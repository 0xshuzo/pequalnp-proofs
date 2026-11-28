import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_48372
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
def graph : Sig := (bitLimbs [0xfee8eac8,0xeee0e080fee8eac8eee0,0xe080fee8eac8eee0e080,0xfee8eac8eee0e080fee8,0xeac8eee0e080fee8eac8,0xeee0e080fee8eac8eee0,0xe080fee8eac8eee0e080])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1 && x 2) || (x 0 && x 2 && x 3) || (x 1 && x 2 && x 3) || (x 0 && x 2 && x 4) || (x 1 && x 2 && x 4) || (x 0 && x 3 && x 4) || (x 1 && x 3 && x 4) || (x 0 && x 1 && x 5) || (x 1 && x 2 && x 5) || (x 0 && x 3 && x 5) || (x 2 && x 3 && x 4 && x 5)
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
  if m=4135 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4123 then (x 1) ||| (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2108 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 3 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2106 then (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2103 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2102 then (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 1 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) else
  if m=2095 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 1 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2093 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2091 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 5) else
  if m=2087 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 5) else
  if m=2079 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2078 then (x 1 &&& x 2) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2077 then (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=2071 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 4) else
  if m=2063 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) else
  if m=58 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=57 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4 &&& x 5) else
  if m=54 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4 &&& x 5) else
  if m=53 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=51 then (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) else
  if m=46 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3 &&& x 5) else
  if m=45 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 1 &&& x 5) else
  if m=37 then (x 0 &&& x 2) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=28 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=27 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=22 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=19 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5)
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
  if m=4135 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4123 then (x 1) ||| (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2108 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 3 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2106 then (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) else
  if m=2103 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2102 then (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 1 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) else
  if m=2095 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 1 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2093 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2091 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 5) else
  if m=2087 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 5) else
  if m=2079 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2078 then (x 1 &&& x 2) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2077 then (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=2071 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 4) else
  if m=2063 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) ||| (x 2 &&& x 5) else
  if m=58 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=57 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4 &&& x 5) else
  if m=54 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4 &&& x 5) else
  if m=53 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=51 then (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) else
  if m=46 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3 &&& x 5) else
  if m=45 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 1 &&& x 5) else
  if m=37 then (x 0 &&& x 2) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=28 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=27 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=22 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=19 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
set_option maxHeartbeats 2000000 in
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  by_cases h0 : m=4135
  · simp only [graphGoal,liftGoal,if_pos h0,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h1 : m=4126
  · simp only [graphGoal,liftGoal,if_neg h0,if_pos h1,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h2 : m=4125
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_pos h2,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h3 : m=4123
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_pos h3,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h4 : m=4119
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos h4,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h5 : m=4111
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_pos h5,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h6 : m=2110
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_pos h6,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h7 : m=2109
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_pos h7,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h8 : m=2108
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_pos h8,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h9 : m=2107
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_pos h9,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h10 : m=2106
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_pos h10,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h11 : m=2103
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_pos h11,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h12 : m=2102
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_pos h12,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h13 : m=2101
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_pos h13,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h14 : m=2099
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_pos h14,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h15 : m=2095
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_pos h15,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h16 : m=2093
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_pos h16,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h17 : m=2091
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_pos h17,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h18 : m=2087
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_pos h18,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h19 : m=2079
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_pos h19,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h20 : m=2078
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_pos h20,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h21 : m=2077
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_pos h21,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h22 : m=2075
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_pos h22,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h23 : m=2071
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_pos h23,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h24 : m=2063
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_pos h24,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h25 : m=60
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_pos h25,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h26 : m=58
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_pos h26,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h27 : m=57
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_pos h27,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h28 : m=54
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_pos h28,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h29 : m=53
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_pos h29,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h30 : m=51
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_pos h30,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h31 : m=46
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_pos h31,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h32 : m=45
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_pos h32,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h33 : m=43
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_pos h33,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h34 : m=37
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_pos h34,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h35 : m=28
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_pos h35,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h36 : m=27
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_pos h36,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h37 : m=25
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_pos h37,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h38 : m=22
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_pos h38,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h39 : m=19
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_pos h39,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide)]
  by_cases h40 : m=14
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_pos h40,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h41 : m=13
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_pos h41,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h42 : m=11
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_pos h42,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide)]
  by_cases h43 : m=7
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_pos h43,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide)]
  simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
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
private def limbs80 (pages : Array (Array Nat)) (i : Nat) : Nat :=
  ((pages[i/32]?).getD #[])[i%32]?.getD 0

def packedAt (word : Nat → Nat) (pos len : Nat) :=
  let i := pos/80
  let shift := pos % 80
  let lo := word i >>> shift
  if shift+len ≤ 80 then lo &&& ((1 <<< len)-1)
  else (lo ||| (word (i+1) <<< (80-shift))) &&& ((1 <<< len)-1)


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



def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276677320 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.and,[4,3]⟩,⟨.or,[2,0]⟩,⟨.and,[4,2]⟩,⟨.and,[7,5]⟩,⟨.or,[8,3]⟩,⟨.or,[0,10]⟩,⟨.and,[11,2]⟩,⟨.or,[12,6]⟩,⟨.and,[0,10]⟩,⟨.or,[1,14]⟩,⟨.and,[9,6]⟩,⟨.or,[13,9]⟩,⟨.and,[17,15]⟩,⟨.or,[18,16]⟩], 19⟩
theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 14 := rfl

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

def lowRow (i : Fin 6) : Row := Fin.ofNat 512 (([6, 5, 3, 5, 5, 3] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (([6, 5, 3, 5, 5, 3] : List Nat).getD i.val 0))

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
theorem replaceShort 
    (lower : Impossible true graph 11 instanceInputs.toFinset) (gates : List Gate) (o : Nat) (width : gates.length ≤ 12)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 6 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 6 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 14 ≤ gates.length
  · exact ⟨smallCircuit.gates,smallCircuit.output,witnessMonotone,witnessSize.symm ▸ big,witnessCorrect⟩
  by_cases mono : ∀ g ∈ gates, g.op ≠ GateOp.not
  · exact ⟨gates,o,noNotReuse fit mono,Nat.le_refl _,correct⟩
  push Not at mono
  obtain ⟨g,hg,hop⟩ := mono
  have lt : gates.countP (fun q => !isNot q) < gates.length := by
    rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
      simp [isNot,hop] at eq
  have legal : PEqualNP.MetaComplexity.FanInTwo (Circuit.mk gates o) := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨k,hk,run⟩ := physicalSigned (Circuit.mk gates o) legal correct
  change k ≤ gates.countP (fun q => !isNot q) at hk
  exact (lower k (by omega) run).elim

def g7Y : Array (Bits × Bits) := #[((bitLimbs [0xb5dfb5dfb5dfb5dfb5,0xdfb5dfb5dfb5dfb5dfb5]),(bitLimbs [0x942094209420942094,0x20942094209420942094])),((bitLimbs [0xeeeeeeeeeeeeeeeeee,0xeeeeeeeeeeeeeeeeeeee]),(bitLimbs [0x281228122812281228,0x12281228122812281228])),((bitLimbs [0xdb7bdb7bdb7bdb7bdb,0x7bdb7bdb7bdb7bdb7bdb]),(bitLimbs [0x38803880388038803,0x88038803880388038803])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g7C : List ColumnInfo := []
def g7A : List (List Nat) := [[],[33],[16],[16,32],[32,16],[32]]
def g7D3 (j : Nat) := if j=0 then 0x7 else 0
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
def K7 := extendKnown [] 4 [(7,[]),(11,[50]),(13,[33,49]),(14,[16,32,48]),(19,[66,50]),(22,[16,32,64,48]),(25,[49,66]),(28,[32,49,64,16]),(37,[33,81,49,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V7 : Known true K7 := extend_ok (m:=7) baseKnown low7 (by decide +kernel)
def g15Y : Array (Bits × Bits) := #[((bitLimbs [0xdadebf5bfd9fdadebf,0x5bfd9fdadebf5bfd9fda]),(bitLimbs [0x1a2544cbc5431a2544,0xcbc5431a2544cbc5431a])),((bitLimbs [0xaf7fd2ff7b79af7fd2,0xff7b79af7fd2ff7b79af]),(bitLimbs [0xab805d1aaa48ab805d,0x1aaa48ab805d1aaa48ab])),((bitLimbs [0xffffffffffffffffff,0xffffffffffffffffffff]),(bitLimbs [0xf403810058b1f40381,0x58b1f403810058b1f4])),((bitLimbs [0x77b9edfcffe677b9ed,0xfcffe677b9edfcffe677]),(bitLimbs [0x474e1886b146474e18,0x86b146474e1886b14647])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g15C : List ColumnInfo := [(0,4,11,0,4)]
def g15A : List (List Nat) := [[],[49],[16],[16,48],[48,16],[48]]
def g15D4 (j : Nat) := if j=0 then 0x1f else 0
def g15L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g15D4)
  | _ => emptyPacking
def g15I (_ _ : Nat) : Option (Nat × Nat) := none
def g15 : Forest := ⟨15,4,fun i => g15Y[i]?.getD (0,0),g15C,g15A,g15L,g15I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15P4_0 : block g15 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g15B4 : block g15 4 0 1=true := g15P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15T : checkedTables g15 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g15 0 0 0 = true)
  · exact (rfl : block g15 1 0 0 = true)
  · exact (rfl : block g15 2 0 0 = true)
  · exact (rfl : block g15 3 0 0 = true)
  · exact g15B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g15G : graphValid g15 (boundsBefore K7) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low15 : Lower true (varsX 15) (graphGoal 15) 5 := lower_forest (g:=g15) (i:=0) (hints:=671877638) (before_sound K7 V7) g15G g15T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K15 := extendKnown K7 5 [(15,[]),(23,[67]),(29,[32,49,65]),(30,[32,49,16,64]),(39,[33,83,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V15 : Known true K15 := extend_ok (m:=15) V7 low15 (by decide +kernel)
def g27Y : Array (Bits × Bits) := #[((bitLimbs [0xfe7faf77fffbbfbffc,0xff5eeffff77f7ff9febd]),(bitLimbs [0x28070c080040612850,0xe18100080c250a01c30])),((bitLimbs [0xa7b1d7bcdbfe6bff4f,0x63af79b7fcd7fe9ec75e]),(bitLimbs [0x8070d303550092d100,0xe1a606aa0125a201c34c])),(0x0,0x0),((bitLimbs [0x5beef8dbb7cff7ccb7,0xddf1b76f9fef996fbbe3]),(bitLimbs [0x1350b0e442a08e0426,0xa161c885411c084d42c3])),((bitLimbs [0xaba87d9d523df74357,0x50fb3aa47bee86aea1f6]),(bitLimbs [0x12ac6da2a9e8513225,0x58db4553d0a2644ab1b6])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g27C : List ColumnInfo := [(0,16,11,0,4)]
def g27A : List (List Nat) := [[],[49]]
def g27D4 (j : Nat) := if j=0 then 0x1f else 0
def g27L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g27D4)
  | _ => emptyPacking
def g27I (_ _ : Nat) : Option (Nat × Nat) := none
def g27 : Forest := ⟨27,4,fun i => g27Y[i]?.getD (0,0),g27C,g27A,g27L,g27I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P4_0 : block g27 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B4 : block g27 4 0 1=true := g27P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27T : checkedTables g27 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g27 0 0 0 = true)
  · exact (rfl : block g27 1 0 0 = true)
  · exact (rfl : block g27 2 0 0 = true)
  · exact (rfl : block g27 3 0 0 = true)
  · exact g27B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27G : graphValid g27 (boundsBefore K15) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low27 : Lower true (varsX 27) (graphGoal 27) 5 := lower_forest (g:=g27) (i:=0) (hints:=687328985602) (before_sound K15 V15) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K15 5 [(27,[]),(43,[48,16,84]),(45,[33,84]),(46,[16,32,84]),(54,[16,32,67,83]),(57,[49,33,66,82]),(2071,[16,50]),(2087,[32,16,49,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V15 low27 (by decide +kernel)
def g51Y : Array (Bits × Bits) := #[((bitLimbs [0xef67f2dfef5eec7fef,0x67f2dfef5eec7fef67f2]),(bitLimbs [0x4445c02001a080c544,0x45c02001a080c54445c0])),((bitLimbs [0xb698ddbb9aabffc1b6,0x98ddbb9aabffc1b698dd]),(bitLimbs [0xa0c8d445a5c030c6a0,0xc8d445a5c030c6a0c8d4])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xd5fe8ff7dff9bff0d5,0xfe8ff7dff9bff0d5fe8f]),(bitLimbs [0x8120b0a02044e3008,0x120b0a02044e3008120b])),((bitLimbs [0x7aa375aebd96ea5f7a,0xa375aebd96ea5f7aa375]),(bitLimbs [0x1a3235514e0178221a,0x3235514e0178221a3235])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g51C : List ColumnInfo := []
def g51A : List (List Nat) := [[],[64,81]]
def g51D3 (j : Nat) := if j=0 then 0xf else 0
def g51L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g51D3)
  | _ => emptyPacking
def g51I (_ _ : Nat) : Option (Nat × Nat) := none
def g51 : Forest := ⟨51,3,fun i => g51Y[i]?.getD (0,0),g51C,g51A,g51L,g51I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51P3_0 : block g51 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g51B3 : block g51 3 0 1=true := g51P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51T : checkedTables g51 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g51 0 0 0 = true)
  · exact (rfl : block g51 1 0 0 = true)
  · exact (rfl : block g51 2 0 0 = true)
  · exact g51B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51G : graphValid g51 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low51 : Lower true (varsX 51) (graphGoal 51) 4 := lower_forest (g:=g51) (i:=0) (hints:=35253091573776) (before_sound K27 V27) g51G g51T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K51 := extendKnown K27 4 [(51,[]),(2063,[33,65,83]),(2102,[16,64,32]),(2106,[48,32,84]),(4135,[50,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V51 : Known true K51 := extend_ok (m:=51) V27 low51 (by decide +kernel)
def g53Y : Array (Bits × Bits) := #[((bitLimbs [0xdefdfcf7fefffffede,0xfdfcf7fefffffedefdfc]),(bitLimbs [0x880848080000400888,0x8480800004008880848])),(0x0,0x0),((bitLimbs [0x6f4e177c79577eab6f,0x4e177c79577eab6f4e17]),(bitLimbs [0x41c61683e6220c9241,0xc61683e6220c9241c616])),(0x0,0x0),((bitLimbs [0xa9b78bcded7ccf27a9,0xb78bcded7ccf27a9b78b]),(bitLimbs [0x10d781320c92362510,0xd781320c92362510d781])),((bitLimbs [0xf522e75b2feb5e5df5,0x22e75b2feb5e5df522e7]),(bitLimbs [0x3430a7a450709a9034,0x30a7a450709a903430a7])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g53C : List ColumnInfo := []
def g53A : List (List Nat) := [[],[84],[66],[66,82],[82,66],[82]]
private def g53D3Page0 : Array Nat := #[0x2b10910ae42042b50810,0x19d43887948421af4244,0x91e61230602790e2]
def g53D3 := limbs80 #[g53D3Page0]
private def g53D4Page0 : Array Nat := #[0xfc21fe21f843e887c10,0x48f30918301f887e9]
def g53D4 := limbs80 #[g53D4Page0]
private def g53H4Page0 : Array Nat := #[0x34800000102cc0001,0x2153251400014402ec00,0x1a8039803]
def g53H4 := limbs80 #[g53H4Page0]
def g53D5 (j : Nat) := if j=0 then 0xf else 0
private def g53H5Page0 : Array Nat := #[0x3c2000e68302,0x5100000000dd0000,0xa88000000040c0,0x604c0000000001800000,0x410019,0x6180000000e8c00b700,0x29200010680000000,0x0,0x4000000038d001450000,0x37acef878,0x4b8000000]
def g53H5 := limbs80 #[g53H5Page0]
def g53L : Nat → Packing
  | 3 => (7,2,1,0,0,6,0,g53D3)
  | 4 => (7,1,1,0,0,6,0,g53D4)
  | 5 => (1,0,1,0,0,0,0,g53D5)
  | _ => emptyPacking
def g53I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 29 1 8 3 1 g53H4
  | 5 => lookupWord 6 89 1 10 3 3 g53H5
  | _ => fun _ => none
def g53 : Forest := ⟨53,5,fun i => g53Y[i]?.getD (0,0),g53C,g53A,g53L,g53I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P3_0 : block g53 3 0 7=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g53B3 : block g53 3 0 7=true := g53P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P4_0 : block g53 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g53B4 : block g53 4 0 7=true := g53P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P5_0 : block g53 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g53B5 : block g53 5 0 1=true := g53P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53T : checkedTables g53 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g53 0 0 0 = true)
  · exact (rfl : block g53 1 0 0 = true)
  · exact (rfl : block g53 2 0 0 = true)
  · exact g53B3
  · exact g53B4
  · exact g53B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53G : graphValid g53 (boundsBefore K51) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low53 : Lower true (varsX 53) (graphGoal 53) 6 := lower_forest (g:=g53) (i:=0) (hints:=35253091827716) (before_sound K51 V51) g53G g53T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K53 := extendKnown K51 6 [(53,[]),(58,[16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V53 : Known true K53 := extend_ok (m:=53) V51 low53 (by decide +kernel)
def g60Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),((bitLimbs [0xefbfbc7efffaf53bdf,0x7f78fdfff5ea77befef1]),(bitLimbs [0x400990010200090080,0x13200204001201002640])),((bitLimbs [0x53d54fb9b3dd7feca7,0xaa9f7367baffd94f553e]),(bitLimbs [0x32144c862520802464,0x28990c4a410048c85132])),((bitLimbs [0x90fec3ef3f5f8bdf21,0xfd87de7ebf17be43fb0f]),(bitLimbs [0x84a20350c05030c909,0x4406a180a0619212880d])),((bitLimbs [0xfed87a65f6b61443fd,0xb0f4cbed6c2887fb61e9]),(bitLimbs [0x24f06a5a1d4154a649,0xe0d4b43a82a94c93c1a9])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g60C : List ColumnInfo := [(32,0,28,0,4)]
def g60A : List (List Nat) := [[],[67]]
def g60D4 (j : Nat) := if j=0 then 0x1f else 0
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
theorem g60G : graphValid g60 (boundsBefore K53) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low60 : Lower true (varsX 60) (graphGoal 60) 5 := lower_forest (g:=g60) (i:=0) (hints:=141012905230336) (before_sound K53 V53) g60G g60T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K60 := extendKnown K53 5 [(60,[]),(2091,[32,65,16,48]),(2093,[16,64,48,83]),(2099,[32,49,16]),(2101,[16,48,84]),(2108,[50]),(4125,[16,80]),(4126,[81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V60 : Known true K60 := extend_ok (m:=60) V53 low60 (by decide +kernel)
def g2075Y : Array (Bits × Bits) := #[((bitLimbs [0x75ef25b6f9ffa3f75e,0xf25b6f9ffa3f75ef25b6]),(bitLimbs [0x110025800680040110,0x2580068004011002580])),((bitLimbs [0x9af9fe4df6c77fe9af,0x9fe4df6c77fe9af9fe4d]),(bitLimbs [0x1480c0834002000,0x1480c08340020001480c])),(0x0,0x0),((bitLimbs [0xd5b2db235de5bc7d5b,0x2db235de5bc7d5b2db23]),(bitLimbs [0x8cb40223a04a40d8cb,0x40223a04a40d8cb40223])),((bitLimbs [0xaf6772f89edee90af6,0x772f89edee90af6772f8]),(bitLimbs [0x87612706102325087,0x61270610232508761270])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2075C : List ColumnInfo := [(8,0,19,0,4)]
def g2075A : List (List Nat) := [[],[67],[16],[16,67]]
def g2075D4 (j : Nat) := if j=0 then 0x1f else 0
def g2075L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g2075D4)
  | _ => emptyPacking
def g2075I (_ _ : Nat) : Option (Nat × Nat) := none
def g2075 : Forest := ⟨2075,4,fun i => g2075Y[i]?.getD (0,0),g2075C,g2075A,g2075L,g2075I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075P4_0 : block g2075 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2075B4 : block g2075 4 0 1=true := g2075P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075T : checkedTables g2075 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2075 0 0 0 = true)
  · exact (rfl : block g2075 1 0 0 = true)
  · exact (rfl : block g2075 2 0 0 = true)
  · exact (rfl : block g2075 3 0 0 = true)
  · exact g2075B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075G : graphValid g2075 (boundsBefore K60) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2075 : Lower true (varsX 2075) (graphGoal 2075) 5 := lower_forest (g:=g2075) (i:=0) (hints:=68853694978) (before_sound K60 V60) g2075G g2075T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2075 := extendKnown K60 5 [(2075,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2075 : Known true K2075 := extend_ok (m:=2075) V60 low2075 (by decide +kernel)
def g2077Y : Array (Bits × Bits) := #[((bitLimbs [0xff7b7d9fdfff1ffff7,0xb7d9fdfff1ffff7b7d9f]),(bitLimbs [0x364015162080a62364,0x15162080a6236401516])),(0x0,0x0),((bitLimbs [0xf5d6c3f56fb9f35f5d,0x6c3f56fb9f35f5d6c3f5]),(bitLimbs [0xe80652b590149cce80,0x652b590149cce80652b5])),((bitLimbs [0xbebffe7bbeeffefbeb,0xffe7bbeeffefbebffe7b]),(bitLimbs [0x88b80a49403c01188b,0x80a49403c01188b80a49])),((bitLimbs [0xf1f6abe675b7e5ef1f,0x6abe675b7e5ef1f6abe6]),(bitLimbs [0x131aa9e28849338131,0xaa9e28849338131aa9e2])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2077C : List ColumnInfo := [(0,4,25,0,4)]
def g2077A : List (List Nat) := [[],[66],[48],[48,66]]
def g2077D4 (j : Nat) := if j=0 then 0x1f else 0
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
theorem g2077G : graphValid g2077 (boundsBefore K2075) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2077 : Lower true (varsX 2077) (graphGoal 2077) 5 := lower_forest (g:=g2077) (i:=0) (hints:=343736057864) (before_sound K2075 V2075) g2077G g2077T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2077 := extendKnown K2075 5 [(2077,[]),(2078,[16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2077 : Known true K2077 := extend_ok (m:=2077) V2075 low2077 (by decide +kernel)
def g4111Y : Array (Bits × Bits) := #[((bitLimbs [0x3f6997f9e86ed67ed3,0x2ff3d0ddacfda65fe7a1]),(bitLimbs [0x48800294810280910,0x52902050122000a520])),((bitLimbs [0xdf4e679d13fb6bbe9c,0xcf3a27f6d77d399e744f]),(bitLimbs [0x10041410c4d00020,0x8282189a00040105043])),((bitLimbs [0x56f6d97ec5bd74aded,0xb2fd8b7ae95bdb65fb16]),(bitLimbs [0xb80211008502017004,0x22010a0402e008440214])),((bitLimbs [0xf69b7ce63e36cfed36,0xf9cc7c6d9fda6df398f8]),(bitLimbs [0x32040c22209000640,0x81844412000c81030888])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4111C : List ColumnInfo := [(1,0,14,0,4),(2,0,13,0,4),(4,0,11,0,4),(8,0,7,0,4)]
def g4111A : List (List Nat) := [[],[50],[33],[33,49],[49,33],[49],[16],[16,50],[16,32],[16,32,48],[16,48,32],[16,48],[32,16],[32,16,49],[32],[32,48],[32,49],[32,49,16],[48,16,33],[48,16],[48,32],[48],[48,33,16],[48,33]]
private def g4111D3Page0 : Array Nat := #[0x23ea6a1221e12148110,0x8028]
def g4111D3 := limbs80 #[g4111D3Page0]
private def g4111D4Page0 : Array Nat := #[0x2fd0910bd42443e48110,0x609085870]
def g4111D4 := limbs80 #[g4111D4Page0]
def g4111H4 (j : Nat) := if j=0 then 0x389 else 0
def g4111D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
private def g4111H5Page0 : Array Nat := #[0x2000000000000000138c,0x80c1801c00009401e,0x104003700000000000]
def g4111H5 := limbs80 #[g4111H5Page0]
def g4111D6 (j : Nat) := if j=0 then 0x3904f else 0
private def g4111H6Page0 : Array Nat := #[0xb0940024000c15a80000,0xf200000000000001]
def g4111H6 := limbs80 #[g4111H6Page0]
def g4111L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g4111D3)
  | 4 => (3,2,2,0,0,5,0,g4111D4)
  | 5 => (1,1,2,0,0,0,0,g4111D5)
  | 6 => (1,0,2,0,0,0,0,g4111D6)
  | _ => emptyPacking
def g4111I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g4111H4
  | 5 => lookupWord 2 31 2 9 2 3 g4111H5
  | 6 => lookupWord 1 17 0 9 0 5 g4111H6
  | _ => fun _ => none
def g4111 : Forest := ⟨4111,6,fun i => g4111Y[i]?.getD (0,0),g4111C,g4111A,g4111L,g4111I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111P3_0 : block g4111 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4111B3 : block g4111 3 0 2=true := g4111P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111P4_0 : block g4111 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4111B4 : block g4111 4 0 3=true := g4111P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111P5_0 : block g4111 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4111B5 : block g4111 5 0 1=true := g4111P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111P6_0 : block g4111 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4111B6 : block g4111 6 0 1=true := g4111P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111T : checkedTables g4111 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4111 0 0 0 = true)
  · exact (rfl : block g4111 1 0 0 = true)
  · exact (rfl : block g4111 2 0 0 = true)
  · exact g4111B3
  · exact g4111B4
  · exact g4111B5
  · exact g4111B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111G : graphValid g4111 (boundsBefore K2077) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4111 : Lower true (varsX 4111) (graphGoal 4111) 7 := lower_forest (g:=g4111) (i:=0) (hints:=134480386) (before_sound K2077 V2077) g4111G g4111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4111 := extendKnown K2077 7 [(4111,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4111 : Known true K4111 := extend_ok (m:=4111) V2077 low4111 (by decide +kernel)
def g4119Y : Array (Bits × Bits) := #[((bitLimbs [0xc4ffcdee6badc4ffcd,0xee6badc4ffcdee6badc4]),0x0),((bitLimbs [0xb8d5f2e59eb2b8d5f2,0xe59eb2b8d5f2e59eb2b8]),(bitLimbs [0x98240c128a0098240c,0x128a0098240c128a0098])),((bitLimbs [0x13772bb9b6c713772b,0xb9b6c713772bb9b6c713]),(bitLimbs [0x1889020108f018890,0x20108f01889020108f01])),(0x0,0x0),((bitLimbs [0x6bed357dd8546bed35,0x7dd8546bed357dd8546b]),(bitLimbs [0x6213420d0100621342,0xd01006213420d010062])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4119C : List ColumnInfo := [(1,0,22,0,4)]
def g4119A : List (List Nat) := [[],[66],[33],[33,65],[65,33],[65]]
def g4119D4 (j : Nat) := if j=0 then 0x1f else 0
def g4119L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g4119D4)
  | _ => emptyPacking
def g4119I (_ _ : Nat) : Option (Nat × Nat) := none
def g4119 : Forest := ⟨4119,4,fun i => g4119Y[i]?.getD (0,0),g4119C,g4119A,g4119L,g4119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4119P4_0 : block g4119 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4119B4 : block g4119 4 0 1=true := g4119P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4119T : checkedTables g4119 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4119 0 0 0 = true)
  · exact (rfl : block g4119 1 0 0 = true)
  · exact (rfl : block g4119 2 0 0 = true)
  · exact (rfl : block g4119 3 0 0 = true)
  · exact g4119B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4119G : graphValid g4119 (boundsBefore K4111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4119 : Lower true (varsX 4119) (graphGoal 4119) 5 := lower_forest (g:=g4119) (i:=0) (hints:=137439479808) (before_sound K4111 V4111) g4119G g4119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4119 := extendKnown K4111 5 [(4119,[]),(4123,[16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4119 : Known true K4119 := extend_ok (m:=4119) V4111 low4119 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((bitLimbs [0x57d57becfefe5fdb73,0xaebef77b2ba6dffbb612]),(bitLimbs [0xc898006b45a080ae2,0x2c8283702af8ceb2b412])),((bitLimbs [0xabeecf3bd1fbad3ccf,0x75ffeba5fc5fa066ddfd]),(bitLimbs [0x2d48630024017a0683,0x60a8e8f0b25e80669978])),((bitLimbs [0x77faab5ffd3ebde5e8,0xeffffabf7e94ffcac77f]),(bitLimbs [0x900514c1403195404c,0xc956540f040433484747])),((bitLimbs [0xedb75cee2fd9fe7b7f,0x7bc42fcff3ff51b77ba3]),(bitLimbs [0x55941d3b812402331c,0x82442f096253f1837aa1])),((bitLimbs [0xdfedfcf54ef7629e9f,0xff335d73f5eb7f3df8cc]),(bitLimbs [0xa234aa901da4c89885,0xb771845b5188253dc08c])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(0,1,4126,0,5),(0,2,4125,0,5),(0,4,2075,0,5),(1,0,30,0,5),(2,0,29,0,5),(8,0,23,0,5),(16,0,15,0,5),(8,4,19,0,4),(16,4,11,0,4)]
def g31A : List (List Nat) := [[],[67],[16],[16,67]]
def g31D6 (j : Nat) := if j=0 then 0x1cc520e420809fd43 else 0
def g31D7 (j : Nat) := if j=0 then 0x43b2a190813f else 0
def g31H7 (j : Nat) := if j=0 then 0xa0 else 0
def g31L : Nat → Packing
  | 6 => (1,1,4,0,0,0,0,g31D6)
  | 7 => (1,0,4,0,0,0,0,g31D7)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g31H7
  | _ => fun _ => none
def g31 : Forest := ⟨31,7,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : block g31 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : block g31 6 0 1=true := g31P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P7_0 : block g31 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B7 : block g31 7 0 1=true := g31P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact (rfl : block g31 4 0 0 = true)
  · exact (rfl : block g31 5 0 0 = true)
  · exact g31B6
  · exact g31B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K4119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 8 := lower_forest (g:=g31) (i:=0) (hints:=344269261318) (before_sound K4119 V4119) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K4119 8 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V4119 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((bitLimbs [0x57fca7efadfecdef7a,0xff9dbbbf46dfcfff1e63]),(bitLimbs [0xb88804008f8f42cc08,0xbc9722040267cf361463])),((bitLimbs [0xeff77ddbf7bf7379df,0xd9ffcdd7bba4fcbeedfc]),(bitLimbs [0xb0a2afca0060a00017,0x71258f8223b064ba683c])),((bitLimbs [0xfee7fdf3ffa5bb769d,0x93ebf7ddbdeff7c6e7be]),(bitLimbs [0xe4d0007341a16f088,0x824ae05de4c809c4879a])),((bitLimbs [0x9b2bf62fec57fc9737,0xae99f2eff77b3763ba8f]),(bitLimbs [0x93e0eab51131801711,0x22dd1eabd0307263aa85])),(0x0,0x0),((bitLimbs [0xbdfbce5f567e4fcde7,0xfe775db3eed1997d79d1]),(bitLimbs [0xa44a1304af63d916e,0x88427d994c11b94d79c0])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(0,2,2093,0,5),(0,4,2091,0,5),(8,0,39,0,5),(32,0,15,0,5),(0,8,4135,0,4),(0,32,2063,0,4),(8,2,37,0,4),(32,4,11,0,4)]
def g47A : List (List Nat) := [[],[33,83]]
private def g47D4Page0 : Array Nat := #[0xd554c210435553c4010,0x3]
def g47D4 := limbs80 #[g47D4Page0]
private def g47D5Page0 : Array Nat := #[0xf421043ee20085754c10,0xbaa6085f94810be29021,0xf14930bf296217c52c43,0xf280437d50086fca5185,0xc5050efca120df54241b,0x4640261b1000bfa82877,0xc8c2bca7a17d77675751,0x20402906210208015402,0x520c4100c01461146100,0x18820002080180]
def g47D5 := limbs80 #[g47D5Page0]
def g47H5 (j : Nat) := if j=0 then 0x3e4 else 0
private def g47D6Page0 : Array Nat := #[0xfc21fe30fd30ff10fc10,0xc294724c2600fd43fe41,0x543a21021950e88408ec,0xa65432101d950c860086,0x543a291025d952ce8840,0x1d950ca4600a7]
def g47D6 := limbs80 #[g47D6Page0]
private def g47H6Page0 : Array Nat := #[0x2a4000d0000001ea100,0xbc148400000000000000,0x9456640c01ee0033c002,0x80000000000027006990,0x32000a0005c]
def g47H6 := limbs80 #[g47H6Page0]
def g47D7 (j : Nat) := if j=0 then 0x1f3440df else 0
private def g47H7Page0 : Array Nat := #[0xe600008a00000100,0x800000000000000000,0x45000000000,0x2cc80162d6f200000000,0x7400000000000000,0x0,0x11a]
def g47H7 := limbs80 #[g47H7Page0]
def g47L : Nat → Packing
  | 4 => (2,3,3,0,0,3,0,g47D4)
  | 5 => (16,2,3,0,0,8,0,g47D5)
  | 6 => (7,1,3,0,0,8,0,g47D6)
  | 7 => (1,0,3,0,0,0,0,g47D7)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 3 0 5 1 0 g47H5
  | 6 => lookupWord 4 43 3 9 4 1 g47H6
  | 7 => lookupWord 3 61 3 8 3 1 g47H7
  | _ => fun _ => none
def g47 : Forest := ⟨47,7,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4_0 : block g47 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B4 : block g47 4 0 2=true := g47P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_1 : block g47 5 1 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 16=true := (@block_merge g47 5 0 1 15 g47P5_0 g47P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 7=true := g47P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P7_0 : block g47 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B7 : block g47 7 0 1=true := g47P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 7 := by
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 8 := lower_forest (g:=g47) (i:=0) (hints:=105553788144134) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 8 [(47,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[((bitLimbs [0xfb99e7bbf0ebffedfa,0xf6fafdcd3a8ffeffc39d]),(bitLimbs [0x80e88a40020de3f06c,0x36696d84128d8676429d])),((bitLimbs [0xffef7ffcbfdef67eef,0xffbdfe7be7fbe32d7ffe]),(bitLimbs [0x8107ccd07183840402,0xc23d84baa50a4309693e])),((bitLimbs [0xbffedc7fffbfebdbf5,0xf9cfcfbfff7f3fdabefb]),(bitLimbs [0x505802ae0a02104bad,0xb982400b18602cd896e2])),(0x0,0x0),((bitLimbs [0x7d7da24f737f89e571,0x8de35fb7bc5eddd7f40b]),(bitLimbs [0xe922b5594804460751,0x3953b85ac1a9387f409])),((bitLimbs [0xe4f3fbdc9d62977e6e,0x5f7e335beba8f5e75b64]),(bitLimbs [0x656c133390e032936d,0x6c563255760071e71b40])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(0,2,2101,0,5),(0,4,2099,0,5),(0,16,2087,0,5),(0,32,2071,0,5),(16,0,39,0,5),(32,0,23,0,5),(0,1,2102,0,4),(0,48,7,0,4),(16,2,37,0,4),(32,4,19,0,4)]
def g55A : List (List Nat) := [[],[33,84]]
private def g55D4Page0 : Array Nat := #[0x9759632043e02108010,0x3]
def g55D4 := limbs80 #[g55D4Page0]
private def g55D5Page0 : Array Nat := #[0xf421043f640087e08010,0xfca4085f14810ef19021,0xf94b10ef19621dd53042,0x138c090483002fca010d,0x20480420000611c9b18,0x50c20040440821440c21]
def g55D5 := limbs80 #[g55D5Page0]
def g55H5 (j : Nat) := if j=0 then 0x326 else 0
private def g55D6Page0 : Array Nat := #[0xfc21ff10fc10be41bc41,0x82d0728808bd8a572e00,0x8310404a0f41ca201d2,0x168316841882025062d,0x128354b420c41]
def g55D6 := limbs80 #[g55D6Page0]
private def g55H6Page0 : Array Nat := #[0x68000000000000000101,0x1808080000,0x48013100001c400e2d8c,0x41000000041c67b7b4d,0x1c60]
def g55H6 := limbs80 #[g55H6Page0]
def g55D7 (j : Nat) := if j=0 then 0x2a19080df else 0
private def g55H7Page0 : Array Nat := #[0x2e64400d3686fcc03605,0x3484]
def g55H7 := limbs80 #[g55H7Page0]
def g55L : Nat → Packing
  | 4 => (2,3,4,0,0,3,0,g55D4)
  | 5 => (10,2,4,0,0,8,0,g55D5)
  | 6 => (5,1,4,0,0,8,0,g55D6)
  | 7 => (1,0,4,0,0,0,0,g55D7)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 5 1 0 g55H5
  | 6 => lookupWord 3 37 3 9 4 1 g55H6
  | 7 => lookupWord 2 11 3 8 3 1 g55H7
  | _ => fun _ => none
def g55 : Forest := ⟨55,7,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P4_0 : block g55 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B4 : block g55 4 0 2=true := g55P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_0 : block g55 5 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : block g55 5 0 10=true := g55P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_2 : block g55 6 2 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B6 : block g55 6 0 5=true := (@block_merge g55 6 0 2 3 g55P6_0 g55P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P7_0 : block g55 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B7 : block g55 7 0 1=true := g55P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact g55B4
  · exact g55B5
  · exact g55B6
  · exact g55B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 8 := lower_forest (g:=g55) (i:=0) (hints:=105896714439174) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 8 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((bitLimbs [0xff7fffec79eff3afe8,0xffff7f87fe4fefbee3ef]),(bitLimbs [0xc0410202b5c10a98e0,0x6ce479070423790aa3ed])),((bitLimbs [0xeca9bfffff335f563f,0xa5b9ea7eddf3bfcf7cb9]),(bitLimbs [0x14604b05ca2cd3e8c,0xcd0062aed9f213cf7809])),(0x0,0x0),((bitLimbs [0x5ff7ed9bafffbdffff,0x5e6fdffd6ffd5571ff5f]),(bitLimbs [0x1d4823c9511a58219f,0x530b00b32c4915706c5e])),((bitLimbs [0x76f25dfbd7ff9ef5bf,0x2e4f9b7dfbb7b15dbe73]),(bitLimbs [0xa8234d4a8605a10031,0x8e4daa4073ace81d9633])),((bitLimbs [0xefeff2fe7d386baa7c,0xf7f3e79b96caefbed9bc]),(bitLimbs [0x5eaf95434267252229,0xa13787b8a308ccb4d9b0])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(0,16,43,0,5)]
def g59A : List (List Nat) := [[],[48,84]]
def g59D5 (j : Nat) := if j=0 then 0x3f else 0
def g59L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g59D5)
  | _ => emptyPacking
def g59I (_ _ : Nat) : Option (Nat × Nat) := none
def g59 : Forest := ⟨59,5,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B5 : block g59 5 0 1=true := g59P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact (rfl : block g59 4 0 0 = true)
  · exact g59B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 6 := lower_forest (g:=g59) (i:=0) (hints:=106173873270808) (before_sound K55 V55) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K55 6 [(59,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V55 low59 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[((bitLimbs [0xfffffffafefbf7ffff,0xeffbffbd7feffffe7f77]),(bitLimbs [0x40011203215026536f,0x258e934728090845b67])),(0x0,0x0),((bitLimbs [0x6fabd6bdf7bdafb2b5,0xbbee5b7eaafeae9bafea]),(bitLimbs [0xec3021eec348108580,0x9ba6902f28ee899ba4e2])),((bitLimbs [0xfff7ffe72b7ffbdfdb,0xf7bff7ffff5953f7f8dd]),(bitLimbs [0x83b88c304017900c10,0xb4a20781ce1d4372a89d])),((bitLimbs [0xfcefab3fddf73c66a7,0xbb7d2fcafdb6ed2de7be]),(bitLimbs [0xb90e319104a1ea8a61,0x21e922ca11357d2d6798])),((bitLimbs [0xcdd6367f77166dcd49,0xdc74fe6be319faef91a9]),(bitLimbs [0x37e23a53d189419621,0xc816decdb1a132ef9128])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g61C : List ColumnInfo := [(0,8,53,0,6),(0,1,2108,0,5),(0,4,57,0,5),(0,16,45,0,5),(0,32,2077,0,5),(32,0,29,0,5),(0,36,25,0,4),(32,1,28,0,4)]
def g61A : List (List Nat) := [[],[66]]
def g61D4 (j : Nat) := if j=0 then 0x26e6214c10 else 0
private def g61D5Page0 : Array Nat := #[0x7e53042f8a6087d0c410,0x741843c2a540bf28063,0xa40]
def g61D5 := limbs80 #[g61D5Page0]
def g61H5 (j : Nat) := if j=0 then 0x0 else 0
private def g61D6Page0 : Array Nat := #[0x550c8600ab80fc31fc10,0x5c43218021db]
def g61D6 := limbs80 #[g61D6Page0]
private def g61H6Page0 : Array Nat := #[0x90000018f5000003080,0x9]
def g61H6 := limbs80 #[g61H6Page0]
def g61D7 (j : Nat) := if j=0 then 0x163440df else 0
def g61H7 (j : Nat) := if j=0 then 0x29e12 else 0
def g61L : Nat → Packing
  | 4 => (1,3,3,0,0,0,0,g61D4)
  | 5 => (4,2,3,0,0,6,0,g61D5)
  | 6 => (2,1,3,0,0,6,0,g61D6)
  | 7 => (1,0,3,0,0,0,0,g61D7)
  | _ => emptyPacking
def g61I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g61H5
  | 6 => lookupWord 1 13 0 7 2 1 g61H6
  | 7 => lookupWord 1 3 0 6 1 1 g61H7
  | _ => fun _ => none
def g61 : Forest := ⟨61,7,fun i => g61Y[i]?.getD (0,0),g61C,g61A,g61L,g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P4_0 : block g61 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B4 : block g61 4 0 1=true := g61P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5_0 : block g61 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B5 : block g61 5 0 4=true := g61P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6_0 : block g61 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B6 : block g61 6 0 2=true := g61P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P7_0 : block g61 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B7 : block g61 7 0 1=true := g61P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 7 := by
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 8 := lower_forest (g:=g61) (i:=0) (hints:=317003619631116) (before_sound K59 V59) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K59 8 [(61,[]),(62,[16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V59 low61 (by decide +kernel)
def g2079Y : Array (Bits × Bits) := #[((bitLimbs [0xfa7ab5fb753972f3dd,0xb3e8bbcf7da4bb43cea7]),(bitLimbs [0x80d2004810c021089,0x8050090e10841b400ca2])),((bitLimbs [0xffb7a5effaeeb3df7,0xcc37c873f773bcb6752e]),(bitLimbs [0x8020006000f0440754,0x7c0200502a4a25104])),((bitLimbs [0xf5a7f96e5be65dccd3,0xf717277ca6fb52fc9c59]),(bitLimbs [0x1c0814131105b8180b,0x52102244aa3052548459])),((bitLimbs [0x4e04dee9ebd9d6ab3b,0x3fcefded980d65c923dd]),(bitLimbs [0x70d0446872100da316,0x6f0b04c108010489221d])),((bitLimbs [0xf54f3740cbfdbd4122,0xbac6c69df59b5f2fa952]),(bitLimbs [0xa0675082ec43a3c420,0xb08c801bf60d812fa942])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2079C : List ColumnInfo := [(0,16,4111,0,7),(0,4,4123,0,5),(0,8,4119,0,5),(1,0,2078,0,5),(2,0,2077,0,5),(4,0,27,0,5),(8,0,2071,0,5),(1,8,22,0,4),(1,16,14,0,4),(2,4,25,0,4),(16,0,2063,0,4)]
def g2079A : List (List Nat) := [[],[16,50]]
private def g2079D4Page0 : Array Nat := #[0x2c0108619c5456008430,0x21867151d81210c31d2a,0xf5d46448430c68c8a8a4,0x89510c29b3a0c4a88610,0x3087cec2a24298534745,0xb92c22a2614b1c961151,0x36c2a91e6123060297]
def g2079D4 := limbs80 #[g2079D4Page0]
private def g2079D5Page0 : Array Nat := #[0xbd58720442ac6448720,0x109f59432442f9600c91,0x4309f59731c827e650c9,0x8430cf950210c2f96008,0x48430bed81210c27d650,0x448430cf951210c37551,0x51884309fd95210c2bc6,0xd6588430cf952210c375,0x3e54c8430dd547210c27,0x3756254430dd189510c3,0xc3776254430dd989510c,0x4c27c6548530cf151214,0x14c27e6588530cf15221,0x544c33c54c8530ddd472,0x8544c33e6115130cf584,0x96218c33e6215130cf58,0xa0140027f61540329f5,0x3c8e52d48c1a8641783c,0x62d7e5c56b5954a4a114,0x83dfb79dda751ce6cd91,0x96e5593e428ba2888a15,0x20040c1020a00288042,0x70850a120e010000502,0x8228203040400c28406,0x588044142020c0e15010,0x104182000281800c54,0x4000322601860689808,0x80000820460410a0010a,0xa041100]
def g2079D5 := limbs80 #[g2079D5Page0]
private def g2079H5Page0 : Array Nat := #[0x32000000000000b65408,0x20135739a5007138]
def g2079H5 := limbs80 #[g2079H5Page0]
private def g2079D6Page0 : Array Nat := #[0x3e54042dca4085b54810,0xeca2185d544309f2a441,0xf95030b7290616d520c2,0xea8c213c544ca78a8984,0xd51c83da43905f54420b,0xaa3185fd4530bea88617,0xc8110bea8c657d500caf,0x29221fc52443f864887f,0x210c3f842187fcc720ff,0x42987fc8430ff10861fd,0x8630ff90a61fe214c3fa,0xe001ff21cc3fe43187f8,0x1c3a8630a21081801e01,0x9a917204390600ae1322,0x9dd3906e4cf1802d6540,0x94d495521a2841a7ecf7,0x10307012b554ca7545a7,0x501481c40d0145103c04,0x40e2c051838b01081c30,0x1850e2c05183881c0518,0x4a1e68c24062060e2405,0x40c20704002c91c20501,0x1850c2841c002491c614,0xa10700091440d2070187,0x61438820700082461430,0x700061c6143081c0020,0x7185122081c002450c2,0x51110441c50c2841c002,0x24511104518510308118,0x604081c6142045245043,0x51030818102061440c20,0x1440c18061440c180518]
private def g2079D6Page1 : Array Nat := #[0x5185081805081810109,0x32450811020422451028,0x1c614]
def g2079D6 := limbs80 #[g2079D6Page0,g2079D6Page1]
private def g2079H6Page0 : Array Nat := #[0x2462c0021711010d6700,0xc1e8ffd7000002500001,0x400313706a3b02d09001,0x698c43608a837cc001c8,0x88000a3e00b140000004,0x401460e3800092244007,0x57004ea1e48400000319,0x7363000314000c8104d3,0xa0a800a2c4]
def g2079H6 := limbs80 #[g2079H6Page0]
private def g2079D7Page0 : Array Nat := #[0xfd20fc20fe10fd10fc10,0xfe30fd30fc30ff20fe20,0xcc00fe32fd32fc32ff30,0x69a75e541438d628c6b0,0x20c418009a726e8da037,0x524e6290620c0051cc5,0x620c004a4e6290620c0,0x2527314831060028e629,0x41883001493988310600,0x498a4188300109398a,0x9483106001ce6290620c,0x31060028e6290620c004,0x849c831060021273148,0xe520c4180]
def g2079D7 := limbs80 #[g2079D7Page0]
private def g2079H7Page0 : Array Nat := #[0x3b600000000841010,0xa06000000000000004c,0x1c784880,0x1c81c70000,0x50600000000000000,0x31e00,0x0,0x1b5c00000001750000,0x6240000b0012116e000,0x22929900,0x61001134000000000,0x1f580d800380000,0x38380000000000,0x160909000000002cf80,0x1068eb95000a36d08000,0x2af590e1800000000001,0x0,0x0,0x1a2000000000000001,0xe0545000,0x2140000000000000,0xd44000000000000,0x69c726000,0xa00000000000cbe85c4b,0x2c28000005680061]
def g2079H7 := limbs80 #[g2079H7Page0]
def g2079D8 (j : Nat) := if j=0 then 0x3f else 0
private def g2079H8Page0 : Array Nat := #[0xaa408f54f4900489d0f9,0x20059fc593f4,0x16d000026a00007d8,0x4001a6e353130e945e58,0x2dfa4008]
def g2079H8 := limbs80 #[g2079H8Page0]
def g2079L : Nat → Packing
  | 4 => (10,4,4,0,0,6,0,g2079D4)
  | 5 => (35,3,4,0,0,10,0,g2079D5)
  | 6 => (35,2,4,0,0,11,0,g2079D6)
  | 7 => (14,1,4,0,0,10,0,g2079D7)
  | 8 => (1,0,4,0,0,0,0,g2079D8)
  | _ => emptyPacking
def g2079I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 17 4 8 4 0 g2079H5
  | 6 => lookupWord 10 59 4 11 6 1 g2079H6
  | 7 => lookupWord 12 179 2 11 6 1 g2079H7
  | 8 => lookupWord 6 37 3 9 4 1 g2079H8
  | _ => fun _ => none
def g2079 : Forest := ⟨2079,8,fun i => g2079Y[i]?.getD (0,0),g2079C,g2079A,g2079L,g2079I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P4_0 : block g2079 4 0 10=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B4 : block g2079 4 0 10=true := g2079P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P5_0 : block g2079 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P5_1 : block g2079 5 1 34=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B5 : block g2079 5 0 35=true := (@block_merge g2079 5 0 1 34 g2079P5_0 g2079P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P6_0 : block g2079 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P6_11 : block g2079 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P6_20 : block g2079 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B6 : block g2079 6 0 35=true := (@block_merge g2079 6 0 11 24 g2079P6_0 (@block_merge g2079 6 11 9 15 g2079P6_11 g2079P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P7_0 : block g2079 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B7 : block g2079 7 0 14=true := g2079P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P8_0 : block g2079 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B8 : block g2079 8 0 1=true := g2079P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079T : checkedTables g2079 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2079 0 0 0 = true)
  · exact (rfl : block g2079 1 0 0 = true)
  · exact (rfl : block g2079 2 0 0 = true)
  · exact (rfl : block g2079 3 0 0 = true)
  · exact g2079B4
  · exact g2079B5
  · exact g2079B6
  · exact g2079B7
  · exact g2079B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079G : graphValid g2079 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2079 : Lower true (varsX 2079) (graphGoal 2079) 9 := lower_forest (g:=g2079) (i:=0) (hints:=343732126210) (before_sound K61 V61) g2079G g2079T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2079 := extendKnown K61 9 [(2079,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2079 : Known true K2079 := extend_ok (m:=2079) V61 low2079 (by decide +kernel)
def g2095Y : Array (Bits × Bits) := #[((bitLimbs [0xe68e7ff7cfb62903ba,0x69f3a6bff65d9b9392b5]),(bitLimbs [0x430418088149340208,0x410808b9464580911095])),((bitLimbs [0x51f7ee7a33fddb7f70,0xf64df8d70dabe4e8717b]),(bitLimbs [0xf480308a160002030,0xa44908d8410300c80139])),((bitLimbs [0xfe685abf3773edd9af,0xdab37d504bffd1adcf44]),(bitLimbs [0x201084704c00c90986,0xa82600018a81520ce40])),((bitLimbs [0xe9d5f713f9ca76bec5,0xbdcca7acbf952e566e8b]),(bitLimbs [0x900264a20c80801402,0x1084e50490900e066602])),(0x0,0x0),((bitLimbs [0xcf43885f9f84fcc25d,0x5fd795d32b88085f9c72]),(bitLimbs [0x6c26b0533220172641,0x58519422ab6a105f9862])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2095C : List ColumnInfo := [(0,32,4111,0,7)]
def g2095A : List (List Nat) := [[],[50],[16],[16,50],[32,49],[32,49,16],[48,33,16],[48,33]]
def g2095D7 (j : Nat) := if j=0 then 0x3f else 0
def g2095L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g2095D7)
  | _ => emptyPacking
def g2095I (_ _ : Nat) : Option (Nat × Nat) := none
def g2095 : Forest := ⟨2095,7,fun i => g2095Y[i]?.getD (0,0),g2095C,g2095A,g2095L,g2095I⟩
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
  · exact (rfl : block g2095 4 0 0 = true)
  · exact (rfl : block g2095 5 0 0 = true)
  · exact (rfl : block g2095 6 0 0 = true)
  · exact g2095B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095G : graphValid g2095 (boundsBefore K2079) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2095 : Lower true (varsX 2095) (graphGoal 2095) 8 := lower_forest (g:=g2095) (i:=0) (hints:=105553250748420) (before_sound K2079 V2079) g2095G g2095T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2095 := extendKnown K2079 8 [(2095,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2095 : Known true K2095 := extend_ok (m:=2095) V2079 low2095 (by decide +kernel)
def g2103Y : Array (Bits × Bits) := #[((bitLimbs [0x7ddffdadaee848fbfe,0x24e2a7edb32fe384b2af]),(bitLimbs [0x203006000010028104,0x802244d501208020ac])),((bitLimbs [0x962a8b5f65bfffedcf,0xdf19f80ae5d23e5a2d7a]),(bitLimbs [0x207d1b061014002884,0x100584c55a23210293a])),((bitLimbs [0xcd10ffedd9fee9757,0xf6fe56b01cc2373b43e1]),(bitLimbs [0xc900a01808e8911453,0x664a01810810052b0241])),(0x0,0x0),((bitLimbs [0xf2ae6e82bfe5bd6ea9,0x3dd7e8374b996c6dce1c]),(bitLimbs [0x58000071a5201c0238,0x3c1c802102140c4dc600])),((bitLimbs [0xfdfef553dd9990928f,0x3b070758abe5d6f57053]),(bitLimbs [0x86c6a04d36870422ab,0x50031d9020e44a745053])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2103C : List ColumnInfo := [(2,0,53,0,6)]
def g2103A : List (List Nat) := [[],[66]]
def g2103D6 (j : Nat) := if j=0 then 0x3f else 0
def g2103L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g2103D6)
  | _ => emptyPacking
def g2103I (_ _ : Nat) : Option (Nat × Nat) := none
def g2103 : Forest := ⟨2103,6,fun i => g2103Y[i]?.getD (0,0),g2103C,g2103A,g2103L,g2103I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2103P6_0 : block g2103 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2103B6 : block g2103 6 0 1=true := g2103P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2103T : checkedTables g2103 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2103 0 0 0 = true)
  · exact (rfl : block g2103 1 0 0 = true)
  · exact (rfl : block g2103 2 0 0 = true)
  · exact (rfl : block g2103 3 0 0 = true)
  · exact (rfl : block g2103 4 0 0 = true)
  · exact (rfl : block g2103 5 0 0 = true)
  · exact g2103B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2103G : graphValid g2103 (boundsBefore K2095) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2103 : Lower true (varsX 2103) (graphGoal 2103) 7 := lower_forest (g:=g2103) (i:=0) (hints:=35253091829764) (before_sound K2095 V2095) g2103G g2103T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2103 := extendKnown K2095 7 [(2103,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2103 : Known true K2103 := extend_ok (m:=2103) V2095 low2103 (by decide +kernel)
def g2107Y : Array (Bits × Bits) := #[((bitLimbs [0xef39f7e464eae57ff2,0x960eee7fff19a49aa396]),(bitLimbs [0x9400280e04401a10,0x900082195500108aa002])),((bitLimbs [0xbef72d5ff987dabf1d,0xaffb159e149f5b41d47b]),(bitLimbs [0x40000000002a80080,0x2091084000000014018])),(0x0,0x0),((bitLimbs [0xd28d6a77f775e8e85,0x5dbdeaf23b6c0d7e0d0d]),(bitLimbs [0x50020314c1c8018507,0x4202962284c0b700d05])),((bitLimbs [0x56fd7fb78759a9766e,0xcee55e21e5e1e3b53ac1]),(bitLimbs [0x122195c2102011800a,0x4c8444600003eb141ac1])),((bitLimbs [0x98c3c6ce9f1b8ff924,0xf0d079af1177d5267da2]),(bitLimbs [0x2b90dc64da4940217d,0x80d0c9025933342635a2])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2107C : List ColumnInfo := [(1,0,58,0,6),(0,32,4123,0,5),(2,0,57,0,5),(8,0,2099,0,5),(16,0,2091,0,5),(32,0,2075,0,5),(2,32,25,0,4),(40,0,19,0,4)]
def g2107A : List (List Nat) := [[],[67]]
def g2107D4 (j : Nat) := if j=0 then 0x27b6054d21 else 0
private def g2107D5Page0 : Array Nat := #[0x7f53486faa690fb4c921,0x752083c2a540bfa8a65,0xa10]
def g2107D5 := limbs80 #[g2107D5Page0]
def g2107H5 (j : Nat) := if j=0 then 0x2 else 0
private def g2107D6Page0 : Array Nat := #[0x50ca4600ab80fd32fd21,0xd543218021d9]
def g2107D6 := limbs80 #[g2107D6Page0]
def g2107H6 (j : Nat) := if j=0 then 0x4918080028800030000 else 0
def g2107D7 (j : Nat) := if j=0 then 0x163440df else 0
def g2107H7 (j : Nat) := if j=0 then 0x20d40000000026 else 0
def g2107L : Nat → Packing
  | 4 => (1,3,3,0,0,0,0,g2107D4)
  | 5 => (4,2,3,0,0,6,0,g2107D5)
  | 6 => (2,1,3,0,0,6,0,g2107D6)
  | 7 => (1,0,3,0,0,0,0,g2107D7)
  | _ => emptyPacking
def g2107I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g2107H5
  | 6 => lookupWord 1 13 0 7 2 1 g2107H6
  | 7 => lookupWord 1 11 0 6 1 1 g2107H7
  | _ => fun _ => none
def g2107 : Forest := ⟨2107,7,fun i => g2107Y[i]?.getD (0,0),g2107C,g2107A,g2107L,g2107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P4_0 : block g2107 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B4 : block g2107 4 0 1=true := g2107P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P5_0 : block g2107 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B5 : block g2107 5 0 4=true := g2107P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P6_0 : block g2107 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B6 : block g2107 6 0 2=true := g2107P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107P7_0 : block g2107 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2107B7 : block g2107 7 0 1=true := g2107P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107T : checkedTables g2107 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2107 0 0 0 = true)
  · exact (rfl : block g2107 1 0 0 = true)
  · exact (rfl : block g2107 2 0 0 = true)
  · exact (rfl : block g2107 3 0 0 = true)
  · exact g2107B4
  · exact g2107B5
  · exact g2107B6
  · exact g2107B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107G : graphValid g2107 (boundsBefore K2103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2107 : Lower true (varsX 2107) (graphGoal 2107) 8 := lower_forest (g:=g2107) (i:=0) (hints:=70437597872642) (before_sound K2103 V2103) g2107G g2107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2107 := extendKnown K2103 8 [(2107,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2107 : Known true K2107 := extend_ok (m:=2107) V2103 low2107 (by decide +kernel)
def g2109Y : Array (Bits × Bits) := #[((bitLimbs [0xcd48dd4a5a7c97fecd,0xb1f9cc6786227f938bc9]),(bitLimbs [0x16521090d00184c8c1,0xb1124160952005838849])),(0x0,0x0),((bitLimbs [0x3ffd39f7ef4eead5de,0xfe8431fb38b3d648b4f5]),(bitLimbs [0x80080200000c200000,0x41002001210082084])),((bitLimbs [0x7d7eee7835d9385b39,0x3c7bd2297ffd10274e66]),(bitLimbs [0x51114544720442658,0x210960213b4508234660])),((bitLimbs [0x67fa6e4cddb76793b4,0x7e37cb90e75e64ed5903]),(bitLimbs [0x4240a92b2001821924,0xdc3283140000e5c41903])),((bitLimbs [0xa6c19ddd34fdbded13,0x477d7e6fc005efb63718]),(bitLimbs [0x6004a9442172020630,0x661281d4840ca341710])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2109C : List ColumnInfo := [(1,0,60,0,5),(8,0,2101,0,5),(16,0,2093,0,5),(32,0,4125,0,5),(24,0,37,0,4),(33,0,28,0,4)]
def g2109A : List (List Nat) := [[],[67],[48,84],[48,80,64],[64,48,83],[64,83],[80],[80,67]]
private def g2109D4Page0 : Array Nat := #[0x97d8d52c425f6354910,0x31825d631452]
def g2109D4 := limbs80 #[g2109D4Page0]
private def g2109D5Page0 : Array Nat := #[0xf920443f620884fd5110,0x7ea8885fd4910bea9221,0xf14520bfa96217d52c43,0x4778d93160c02fea2905,0x620a610a60080e5629,0x62080400408c1]
def g2109D5 := limbs80 #[g2109D5Page0]
private def g2109H5Page0 : Array Nat := #[0x4a00a800,0x510000b082000000]
def g2109H5 := limbs80 #[g2109H5Page0]
private def g2109D6Page0 : Array Nat := #[0x10178680fd20ff10fd10,0x54b3a210216cc8406532]
def g2109D6 := limbs80 #[g2109D6Page0]
private def g2109H6Page0 : Array Nat := #[0xf9261d48e0c01c19540c,0xb0421400000000000094,0x4000000020197003d6d0,0x1e20000032]
def g2109H6 := limbs80 #[g2109H6Page0]
def g2109D7 (j : Nat) := if j=0 then 0x163440df else 0
private def g2109H7Page0 : Array Nat := #[0x66000000110004463222,0xc4a800000b000649b900,0x90a5a]
def g2109H7 := limbs80 #[g2109H7Page0]
def g2109L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g2109D4)
  | 5 => (10,2,3,0,0,7,0,g2109D5)
  | 6 => (3,1,3,0,0,6,0,g2109D6)
  | 7 => (1,0,3,0,0,0,0,g2109D7)
  | _ => emptyPacking
def g2109I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 19 0 8 2 2 g2109H5
  | 6 => lookupWord 4 29 2 10 4 2 g2109H6
  | 7 => lookupWord 3 19 3 9 2 3 g2109H7
  | _ => fun _ => none
def g2109 : Forest := ⟨2109,7,fun i => g2109Y[i]?.getD (0,0),g2109C,g2109A,g2109L,g2109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P4_0 : block g2109 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B4 : block g2109 4 0 3=true := g2109P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P5_0 : block g2109 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P5_1 : block g2109 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B5 : block g2109 5 0 10=true := (@block_merge g2109 5 0 1 9 g2109P5_0 g2109P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P6_0 : block g2109 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B6 : block g2109 6 0 3=true := g2109P6_0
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
  · exact g2109B4
  · exact g2109B5
  · exact g2109B6
  · exact g2109B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109G : graphValid g2109 (boundsBefore K2107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2109 : Lower true (varsX 2109) (graphGoal 2109) 8 := lower_forest (g:=g2109) (i:=0) (hints:=35459787128836) (before_sound K2107 V2107) g2109G g2109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2109 := extendKnown K2107 8 [(2109,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2109 : Known true K2109 := extend_ok (m:=2109) V2107 low2109 (by decide +kernel)
def g2110Y : Array (Bits × Bits) := #[(0x0,0x0),((bitLimbs [0xcd49b4cad3f437fb36,0xc7e35e138645fda6c9c9]),(bitLimbs [0x16520138802104cb06,0xc44d0890954009868849])),((bitLimbs [0x3ffc676c7a76ead773,0xfa106afd38e7ac50d6e5]),(bitLimbs [0x80080c030954400040,0x106241082532104684])),((bitLimbs [0x7d7fff97aec9585cec,0xf1efa1157ffa220f2c76]),(bitLimbs [0x51011083000842120,0x84250010330a00072060])),((bitLimbs [0x67fafca8ed97c796d1,0xf8db13e8e73cc8da3b03]),(bitLimbs [0x424162c40029221c93,0x70ca818a0000c9c81903])),((bitLimbs [0xa6c13597a7ed7dec4d,0x1df5ff17c00adfad5718]),(bitLimbs [0x600564060b922200c0,0x1980924f480196285710])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2110C : List ColumnInfo := [(2,0,2108,0,5)]
def g2110A : List (List Nat) := [[],[81,50]]
def g2110D5 (j : Nat) := if j=0 then 0x3f else 0
def g2110L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g2110D5)
  | _ => emptyPacking
def g2110I (_ _ : Nat) : Option (Nat × Nat) := none
def g2110 : Forest := ⟨2110,5,fun i => g2110Y[i]?.getD (0,0),g2110C,g2110A,g2110L,g2110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110P5_0 : block g2110 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2110B5 : block g2110 5 0 1=true := g2110P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110T : checkedTables g2110 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2110 0 0 0 = true)
  · exact (rfl : block g2110 1 0 0 = true)
  · exact (rfl : block g2110 2 0 0 = true)
  · exact (rfl : block g2110 3 0 0 = true)
  · exact (rfl : block g2110 4 0 0 = true)
  · exact g2110B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2110G : graphValid g2110 (boundsBefore K2109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2110 : Lower true (varsX 2110) (graphGoal 2110) 6 := lower_forest (g:=g2110) (i:=0) (hints:=70644159481856) (before_sound K2109 V2109) g2110G g2110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2110 := extendKnown K2109 6 [(2110,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2110 : Known true K2110 := extend_ok (m:=2110) V2109 low2110 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((bitLimbs [0x6debdb7a9f72fee5ff,0x1cb9d1f16d8e756bfdac]),(bitLimbs [0xa8e9197802925444d6,0x46111710d88702bdd20])),((bitLimbs [0x9fb636f7ecafb75ef3,0xe34d3f129a9b8af71efb]),(bitLimbs [0x85b20afa28a0c10401,0x42451c12929a80f11aa9])),((bitLimbs [0x7595f1d767ff972a0c,0xfbea36cf177dfe17263c]),(bitLimbs [0x1300d001156d1a0a8c,0xf30a22cf04451e16261c])),((bitLimbs [0xa6692fb991c6fad97d,0xfd96febee76519a9f1c3]),(bitLimbs [0x26c1ac0191caea9b38,0x89938eb8e365090170c2])),((bitLimbs [0xdb7fde6e2e192e7469,0x83f6f9ddf0726cb4c977]),(bitLimbs [0xda0e826e26482e6161,0x80c0f18c70326ca48977])),((bitLimbs [0x785667e3fc25f187d2,0xde2f056cc8f3b7c8be92]),(bitLimbs [0x401c6782df05b00bc4,0x182c8544c873b7c8a492])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(0,32,2079,0,9),(0,2,2109,0,8),(0,4,2107,0,8),(0,16,2095,0,8),(1,0,62,0,8),(2,0,61,0,8),(8,0,55,0,8),(16,0,47,0,8),(32,0,31,0,8),(0,8,2103,0,7),(0,48,4111,0,7),(0,1,2110,0,6),(1,4,58,0,6),(2,8,53,0,6),(4,0,59,0,6),(0,36,4123,0,5),(0,40,4119,0,5),(1,2,60,0,5),(1,8,54,0,5),(1,16,46,0,5),(1,32,2078,0,5),(2,1,2108,0,5),(2,4,57,0,5),(2,16,45,0,5),(2,32,2077,0,5),(4,16,43,0,5),(4,32,27,0,5),(8,2,2101,0,5),(8,4,2099,0,5),(8,16,2087,0,5),(8,32,2071,0,5),(16,2,2093,0,5),(16,4,2091,0,5),(24,0,39,0,5),(32,1,4126,0,5),(32,2,4125,0,5),(32,4,2075,0,5),(33,0,30,0,5),(34,0,29,0,5),(40,0,23,0,5),(48,0,15,0,5),(1,40,22,0,4),(1,48,14,0,4),(2,36,25,0,4),(2,48,13,0,4),(4,1,2106,0,4),(4,8,51,0,4),(4,48,11,0,4),(8,1,2102,0,4),(8,48,7,0,4),(16,32,2063,0,4),(24,2,37,0,4),(33,2,28,0,4),(34,1,28,0,4),(40,4,19,0,4),(48,4,11,0,4)]
def g63A : List (List Nat) := [[]]
private def g63D5Page0 : Array Nat := #[0x20d0b1d49460c6248110,0xc2082fea584211760c4,0x64c52083dea581205761,0xc765052082fea5842107,0x2087650530837ea58320,0x82208764c54083bea582,0xa5802017610c2183bea5,0xbe9d90219421093183ee,0x30aa479848c180a2]
def g63D5 := limbs80 #[g63D5Page0]
private def g63D6Page0 : Array Nat := #[0x88021af0956183244010,0x86109100435e52ac3064,0x794ab0c21220086bc255,0x80216f19610c5244010d,0x610d100435e124c30868,0x84ab0c21a20086bca498,0x21af2956184344010d7,0x189204431daed4108629,0x4be86312408871b1d743,0x216ac9460c6248110a77,0xd204438d8eac18c4902,0x30eba1a408861f218755,0x1acf63a0843d4910c3f4,0x528431bb0fb1887a922,0x504218a50857aa48435c,0x4ee92211760c420c76bb,0x3108317b08422ec18841,0xeca18861062fe12845d8,0x9f915d94310c20e4ec8a,0x30831eb0240aec21841c,0x83b2629063de06815d84,0xc85610764c520c5ec210,0x48317f09420ec98a4187,0x3b2829061f217841d931,0x83a0c7650520c6ec1906,0xc31db04410eca0a618df,0xb262a063be0a821d9414,0x2a08764c540c76c11043,0x29f720c08ec992818ef8,0x8610c3fe63761093114,0xa017610c21c7cc0100bb,0x55b2043284212638fb80]
private def g63D6Page1 : Array Nat := #[0xc4a0eabe4086508424c7,0xa8380c800c3e42ae6b80,0x20ec398e02b8a81d8701,0xe9745b9685894647d0e4,0x1ba6d1ae6498c619805,0x72168420a811fe7e1c67,0xe7d9023a8d22e8a2228,0x6b08400148c6208b084a,0x318822c310001650c758,0x18e318822c310018e,0x80b0841d460400174102,0x182c30a0c,0x1441100000000cb82080,0x650564,0xd8c4842302f00500000,0x2e62542a02200]
def g63D6 := limbs80 #[g63D6Page0,g63D6Page1]
private def g63H6Page0 : Array Nat := #[0xd80000000000000390c2,0x9c0000000094000a8403,0x20c00a3]
def g63H6 := limbs80 #[g63H6Page0]
private def g63D7Page0 : Array Nat := #[0x10910042bc6183244010,0x442bc6184344010af186,0x2194210910c6c7518920,0x4c420a9c8650c43442ab,0x87d861d5310821fa1e65,0x50c43083879954310c20,0x4831e195700c520c9d76,0xa18754c52087e8719531,0x10d20c78655c0414821f,0xe1c6550c434831b19672,0xd51610c2a72194310d20,0x4c72b5d94210831ad583,0x2194210931e2c6550842,0x44010fb04390910042ab,0xbf28290d10042fca0843,0x90c42042fca0b5444010,0x423fe1d6310810cbd76,0xa1f5458c10e9d6310e42,0x8c510c7c75d8d204423f,0xced8718b32442bd21942,0x10e42443a7d8c4390910,0x4423f61c4318910abe86,0xd8e7210d10abc845cc62,0x483109f4874c520c4337,0x9f4874c540c423f21d63,0x10931c43e9508424c710,0xc43ab58d4210b109f687,0x21d6350b108ff8758c42,0x58c20abd8610e420823f,0xc7c65dcd404823fa1f54,0x1d9314831f19573d0120,0x4831fe14764c520c7c85]
private def g63D7Page1 : Array Nat := #[0x1977350520c7c655cc41,0xd0520c7c655ce414831f,0xcfb865c0318831f19573,0x5c0418833b618724c620,0xc833b6187250620cfb86,0x61872504308fe87d5163,0xd89308fe861c9414c23f,0x8fd861c9418c2bba0b64,0xdc1311023fe1d6310a30,0x5023f618724c440cfa62,0x61c62885408fc865cc21,0x4c5408fd87188315033b,0x8fe87189315031f1d462,0x989319033ee197008640,0x1433e98b704c740c7c75,0xa1c43580218fd861c931,0x908218fe8790d600863f,0x8fe87d5163086af61843,0x10f60486bba0843d8121,0xc863f2197010d21e9d43,0x50c4358321aee8210d60,0x58031ead42109600c7a7,0x8fc87509600c63fa1c42,0x5c0424c7ab50842d8131,0xcc69f21570189318fc86,0xa1c3258041ead4210960,0xc9418fe87cc9601063f,0xced8718b325063f21970,0x109600ca9f2157018941,0x42bba084358052add83,0x5db540c810ff04314910,0xc810afd86d50320433f]
private def g63D7Page2 : Array Nat := #[0xcfd845d8320427f61f54,0x5d8320433fe11760c810,0x433fa15760c810cfc85,0xa157610810cfc855d842,0x14810bee8210c520433f,0xcfd7610c52043b758c43,0x5d843042bf6184314810,0x433fa097610c10cfc82,0xa157610c10cfc855d843,0x48110eef43189204433f,0xd7c7550d20443bb60c62,0xd0d20442bf2194348110,0x442bfa1b4348110d7c75,0x21943c81109fe87d0d20,0x4c910afe86d0f20442bf,0xafe86d51324433f1db54,0x1d9324427fa1f544c910,0x4433fe10764c910cfd84,0xa14764c910cfc851d932,0x8c910afe86d52324433f,0xcfd831d9424427f61f54,0x5c0524433fe0c7650910,0x443b7d8c4314910dfb43,0xa184314910cfe7610c52,0xd4910cfe76d0c52442bf,0xedf6310f52442fba0843,0x10f52442bfa1843d4910,0x8427f61f43d49109fd87,0xa084314a10df8435c052,0x50310cfd7610c52842fb,0xdf6724c740c437d1c931,0xd5032c42bf61b540cb10]
private def g63D7Page3 : Array Nat := #[0xc433f5d84314b109fd87,0x61c43d4b10bee8210f52,0xc420df8835c0210827f,0x9fd87108310833f5d842,0x5d8310833f5da420c420,0x833f611760c420cfc84,0xe11760c420cfe845d831,0xcc420bf98010b310833f,0xcfc835d841082fe60242,0x5c0420833fa0d7610420,0x833f2057610c20df883,0xa057610c20cfd815d843,0x50120cff815d8430833f,0xcfc841d9314837b60c72,0x1d9314833f610764c520,0x4833fe10764c520cfe84,0x60c7650520cfc831d941,0x50520cfe831d9414833f,0xdf8845c0318833fe0c76,0x5c0418837ee11700c620,0x8837b60c7250620df883,0x61c420c720dee831c941,0x8430cfd845d8210c27f,0xcfd861c9410c33fe1176,0x1d9214c33f6107648530,0x4c33f2087650530cff84,0xa087650530cfd821d941,0x10930cff821d9414c33f,0xcfc859d8424c33f9d865,0x1d9424c33f6047650930,0x503af5d06418930cff81,0xe0c7648540cfd831d921]
private def g63D7Page4 : Array Nat := #[0xc540eee8318a215033f,0xcfc821d9315033f61c62,0x1d9315033f608764c540,0x5033fe08764c540cfe82,0x61c62cc540edd8318b31,0x4c940cfd811d9325033f,0xcfd735c0625033fe0476,0x9c4625033f5cd7118940,0x9037e20d7008640cfe73,0xdd8424c450df8825c031,0x4c450afd86109311433f,0xafd8610a311427fa1c42,0x10931d427f61c428c450,0x867f61c428c7509fe87,0x2017610c21ebc4390960,0x10c21cfd805d8430873f,0xcff805d8430873fa0176,0x5c242c87af10e4258321,0xc6bf21d4258031cfd63,0x1d07258031afe87d0960,0x50931cff74dc9600c73f,0xcff801d9424c73f60076,0x1d9325073f1cc7258041,0x5073fe00764c941cfd80,0x5cd7018941eed8018b32,0x60000cfe739c0625073f,0x8380d7014e01f002b002,0x7b40e1019702d804f00,0x205ba0ac813e82520444,0xea83b407080d64197031,0x135024f8479088810501,0x50b9216502b4852f09f4]
private def g63D7Page5 : Array Nat := #[0x7486b90d1c193c30085e,0x1f003c3076f0e9c1cb43,0x811a6225042a88340ffe,0x1a09fa138a262c4a6090,0x2d085868add155029b85,0xc1878301c5f30bbb16f8,0xbd0d401a3e33306490c6,0x394471a8e051bbe36bc6,0x1eb43c947820ecf1d34,0x38103620023f947d58f8,0x46708ae911421be426c8,0xf254a49d491d920623a2,0xd1138626d44cfc98792d,0x507ca0693e727964ee49,0x829565214a349457288a,0x9f95282a2c53c0a6f14b,0x57ccae695a22af85558a,0xa2d0859a0b2396302c28,0x9617152dfc5b9cb6816a,0x5eb8bcb978f2ef05d5cb,0x5309260c8c0617fa2fa8,0x8c98e931b862c4c45986,0x6658cb0994a325c6498c,0xf342667a0ce619b03346,0x449a8634f269b0d2f9a2,0x6c68d701add35966a30d,0x337066db0dad1b4d3676,0x159c1e37e66f98dea1bb,0x7250e399c57389470e0e,0x23a407438e769cc23942,0xd01d933b0c7594ea21d3,0x7888f059df93ba67704e]
private def g63D7Page6 : Array Nat := #[0xc3d027980f2c1e553c86,0x8f9eef3dba7b18f5c9ea,0x7efcfd19f873ec27cd8f,0x940c88135016200b3fb6,0xa1a10e419e82e1055a09,0x86610c5a16f42ce85550,0x7447088990fb21df4354,0x1e31945c88b0d156227,0xc02433030c6412c2c07c,0x334340c31d04b0ec2c07,0x10c31cc6412c3c07c01c,0xc21983948c1042a05c02,0x12a47e178410981f0090,0x6e178410d81f0090cc0c,0x84e0941b00a0c02112a4,0x6c0241a0514922346d16,0x2e04249123466138290,0x664d6224661243e09c02,0x9364a1198490f82f0080,0x891a45a1182d05c02019,0x46d1784a0941b00a02d8,0x182906c0261503d49223,0x5c021150424912346e1,0x700a02d8891e45d0d82d,0x720e6224791b84d0c82,0xd62246e1243609c0202d,0x4a91b8410d82f00a0c24,0xc3c06c0143008419134,0x298661642e07c02089c1,0xe1b859098170080864c9,0x6e1442607c0258962247,0xc330b01184c1298991f8]
private def g63D7Page7 : Array Nat := #[0xcc2c0401300c31dc6c10,0x42d430c831cc6c100430,0x1b04010c330b01004c02,0x30cc2c0401b00c028c83,0x300e42e047324c6c1004,0x300801000a0cec66124,0xe421c0851c0601684010,0x2889026473198490,0x3805c100430c0300801b,0xa1f048128350802a04b0,0x430cc240480c28952008,0x81005c0283301b050170,0xc50640e02d4851d4610a,0xc0260452240991cc690,0xc02c0401000f11e430,0x650e02c0831c0731ac3,0x6e1784d0b01f00c0c02f,0x1221a8380d024c701ec,0x490b40b4264891c46604,0x522a1a85017045088100,0xd420090120401000d0a,0x4602007a1405c10040,0x430b011a850170450c81,0x501404404431f06c170,0xc076158490802605802f,0xc0200400320c6258891,0xb40b2240801a85014040,0x114300d4200801000a0,0x490c03c0802180b02005,0xc300c02006c0000c3198,0xa41300e4350901704010,0x58802245c120490d8200]
private def g63D7Page8 : Array Nat := #[0x124360802904a9340b92,0x70000358802247917048,0xa0a285746d1784a0a41,0x5e1282905c030340ac29,0xb0d0320a61502808d1b4,0x891e458124360802904,0x24360802904a02e49620,0xa412c0b925880238481,0x2e49620089160490d820,0x9160490d8200a412e120,0x3609c02c0b9258802247,0xb0898891806914052118,0x876108290401f01c0282,0xc052118270090b41a025,0x5c0600a0ac226258801,0x2c2d929866100320a410,0x140430c0300801b0000,0x290401f0000310c02c09,0x802186019840124300c0,0x80180400c0290401000,0xa0b40b024c500d4218,0x20066100400c02904010,0xa100400c020040024090,0x902587210011c0801805,0x300a41004002c112324,0x42490240861c07610,0x405e100460c0300801f0,0x606412038490200791,0x4002c0b5168300c427,0x214651405a0c0300b41,0x8a1e06a0e8250401280b,0x2504010009854095200]
private def g63D7Page9 : Array Nat := #[0xdc0600702c080180500c,0x9410049031890148460,0x450254802206a1283a,0x100780000e02c0961c84,0x902588020076100300a4,0x400c0200400281a2324,0x801000a0380801cc6014,0x80e020c60180530c0300,0xa31a4300f0200b811,0x2c05010c300c02006c0,0xc4330801cc601b011c0e,0xc6018c300f02c0700201,0x36080260401000bc20,0x1c06c045020079180601,0x30c03c0b01c00a03b080,0x2c07002c19c20c601b05,0xac20c701f06c17043080,0x60140400c020040020c,0xc300cc200801000d020,0xa32808c1806c140501,0x20c701f05c10c200b01c,0x140300981004003b09c,0xb8150384b0224701c06,0x802386e16c4d0b01700c,0x2c07002a198380bc24c,0xac20c701f06c1704308,0x731805010030080100,0x14033080200400280902,0x60401000b02007318060,0x3808918060118300c02,0x4a0c0310a81005c05009,0x8b1303d0b01700b5194]
private def g63D7Page10 : Array Nat := #[0xe82c0490dc278380b320,0x92360c2270801d06b0,0xb40ec200701b4440b01e,0xacca320c6410c230080,0x4314330c80800c00142d,0xc3206404103204e47018,0x1188400c50cc0700c30c,0x811884509c000070cc07,0x9c00007021c000030a40,0x21c000035280811d4350,0x620e4290050b70810030,0xf9284801a4290070ac4,0x188450c021c0f0202094,0x1c0e230020c0e230471,0xc0811c46211437000,0x8402d46410421008700,0xb0e8340a811c1902d461,0x530c02407401c3086704,0x86c120440a8120300670,0xb0500901d00702e89a1e,0x2686c1102004607c4991,0x510300330521405140d2,0x801c030006033052140,0xc3208a4710c021432430,0x1c320910ca1c83006c01,0x310338304901c0310881,0xc021c000040ce0c01c0,0x24489004830087000012,0x43509a1f0620c01201c0,0x30240610c42204607019,0xc481410cc0901a81103,0x1a85a10811c2d920462]
private def g63D7Page11 : Array Nat := #[0xe02304008001c2203e4a,0xf011c1d03c070c3003c0,0xc83101c0390c21c86a0,0x680e11e43008591c469,0x70701a4308721a830047,0x80801a43089a1902004,0x8250540b528485098150,0x12006212429009c20400,0x40449118208c1503e4a,0x16801017046470184316,0x188590a81900a044880,0x206902082d0880f92848,0x40d11484507801411014,0xa0b80201705407212821,0x300850d81521e8310c03,0x3609417009080152100,0x80700c20d00711845210,0x5c0300000700c201c030,0x40911c061148450d8250,0x2c01340901830d01913,0xd11c460148450d82005c,0x47015436080118360654,0xc050042534050043064,0x90c82801c03100b10c82,0x150284901c0320841700,0xc340c82801c0370060d0,0x1700802406080a01c030,0x6083405409018432084,0x82d60d820c090182024,0x60b40d11582504560d82,0x882082d0398661043208,0x200c21e8310c03a08661]
private def g63D7Page12 : Array Nat := #[0xcc0d01c86a100350941,0x10c3301c45a10035046,0x1c030c3301c030c04208,0x39476198410c0218330,0x2080e51d4510c021046,0x1ac010000180e0082038,0x20047021c00003020074,0x500432348951c0510c4,0xc41180e01cc300c4234,0xcc0901830cc15024062,0x9875194520c021805040,0x540e1248300841700803,0x41100e00820380208340,0x900d4100435340d01b,0xdc4d1240520e42108017,0x210802204d0164200440,0x42004702c093180640e4,0x4c10045024c63140580d,0x35871158350450b80601,0x240090898760d8270050,0x60440ea284901e4600c0,0x10118280250801801c00,0x1c0590c407d09c1b0501,0x41404a0e82c0400281b1,0x20500800030b81b02087,0xc0810941b011014020,0x2c471188501143609817,0x50d82605c028360660d0,0xb01030da0d0340b11c04,0xc520818340b01038340,0x20cc2008204c0b025070,0xc300cc200ac028053080]
private def g63D7Page13 : Array Nat := #[0xc0300840880e01e05414,0x240410c42205c0242d31,0x304c02c040c361300b2,0xb024068150530802606c,0x4210881700a0880e0340,0x24210371300b1240420e,0x35465104270061300b01,0x3100450a01406c028374,0xd23406010402c0931806,0x2]
def g63D7 := limbs80 #[g63D7Page0,g63D7Page1,g63D7Page2,g63D7Page3,g63D7Page4,g63D7Page5,g63D7Page6,g63D7Page7,g63D7Page8,g63D7Page9,g63D7Page10,g63D7Page11,g63D7Page12,g63D7Page13]
private def g63H7Page0 : Array Nat := #[0x3e6d06c20c20fa00093,0x32900220284037581d0,0x1588000009af5e0039a0,0x2a9891c40995c6001e39,0x21c548d400000000001,0x8aa47a00052c90410000,0x540faa89379c00a7c59c,0x151b3b17a340c76d09b]
def g63H7 := limbs80 #[g63H7Page0]
private def g63D8Page0 : Array Nat := #[0x3f821220087f03244010,0xfe0a488021fc9091004,0x43f921a20087f0434401,0x10fe0a888021fc14d100,0x427ebb064087f354440,0x8109faed210213f5d842,0x30436eb1886084fd7614,0x4c109faed218213f5d84,0x540427e392c6084fd761,0x48110dd8c4902213f5db,0xf3044376316408857c75,0x20c910bf2e019221b7d8,0xd8324436fb1864886ec6,0x744c910b78e8992213f9,0x9da324427e3b264885bf,0xe76cc910dd8c5992213f,0xb50842442fcb8084884f,0xfe7610910dd8c421221e,0x3f9da424427e3b284884,0x4fe76d0910dd8c5a1221,0x1bb18852442fcb80a488,0x86ec62d49109fcec2922,0x217e5c0434427f3b6a48,0x886df6310d10f3a8621a,0xa213f1d9434427f3b086,0x6884fe76d0d109fced21,0x9a213f9d8534436fb18a,0xa8884fe72d8d109fceda,0x194217e5c0328427f3b6,0x85084fd768ca109faec,0xd214213f5d842842fcb8,0xb0a5085f97014a109fae]
private def g63D8Page1 : Array Nat := #[0x8621c217e5c0438427eb,0xbb287084fd7610e10f3a,0xaeda1c213f5da438427f,0xebb6a7084fd7614e109f,0xfaedaa4213f1c9638427,0xbe3aa41886ee62483109,0xdbac798621bb98b20c42,0x27ebb665884fd760cb10,0x9faec21621eb50842c4,0x427ebb485884ff7650b1,0x109faec296213f5db42c,0xc427ebb087884fd76d4b,0xf109faec29e213f5da43,0x10827ebb6a9884fc7258,0x8420cfcca108417e5c02,0x310833f32e42105f970c,0x4c4209faec188419f994,0x531082f639262105fb70,0x64c420af8ea988419f99,0xda310833f32c62104ff7,0x6510420cfccb988413f5,0x1c9410827ebb0821067e,0xf7650420cfccaa08417b,0xf5da410833f32c82104f,0xfd76d0420cfccba08413,0x3f5db510827ebb0a2104,0x6dd630c820bf2e019041,0x13f5d8320833f3286410,0x67e658c820bf2e11904,0x419f99442082fcb80841,0x1067e6590820bf2e1210,0x841e750c43082fcb80a4]
private def g63D8Page2 : Array Nat := #[0x6104fd7610c20cfcca21,0x18413fdd9430833f32a8,0x861067e6590c20dbac72,0xa18419f997430827ebb4,0x6a6104fd7614c209faed,0x4982413f5db540827ebb,0x96609067c654c120bd8e,0xcb98241b7d8f30482f73,0x39280904fe76cc120cf8,0xce5a02419f19540482f6,0x7396a09067c65d0120bd,0xf8ca18a417e5c031482f,0x3e32a62904fe760c520c,0x9f8ec98a415f1d531483,0x27f3b4629067c658c520,0xbf2e020a419f1973148,0x827f3b0829067c651052,0x209f8eca0a419f195414,0x4827f3b4829067c65905,0x5209fceda0a419f19741,0x1482f7390a2905f97014,0xd209fceda8a413f9d85,0x43483cea1886905ee721,0x10d20cf8ca21a41b7d8c,0x9434833e32a86904fe76,0x690d20cf8cb21a413f1d,0xdb434833e32e86904fe7,0x7614d20bdce429a413f9,0x9cb544827f3b6a6904fe,0x9700c6209fcedaa2417b,0xb1c9318827ebb063105f,0xff764c620af8ea98c417]
private def g63D8Page3 : Array Nat := #[0x7e5c0418827ebb463104,0x5ec72506209faec20c41,0x13f5da418827fbb28310,0x5f970146209faeda0c4,0x413f5db518827ebb0a31,0x104fd7610e20f3a8621c,0xc413f5da438827fbb287,0x7104fd7614e209faeda1,0x86413f5db548827ebb6a,0x81905ee72cc320bd8e49,0xa86417b9cb40c82f6392,0x643905f97008720bdce5,0x98e413f9d831c82fcb8,0xb2639057c754c720bf6e,0xec20e413f9da31c827e3,0x3b483904fc76507209fc,0xce428e413f9db41c827f,0xf3b6a3904fe7614720bd,0xf2e1196417e5c032c827,0xfcb8485905f97010b20b,0xbdce421e417e5c052c82,0x27f3b0879079d4310f20,0x9fced21e413f1d943c8,0x82f7390a7904fe76d0f2,0x209fceda9e413f9d853c,0xc27f3b6a9905ee72d53,0x4309faed908613f5d821,0x10c2fdb8282184fd7610,0x4309feeca086177dcd4,0x510c27ebb682184fd769,0x584309faeda88613f5d8,0x9610c37b212c2186f442]
private def g63D8Page4 : Array Nat := #[0x458430de8a8b0861bd14,0xa610c37a214c2186f75,0x5498430de8a530861bd9,0x5d8420c37baa4c2186f4,0xd7690830ddcc5210613f,0x75cf540c27ebb0a4184f,0xfc76485309faedaa0617,0x3f1d9414c27f3b642984,0x4fe76d45309fceda0a61,0x13f9d8424c3d6a108498,0x84fe76909309f8eca126,0x613f9d8524c27f3b6849,0x184fe76d51309fceda92,0xc613fdd9418c27ebb643,0x5184fd76d46309faeda0,0x94613f5da428c27ebb08,0x81984fd76d52309faec2,0xa8661775cf40cc2efb9a,0x43985dd7308730bbae7,0xc90e617edc121cc27ebb,0xb643984fd76887309fee,0xe0a0e613f5d841cc27eb,0xb9c83984ff7650730bf6,0xaeda0e613f5da41cc2ee,0xebb0a3985dd73147309f,0x5a84216613f5db51cc27,0x7ebb085985dd7310b30f,0x9faed216613fdd942cc2,0x27ebb0a5984fd76d0b30,0x9faedaa6613f5db52cc,0x27ebb642204fd760844,0x40bf6e0988813f5d8311]
private def g63D8Page5 : Array Nat := #[0x1027fbb2622057c754c4,0x4409faec288813f5da31,0x21027ebb064204fd76d4,0x48409faed19081bb98a3,0x531027ebb0a6204fd761,0x85409f8e4b18813f5db,0x8215037631042a05f970,0x2885409f8ec90a813f9d,0xdb215027f3b442a06ec6,0x760c540bf2e018a813f9,0x1d931502be3aa62a04fe,0xf630c9409fced18a813f,0xf1d9325027f3b064a06d,0xfe76cc9409fced192813,0x7e5c0219027f396c6a04,0x4fd76c86409faec10c81,0x13f5d831902fcb806320,0x4ff764c640af8ea98c8,0x813f5d8329027ebb4632,0xa04fc7258e409faed194,0xe813fdd921d027ebb043,0x3a04fd76c87409faed10,0x8e817edc131d027ebb06,0x63a04ff764c740af8ea9,0xa8e813f5d851d027ebb4,0x265a04fd760cb409faed,0xd996813f5da32d027fbb,0xb6a5a04fd7614b409fae,0xeda9e813f5d853d027eb,0xbb042284fc7258f409fa,0xaed908a1bb98b211427e,0xebb062285f9700c4509f]
private def g63D8Page6 : Array Nat := #[0xfaed188a13fdd9311427,0x7ebb082285f970104509,0x9faec190a13f5db41142,0x27ebb464286ee628c850,0x9faec210a1bb9884214,0x427ebb686284fd7610c5,0x509faec10ea13f1c9631,0xd42fcb8443a84ff76487,0x7509faed90ea13f5da21,0x1d427ebb063a85f9700c,0x7509faed18ea13fdd93,0x41d427ebb083a85f9701,0x4cb509faec196a13f5db,0x932d42de3a265a85fb70,0x6ccb509faed196a13fdd,0xdb42d427ebb085a84fd7,0x7610f50dbac621ea13f5,0x1c963d427ebb687a84fd,0xd7610c21dbac6190433f,0xf5da430876eb1c8610cf,0xff7058c219faec298433,0x3f5db54086f7396a810c,0xf9d4310d21bdce421a43,0x33f1d9434867f3b08690,0xcfe76d0d219fced21a4,0x433f9db534867f3b0a69,0x10cfe76d51219fae1b1a,0xc433f5d8438876eb1887,0x710cfd7614e219faed21,0xa4437b9cb548867fb82c,0x8790edd630cb219faeda,0x21e43e750c43c86f7390]
private def g63D8Page7 : Array Nat := #[0x48790cff7650f219faec,0xc29e433f5db43c867ebb,0x82c790cfd76d4f219fae,0xe4b00633f5db54c867fb,0xbb08418fad42108319f8,0xeeca1063bb989420c67e,0xebb48418eee62908319f,0xfaec290633f5db420c67,0x7eb84c418cfd76d48319,0x9fce5b02633f5db540c6,0x7763108498fad4210931,0x19fcec212639f194424c,0xc67e3b28498e7c655093,0x319fced212639f196424,0x4c73e32e8498eec62d09,0x9319fcec292633f9db42,0x44c67eb80c498cfe76d4,0xa319f8e4b04633f9db5,0x428c67ebb08518fad421,0xd0a319faed214633fdd9,0xb528c67ebb0a518cfd76,0x6d52319fae1314633f5d,0x842cc67e392c198cfd7,0x72580419fae131663eb5,0x58f321067ebb06420cfc,0xd76148419faed99083b7,0xf5c2621067ebb6a420cf,0xff7058c419faec298833,0x3f9cb605067e392c620c,0xcfe760c941dd8c419283,0x33f9da325067e3b264a0,0xcfe76cc941dd8c59928]
private def g63D8Page8 : Array Nat := #[0x833f5c3635067eb80c4a,0x20cfc72582419fce5b1a,0x4833f5d8329076eb1865,0x720cfd7098a419faed99,0x6833f1c9639067fb82c,0x65a0cfd760cb419f8e4b,0x996833f5da32d067fbb2,0x6a5a0cfd7614b419faed,0xc29e833f5c262d067ebb,0x82c7a0cfd76d4f419fae,0xe4b00a33f1c963d067fb,0xb1e6428cfd760c8519f8,0xaec210a33f5db321476e,0xeb84c428cfd76d08519f,0xfaec218a3b758c431467,0x7e392c628cff7058c519,0x9faec196a33f1c960d46,0x67fbb265a8dbc744cb51,0x19faed996a33f5da32d4,0x467ebb085a8eee6210b5,0x519faeda16a3bb98b42d,0xd467ebb087a8cfd7098b,0xf519fee0b1ea33f5db43,0x20caeeb9884194fc7258,0x5032bbae629065775ce4,0x548ca7f3b6a8994fd76d,0x14c429faedaa6653f5db,0xb5310a7ebb0a6216dd63,0xd8d429fee0b18853f5d,0xd853d0a7fb82c7214fd7,0x7058f429faeda9e853f5,0x5d84314af739086294ff]
private def g63D8Page9 : Array Nat := #[0xf7058c529faeda18a53f,0xf5d843d4af739087a94f,0xff7058f529faeda1ea53,0x3f5c26210e7e392c021c,0xcfd70189439fce5b0287,0x73f5c26290e7e392c121,0x9cfd7098b439f8e4b068,0xa73f5c26214e7e392c02,0xaa4fd7098b539f8e4b06,0xea93f5c262d527e392c1,0x4084fc7258f549fee0b1,0x1021bf58c42043df2188,0xa4086fd6390810f78872,0x31021bf10e620437eb18,0x486085fe7210c10df8a7,0x8b1821bf15163042ff39,0x1a40885fe72d5010dfea,0xc498221bfd8f204437fb,0x31660885fc724c110df8,0x8e4a02217f9cb304437e,0xe31680886ff6350110bf,0xf8c5a82217f9cb404437,0xfaa1462885fe72d4110d,0xdfec6a1221fd90a31443,0x37fb1c84887bc4390910,0xdfec7a9221bfd8c5244,0x437e218c4886fd701891,0x10df8a631221bfd0c624,0x4437eb98c4886ff53189,0xd10bfce421a21bf9cc62,0x3442ff39686885fe7290,0x8d10bfce5a9a217f9c85]
private def g63D8Page10 : Array Nat := #[0x42842ff396a8886ff54d,0x98a10dfac721421ef10e,0x8438437fa1cc5086fc43,0x2d0e10bfce521c217f9c,0xcb54842ff396a7085fe7,0x6348310fea62906217f9,0x58f20c43fa98e41886fd,0xe72cc310dfcc598621bf,0xf1c940c43fa98a81885f,0xf531d0310dfac6a06217,0x7f9cb40c437f31681887,0x5fe72d4310dfac7a0621,0x1fd50931c43fa2126388,0x87f7424c710fec8498e2,0x21bf58c42c43df218858,0x887bc4390b10dfac6a16,0x621bf58f42c437eb1c85,0x7885fe7210f10df88731,0xa6217f9c853c42ff3948,0x62106fe624c420bfce5a,0x21041bf98b410837f316,0xc84107bc4390820dfac6,0x731041bf58c520837eb1,0xa2c6106ff4398820df88,0xc6a0241bfd51630837e2,0xb1e80905ff7350120dfe,0xae620a417f5cf404837f,0xeb9c82905ff7350520bf,0xfee6a06417f5cf41482f,0xfeb9ea1905fd73d0320b,0xbfae790e417f5cc21c82,0x2ffb9a83905fd7310720]
private def g63D8Page11 : Array Nat := #[0xbfae7a0e417f5ce41c8,0x82feb9ea3905fd731472,0x20bfae7b0e417f5cc61c,0xc83de21c85905fd7310b,0xf20bfae6296417f5ce42,0x4c837faa2c7906fc5458,0x9320bfae6326417f5cf5,0x410c2feb98cb905fd73d,0x50430bfce420861bf988,0xb410c37f31682185fc72,0x2d0130bf8e4a02617f9c,0x8b504c2ff39680986fc6,0x62d0530bf8e4a0a61bf1,0x18b514c2ff39682986fc,0xf6410930bfce5a8a61bf,0xf1d9424c2ff3b084987b,0xfe7690930f78c9212617,0xbf190624c2ff3b684985,0x6fd7018930df8ca31261,0x1bfd93624c37eb88c498,0x85fe7219130bfce5aa26,0x617f1c9418c2ff396c89,0x185fe72d0630dfcc5a0c,0x4617f9cb518c37f316a3,0x9186fd6390a30dfac621,0x6617f1c940cc2ff396a,0x83985fe72d0330dfcc5a,0xa0e617f9c841cc37f310,0x683986fe62d0730bf8e4,0x418881bf98831102ff39,0x9262206fe624c440bfce,0xc598881bf98a31102fe3]
private def g63D8Page12 : Array Nat := #[0xb18a4205fe72cc440dfc,0xee690a817f5cc215037e,0xeb9e42a05fd7388540bf,0xf8c498a81bf18831502f,0x7e31662a06fc628c540d,0xdfae231281bf5c062503,0x37eb98c4a06fe7118940,0xdfcc418c81bf9cc6250,0x37f31463206fe624c64,0x40bfae610e81bf98b319,0xd037f31063a05fd73887,0x740dfcc498e817f9c831,0x1d037f31463a05fc724c,0x4740bfce598e81bf98b3,0x52d02ff39065a05fd731,0xd4b40bfae629681bf58c,0x931142feb9ea5a06fd63,0x28c450bf8e4988a1bf98,0x8c42142ff39462286fe6,0x728c750bf8e498ea1bf5,0xc9600877eb1885a85fe,0xe4258021df884b0043bf,0xf90d600877e21ac010ef,0xfc7458021df8e6b0043b,0xbf58c420877fba2c010e,0xefd6390821f788721043,0x3bf151630877eb18a410,0xefc43d8121dfea8b184,0x43bf90f604877ea1ec09,0x90dfd7010d21dfe87b02,0x4437f5c343486feb8486,0x190efe4358221df886b0]
private def g63D8Page13 : Array Nat := #[0x643bf8c960c877e192c,0xc190efe4258321df884b,0xb0643bf50d60c877e21a,0x6590eff4358321dfc86,0x216437f5c232c86feb8,0x1c8590dfd7090b21bfae,0xe021e43bf58e42c87de2,0xb868790dfd7090f21bfa,0x884b0063bfd5163c86fe,0xf212c018efd4258031df,0xf8e4b0063bfd09600c77,0x7e3a2c018eff7258031d,0xdf885b0263bfdd1600c7,0x77f216c098efd42d8131,0x1bfae021263bfd0b604c,0xc6feb848498dff705093,0x31dfae0312637f5c3424,0x8c6ff396a898efe70189,0x231dfc84b0463bf50960,0xcc77e212c198dfe72d5,0x8331dfc84b0663bf5096,0x42cc6feb808598eff425,0xd0b31bfae1216637fdc1,0x9601077e192c020dfd70,0x258041df8e4b0083bfcc,0x8c521077e39ac020eff7,0x32d8141dfac7a9083bf5,0x8cb605077e996c0a0efc,0xd700c941dfe65b0283bf,0xf5c232506ffb8264a0df,0xfd7018941bfae1992837,0xbf5cc625077f380c4a0e]
private def g63D8Page14 : Array Nat := #[0xefc3258341dfce631283,0x3bf8c960d077e992c1a0,0xdfd700cb41dfe64b068,0x837f5c232d06ffb8265a,0xa0efd6314b41bfae1996,0xa3bf0c9601477eb1ea5,0x28efc4258051dfe64b0,0x10a3bf10d601477fa12c,0xc1a8efc3258351dfac62,0xb06a3bf10960d477f192,0x2c0196ff4358351df886,0x8b0065bf909600cb7e21,0x8084196ff7458032df8e,0xe0290657f5c2420cafeb,0xb86a8995fd70d5032bfa,0xc84b0465bf109608cafe,0xeb8485195fd7010a32df,0xfae1aa4657f5c0528caf,0xfeb86a9995ff7059232b,0xdfee6b0085bf1cd6010a,0xb7eb18a4215fd7014842,0x2bfae0298857f5cc5210,0xafeb80a7a15fd70d4c4,0x52df886b00a57f5c353d,0xd4b7e21ac1a96ff43580,0x43df8e4b0087bfd0d60,0x250f7eb80c4a1eff7258,0x4810ffea819021bf9c06,0x20443fea1a40887fc431,0xc8110ffa8790221ffd0d,0x232443ffaa264887ff43,0x314910ff88629221ffd5]
private def g63D8Page15 : Array Nat := #[0xf52443fe21ea4887ff4,0x540cb10ff88629421ffd,0x10f52c43fe218a5887ff,0xe420c420ff88418841ff,0xf90b31083fe21662107f,0xfe420c720ff88418e41f,0xff90b31c83fe21663907,0x7fd7418930ff8ca21261,0x1ff10931143ff3a0c498,0x87fc424c750ff885188a,0x420007b00003fe21463a,0xbf4028b00840018c00,0xac01410046500fcc0378,0x83101e48070e019bc05,0xc0ab602880097802364,0x34e00ccf031500bbe02d,0x603e400f03039240db30,0x2c60489c119a04314102,0xc150c0514813bc04ce01,0x5417a305bec1665056a,0x6a4419e90652818a206,0x5b072cc1c0b06e1c1afa,0x1fe907d281ebd0780c1d,0x14222f0873c214208268,0x9450246c08f34236408b,0xb09b70266a097e0256b0,0x9ee0a58428b90a08c277,0xc2c2b0aec02b1a0aa102,0xc882e7a0b6b82d3c0b2b,0xc72c31080c1802f9d0b,0x2e0d23c33e70ccd83285,0x37b30dc9836900d75835]
private def g63D8Page16 : Array Nat := #[0xd4398d0e42438970e0dc,0xf15c3bc10ecd03ac20e8,0xfb283e460f6543d080,0x18b103d4407a100443f6,0x4440710d5842c9108604,0xad846441176c45691130,0x12360485d11f40475e11,0x4812b104a49127384965,0x4dc4134284c7412f544b,0x804fe613d404eb1138d8,0x4c70528f147c0513f142,0xe153b4547b1504853a91,0x75d15bac568215840559,0x5952162cc582f15ef45,0x1485baa16c745a7e167a,0x17a3c5dde175445cd617,0x3e182e8601217e385f01,0x637b18b2862461879861,0xf065b8194f464b019068,0xa298682b19dc466e4198,0x81ac406a8c1a74869451,0xdfe1b6306ced1b1a46bb,0xc70441be946f181ba506,0xc1472781c83c71671c38,0x1d52c74ac1d13073ad1c,0x1e1de4476e91d94c75e1,0x7a7f1e7a479531e31878,0x4c7c981f0507b901ec54,0xfcb07ea81f86c7da91f4,0xc206a08109201a87fcb1,0x47220f70836120b08822,0x88670217b08568213b48]
private def g63D8Page17 : Array Nat := #[0x434888021fa8875d21b8,0x22d048ad8228e489b522,0xe7234fc8ccd231488bbc,0x8ff723ea48f4023a3c8d,0x90928e24798913524234,0x53f8949525068939f24c,0x825b3c965425764955e2,0x93f2625c983725e60973,0xc9b5826ae49a23267549,0xa5c9e0a275ac9cb12706,0x28590a0aa27f9c9f4827,0xb529058a36528b3ca21e,0xa78b29b44a60e295bca4,0xa0a9c82a57ca8e42a114,0xb194abcf2ade0aabe2a8,0x52bb3cae782b71cad0d2,0x1b42c4e4b0882bf80af6,0xcb4032cdb4b2f22c970b,0xd08b69a2d7c8b5412d2a,0x2e740b91f2e1b8b7e12d,0x182f178bba42ec38ba81,0xbf8b2fc1cbe5f2f700bd,0x4cc22b3060cc0e430114,0x14d0c49530f48c34e30b,0x631e78c72c319c8c5b83,0xab9328b0c97b3234cc84,0xcd7433354cc1232da8c,0x1accfe733cfcce973387,0x34b54d22d34614d10a34,0x23558cd4a93504cd36b,0xd89036054d77635af0d6,0xf4db3036a20d9d736498]
private def g63D8Page18 : Array Nat := #[0x79e0ddd93747cdc6536e,0x7383f4e05537f20df203,0x40f38dc0e2bf3897ce1b,0x4e6a6397f8e556392b8e,0x704e9103a230e7ed39d1,0x3b088eb7a3ab48ea3c3a,0x223b9e8edff3b5c8ecb8,0xf1a73c3fcf0603bf4cef,0x50f42c3ce58f2ee3c960,0xdd1cf68d3d770f5583d3,0x13e610f91b3e214f7d43,0xcba3f024fb7c3eb08fa1,0xff363fa14fde63f4f8f,0x74d01344032d00473fea,0x4111903b940c45027b40,0x22419c505f6415a504dc,0x98c42421086941f2907,0xa50b8142c190a94428ad,0x3b250e2a435e50cda430,0x4453910a6440410f714,0x3e244e0912e3449a111c,0xd168b457b115444524d1,0x5c118ec461c517d245cc,0x46f8d1b4446add1a0646,0xfe479351dc0474a91c79,0x21a7483fd206047ebd1e,0xe1243e48e5922dc48961,0x9f152714499b125b2493,0x54a82d29754a40d286d4,0xd534b2892bf14adfd2ac,0x52ff34bd092eac4b7ed2,0xb3d32394c68d313a4c2b]
private def g63D8Page19 : Array Nat := #[0x4d3e9346d4cf5d33654c,0xf14dd2536bc4d8513587,0x3a7f4e78139414e26537,0xad3d434f2253bd84ec79,0x1553fbf4fca53e814f7,0xd50bb1423b5064d40f45,0x622515c544b75103d439,0xd48a751fd9475751b4d4,0xe554af652a1149e55253,0x537914d4e5334d4c3d52,0xb7540614f8253b8d4e4d,0x52be5497951e35453550,0x9154ce550e153a254c79,0x5f81572f559f955f1555,0x25694d59ab56431586d5,0xd5c572ad5bfa56d915af,0x95f9957c315e6d5775d5,0xb1962305862160e05812,0x5957564b559035635358,0x8a59ff5675e59ab565f3,0x6aeb5a87d69925a43968,0x356ddc5b41d6c445adbd,0xc5f970c45c0056f505ba,0x5d34973e25cbed72385,0x8e05e07577365d9f175b,0xd7c465ed7d7a815e6d57,0xe397eb05f8b17d695f34,0x60ad581e960499806c5f,0x84617298510610ed8381,0x89ab6235987f861d1d86,0xa58c6f62ff58b31629dd,0x3ffd8f5763a758de3634]
private def g63D8Page20 : Array Nat := #[0x164b5592486465d90d46,0x6ad657859515650dd93a,0x99944662dd97eb65ca19,0x5d99ce066fc19b096688,0x67ea99f2667a659e0367,0x5568a25a1ab684c1a07f,0xa6976972da511690f1a3,0x4da9be6a3eda84169dd5,0xb5a5ac946af21ab056aa,0x66c169afa06bbe1ae356,0x4176cdbdb2a36c7a5b12,0x1b7596da11b59d6d369b,0xe09bad16e7f1b9276e10,0x6fb11be136f48dbc606e,0xae70765c16770195bf90,0xc59f71371c43d70e0dc2,0x6dc8d872055c749719d1,0x3255cbb772bf5ca43726,0x474059cf5c73969cd7c7,0x3ee74d3dd28c746ddd0f,0x1d661756e5d52375259d,0x975d99a76381d7f975c0,0x7767ddcc176fd5db2076,0x417821ddfdf77c71de62,0xe45f78e95e2e278835e1,0xd9e7b379b79e600794ad,0xae51ead17a839e94b7a1,0x7bb11ee017b4b1ec697,0x28a7c741f1287c14def9,0x1f5967d305f4077cd59f,0x4bdf8757deedf7017d94,0x7f0c9fb6f7eab1f9f27e]
private def g63D8Page21 : Array Nat := #[0x257fd65fe8d7f729fce3,0x37080a9201c6803ea00,0xf606df81806052c810f2,0x2b4a0a0f824ea088081e,0xb838760d3f831aa0ba78,0x2bb8477610d283f8a0ef,0xa15fd854a2145c84e661,0x7c21912860ae17c285b4,0x872d21c1586dda1abc86,0xe187c9e1e91877a61d41,0x22e48883e2155882b61f,0x3e25de89492246a88ee6,0xa5ba28b48a00e275289a,0x48aff22b308a9da2a0d8,0xf958bbb62e218b5c22ca,0xe32a18c79e31368c1aa2,0x97a35928d3aa34158cd6,0x8e61638b08dfb637188d,0x4b8f2463bc58ec0a3a48,0x40698ff063ef58f85e3d,0xc2433690a5e41dd9048e,0x1baa4630915b6449890f,0x992846494e921e647b69,0xd509325a4c0992d864ab,0x64ff993d464ebb937e24,0xd9652ab947c651499428,0x959c655ae95366542894,0x2e965d258ba95fba5746,0x5d3a971965ba296b5a5a,0x26604f97e325edb978aa,0x8fea634098a1a61ba984,0x999c6266319960264b49]
private def g63D8Page22 : Array Nat := #[0xaf99a84a69589a1ea67c,0xa6e689b62a6cc79af166,0x96e71749c1ee6fb89bbf,0x9d6be74f59d05e73429c,0xbd9e43278529dd8a7672,0x7cae9ef8a7b1f9e99679,0x7e7e769f7a67d6e9f3f2,0x376801a9fea27f519fb,0x8a0bfe827ba0802816aa,0x542a131e845ea0fb2836,0x68713a1aaa864aa17628,0x41688aea218287f7a1e1,0xc0368ad0a28ea89bfa2,0x18ec68201186c2808078,0x36140403c0601e330632,0x70d0683190c76341008c,0x201186c28080780c0386,0x2c0381a0c653218ec68,0x2990c76341008c361404,0xc28080780c0361a0d063,0x180d863218ec68201186,0x6341008c36140403c060,0x186c2808058068cd94c8,0x346629863298ec68201,0x4c76341008c36140402c,0x1b0a020160183386c319,0x88ce1a0d8631a08046,0x15080401d08058100f00,0x48660c048200e46428,0xa84a180e8402c080780,0x54668d06024104703214,0x842180e8402c08078000]
private def g63D8Page23 : Array Nat := #[0x184a048228e07032140a,0x1604034000222009a34,0x4a0481c0c8502a100742,0x80e8581e0500e07a3419,0x460268e46428150804a1,0x9430180b0201e00011,0x3918082381c8c8502a1,0x8042180c058100f00009,0xc1c8c250208c06428150,0x40200c058100d0000884,0x610072329407232140a8,0x200d8402c08078000486,0xe060241007a34140b040,0xc0602c0806800040320,0x98391a8c048190a05421,0x8f4682108048100f00f0,0x601a3011068321107522,0x480461f0d04c19080581,0x80781404000101805416,0x702e9147a3410840240,0xc8d040220403c0343419,0x1e0162d1104a1809a451,0xa220702c8c0602a12858,0x3d1b0b842120403c0345,0x201e0201a0c8381748a,0x2c1348a391b0b84a1009,0x8100f0000a0cc5a29860,0xe46c2817080401d0804,0xc01e331686e1b0c04820,0x7a341b0b842100b03c0,0x607818040184904e208e,0xc451a0d85c210c064201]
private def g63D8Page24 : Array Nat := #[0x90201e00011061289209,0x8200f46c281708032100,0x48100f0000b8cc184904,0xe8c06c2817080401d080,0xcc5a290e03618490401,0xf46c2e10848100f00f1b,0x222f0d0641c0c05d228,0x502e1006420120403c00,0xc1986c1808039180d8,0xa8381647038168742c0f,0x842016078180385a220,0x40660c256208e07c3617,0x46c2e1286032120403c0,0x1416868320e05d228f,0xc20128603a10090201e0,0x2d0fc3012082381b0a05,0x80c84024080780004466,0x61281208036140b8421,0xc07420120403c0002833,0x2411470381b0a05c210,0x642408078080b4410c25,0x8180ba451e8d85c250c0,0x20120403c000242f0c83,0x2082381c0d8502e12864,0x40168581a0182f0c8301,0x78c056150702e94480,0x228f46c2e10848100d00,0x1a00012110641c0ba55,0xe06c2817080401d0902,0xa000111103e194a04920,0x4aa451e8d85c21090201,0xd000090bc34190703017]
private def g63D8Page25 : Array Nat := #[0x36140b8401908048100,0x78058bc340ca50249007,0x2c8e07230180a84a1e0,0xb842180f0581e0600f11,0x1c300c83495882301b0,0x8a391b0b84a180d0201e,0x403c00024301482c134,0x391b0a05c20128603012,0x3c00024300d83810470,0x1e8d8502e10860301204,0xc0002421071289208a38,0xd8502e1086030120403,0x28331806c1c4a04118,0x5c201286030120403c0,0x521d071241047a301b0a,0x23617088100d000078c4,0x1119888200ba50269147,0x8170804018090201a000,0x98cc4410075280e46c2,0x40b840200c048100d000,0x8883c0ea51249007a361,0x8036100a0201e0001218,0x41c8c058241007a36100,0x3018090201a0000f0d06,0x433110381206c2817084,0xa8301646032128581e01,0x7420120403c00020220,0xcc2a0c048200e4642010,0x401d08048100f000088,0x5212061241007a301908,0x591c0e84a1d0b03c02c,0x8048100f000088882a0c]
private def g63D8Page26 : Array Nat := #[0x24104703210094301d0,0x40240807800048661506,0x411470381908042180e8,0xa4250b034024260c2502,0x40340001e290a830174,0x65281207032100803a12,0x8c064250f03c030520f0,0xe0600c11055180b2381c,0x4ac41180d842180f0581,0x50c06024080780004432,0xa83918082381c8c8402,0x86030120403c0002435,0x23094490451c0f464201,0x6030120403c000201207,0xc1c8c250208c06420108,0x4a180c048100f0000904,0x40e461241047a3019080,0x200c048100d000078a42,0x198401c8ca501c8c840,0x190804018090201a0001,0x40621207232944903d,0x8d040200d84028080780,0xa000100c83818090401e,0x9032100843018090201,0xb03c03466290983918,0x11064220e46a140b0421,0xb0b04c19080581601c30,0x1e34186349008c3e1,0x68502c108402c0f02808,0x201303c0303419072341,0x61688a180b049190a058,0x100803a100b0201e0001]
private def g63D8Page27 : Array Nat := #[0x883618090401c8c8502e,0x201e000121a0cc5a2b0,0x180c8502e1008032100b,0x81e0600d158441808039,0x95882381f0d85c210805,0x1d08058100f0000a830,0xc048208e0642e100943,0x807800048662d158451b,0x321708042180c8402c0,0x7800054228d061281208,0x21708042180e8402c080,0x8a36184a048228e0703,0xc06420160403c0002820,0x241047038190b840250,0x58100d000098ac228d06,0x4900703217080401d080,0x1a000130883d1b0ca502,0xe0642e1008032100b020,0x242f08a34194a049200,0x5c201286030160403c00,0x234088381047039190a0,0x201086030160403c0002,0x2088389408230190a05c,0x1708040180b0201a0001,0x98ac2210075280e46428,0x8036100b0201e000141,0x3016090401e8d0502e10,0x2c08068000403419072,0x1c8d048190b840210c06,0xc1c080541e0600f15844,0x1a0c8589a0d059140a84,0xd1a8a840250e0541601c]
private def g63D8Page28 : Array Nat := #[0x201e01419095351008a3,0x181a0c8441684810088,0x80451e8c840250e05416,0x12878281505807064248,0x90d81c880451e8d45420,0x80401e08054100f0000,0xd05615058200e4622815,0x46a2a130402208078078,0xf00c16888220b248270f,0x248270f46a2e11044100,0x943c140a82c03c320e,0xb81d49440228f46a2a1,0xd06a2e13078220805808,0x262e1112412480461e8,0x54201007820110403c00,0xc290882c920803d1a8a0,0x2a100943c140a82c03c5,0x98b81d49440228f46a,0x15080401e08054100f00,0x70a4240b248200f46228,0x8a840250f0502a0b00e1,0xa0b0101b0391008a3d1a,0x8a3d1a8a840250f0502,0x80780004c32120753510,0x238188a84a180f0402a0,0x30058d032152682c1208,0x12b0d842180d044100f0,0xc840250f0502a0b00d07,0xf00008064240e440228,0x904019084301e0804410,0xa0541601e190882c940,0x75351008a35150804a1e]
private def g63D8Page29 : Array Nat := #[0x402a080780004c32120,0x281208031140a842180f,0x8281505807864264d059,0x1c880451e8d454201287,0xc10088201e000130c848,0x90411c0d4502a128603,0x504034000282c0c84416,0x49200e0622a10078201,0x90d84a1a0a934174a,0x81a8a8401e08044100d0,0x60b0521a0882e940903,0x42a0b230190902016078,0x4a1c080541e0161c0d06,0xa82c030320d04919080,0xca201147a35150804a1c,0x7020100780802000120,0x381a090401c8c0542010,0x4904d19090201700c0c8,0xc0a82c03c34190913416,0xa4a201147a35150804a1,0x28702016078068641d4d,0x3c5c200d054164703a1,0x147a35150804a1c0a82c,0x100b8058d85c19092201,0xd17054260b2521086038,0x228d45420128702a0b00,0x2016068068d85c12440,0x56290c8541e0ba502109,0xc2e108603c1607818038,0xa82c03c324d256208c06,0x228f46a2a100943c140,0x40200f000088d8320e44]
private def g63D8Page30 : Array Nat := #[0x8e07230150804a180f0,0x3c140a82c0406c190582,0xb49440228f46a2a10094,0x1e080401e000140c83a9,0x90451c0f4602a1008430,0xa83c03032122682c944,0xc8381b4a049190804a1e,0x8a840250f0502a0b00d0,0xf000088641c880451a,0x460301508042180f0402,0x40a82c04032130592810,0x440228f46a2a100943c1,0x80401e000140c83a9b49,0x11e8c0602a10094301e0,0x44521909134164904,0xc8c05420100782010068,0x26340d040174a2401,0xf4602a100803c1008034,0x4621a09134174a249200,0x54210c07820100680004,0xe3414864260b04d1c0c0,0x69241346c2c110402e01,0x82c03c441a0c854240e2,0x201147a351609434100a,0x44100b8058569a0ba4a,0x700b110642a12071180d,0x68268e46a2c10088201,0xa8b04a1a080541601822,0x401000098551008a3d1,0xe4602c1008034100803c,0x1700c110641a0b048200,0x50983895858210c06820]
private def g63D8Page31 : Array Nat := #[0x1609434100a82c030601,0x8201700b0a82d1008a35,0x18220a84c1c4703c1286,0xa3d1a8b04a1a08054160,0x811044100a8050551008,0x3c15078060a42a140752,0xc2205e208c0622815098,0x35170904a1a080541601,0x3c000221505a201147a,0x188a05c2010068201504,0x2a0b010158541608039,0x1008a3d1a8b848250d04,0xc110402c040681505d25,0x9240230f46835170983,0x88201e000111145492,0x248200f46a2817080341,0x28682015058078d02a0b,0x82e92880451e8d45c241,0x8034100a8201e000120a,0x416490401e8c4502e100,0x48250d0402a0b00e1585,0xd0a82d1008a3d1a8b8,0x5e208e07228168782a0f,0x8682015058078889a0d0,0x3416880451e8d45c2412,0x34100a8201e000130ad,0x16090411c0c45c201286,0xa1a08054160182b0a934,0x785416880451b0904,0x1b084301a08044100f0,0x402a0b00e0a82c940904,0x416880451a8b848250d0]
private def g63D8Page32 : Array Nat := #[0x34100a8201e000120ad3,0x64a048200c4502e10860,0x250d0402a0b00e0a9341,0x20a82d1008a3d1a8b848,0x170943410088201e0001,0x605c2a0b048208e06a28,0x174a041140b82a0d00a1,0x2e100882a0d00e18134,0x131b0582a0e26d281045,0xe1008034100a8201a000,0xa934174a049200e0622,0x682011040340002236,0x602a0ba50240e06a2e1,0xc06c20128682c0f01016,0xc6c2d0e0681d882381c8,0x6c2e108603c160781803,0xb8068c0324d256208c0,0x58268e46a2e128603410,0x9434100a82c038520d0,0x48600b440228f46a2e12,0x840250c0682010078000,0x6c300e02c1047039180b,0xa2e1209434100a82c03c,0xa5341749440228f46,0xd180b842180d040200f0,0x108649a0b25124114703,0x70904a1a080541601a33,0x1e000111802d1008a351,0x4603017084301a08040,0x15058078c03819059281,0x80451e8d45c241286820,0x80401e00014a682e928]
private def g63D8Page33 : Array Nat := #[0x411e8c0602e10094301a,0x5403862290e93416490,0x70320ea50208c06c2011,0x8201006800048682b110,0x174a2401c8c05c201006,0x100680004c682b11040,0x492401e8c05c20100682,0xa0a8070c4441e2682e94,0x1104c1c08c2e10084301,0xd040200d000088d05624,0x641609a38180b842180,0xa84c1e0a83c030682b11,0x101102f1046031140,0x502a1008034100a8201e,0x403c03856160401c8c4,0xc8389209c3d1a8b84411,0x983c110402c03c521a0,0x2412480461e8d06a2c17,0x401a08044100f000089,0x5211248200f46a281508,0x200d0402a0807800044,0x29091241007a31140a84,0x81c8a054250f0541e01c,0x3c000242226834178823,0x88a840250c0682015040,0xc0162b0b13412082381,0xc4ac361086034110403c,0x180d04022080780003c1,0x904494090401908042,0x10084301a08054100f00,0x884c9a4a048200c4502a,0x804a1a08044100f0000]
private def g63D8Page34 : Array Nat := #[0x285811048208e06a2815,0x252682e944502e0a8340,0xd0402a08068000446c,0xb1369409038188a8402,0x682011040340002036,0xb05211a50240e064201,0xd85c210c0782c0f03006,0x100803c000204ac41180,0x82381c8c054201286034,0xd040200f000090d8380,0x48228e07a30150804218,0x40200f000078489a4a2,0x2810460301508042180d,0x4301a080401e00012099,0x9a490411e8c0602a1009,0x1a080401a0000f14848,0x34158429407230150804,0xa1008034100803400020,0x80c4244da51240f4602,0x508042180d040200d000,0x2034158a426090301,0x209a3616088201703004,0x1000068642a0e2682c9,0x50702c8c068220805c0c,0xd0402e0600800038321,0x382a0e0592b0b04218,0x8e078250d0402e060080,0xa040080003434150702c,0x190a838174a244110402,0x60e0402a0f0300400020,0x6068324d0602c8a0542,0xd09020110403c0c01000]
private def g63D8Page35 : Array Nat := #[0x3c150403c0001e1a0c82,0x20e058200e4622817080,0x351509820110403c0383,0x2c0445a22059241387a,0x230f46835170983c1104,0xc000222e8ae309209240,0x8c06a28170803c110403,0xe000110c83816490401e,0x46031140b8401e0a8201,0xf000088641c0b248200f,0x238188b84a180f054100,0x7800038340e2682c1208,0x241006c210c07822080,0x782a08078000401c0b25,0x4164a048200c4502e108,0x301e088201e000110713,0xc0b048208e06a2817094,0x28170804415068068681,0x800040321507135194a2,0x240e0622e100782a0806,0x41a0000d0c8389a0ba50,0x1c0ba50240e06c200f04,0x8100b03c0c0100006864,0x8000383215059180c84,0x82c9209a32120402e060,0x581e0600800038321526,0x34150591c0e84a1c080,0x42180e0402e060080003,0x6810020000d0a82c948,0x78642a0ba51210902016,0xe460361009434160780,0xe06010168681c8cc411c]
private def g63D8Page36 : Array Nat := #[0x882301b0b842180f0581,0x780003c601926e3095,0x411c0e4602e128603c1,0xc078200f000090541c0b,0x124114703d180c05c210,0x78200f000070389a0b25,0x8164a041180c05c210c0,0x5c250c078200f0000883,0xa0e2682c920823d180c0,0x65288c06c201105402c2,0x78200d00006888320e4,0x402a0e05d280e4602e10,0x46030170803c10068000,0x500d0a8389a0ba51240f,0x110391985c2010860341,0x878200d000060d4682e,0x24150702c120602e1,0xa054201007420150403c,0x2434198301007430188,0x54201007420110403c00,0x62b0883010074301a8a0,0x201286030150403c0002,0x1072301047430188a054,0x1908430190403c02c682,0x320807804045180b256,0x10403c000204a04e1086,0x250210c0642010860301,0xc054100f000090441c8c,0x210c062281508042180,0x44100f0000984c1c8c25,0xd0c06a28150804a180c0,0x1a00012160441c8c0411]
private def g63D8Page37 : Array Nat := #[0xc062281508040180a820,0x10198941c8ca501d0,0x7430190804018088201a,0x780c034561107232940,0x431e0c068201186c2808,0x8c36140403c0601a0c6,0xb00d653218f0603410,0xc863c180d040230d8501,0x1186c28080580583194,0x50100b00a6531e0c0682,0x300d1b4180d040230d8,0x78301a0a058201186c2e,0x1008c36170180683190c,0xc03594c863c180d0502c,0x8f06034140b040230d84,0x8201186c260160c65321,0xd84c02994c78301a0a05,0x446d06034140b040230,0xa840250c074201007800,0x1433108301047430180,0xca52180c840250c85c0a,0x108603a100803c000240,0x6128114703a180c05420,0x803a100803400020130,0xac1e0ca501d0c0602a10,0xdc6027084301e068040,0xa1008430180803400020,0x88d06613072310c0602,0xb080401908044100f000,0x546833062241007c301,0xb840200e840220807800,0x41b0c448200f86035140]
private def g63D8Page38 : Array Nat := #[0x30110403c000202b0b05,0xc4a448230c06c2010860,0x180c044100f0000a0541,0x90411f0c06a28170804a,0x4034000222c0b8541c8,0x52240f86036100803011,0x581e0600f158602a0ea,0x2b13882381f0d85c2108,0x3a100803c000278d061,0x120823e180c05c201286,0x1007800044662d46c31,0x8c30180b840210c0642,0x803c0002a8d0612912,0x3e180c05c20108603a1,0x14168811b0c252241147,0xe100943019080401e000,0x4683112082381f0c0602,0x742010068000505e19,0x529124803e180c05c201,0x401a00013158881e8d86,0xf86030170804019080,0x202f0d234194a4492,0xc0602e10084301808034,0xf000098d0440e46a270,0x6a2815080401d0804410,0x11158441889048200f8,0x32100843018088201e00,0xa0441c8c252241208c,0x150804a180c044100f00,0x88391889048208f86a28,0x80301104034000222c0,0x441c8ca52241207c3210]
private def g63D8Page39 : Array Nat := #[0x4301d080401e00015158,0x12090411f0c0602a1009,0xf0000a0cc602e46831,0x7c301508042180e8402,0x2813468309489048228e,0x2a100803a1008034000,0x8d0652912092401f0c06,0x10c060200d000088ac1e,0x7235188904e180a8402,0x608042180f8180346813,0x3e0161206c3094094361,0x40d860248e0743410094,0x65281387434100940284,0x983a1507818040540d8,0xa4240e860250c4502e10,0x3a100a8201e00014168,0x18090401d0c4502e1008,0x110403c0245a2909036,0x403c000202205e190842,0x8200e86c201006420110,0x54100f000090a4240c04,0xe86228170804019080,0x100f0000a0a4240c0482,0xe86a2817080401d08044,0x26290b04a1b0c048200,0x5c201286030150403c00,0x21207034120823a188a0,0x561908430190403c0245,0x86030110403c000200b2,0x481d0d250241086c2010,0x5c20108603a0f030068,0x807800048244a04a188a]
private def g63D8Page40 : Array Nat := #[0x431140b840210c0602a0,0x780004c240e069281208,0x5140b840250c06022080,0x68a4240e86824104743,0x70e86228170804c15068,0x2a08068000486612a502,0x40903a188a05c2010060,0x8068000406612070369,0xda50240e86c201006022,0x80581e0600d158481d0,0x803095882381f0d85c21,0x8e07436100943a160780,0x2429090381b0c04e20,0x5c20128603a100803c0,0x202d1484a18090411d0c,0xc201086032100803c000,0x9848184a048210c05,0x1708042180e840200f0,0x1004a184a048228e0743,0x943019080401e00012,0x84818090411c0e8602e1,0x80401d080401a0001214,0x81f0ca50249007430170,0x4019080401a000111584,0x40ca5024900743017080,0x210c060200d000078bc2,0x31a8cc240e04a180b840,0x130603a100a8201e0001,0x993418090421c0e0622a,0x7420110403c00026341,0x2410870381a8a054260c,0x2a080780004c5611060]
private def g63D8Page41 : Array Nat := #[0xe07231140a840260c06,0x208078078d0420e46021,0xb248270f46a2a130603,0x60f044100b0101104518,0x49201187a341a8b05c2,0xc0602208078000506e49,0x8210e07a35140a840260,0x201e00014148441c8c24,0xe8c4502a1009830180a8,0x4852120723092084381,0xc454260c0602a0806800,0x466250713518094381c0,0x64260c06022080680004,0x42b148441c8c04a1c0e0,0x20130603a100803c0002,0x31083012084381c8c054,0x1e8c06420130642e01c3,0xc000281a075341949438,0xc05420130603a100803,0xa4244d06124108703d18,0x84c180e840200d000088,0x5629078301287038180a,0x42013060301006800044,0x330803918484381c8c05,0xa1009830180803400024,0x90389a8c24a1c0f4602,0x306036100803c0002433,0x83012088381e8c058201,0xa05c1d0a83c0c01a0e06,0xf00e0c8389a0d05e288,0xb4561e8b844180c85410,0xa8201e000150a83a9a0]
private def g63D8Page42 : Array Nat := #[0x381c0c45c20110603a10,0x88642a4d862281208c,0x1b088301908044100f00,0xc038660c450241187038,0x1587a2e1106032150403,0xa08078000501d4d0602d,0x7031140b844180c8402,0x140a934188a048230e,0x2e110603a10088201e0,0x15862281208c381c0d45,0x1140a84c1e0a83c0302c,0x201e0001205e2b104603,0xc8c4502e1008830180a8,0x100b00f0a8391408c381,0x8c3d1a0d45c260f044,0x110403c0002515248249,0x8c381e8d4502e1106030,0x403c000261507228920,0x3d188a05c20110603015,0x81403c2a0e4512411870,0x270e46a2e110603a100b,0x200f00009836180b450,0xe072301708044180e84,0xe0001216866188a04823,0x7a30170883019080401,0x15268311449048230e,0x2e10088301d080401e0,0x4d862289208c381e8c06,0x80c840200f000088b432,0x450230e07230180b8441,0xc06c2010078000483a0c,0x2e1409045180b840240]
private def g63D8Page43 : Array Nat := #[0x983a15078180341c0d46,0x244d06830178a228150,0x40220c07420150403c00,0x417268311409040188a8,0x220c07420110403c0002,0x1062281208035140a840,0x188a054260f0541e01c1,0xc00022214602f1588230,0x8a054201106030150403,0xb00d0b839188a04118,0x480451a0d45c260f0441,0x80c044100f0000912412,0x451241146a2815080441,0xc054100f000090441c8c,0x12411462281508044180,0x40200f000080481c8c45,0x812082301508044180e8,0x3a100803c00024190622,0x449045180c0542011060,0x100803c0002012268311,0xa048228c058201206036,0x8054100f0000a034190,0x48210e0622e10098301d,0x3c000222a0c84c9b0c0,0x1c0d840260c064201104,0x1e000141504c1809042,0x8a05c201306032100a82,0x50541326830120843818,0x4c180e8402208078000,0x270c048210e06a281708,0x180a8201e0001115058,0xe0421c8c4502e100983]
private def g63D8Page44 : Array Nat := #[0xa130603208078068a826,0x2c040440b248270f46a2,0x30f46835170983c11040,0x1e000131bc5492092402,0xd4502e10098301808820,0x262a09838920843d180,0x5c201306030150403c00,0x413071241087a30188a0,0x260c0602a08068000485,0x3071341248438188b840,0xc06022080680003c661,0x90ac260e04a1c0d84026,0x804c180e840200f0000,0xa8321386024108723017,0x4c180c840200f0000a0,0x1849048210f460301708,0xa100803c000282a09934,0x843d180c05c20130603,0xf000088a8321326c3092,0x30170804c180c840200,0x68000485413060210e46,0x8180b840260c07420100,0x48561307c30124843,0x80b840260c0642010068,0x3c6a340983012484381,0xc05c2013060301006800,0xd000090cc26100721c8,0x7a30180b840260c06020,0xa0cc260e26924908,0x30170804c180d840200f,0xa07035180b048220e07a,0x10074201504038000241]
private def g63D8Page45 : Array Nat := #[0x3134198a04a200e0622a,0x1547420108541c014361,0x1104038000261909033,0x94401c0d4502a100742,0x5070000446e360883314,0xc56208c06228150983c1,0x4038000223611061180b,0x1c8c4502a1008030150,0x201c000121b0981c8cc5,0xf46a28150804018088,0x1c0001208839198a24a2,0xf462281508040180a820,0x12198481c8cc51240,0x82381c8a054250f0541c,0x111b888304d06a30178,0x311509430180a8201c00,0x90dc4c0e26a3012470,0x140a84a180c044100e00,0x88dc220e460251047035,0xa840200e840200e0000,0x386e2706628128803918,0x49a3d180c840210a8380,0x700004c320ea683315,0x3d180c0542010074201,0x70068dc244d066289288,0x3215474201286032150,0x742010070000406c2e09,0x18094411c0c054250c0,0x4a180c0401c000121b0a,0xc8c852208e0723015080,0x180c0401c000121b09c1,0xd461248f46030150804a]
private def g63D8Page46 : Array Nat := #[0x80401c000101b8481c4,0x66281207a3016080401b,0x8402a08070000501c0d0,0x281288038188b840200e,0x1c0000f14868284d866,0x14090381b08032100882,0x2100a8380001a290a033,0x1218134178ac41140a84,0x81708032100a8201c000,0x148509a0cc50240e0622,0x70803a10088201c00013,0x52198a04a200e06a281,0xa84c1e0a8380001e290b,0x45a2b05e2b1046031140,0x5c20100602a080700004,0x42a0a03b1488039188a0,0x28170803011040380002,0xa0a03b14494401e8c06a,0x10080301504038000262,0x7628928803d180c4502e,0x943c150700004054140,0xac9a0d05e208e0722815,0x430180a8201c00012168,0x1c4d04a208e0622e1009,0x18088201c0001014850,0x14070248e06a28170943,0x1007420100700004852,0xa43314094401c8c05c2,0xb0a842100b000038541a,0x382a4d05e289209c451,0xe07a341b0b842100b038,0x100700004c184904e208]
private def g63D8Page47 : Array Nat := #[0x94401e8c0602e1006420,0xa0a8284d06628920,0x30180b840200e840200e,0xa0d0509b0cc51251007a,0x170803210080380001e2,0x4c5414066280e46030,0xb840250c07420100700,0xa4341486428128823818,0x84a180c840200e000080,0x16290a0301247038180b,0x5c281347236128603c0,0x286030100700003c540d,0x8d8280e2381c8c05c201,0xb840250c060200e00009,0x8280e269251047a30180,0x401b080401c000141b8d,0x78a04c201007a3017080,0x160781403c320e06a301,0x50743012464281687020,0x8058100f00009868321,0x411c0e4642814094301e,0x581e0500e1b0641a0b0,0x54240ea50248c8502d0f,0x3c100b0201e000120c8,0x164a041180c850281086,0xc100b0201a000110c85c,0x1005d280e46428140803,0xe08058100f000098a434,0x48200f4682815880401,0xd058100d00c168881c0b,0x44682d1103b1b852180,0xc850210f0402c0806800]
private def g63D8Page48 : Array Nat := #[0x1c351a0642e8d058240,0xcc411c0e460350d0581e,0xb03c0c016360e0681c8,0x4495882301b084301e,0x8c04a180d04024080780,0x24360da3016082381c,0x460210c06820120403c0,0x20214602c94490451c0f,0x210c06820120403c000,0x906d180b250208c06,0x18094301a08048100f0,0x78c43a8c059241047a3,0xc8c0401a08048100d000,0x1a0001014841180ba501,0x44903d18080341009020,0x80780003c621e4602e9,0x90401e8cc40200e04028,0x8048100d00007888160,0xa0cc468c058240c0421a,0xa05a180d0402c0f00d1,0xf000098a51809a3919,0x4642814094301a080581,0x121b071180b0411c0e,0x281086034100b0201e0,0x110ba30164a041180c85,0x81408034100b0201a000,0x88a4208c05d280e4642,0x5880401c08058100f000,0x38440b048200f468281,0xd8d46614860341604034,0x8068000446a24118881,0xb048190a050210d0402c]
private def g63D8Page49 : Array Nat := #[0x90201e016350ba35180,0xc0303419860248d85810,0x1047039180c05a1a0b03,0x2180f0581e0600d0d03b,0x906495882301b0b84,0x814094301e08048100f0,0x98ac2c0b0411c0e46c2,0x4084301e08048100f000,0x2c94490451c0f46c281,0x603c10090201e000110b,0x8164a041180d85028108,0x301e08048100f0000985,0x6490411e8c06c2814094,0x10090201a00011158581,0x5d280e46c28140803c,0x8048100d000090a42c1,0x51249007a36140a0401e,0x50100f000088c42c0ba,0x2c120803d19880401e08,0x2408068000405a22070,0x2c0b0481b0a050210f04,0x6100b0201e000121a0cc,0x803c180d0502d100803,0x1080581e0600c0c83816,0x4895882381f0d85c2,0x40a04a180e8402c08078,0x346c2b1082c10474321,0x407430190a05a190b03c,0x160403c0002216071329,0xa042190a050210c06420,0x168642c0f00a0b130164,0x1e00013075290c06428]
private def g63D8Page50 : Array Nat := #[0xc85028108603a100b02,0x26200b82c9408a381d,0x50250c06420160403c0,0x56162602c104703a190a,0x200e8402c0806800048,0x340782e944803a190a05,0xc8402c08068000446a,0xb130174a03a190a0502,0x7420160403c000242f,0x838160803c180d0502b1,0x6030160403400022220c,0x56170702d0c85028108,0x36100a0201e000111a8d,0xc0b848241007c3510080,0x2e108402c0f030068641,0x3c0389589c411c0f86c,0x268f86c2d12860321204,0x43a120402c040340e448,0x1209440228f868361689,0xa10090201e0001317089,0x823e180d85028128603,0xd090201601e2e0f82d12,0x4a201186836160b44a1,0xc8402408078000444489,0x9291208c36140a042180,0xb44a1d09020160204c05,0x8448904a201147c341b0,0x301d08048100f000098b,0x4890451c0f86c2814084,0x180c848100f0101002c9,0x9071311209a3e1b0b44a,0x168943a120402c03c5e1]
private def g63D8Page51 : Array Nat := #[0x98891209440228f86836,0xa04a1908048100f0000,0x64980b448208e07c3614,0x401d090201a00013178,0x174a449200f86036140a,0x120403400026341483c,0x892401f0d85028100642,0x8078000445e1a2602e94,0x48200f866200e840280,0x403400024220c8381709,0xd1f0d850281086030120,0x3c00026341488c1c0b44,0xa0a05a201006c2016040,0x38320e05c24120803e1,0xe07c3617084201607818,0x807800050664ac4e208,0x6032140a04a180e8402c,0x12170ac360b448208f8,0x281086032100b0201e00,0x40b130164a448230c850,0x108603a100b0201e0001,0x59291208a381f0c85028,0x8402c080780005040170,0x208e07c32140a04a180c,0x1a0001415858980b448,0xc06428140803a100b02,0x4866290782e94892401f,0x50200c8402c08068000,0x5e162602e948903e190a,0x6200e8402c080780004c,0xe05c24120803e1a0a05,0x80c058100d0000908832]
private def g63D8Page52 : Array Nat := #[0xb8381689c32140a0421,0x8050100f000080d45629,0x2c10078301a880401b0,0xb842100b03c0c0181907,0xf0000812b104703e1b0,0x803c180cc401d0805010,0x403c00028220c838160,0x381a0a05a260c06c2016,0xa0681d0d0582411070,0x14098301d08058100f00,0x8641a0b048210e46428,0x8c8502e0e8581e018371,0xf000098a698094381c,0x6428140983019080581,0x1315858980b0421c8c,0x428130603a100b0201a0,0x351a03d1a0b049210e06,0x60c06420160403400024,0xb234980b04a1c0c8502,0x307420160403c0002635,0x82c12088381c0d0502b1,0x602c0806800040440e86,0x1c0b439190a050260c0,0x30180b0201e000131484,0x2088381e8d0502b10098,0x160403c00028220702c1,0x703d1a0a050260c06c20,0x7868240e05824110,0x401a890301b08050100f,0x201e0500b0702e14090,0x200e4551a888301909,0x460220c07420120403c0]
private def g63D8Page53 : Array Nat := #[0xf000080661a0b4502410,0x4518088301908048100,0x403c000204c05a289209,0x8228c060220c07420120,0x48100f02806064168a24,0x200e2622a8d444180c8,0x60220c06420120403c00,0x786c980b450208c0,0x4019890301d08050100f,0x201e0000f0702e14090,0x281208a331009030180a,0xc20140403c0001e0e05c,0x1c0b8502411460240c06,0x8180d8402c0807800048,0xd05c281208034140b44,0xa0c07420160781403c1d,0x90642a12450248c8502,0x4088301d08058100f000,0x641a0b4502410464281,0x88301908058100f00009,0x8980b450208c06428140,0x301d08058100f0000905,0xa0b85024100682815890,0x180c058100f0000883a1,0xb8502411468281588048,0xd8402c08078000441c0,0x5c281208a34140a04818,0x6c20140403c000220e0,0x3816090441c0e06a260c,0x3a10090201e000140d0,0x16090421c8d850281306,0x4080780004c58190bc34]
private def g63D8Page54 : Array Nat := #[0x843d1b0a050260c8402,0xf0000a0b02e4c0592412,0xc2814098301d08048100,0x2c0c85c16490421e8c06,0x81306420120403c00024,0xb9301608439180d8502,0x30603a1204034000202c,0xd01e0b04a1c0d850281,0xa04c1908048100d00009,0x2e4c058249087036140,0x4c1d08050100f000080d,0x220702c12088381c0cc,0x28130603012040340002,0x88a4200e05a1c8d850,0x140a04c180c048100d00,0x4468170702c9287a36,0x8cc40260c06028080780,0x24220702c12088381e,0x460260c06c20140403c0,0x261a0903816090441c0f,0x2d1006c201604038000,0xe8682f14098401c0d05,0xe8402c080700004c32,0x682f1409039190a0502,0x90a05a16070060cc4e1a,0x24330ad331409a391,0xc8502810064201604038,0x28330b130178a039180,0x50250c07420160403800,0x1a4682e14094411c0c8,0x1908058100e000098cc5,0xc058248e070321409430]
private def g63D8Page55 : Array Nat := #[0xb0201c00013198591a4,0x4c200e06828158803a10,0x8581c01c3007434178a0,0x4a1409a39190a05a180e,0x30160403800022360a8,0x1c0b2381c8c850281286,0x180b0201c000131b09c,0xbc50240f46828158804,0x6040380002436168481c,0x481e8d050281006c201,0x4038000201909038178a,0x2610070351006c20140,0x48100e000088641c0bc5,0x4178a0481c8c0401d080,0x42100b038030581a0c43,0x1115924124703d1a0d8,0x3d180803210090201c00,0x90b0304c05e2892090,0x180c0401d08048100e00,0x80b0521a0c02f144903d,0xc0401908048100e0000,0xc01a2c0c130178a03918,0xe850228f43019090201,0x90201c00010198b85a,0xc02c1247030128603a1,0xe86032120403802c661a,0x100e000080cc320e2651,0x6092381c0c04a1908048,0x140403800022330c1301,0xbc502610070331007420,0x90201c000101b0c01c0,0x702e1447039180943018]
private def g63D8Page56 : Array Nat := #[0x6024080700004456180,0x601c0b2491e8c060250c,0x301404038000202b148,0x560e05e281207a331008,0x1b08050100e000080b4,0x1909038178a0481e8c04,0x11c0e86a1c080581e01a,0x70201700a0d0361809c4,0xd00a06c3094094310c0,0xe0c836194a04a1a0402c,0x14084301e080401a0000,0x1a00010198641609430,0x1209c3014084301a0804,0x1006800040488d4602d,0xb44e180c050210c0782,0xa080401a00010148651a,0xea30168603014084301,0xc8d83c150680003c662b,0x86824100703413484381,0xa04c180f040200d00007,0x1314868200b439180,0x603014098301e080401a,0x6330f0689a0b249210f4,0x20130603c100803c0002,0xe0682c12088381e8c056,0xc07020100780003c440,0x882e1409045180ac4024,0x88048180f040200f0000,0x441c0d05c281208a3015,0x50260c0682010068000,0x24290823016484381c8c,0x2813060341008034000]
private def g63D8Page57 : Array Nat := #[0x330c935180b24a1c0f46,0x1306038100803c00022,0x682c12088381e8c0562,0xc0e460350d0581c0000c,0x2010070000405a0ec411,0x70a2381c8c050250c078,0x1e080401c000131583c1,0xb24a208f460301409430,0x8038000262b1483c9a0,0x40200f4602b100803c10,0x345a0e0682f14098,0x331047039180d4341607,0x341008038000201a072,0x180b4411c0e460281286,0xa180d040200e00008869,0x4d4602c9247a30180a04,0x1007020100700003c34,0x9834178a0481e8c0562,0x68804c180d840200f000,0x541c0b0441c0f060301,0xac4c1d080401e000100d,0x82a0e058220e07830180,0x40240c06c20100780004,0xd0d05c2a1209046180b4,0x240c0742010078000481,0xe8682e1509048230c056,0xc06c2010078000402a0,0x702e1408830180b44024,0x890301d080401e0000f0,0x280e05c28110603015,0x5a201306036100803c0,0x1d0d05c2412088381f0c]
private def g63D8Page58 : Array Nat := #[0x6260e840200f00009068,0xd05c2412088381f0c05,0xd840200e000090541d,0x5e2a1007830180b4402,0xe840200e000080642a0e,0x2f150803c180c056200,0x80361008038000281507,0xa1209840200f8602d100,0x200e000098641d0d05e2,0x3080401f0c056200e840,0x110a83a1a0bc54241,0x803016890301b080401c,0x78d05c150702c130,0x40180ac48180e840200e,0x401c0000e0a83816098,0x341609a301588048180c,0x301b080401c0000e070,0xe00f070341609a301409,0x6321b0b842180e0442c0,0x78140402c33866208e07,0x8150804a180e840280a0,0x448269088a381d8c4642,0x7084301c088581c01c0c,0x402e20866208ec64361,0x804a180e840280a07814,0x69088a381d8c46428150,0x280a06800054400c4482,0xe46428150804a1a0e840,0x2e0f0622413480451d0,0x46180e044280a0781006,0xc86381d8c0682816080,0xa0580004c1c0d860321]
private def g63D8Page59 : Array Nat := #[0x682816080481b0e04428,0x80a83a180c83b1d8c0,0x2e10090321a08858100e,0xe466209047039180d850,0xd0442c080700404c380,0x41208c06c28170804218,0x850140b0000a8701c8cc,0x1c8d0502c1008c301c09,0x50330c6502a1209638,0x8046180e04c280a0580,0x66190904b20104682816,0x82216040340801014170,0x9386236140b840210c06,0x408068080545c2407230,0x87234160804a1a0e8402,0x32301106d1209a42228e,0x250d074201204034040,0x484451d0e4682a140b04,0x201a1808a180c05a2413,0x8250d06c2411090201a0,0x484451d0f46034150a05,0x101816888380e0602c13,0x260c86c24110b0201c0,0x4904e20918723c188d04,0x8068080585a160703016,0x82a140b04a1a0d044240,0x22090329088a3a1e8c06,0x90d0442c08070040505a,0xc41230e472301a0804c1,0xb0201c010190b0481c0c,0x91f0c468210c06c24110,0xa838180b25127104883]
private def g63D8Page60 : Array Nat := #[0x9048100d0100a8b85a16,0xd21104682c10094301d0,0x805c5c2d0d866948904,0x40b04a180d0442408068,0x2269088a381e8c8682a1,0x58100e0080b064270d06,0xc0f8623410090321a088,0xb82c150983093882411,0x68361208848100d0000c,0x28e87a321a0a8502c128,0x321a07c341889a402,0x64361208858100d02004,0x49008c391f0c46820130,0x100b00f148582a140612,0x106234140b044230d850,0x1b0a0201602033459259,0x863d1a0c468281608846,0x8048100d0100aa2c92c,0x4d21104642c11094301d,0x38038661b8602e94890,0x1d8c86c2e1086038110b,0x240806808060410ec41,0xec6232160884a180e84,0x6c1c0ba522413484451c,0x83a10090201a00018168,0x1147439190b848221286,0x505a2207838168904d20,0x84a1a0e8402408068000,0x168904d228e872321608,0x2100a0201e030150d430,0xd05b218ec64281508c3,0xc0180b0c034190b8391a]
private def g63D8Page61 : Array Nat := #[0x341508c301c08850100,0x198703817086431c0ec6,0xc08850100c0180b0c05e,0x6431c0ec60341508c301,0xa0bc3a190702c1308,0x415090361c08850100b0,0x11068200e05c1d8ec603,0xd87022140402c0002e2f,0xb20110763b180d054240,0xc0505e220f0681c0b04,0x80d85c230e8442808078,0x641c8d0682c12c863b1,0x8c3a110a0201e030140d,0x91a0b04b218ec6036170,0x2c0807004054601a0c83,0xe460361708048190d044,0x262d0e03817882411c0,0x40210c06822160403802,0x80e05e2091072301b0b8,0x190d0442c08070040603,0x82381e8d062361708048,0x17100381a0b24827104,0x260c8682216040340801,0xe058230e472301b0b840,0x68100202c2911070200,0x36170804c190d0442c08,0x4070341649049230e478,0xc07026140402c000282,0xd86417090491a0b04423,0x201a040080b0cc5c220,0x188d85c201086034110b,0x60d45c2411038164983e]
private def g63D8Page62 : Array Nat := #[0x8c86c210c07022160700,0x1204034040290cc411d,0x4703b188c840250c0742,0xc0180a06c188904d2111,0x341008c301c08850100,0x190743019086431c0ec6,0x30c07022140403006028,0x4c2190c703b180d0402,0x8858100e0080a03a180c,0x11c0e4603610090321a0,0x38020241c0a839198824,0x80d840210c0682216040,0x202e1c0a83919882411,0xd840240c868221604038,0x9209c41208e07a34188,0x100d0200405440150723,0xe4783610098321a08858,0x26240a8391849049230,0x42180d0442c080681002,0xc240a8391849c311b080,0x2c100943a120403403c5,0xb0d09348a3a188c850,0xd074201606028100d01,0x42228e87232140b04025,0x8742408068080d11209a,0x269147632188c8582012,0x280a04034040300c859,0x8c46428160804a1a0e84,0x30180b448269088a3a1d,0x834110a028100d0100b4,0x8e87a30190a058201286,0xe0080b048220ca4222]
private def g63D8Page63 : Array Nat := #[0x8502c10098321a088581,0x220e066209187239180d,0x82012874240806806848,0x70040549348431190a05,0x6140b042180d0442c080,0x168441849c41220f8623,0x9058180a040340402c2e,0x2208c8502c10094301d0,0x201a01e2e108651209a4,0xd8c86232160804a1d090,0x1408068080602649a451,0xc8502c10094301a08850,0x41a0c44d21114703d190,0x34110b0201c010190984,0xf86236140b040240c860,0x826110602c93882411c0,0x3a120a028100d0100c8b,0xe07631190a0582012860,0x85c190982d1209a42228,0x24110b0201a040080006,0xf86236140b040260c86c,0x52140883092480461c8,0x502c1108c36140402c04,0xf4592590c7a34188d0,0x34140b044230d850100b,0x2016020114592591062,0x1a0c4682816088461b0a,0xc280805807a2c92c863d,0x90c78311a0a058221186,0x2180e0442c0e00e45925,0x17876208e076321b0b84,0x2128603a100a0281a020]
private def g63D8Page64 : Array Nat := #[0xa42228e07631190a0582,0x5034040262d0702d1209,0x2140b044250c07420140,0x38036180b44826908823,0xd8c86c2e1086038110b0,0x201405034040310ec411,0xec6232140b044250c074,0x4400e05a2413484451c0,0x301d08050140d0100b0b,0x88a381c8c8502c11094,0xc0180c866180b448269,0x502c1108c301c0885014,0xc0d05c2190c703b180d0,0x80700405c60190b4381,0x6c281708048190d0442c,0x8110702f10482381c8c0,0x1a08858100e0080a0b43,0x8241180d8502e1008430,0x68100202c1c08838178,0x28170804c190d0442c08,0x20e0441c0bc391c8c06c,0xd0442c0806810020302,0x48230c46c28170804218,0xb0d05c24110441c0b2,0x1286834100a8201a0301,0x4d21114743d180d45420,0x8201a030100a088180b0,0x180d454201286834100a,0xc0402a0c05d21114743d,0x804a180d0402a080680,0x301689a42200f4643515,0x38100a8281a02017090]
private def g63D8Page65 : Array Nat := #[0x8e076311a8a854201286,0xc0181d0ca351209a4222,0xc643617084301c080581,0xc08054140d0100a8db10,0x3b188d4542a10094301,0x6800058408d448269088,0xa150804a1a0e0402a0a0,0xa522413480451d0e46a2,0x8050160d0200c05c1e8d,0xb180d0562c1008c301c0,0xb0641c0c05c2190c703,0x186038100a02c1a04018,0x3218e076301a0ac58201,0x50160b0000a830160984,0xc8d0562c1008c301c090,0x48330d6502a12096381,0x8046180e048280b05800,0x320e86c24124682b160,0x4a180d0402a0a0680805,0x68904d211046a2a16080,0x160483c0c010160e2341,0x7436148b040210c07820,0x150e934164904e20910,0x201286034100a8281a02,0x904d2111470391a8a858,0x8058120e0080a04d1a8,0x381d0d8522c10090321e,0x8380202c212482710482,0x140b840240c878201404,0x902c9209c41208e07431,0x7820110403802024210,0x2c9209c41210d840210c]
private def g63D8Page66 : Array Nat := #[0x2809078180202a1b090,0x90862281708042180f04,0xc010150e848164904e20,0x45c20120643c10088201,0x240b2482710482381d0c,0xc100b0241e060080c86c,0x4703a1b0a45820108603,0x9b0c0602c9209c41220e,0x2180f0402c090700405c,0x482381d0d8522c100903,0x10000cc30180b2482710,0x260c878201604834080,0x92461c8ec6436148b04,0xf03004064550c0602c92,0xc201306438100a024100,0x4904e20918723a188a05,0x8078180202e198603016,0x228170804c190e040220,0xb248271048c391d0d05,0x90f04028090700405c18,0x2411c0e8622817080481,0x80983b180c059241388,0x610084301e08044100e0,0x7630180b24827104843,0xc07820140483c0c01018,0x8271048431140b840210,0x4054321509038180b24,0x708048190f0402208070,0x2c9209c41208e074311,0x40280906810020340e06,0xd8c86228170804c190f0,0x3b180c059241248c391]
private def g63D8Page67 : Array Nat := #[0x40220806810020263609,0x4138723a1b0804c190f0,0x1208078040581c0c0592,0xc0622817080421e08054,0xc330c05924124823b188,0x40210f04022080780405,0x24823b188c06a29140b8,0x60080e068330c059241,0x4a1c0c86038100b0241e,0x482381d8c86c2917080,0x181a26c30180b248271,0x643617084301c080581c,0x8058120e0080b83310c,0x3b190d8522e10084301c,0x70602c9209c41220e470,0xe0402c0906810020001,0x461c8e86c29170804c19,0x82c000284d0602c92092,0x158b044230c070241405,0x8c31940a848258e07234,0x8c301c09050160b0000,0x56180b848248d0562c11,0x4301e08058120d020040,0x180b248250d8522e1008,0xc100883c0202e0e26e30,0xc6230188b840250c8603,0x344d8602c92092411c0e,0x210c07820110780405c,0x48a391c0ec6230188b84,0x10000b136180b2512412,0x3117080421e080441a0,0xc05d2892092411d8c46]
private def g63D8Page68 : Array Nat := #[0x10a8201e050100a8649b,0x4301a8a0542012860341,0x70040541c8c065211007,0x81708048190d04428090,0x723310482381f0c0622,0xd0442208078180202416,0x62091860341708042180,0x442a0807814040280e46,0xe86035150804a180d0,0x100e0080a039180ca422,0xc0682917080481a08844,0x30200723310482381f0,0x58210c06822160483802,0x3882441c8e07c301b0a4,0xd0100c8b4398d0602c1,0x542c10094301a0885414,0x209a42228e07832180d4,0x9070040603213468311,0x522c1009032180d0442c,0x80b04e20904703e180d8,0x110a8281a0001c0e04c1,0x6035150b040250d06c24,0x68904d20114743e1a0c8,0xf03004050340f468301,0x603610084301a0884410,0x181683a1a0b04e20918,0x221286034110a8201a02,0x904d21114703c190d458,0x700405432170a838168,0x30188b840240d0442208,0x74341609c41208e07c,0xd0682215040340002e2]
private def g63D8Page69 : Array Nat := #[0x4d20114743c190d04425,0x405434180a83816890,0x1b0804c190d044100d02,0x68901d0d058270e47c30,0x8b8421d0885c0a022331,0x34164a448248e07c321a,0x4321d088441e010120ca,0x12482381f0c0622e1009,0x219080441e0100f16a35,0x8d252249186031170804,0x517084301d0885c0a020,0x90b51a0b252241247c3,0x708042180e844220f008,0x8b51a4a449208f860311,0x804a190c840220f00808,0xc6c8d449208f86031170,0x3a1108054160f0280c06,0xc86a2b1709044230c860,0x41c0d0582690c86381e0,0x22100a82c16010000c8b,0xd06435158b044250d874,0x1c0d058259008a3b1f0,0x662a1186420130780c05,0xa0e8682e12096431d0c0,0x11098201e030150d0642,0x904b218f866281708c3a,0x180a868321507034170,0x22118603a100a82c1e05,0xb04d2190478321a8ac58,0x8858120d0200405c1a0,0x46180d8522e10084301a,0x80b090440ec682c12480]
private def g63D8Page70 : Array Nat := #[0x12864301b08840220f00,0x682e12092411c0f8622e,0x840220f0080c0a0400e8,0x1f0c0622e10084301b08,0x7434164a848249147238,0x442208078180202a2d0,0x209107c301b08042180d,0x1a020141703a1a8c04e,0xd454201286034110a82,0x541c8c0622413484401e,0x840240d0442208070040,0x1809c41208e07c30188b,0x21504034000242007435,0x9a3a1e0c840250d0682,0x806810020280e4603112,0x23e180d840260c868220,0x100b0b8480e86a301387,0x128603a100a8281a030,0xa42228e074301a8a8542,0xa8281a030100b8311209,0x1a8a85420128603a100,0x100311209a42228e0743,0xc0682216048340801015,0xa301386036148b840210,0x58120e0080a090440ec6,0xf0c06c2916084301a088,0x402c2d0a84819882441,0xb040250c068221505034,0x819484451c0e86035150,0x2216048380202e130903,0xc06c291608048190c068,0x26120602f10482381f0]
private def g63D8Page71 : Array Nat := #[0x4a180d0442a080680806,0x3484401d0c06a2816088,0x10170e0642a0e0682d1,0x5c201206434110a0241c,0xa0bc41208e07c30188a0,0x8078180202a16090381,0x8c301b08042180d04422,0x17168481d0d05827104,0x221286034110a8201a02,0xd05a26908803a180d458,0x40380202a190b8541c0,0x3e180c45c20120682211,0x5100481d0d05e2090470,0x1206834110a8201a0201,0x42210e07a301a8a05420,0x850120e0080a839180ca,0x180c4502e10098301a08,0x805c2c0e466209187039,0x80481a0d0442a080680,0x2413484421c0f4603515,0x4100e0080a8dc1c8c065,0xf0622e10098301a0884,0x5c320e4612413882461c,0x481a0d0442a08068080,0x90884381e8c06a281508,0xd0100a839180ca4826,0x6a2a10090341a088541,0x1c0d4603290884381e8c,0xc180d044220807004058,0x882461c0e46031170804,0xa06800054380e2683519,0xa2a15080481a0e8402a0]
private def g63D8Page72 : Array Nat := #[0xf0622413480421c0e46,0x80e0442809078180202e,0xc41230e86228170804c1,0x700404832120702c9209,0xa1b0804c180c84022080,0x4050360b248271048c3,0x70804c180c8402809070,0x2c9209c41230e862281,0x603811088201c010160e,0x71048c381d0c45c20130,0x1a020130d8641c0b2482,0xd4502c1106034110a820,0x28150702e908843d180,0x58220c06822150403404,0xa0e05826908843d180d4,0x1a08854100d0100b8b82,0x883a1e8c06a281608830,0x141706c2a0e05826908,0x2c1106034110a8201a02,0xe0682c13484421e8c06a,0xc06420130780c04c2a0,0x702e14c84381d8cc5424,0x84c100f0180a0b842150,0x230ec662817090301d08,0xc060282e0d8541c0b853,0x8a05c240c07422130403,0xb82a0e0682e14c8c3b19,0x848180e844260f0180a0,0x1a0b850259187630198b,0xa110983c0602a2e07334,0x96461d8c0662e120603,0x2014180b8421b0702e14]
private def g63D8Page73 : Array Nat := #[0x220c06822150403c0a0,0x8c065211146035140a84,0xa08854100f028080541c,0x4441e8c06a2a10088301,0x78140402a0e460301348,0x81508044180d0442a080,0x72301809a42228c06a2,0xc06822150403c0a02013,0x329088a301a8a840220,0x44280907818020320d46,0xc0e86228170804c180e0,0x84c240e0592413882461,0x6032100a0241c010150c,0x918703a188a05c20130,0x100d0100b04c164904e2,0xd4502c11090341a08854,0x2a0e05d21108703d180,0x301a08850120e0080b08,0x187039180c4502e10098,0xd0100b858260e05e209,0x6a2c11090341a0885410,0xa0e0582690884381e8c0,0x11088201c010161b8802,0x8c381e0c45c201306034,0x180c84c1c0b24827104,0x221206834110a8201a02,0x9a42210e07a301a8a058,0x6808058401b0a838160,0x3516088481a0d0442a08,0x50703417484421c0f460,0xd044220807004058401,0x461c0e46031170804c18]
private def g63D8Page74 : Array Nat := #[0x4068260e2683417882,0x10098301e08850120d02,0x4824918703b190c4502e,0x80405c662e0c84c240b2,0x10098301908058120e01,0x4e209187039180d8522e,0x54140d0000c04c16490,0x1a8a85c2411090341d08,0x7838168904d201087039,0x442c090681002030220,0x1c0e86c29170804c180e,0xa864260e2682c9209246,0x90341d08054140d0000,0x2413484381c8d4542c11,0x8120d02004050350c05a,0xd8522e1009830190805,0x8020170982c9209c381d,0x840250d0682215040380,0x1949048228e87a301a8a,0x211040380002a2e07230,0x8723c188b840260c8682,0x20170d039184904e2011,0x250d068221504038080,0x4904d1d0f46035140a84,0x4048380002a2e0723019,0x831140b840260c868221,0x170b039184904e230e47,0x50c07420150503808020,0x4d1c0ec6235150a8402,0x40380003027468321489,0x1170804c190d84822110,0x702c9209c40230e4783]
private def g63D8Page75 : Array Nat := #[0x8850120e0000c0bc3414,0xc188a05c201306436120,0xa038164904e20118723,0xe8402a0a070100403216,0x81d8c46a2a160884a180,0x1509c1c0b852241288a3,0xd040280a0403c080301a,0xb1d8c0682816884481b0,0x16864240e0602e10c883,0xd040280a0403c080301d,0x81e0cc68281688446180,0x74341a0c05c2610c863,0x50201e040180c0b43213,0x31a0a052230c06820140,0x104341a0c05c2610c883,0xe048280a07810060302d,0x31c0ec6034140a446180,0xa8c0320e0682c130864,0x186038120a0281e04018,0x2e10c803b180d050291,0x482c0a0780c058601907,0x590c76301a0a052230f0,0x5c44210e86c1c0d0582,0xa446180f0482c0a0780c,0xa1a0d05b218e07634140,0x140f0180b8c044210c83,0xec68281488c301e09058,0x4320e8683416ca6431c0,0x280a0403c0a0201a1807,0xc46428168884a180e040,0x43215448269088a381d8,0x42180e0402c0e00b1687]
private def g63D8Page76 : Array Nat := #[0x781404033886321b0b8,0x221286038100b0301408,0x904d211007631190a05a,0x50201a00018168802a8,0x32140b444250d0702014,0x20a83e948904d228e872,0xe048280a05800058522,0x4b1c0e468281608c4618,0x80005052220cb2815090,0x1608c46180e048280a05,0x48883215074241246828,0x86038100a02018030111,0x3017086431c0ec603111,0xc301c08050100c018088,0x180b04c2190c76301888,0x6180e04028080600c03c,0x18090301708643180c44,0x1888c301c08050100c0,0x90301609843218e0763,0x890321e08058100e008,0x5417882411c0e460321,0x84301e08058100e00808,0x281305e209046032108,0x42240c87820160403802,0x64904e20904703c188c8,0x1c08050140c0180b0481,0x86381d8c068281488c30,0x18090c01b0c0602e10c,0x281488c301c08050140c,0x80a03016ca843218c068,0x14890361a08050100c01,0x5c21910763b180d05428]
private def g63D8Page77 : Array Nat := #[0x8682014040300602e110,0x1d8ec6034150a052240d,0xc05c220e4682c1308644,0xa446180d04028080600,0x2610c86381e0cc682a14,0x100c01809864228d05c,0x91066321488c301a0805,0x803014088391a0b84c21,0x68291186038120a0201,0x32110702e10c86381d8c,0x6180e04828080600c050,0xb04c2190c76301a0a44,0x20a02018030130c8441c,0x643180d0542911860381,0x40300602a19088381708,0xb180d052230c07024140,0xc8441c0b04c2190c703,0x306438100b0201c01013,0x82f1048c391c8c064211,0x7020160403802026160a,0x71048c391e0c842260c8,0x2c0807004050240b2482,0x4703e188c848190e040,0x1011198582a0b24e209,0x62321086038100b0201c,0x700584c1649c41220f8,0xb6218c86c210c0702016,0x8603810090201a020140,0x26908803b188d05a2212,0x2c08070040585a1b448,0x8c06c281508448190f04,0x482c150702f10482381c]
private def g63D8Page78 : Array Nat := #[0x442180f0402c08070040,0x260e05e2090460361508,0x8190f0402c0807004058,0x882411c0f06236150844,0x80580004c240e0592413,0x2341608c46180e048280,0x180b0a4441b0c83a1209,0xc1088c301b08050140c0,0x5c2190c703c180d0502,0x8050140c018090d85a0e,0x4180d0502c1088c301b0,0x50140c0180b82d950864,0x80d0502c1088c301b080,0x8801c0b6542190c703c1,0x6036100a028180301616,0x18e078301a0a05821118,0x1e0301315864980b8432,0xd0502d1088c36100b028,0x282d1106416c863c180,0x5a211186c20160503c06,0xe2602d90c78301a0a0,0x180d858140f0180a0884,0x86381e0c068281688446,0x503c060282d1108016c,0x301a0a05a21118603616,0x80b8b4320b653218e078,0x1088c301b08050100c01,0x482610c86381f0c8682c,0x201803012168441c0b8,0x210d058211186036100a,0x18030160882e1209843,0xd058211186036100a02]
private def g63D8Page79 : Array Nat := #[0x441c0b8482610c863e19,0x36100a0201803014168,0x10c86381d0d058211186,0xc080700405c220b84826,0x7c301b0a848190e0442,0x44150712c1609c41208e,0x1908058100e0080a8b8,0x9c41230c06c28150843,0x80700405c440c2582c94,0xc301b0a842180e0442c0,0x1509838960b04e209047,0x908058100e0080a8b844,0x2411c0f8603615090321,0x780c050440c2582c1388,0xe1b0ac40230e84428080,0x16868320e05c2412c863,0x8c3a110a0201e03015,0x130170904b218f86c2b1,0x201a040080b068321307,0x80d85c211086034110b0,0xd05c24110541c090461,0x8c301b08050140c0180a,0xe1209843210d0502c108,0x2014050300602c330902,0xf86434140b042230c06c,0x30120702e1209843218,0x42180d0442c080681002,0x615070270c06c2817084,0xc0180b0d45c2b120883,0x682c1088c301b0805010,0xd0d0682e10c86381e0c0,0x1b08050100c018090441]
private def g63D8Page80 : Array Nat := #[0xb843220c0682c1088c30,0x8050100c0180a0461a0,0x431e0c0682c1088c301b,0x3006028110743417086,0x1a0b042230c06c201404,0xa0461a0b843218e07830,0x90321c08858100e0080,0x3417882411c0f8603615,0x42016040380202215070,0x9588246180d854210c06,0x8110b0201c010140602c,0x882411f0c06c2a108603,0x8070040482a130703417,0xc301b0a848190c8402c0,0x600c05c180bc41208e07,0x4140a4481a0d840280a0,0x682c13086441c0ec603,0x8050140c0180a8dc5a0e,0x81d8c0682814890341b0,0xc050602b2602e10c883,0x40a44c1a0d8402c0a078,0x88a1a0d05b220e076341,0x6836100b0281e0301616,0x16c88381d8d05029130,0x1e03015110701d0d0693,0xc0682814898341b0b028,0x4441c0682c12c88381d8,0x341d08050140d0000b8b,0x84381c8c8502d11090,0x15110541e0e448269,0x5a22120683a100a0281a,0x415448269087039190a0]
private def g63D8Page81 : Array Nat := #[0x1b08050100c018090883,0xd05c2190876301889030,0x8050100c018090441c8,0x4c21908763018890301b,0x50100c018090451a0b0,0x2610c863018890301b08,0x100c018078441c8d058,0x10c863018890301b0805,0x8110b0201c010140882e,0x49c41208c06421130603,0x80700404832150703416,0x244190844c180c8402c0,0x7004054180bc51241388,0x1190844c180e0442c080,0xa8481c0b24827104883,0xc0642016040380202019,0x301788241180c842260,0x90301d08850100f01809,0x5a0e4682e14c8633100,0x301d08850100f018090c,0xc8d2602e14c863310090,0x1d08850100f018090481,0xe46c2812c86301989030,0x8850100f018090b4240,0x6c2812c863019890301d,0x50100c0180a0c05a0e4,0x1c0ec603414890341b08,0x602811072341708644,0xd052240d06c20140403,0x451a0b04c21910703b18,0x341b08050100c0180a8,0x13086441c0ec60341489]
private def g63D8Page82 : Array Nat := #[0x8080600c04c220e4682c,0xc6034150a4481a0d8402,0xe0080b84417086441c0e,0xc2a10898301c08858100,0xe0682c93882401c8c06,0xb0201c010150c85c2a,0x2401e0d8542113060321,0x80b854980c059241388,0xa10898301c08858100e0,0x592413882401e0c46c2,0xb0201c010120c854240e,0x9180d854211306032100,0x201a000160602f104803,0xc8c85a22120683a10090,0x8881e0e4482690084381,0x683a10090201a0001414,0x413484381c8c85a22120,0x140e0200805052220d22,0xc0682814890361b08050,0x2012128381a0b83b1d8,0x52240d86c20140503808,0x161282e0ec76301a0a0,0x230c06c2014050380802,0xb454258e078331a0a052,0x50380802015128381a0,0x331a0a052230c06c2014,0xb894320d05c258e078,0x1186038130a0281c0401,0xc82d14c703b180d05029,0x38080201a1b0c05a250,0x140b444250c074201405,0x742912094451c0ec6232]
private def g63D8Page83 : Array Nat := #[0x380802013198b44e150,0x1d8c062240d86c201404,0x40261107234160883b,0xc4481b0d84028080701,0x54220e4682c130763b18,0xc301b08050100e020080,0x168a848218e078331888,0x80807010040281107234,0xc703b180c446180e04c2,0x4010098b4321105a2810,0x311186038130a0201c0,0x1616864220b04b1c0ec6,0x11186034100a02c18030,0x843218e078301a0ac582,0xa02c18030141684c180b,0x1a0ac58211186034100,0xc0505a200602e10c883,0x98b442230c0782413078,0x642a0e05b218e078301,0x8c301e0904c1e0301411,0xd94c86381e0c0662d108,0x2c090700405832150702,0xc06c291509032180e040,0xc5a120602f10482381f0,0x42180e0402c090700404,0x40bc41220f86036148a8,0x160483408010000c84c2,0x6036148ac44260c87020,0x6120783016480461c8f8,0x1e08058120d0200404c5,0xe05c1f0c06c291508430,0xb0241a0400809864260]
private def g63D8Page84 : Array Nat := #[0x3e180d8522a108603c10,0x2c18030180c84c16098,0x1a0ac58211186034100a,0x482610c86381f0d06430,0x40280b0600c050240b8,0x230c8682b1608446180d,0x41c010190902e1209843,0x8a84a1c0c86038100b02,0x2c13882411c0f8603614,0x8120e0080b0b4380e060,0xc06c2915084301c0805,0x4c1c0b04e2091072381f,0x20160483408010000e0,0x8f86036148ac44260c87,0x3c1c0c05d2812480461c,0x2c09068100202a2b0e0,0x1186036148a842180f04,0xe010180c84c1c0b04920,0x4562110084301e080441,0x9509049228e4703e180c,0x20d02004040260e8682c,0x6c2915084301e080581,0xe0904c1e030140982f0c,0x6441c0ec603314898341,0x780c054441d0a8381609,0xb180cc52260d07824130,0x110541c0d05825910703,0x8058120d02004000362e,0xe188d8522b11098301c0,0x983c190a24920118703,0xe0402a0a068000645629,0x11a8a85a221307034180]
private def g63D8Page85 : Array Nat := #[0x1103d1a8904d210e0763,0x8058120d020040003229,0xb190d8522e10898301c0,0x168883a4d24824918703,0xc0782016048340801017,0x61c0e46036148a842260,0x10020302508038170a04,0x50844c180f0402c09068,0x1241248c381e8d06c291,0x241a040080a0481c0b85,0xb0a45421130603c100b0,0x202a250c82f0e072301,0x844c180f0402c0906810,0xc92092461c0f06c29150,0x241405838080201a0902,0xc0682b1688446180f050,0x4320e05a2a10086381d8,0x241405838080201a1809,0xc0682b1688446180f050,0x43a190702c13086381d8,0x20140583808020141489,0xe076301a0ac52230c070,0xe0200804c340c05a298,0x682b1488c301c0805016,0x180903016096381d8c0,0x33168844c1a0d840260f,0x80a0882a0b6441c0f060,0x168844c1a0d840260f01,0xa838980b6441c0f06033,0x603a110983c0602a220,0x2a12096461f0cc562012,0xc1e03016198b41d0d05c]
private def g63D8Page86 : Array Nat := #[0xf8662b10090301d0884,0x441d0d2602e150904b23,0x478311a08844190c8168,0xa188d044220c84403066,0x50140d00d1592a104843,0xc601982c11868321c088,0x582012044280a068078c,0x4b05a24928723a188d0,0xc83017058220c870280a,0x8e8682c1205014098300,0x21405024864180b44a1c,0x5024032188723a0c8702,0x43612492421e0c8321c0,0x8838110a02818010151b,0x495082421d0c4642c110,0x280a060078c05a2b1106,0x28d44c20908723a1a090,0x190e044280a050188ac3,0x2861290e47431190a844,0x1d0d02214050240345e2,0x81201c3117c311248439,0x9508242188d044210a02,0x42a0c870140163515888,0x6004038688823c188d05,0x92a10484311a0a852120,0xa8521c08848130682d15,0x1600b1a0bc94474311a0,0x60aa1c8f0522c1108834,0x148b044220c8602c01a3,0x120e0101b0802a0e43c,0xe478311a088441a0805,0x21c048380306c0e86935]
private def g63D8Page87 : Array Nat := #[0x8a1b4349a87834110883,0x838188723c148a8441a0,0x88782915088321808b0a,0x220d05012098200a8381,0x8260561a4d0621c8e464,0x349a0c43a11064301404,0x4723c198080201615074,0x90e844220204a04a2091,0x643a1108916c258e4761,0x90600a0b433096391d8,0x62341608844190d04428,0xa2e0d22a12498421c8f0,0x3c148b044220c8682809,0x241802010198b914872,0x2893084421c8e462190a,0x478291486802c54290d2,0xa8528a842210e]
def g63D8 := limbs80 #[g63D8Page0,g63D8Page1,g63D8Page2,g63D8Page3,g63D8Page4,g63D8Page5,g63D8Page6,g63D8Page7,g63D8Page8,g63D8Page9,g63D8Page10,g63D8Page11,g63D8Page12,g63D8Page13,g63D8Page14,g63D8Page15,g63D8Page16,g63D8Page17,g63D8Page18,g63D8Page19,g63D8Page20,g63D8Page21,g63D8Page22,g63D8Page23,g63D8Page24,g63D8Page25,g63D8Page26,g63D8Page27,g63D8Page28,g63D8Page29,g63D8Page30,g63D8Page31,g63D8Page32,g63D8Page33,g63D8Page34,g63D8Page35,g63D8Page36,g63D8Page37,g63D8Page38,g63D8Page39,g63D8Page40,g63D8Page41,g63D8Page42,g63D8Page43,g63D8Page44,g63D8Page45,g63D8Page46,g63D8Page47,g63D8Page48,g63D8Page49,g63D8Page50,g63D8Page51,g63D8Page52,g63D8Page53,g63D8Page54,g63D8Page55,g63D8Page56,g63D8Page57,g63D8Page58,g63D8Page59,g63D8Page60,g63D8Page61,g63D8Page62,g63D8Page63,g63D8Page64,g63D8Page65,g63D8Page66,g63D8Page67,g63D8Page68,g63D8Page69,g63D8Page70,g63D8Page71,g63D8Page72,g63D8Page73,g63D8Page74,g63D8Page75,g63D8Page76,g63D8Page77,g63D8Page78,g63D8Page79,g63D8Page80,g63D8Page81,g63D8Page82,g63D8Page83,g63D8Page84,g63D8Page85,g63D8Page86,g63D8Page87]
private def g63H8Page0 : Array Nat := #[0x452d1381600000002a00,0x143e00810b6000406c06,0x187c0101000460a25878,0x98640a02280500c07528,0xa8dc0c00000f012071,0x1205516540e800040,0x90101c0709018700,0xf0a2cf1a4a86c612da26,0x16b4c53a14ccfeb1f9f6,0x1ca53b0fa225493e3200,0x620018c326d086168aea,0x530394fe47c3e20f67c5,0x500daf45e697bd4afc5,0x5145afda0006212035c3,0x89837b17cc1e28342b9b,0x74000100af58ce0a5fa3,0x74001479d78000000720,0xe95eb2f8d321055ce4e2,0x1a36da549ac61371f1,0xb3d8de8892916bad6edc,0x67dd390e771af691d7b9,0x13326d41d2a7000039,0x84e5da317bac05ea42bc,0x9fd739c000f4dfd0844c,0xae730eccd113d87ac053,0xd6f29aa08b28fad011c,0xe6c5b53fc45a7af99a92,0xb2abad77c2d8e1aef666,0xebc297b81c19bf1d4f08,0x8c228988a22fca581cef,0xb4a72653c07a4e5ba020,0xbfb0b30dabb75a00749d]
private def g63H8Page1 : Array Nat := #[0x9b6a1d257f54e653c6c,0x985542ab3895bc800000,0x6658ab25896000666001,0x200136c000388419da3f,0x4ac565b74b36000000c4,0x82ca754800011983cf98,0xb960b00e9f977110c8d0,0xb23cc9d31915bd9acb23,0xb50e3c48f9518fcedc4d,0x5a13aabd47ade21e8e9b,0x3067e971777e38093,0x165731e444067239bc80,0xcff0a0b6e60122f44ac,0xfde557de6af48b673e3e,0xef02b393e6230400006b,0xe7f6]
def g63H8 := limbs80 #[g63H8Page0,g63H8Page1]
private def g63D9Page0 : Array Nat := #[0xf195209f99420fc44010,0x19531bd98430bd584309,0x842afd9132af191329f,0xc10bf98810e750c43eb5,0x10bf18910fd8c510bf58,0xbf58e10bf98a10bfd8d,0xbf58f10bf98b10fd4c71,0xfd8d20bf58c20bf98820,0xd8f20bf58f20bf58e20b,0x8a30bf18930bf98830bf,0x840bf98b30bf58e30bf9,0x40bf18940bf58c40bf98,0xbf58e40bf98a40bfd8d,0xbf98850bf58f40bf98b4,0xf58f50bf98b50bf58c50,0xd8121bf58c21bf58021b,0x8e21bf58221bfd8d21bf,0x31bf58f21bf58321bf5,0x31bfd8131bf98831bf58,0x1bf98a31bf58231bf189,0xbf58041bf98b31bf5833,0xfd8141bf58c41bf98841,0x58241bfd8d41bf18941b,0x8341bf58e41bf98a41bf,0x51bf58f41bf98b41bf5,0x51bf58c51bf98851bf58,0x2bf58f51bf98b51bf583,0xbfd8132bf98832bf5803,0xf58042bf58332bf58232,0xd8142bf58c42ef90c42b,0xe42bf58242bfd8d42bf,0xf42bf58342bf58e42ef1]
private def g63D9Page1 : Array Nat := #[0x52bf58c52bf58052bf58,0x3bf58043bf58f52bf583,0xbf18943bfd8143bf9884,0xf58343bf98a43bf58243,0x98853bf58053bf98b43b,0x8354bf98b53bf58353bf,0x810bf58f54bf98b54bf5,0x10ff90810ff10810ff0c,0xff90c10ff10c10ff148,0xffd5010ff15010ff14c1,0xf4c110ffc8110ff48110,0xd0110ff50110ffcc110f,0xc910ff0c910ffd4110ff,0x910ffcc910ff8c910ff4,0x10ff90910ff50910ff10,0xffd4910ff14910ffd09,0xff90d10ff50d10ff10d1,0xfd4d10ff14d10ffd0d10,0xca10ffd5110ff15110f,0xa10ff10a10ff8ca10ff,0xe10ff10e10ff14a10ff9,0x10ffd0e10ff90e10ff50,0xff15210ffd4e10ff14e,0xffc8310ff48310ffd521,0xfd0310ff50310ffcc310,0xccb10ff0cb10ffd4310f,0xb10ff50b10ff10b10ff,0xb10ff14b10ffd0b10ff9,0x10ff90f10ff10f10ffd4,0xffd5310ff15310ff14f,0xff0c420ffc8420ff0842,0xfcc420ff8c420ff4c420]
private def g63D9Page2 : Array Nat := #[0x90420ff50420ff10420f,0x4420ff14420ffd0420ff,0x820ff8c820ff0c820ffd,0x20ff14820ff90820ff10,0xff90c20ff50c20ff10c,0xffd4c20ff14c20ffd0c2,0xf4c120ffd5020ff15020,0xd0120ff50120ffcc120f,0xc520ff0c520ffd4120ff,0x520ffcc520ff8c520ff4,0x20ff90520ff50520ff10,0xffd4520ff14520ffd05,0xff90d20ff50d20ff10d2,0xfd4d20ff14d20ffd0d20,0xc620ffd5120ff15120f,0xc620ff8c620ff4c620ff,0x620ff50620ff10620ffc,0x20ff14620ffd0620ff90,0xff50e20ff10e20ffd46,0xff14e20ffd0e20ff90e2,0xfd5220ff15220ffd4e20,0x50320ffcc320ff4c320f,0x8720ffd4320ffd0320ff,0x720ff0c720ffc8720ff0,0x20ffcc720ff8c720ff4c,0xff90720ff50720ff107,0xffd4720ff14720ffd072,0xf0cb20ffd8720ff18720,0x90b20ff10b20ff8cb20f,0xf20ff10f20ff14b20ff,0xf20ffd0f20ff90f20ff5,0x20ff18f20ffd4f20ff14]
private def g63D9Page3 : Array Nat := #[0xffd5320ff15320ffd8f,0xff19720ffd9320ff1932,0xf10430ffc8430ff08430,0xd0430ff90430ff50430f,0x830ffd4430ff14430ff,0x30ff14830ff90830ff1,0x30ff50130ffd5030ff15,0xff48530ffd4130ffd01,0xffd0530ff50530ffc853,0xf50930ff10930ffd4530,0x14930ffd0930ff90930f,0x8930ff18930ffd4930ff,0x130ffd5130ff15130ffd,0x30ff19530ffd9130ff19,0xffd0630ff50630ffc86,0xff90a30ff10a30ffd463,0xfd5230ff15230ff14a30,0xd4330ffd0330ff50330f,0x8730ff48730ff08730ff,0x730ff10730ffc8730ff8,0x30ffd0730ff90730ff50,0xff10b30ffd4730ff147,0xffd0b30ff90b30ff50b3,0xf15330ffd4b30ff14b30,0xc8440ff08440ffd5330f,0xc440ff4c440ff0c440ff,0x440ff14440ffcc440ff8,0x40ff8c840ff0c840ffd4,0xffd4c40ff14c40ff148,0xff88540ff48540ff0854,0xf4c540ff0c540ffc8540,0xc940ffcc540ff8c540f]
private def g63D9Page4 : Array Nat := #[0xc940ff8c940ff4c940ff,0x640ffc8640ff08640ffc,0x40ff8c640ff4c640ff0c,0xff8ca40ff0ca40ffcc6,0xff48740ff08740ffd434,0xf0c740ffc8740ff88740,0xcc740ff8c740ff4c740f,0xcb40ffd4740ff14740ff,0xb40ff8cb40ff4cb40ff0,0x40ffd4b40ff14b40ffcc,0xff08450ffd4f40ff14f,0xff4c450ff0c450ffc845,0xf10450ffcc450ff8c450,0x8c850ff0c850ffd0450f,0xc50ff10c50ff10850ff,0x750ff48750ff08750ffd,0x50ff0c750ffc8750ff88,0xffcc750ff8c750ff4c7,0xff0cb50ffd0750ff1075,0xfccb50ff8cb50ff4cb50,0x10f50ffd0b50ff10b50f,0x821ff0c821ffd0f50ff,0xc21ff14821ff90821ff1,0x21ff14c21ff90c21ff10,0x1ff10d21ffd5021ff150,0xffd0d21ff90d21ff50d2,0xf15121ffd4d21ff14d21,0x90e21ff10e21ffd5121f,0x5221ff15221ff14e21ff,0xb21ff8cb21ff0cb21ffd,0x21ff14b21ff90b21ff10,0x1ff90f21ff50f21ff10f]
private def g63D9Page5 : Array Nat := #[0xffd4f21ff14f21ffd0f2,0xf10831ffd5321ff15321,0xd0831ff90831ff50831f,0x5031ffd4831ff14831ff,0x931ff10931ffd5031ff1,0x31ffd0931ff90931ff50,0x1ff15131ffd4931ff149,0xff50a31ff10a31ffd513,0xf14a31ffd0a31ff90a31,0xd5231ff15231ffd4a31f,0xb31ff50b31ff10b31ff,0xb31ff14b31ffd0b31ff9,0x41ffd5331ff15331ffd4,0x1ff14841ffcc841ff0c8,0xff0c941ff14c41ffd484,0xfcc941ff8c941ff4c941,0xcb41ffcca41ff0ca41f,0xcb41ff8cb41ff4cb41ff,0xf41ffd4b41ff14b41ffc,0x51ff0c851ffd4f41ff14,0x1ffd0851ff10851ffcc8,0xff4cb51ff0cb51ff10c5,0xf10b51ffccb51ff8cb51,0xd0f51ff10f51ffd0b51f,0x4832ff90832ff10832ff,0x132ffd5032ff15032ff1,0x32ff58232ffd5132ff15,0x2ff90a32ff10a32ff982,0xffd5232ff15232ff14a3,0xf99632ff99232ff59232,0x14842ffd5332ff15332f,0x4f42ffd4c42ff14c42ff]
private def g63D9Page6 : Array Nat := #[0xc52ff10c52ffd4f42ff1,0xffd0f52ff10f52ffd0,0xc00a8003d00150005c00,0x37c019000a50043001a,0xf70068c02e8013d007b0,0x9016700a8c04d8022d00,0x42501f300ebc06d0032,0xae0051d026f0126c08b8,0x1c0d18064d02f9016cc0,0x1edc0f000749038501b,0x48f0230c1118084d0407,0x55050d0278c134809610,0x80b61058d02b5c15300a,0x19680c6d061302f8c173,0x84c1b900d85069f033fc,0x503b9c1d700e85072903,0x81903fac1f500f71079,0x16d089b043dc21601071,0x60126d09130478c23581,0xc2748137d099d04bec25,0x52fc294014590a1104f9,0x70573c2b0815450a810,0x10b8305b0c2d08164d0b,0x18550c0505f4c2f30175,0x370196d0c930638c3148,0x3c35601a590d13067bc3,0x71ac38301bc10db306c,0xf0f076fc3ac81d190e5f,0x10fcd07cdc3db01e810,0x82195109d0832c40d020,0x46e8230d11590893c43f,0x50c49c82485121108f2c]
private def g63D9Page7 : Array Nat := #[0xb09a9c4ca825fd12cd09,0x142509fcc4f482751137,0x9e114c70a4dc51d82895,0x302b39156f0aa3c54782,0xc5a382cb516290afcc57,0xbc3c5d502e5116f10b61,0x790c26c60802fe117b90,0x519370c82c6360314d18,0x344519f70ce1c664832c,0xc7035cd1ab70d42c6960,0xc6f6037511b770da5c6,0xe5ec725038c11c330e0,0xdaf0ec2c75583a411cf1,0x151e5d0f19c78283bc11,0x3e951f1b0f74c7ae83d,0x80d840091fd50fd2c7df,0x91c83c0418520911031c,0xb10f0c86d8430d215310,0x22bf1147c89984471220,0x7212367119cc8c3845c9,0x984879240d11f2c8ee84,0xc947849d524c3124ac91,0x304c97604b51257b12a6,0x151370c9a984cdd26391,0x127e913d9c9df84e9d27,0x518d2897143aca148504,0x7185321295d1496ca3f0,0xdcaa8054d52a2f14feca,0x15bfcad4856452afd156,0xc3d1608caf9057852ba1,0x192ce3165bcb23858d12,0x5b692d8916afcb4d05a]
private def g63D9Page8 : Array Nat := #[0xbaa05ce52e3f1704cb78,0xcfcbdd05e852f15176cc,0xd1839cc0f8600d2fd717,0x31611897cc42061c130a,0x47d320d18f0cc6e86321,0x9065e932c3194ccc9a86,0xccf88676d338b19abccc,0xa67cd28068ed343f1a07,0xb91ac5cd5706a6535031,0x9366d1b21cd8486bcd35,0x6eb5372d1b7fcdb286d3,0xf8701d37e31bdacde10,0x1ce3e07199389b1c37ce,0x1cf0ce6c0730939571c9,0xad31d51ce9c074853a19,0x953b971db1cecd876053,0x79093c5b1e17cf01077,0xf5507a593d051e6ccf2b,0x23cf8587bd53db31ec1c,0x91f85cfb607d513e7b1f,0x3ff91fe2cfe487ed13f3,0x1e540c5204cd01988071,0x70835d418320aad04988,0xd0a2884c142312103d07,0x1b4d0ce8862142e52159,0x6b221dd101087a143a32,0xd4531227ed1340893944,0x8c71460922e5d16508ab,0xcb88dfd46cb234ed19b8,0x2d1fe88f91479323b1d1,0x246bd22c091014853241,0x9a924bcd254092494901]
private def g63D9Page9 : Array Nat := #[0xf94a512513d27e093a14,0x966d4b03256bd2ab094,0x308097e14bc525c9d2da,0x82d3368994d4c792624d,0xf26d8d36189ab94d2d26,0x4e9f2738d39089c254dd,0xf0d4f532792d3bd89d99,0xc8a08d501127f3d3ed89,0xd4508a22150d92852d41,0x90fd47d8a3a151a528bb,0xf52967d4a98a4f5524b2,0x153bb29c4d4d50a64d52,0xa91154672a1dd5048a7d,0x5c0aa7d550f2a70d52e0,0x3d5868abe555c92acdd5,0x2b80d5b40ad3d56752b2,0x7dd2bdad5e18aea95729,0x59587f2c2ad60c0b0115,0xb2b959352c82d6358b1,0x6910b42159e72cddd664,0x9cd6c40b5c15aad2d3bd,0x72df2d6ef8b7215b652d,0x5cd92e53d71f0b88d5c1,0x401c016eb1d74e8ba0d,0x40240102012090040d0c,0x4c01430181007005088,0xc24221a14050060c0605,0xb0080d0c09078602c01,0x702c01434302826180c,0x443428180f0050c0a,0x8070605040342028101c,0x4070000d2f190d0c090]
private def g63D9Page10 : Array Nat := #[0x2c3024201d1814100c0a,0x331549460605840401c0,0x416100d0808070001235,0xcbc6864383024201c1a1,0x685058404030201c0003,0x8070000f33290908074,0xbc643024201c18100d08,0x74604030201c00034d4,0x610100700a35330c0908,0x101c00058d0a52518181,0x90807060584040342028,0xf342f1916110e0d0c0,0x1d181610100c0a040700,0x201c0400044d0a42420,0x150c0b09080706050403,0x4100e0808070000d2219,0x201c0003c3424201d181,0x90d09080746058404030,0x1814100c08070000d362,0x201c0003cd83424201d,0xc090807460584040382,0xd1816100e0807000100d,0x3c886438342c24201,0xc080706050403420201c,0xd08080700014362f190,0x343024201e1818161010,0x420201c00040bc686438,0x190d0c09080786050403,0x814100c0807010000f2f,0x1c0005888343024201c1,0x90807060584040342020,0xf362f291c1a19120e0c0]
private def g63D9Page11 : Array Nat := #[0x1814120c0d0808070000,0x201c00038dc3024201c,0xd0c0908074605048303,0xc1816100d08080700010,0x1c0003c38302824221c1,0x90887074605840403020,0x100d0808070000d0d0a0,0x1c00034302824201814,0xd0c0a09084605040302,0x610120c0d08080700015,0x880684c383024201c181,0x40483030201c0003cdca,0xf290d09080746058,0x28241c1814100d080806,0x4030201800034dcd832,0x6000160d0c8a09074605,0x4201c181610100d08080,0xdcd8a8a490643832282,0x74605840403020180004,0x700010362a0d8a09080,0x24201c1815100e080a04,0x82028101c0003c88342c,0xd291209080746050403,0xc24201c19100c0807000,0x604030201c0003888302,0x103633290c0908074,0x24201c1815100c0a0407,0x28101c0003c8834302c,0x36290c09080746050403,0xa1415100e08080700010,0x1c0004488442c24201c1,0x90807468505040382020]
private def g63D9Page12 : Array Nat := #[0xa04070000e332b29120,0x44882c201c181510100c,0x605040342028101c000,0x700010362f19160e0807,0x4201e1a141510100c080,0x3420201c0004488442c2,0xa190e090807868505040,0x10100c0a0407000112f1,0x48cc88482c24201e1815,0x8605040342028101c000,0xf332f19160e090807,0x1c1a141510100c08070,0x3420201c0004488342c2,0xf190e0d0807068505040,0x120c0c0a040700010362,0x4888342c24201c1815,0x60504830342028101c0,0x70000f37160e0d090807,0x4201d1814120c0c0a040,0x644030201c00030a4482,0x8070000c110b0a09080,0x2c3828242018100d08,0x120a09084604030201c0,0x1815100c0a040700010,0x1c00044cc4c342c28242,0xa0908060504034202810,0xa04070000d33160e0d0,0x40482824211814100c,0x70685054483030201c0,0x808070001122110b0908,0x83824201c1a1414120d0,0x483030201c0003cdc806]
private def g63D9Page13 : Array Nat := #[0xf29120908074685050,0x241c1815100c0a040600,0x42810180004494342e28,0x160e0d8a090706050403,0x4100c0a04060000f3736,0x34d84a2824201d181,0x10b8a090706440302018,0x1c18100d08060000f2b1,0x800034dcd890643a2824,0x2b128a09074604030201,0x510100e0808070001033,0x4488542c24201c181,0x90807060504030201c04,0x807000102f29190d0c0,0x302c24201e181510100c,0x403820201c000488834,0x120d0b09080786060544,0x81510100c08070000f22,0x1c000408854302c201c1,0x90807060544830382020,0x1d180e080b00922150b0,0x3820201c00040cc6428,0x29120d09080746050483,0x4201815100c08070000e,0x30201c0003454302c282,0x110d0c0a09084605040,0x1c1c1815100e08080700,0x8202c01c544c2c282422,0xe080807000100a074603,0x8342824221c1d1814100,0x6054483030201c000404,0xf22150c0b0908070]
private def g63D9Page14 : Array Nat := #[0x24201d1814120c0c0807,0x3820201800048a43430,0x25150b8a090807060544,0x4100e0808060000f342b,0x3c48362824201d181,0xb8a09070605440302018,0x100c08060000d34150c0,0xc0003c343228241d1814,0x8070605440483030201,0xc0d0808070001022150b,0x8d8706838201c1814120,0x786054404030201c0004,0x1133120d0b0a0908870,0x1c1e1814100d08080700,0x1c00038cc3834282422,0x130b0a08060544040302,0x814100d0808070000d15,0x30201c00048703828201,0xb0908078606054404830,0xd0808070001322120d0,0x383424201e181814120c,0x403020180003cdc8068,0x103425150b8a07060544,0x81c1814100d080806000,0x201800044dca470643a2,0xb8a09080786054404030,0xd0808060001234120d0,0x6438362824201e181410,0x544030201800034dc90,0x8060000d3415130b0906,0xd89038241814100d080,0xd0946050403020180003]
private def g63D9Page15 : Array Nat := #[0x80a0407020101536120,0x1d1d181a141610120d0d,0x8101c080405ccc322122,0x86468505840443034202,0x1015338d0d0c88484707,0x610110c0d080a0407020,0x834312a21211e191a141,0x40483434202810140005,0xc4a48088747864685058,0x90a040702010158d0d0,0x1c1d181a141610110c0e,0x8101c080405036322121,0x46068505840443038242,0xa040500014194a884807,0xd181a141610120d0e090,0x101400058cca6312a1d1,0x64685058404430382428,0x12332f8d8c4a0a47078,0x1610110c0e090a040500,0x80405866343632191a14,0x460504834342028101c0,0x3022150d0b8848874786,0x20d0d080a04070201017,0x2e21221d1e191a14141,0x28101c0804060c088543,0x74746068505048343824,0x152d220c0b490988488,0x14120d0e090a04070201,0xb4883221221d1d181a14,0x430382428101c080405c,0xc0b4a88480786460504,0xa040702010182d19150d]
private def g63D9Page16 : Array Nat := #[0xc1e191a1414110c0e090,0x64ccb48854343221211,0x50504834382428101400,0xd0c0b4a4808874786468,0x4070201019302d29150,0x181a141610120d0d080a,0xccb43834302e21221d1d,0x834342028101c0804060,0x9884887474606858404,0x407020101b330d0c0b49,0xd181a1610120d0d080a0,0x43834302d242621221d1,0x2028101c0804058ccb4a,0x74746068505840483434,0x70201019330c0b88488,0x1a141610110c0d080a04,0xb43834302e21211c1e19,0x342028101c0804050cc,0xb4a8848864685840443,0xd080a040702010180d0c,0x1211c1e191a1610110c0,0x804058b43834302d2a2,0x6858404430342028101c,0x9330d0c0b88484707864,0x10120d0d080a04050001,0x302d2920221d1e191a16,0x8101400054d4b4883834,0x47864685840483434202,0x201015350d0c0b4a4887,0x41610110c0e090a04070,0x60c02e21211c1d181a1,0x404430382428101c0804]
private def g63D9Page17 : Array Nat := #[0xb4a49098848474606858,0xa0407020101733190d0,0x1d181a141610110c0e09,0x80405cccc0642d2a2120,0x858404430382428101c0,0xd0b4909884847074606,0x20d0e090a04050001529,0xd28221d1d181a1416101,0x382428101400060cc882,0x80887474606858404834,0x1533220d0b4a49094,0x1a1610110c0e090a0405,0x50ccbc892828211c1e19,0x84044303824281014000,0x353322190d0b07864685,0x20d0d080a04070201013,0x8cc3221221d1d181a101,0x4834342028101c080405,0xc4909884887474606840,0x80a04070201014290d0,0x21211c1e191a10110c0d,0x28101c080404ccc3432,0x88484786468404430342,0xd080a0405000150d0c4a,0x920221d1e191a10120d0,0x101c0804048d4a434312,0x70746068404430382428,0xa040702010158c88484,0x21211d181a10110c0e09,0x1c0804048cc65292426,0x48460684044303824281,0xa0407020101533194a88]
private def g63D9Page18 : Array Nat := #[0x11c1d181a10110c0e090,0x101400050a6312426212,0x74746068404834382428,0x5000163533298c4a088,0x1d181a10120d0e090a04,0x50d4ce3129242520221d,0x84044303824281014000,0x332f298c4a0a47078646,0x110c0e090a040500013,0x8d4cca464363022191a1,0x4834342028101c080405,0xd0d88488747864685050,0x80a0407020101730228,0x221d1e191a1414120d0d,0xc0804058c08a34302e21,0x6850504834382428101,0x172d220c0b8848874746,0x4110c0e090a040702010,0x434312a21201e191a141,0x2428101c0804060b4663,0x84707864685050443038,0x192d228d0d0c0b884,0x1a1414120d0e090a0405,0xa63434312920221d1e19,0x28101c0804068d0c0b4,0x47460685058404834342,0x332d2b0e0d0c0b884887,0x20d0d080a04070201016,0xe21221d1d181a1416101,0x2028101c080406cac302,0x70786468505840443034,0x32d2b0e8d0d0c0b88484]
private def g63D9Page19 : Array Nat := #[0xc0d080a040702010153,0x2d2a2122191a14161011,0x42028101c08040643430,0x48478646850584044303,0x10182d0e8d0d0c0b4a88,0x610110c0d080a0407020,0x4302e21211c1e191a141,0x34202810140006cae343,0x88747864685058404834,0x42b220e8d0d0c0b4a480,0x120d0d080a0405000173,0x2d29221d1e191a141610,0x8101c0804058d2343430,0x46068505840443038242,0x201015300d0b88484707,0x41610110c0e090a04070,0x58c0642d2a2121181a1,0x58404834382428101400,0x32b220b4a87474606850,0xc0e090a040500018343,0x28291c1e191a14161011,0x1400058d0ccbcac8a35,0x46850584044303824281,0x18342b22198d0d0b0886,0x610120d0c09040702010,0x9343621221d1e1919141,0x24101c08040546864483,0x88747864605840483430,0x702010171a19120d884,0x19141610120d0e080904,0x60d0ac543a21221d1d18,0x4834382024101c08040]
private def g63D9Page20 : Array Nat := #[0x9884887474606450584,0x9040702010192e290e49,0xd1819141610120d0e080,0x4b8a45439242621221d1,0x4834382024101c080405,0xe0d88488747460645840,0xe08090407020101a340,0x211c1e1919141610110c,0x4058d064544839343621,0x8404430382024101c080,0x120e0d4a884807864605,0xc0e08090407020101819,0x52a21221919141610110,0x1c080405c64544839343,0x64645840443038202410,0xa3419120e0d884847078,0x10120d0e080904050001,0x352920221d1e19191416,0x140005cd86854483934,0x47864684048343820241,0x3629221a120e0d4a0887,0x120d0c0a05070201015,0x43a21221d1d181a15161,0x343028141c0804060686,0x84887474606854584048,0x2010171a190e4d49098,0x1a151610110c0c0a0507,0xb86864483a21211c1e19,0x44303028141c0804050,0x124a8848078646854584,0x120d0c0a0505000182e,0x92920221d1e191a15161]
private def g63D9Page21 : Array Nat := #[0x1c0804058d0aca464483,0x68545840443038202814,0x1936190e88484707460,0x10110c0e080a05070201,0x242621211c1d181a1516,0x8141c080405064393529,0x46068545840443038202,0x5070201019190e4a8848,0x81a151610110c0e080a0,0x4643935242621211c1d1,0x483438202814140005ca,0xa4808874746068545840,0xa05050001a34221a0e4,0x1d181a151610120d0e08,0x8868393529242520221d,0x43038202814140005cd0,0xa084707864685458404,0xa050500014342922194a,0x2191a151610110c0e080,0x1c0804060d0a46448382,0x60685450483438202814,0x2154d0b4909884887474,0xd0e080a050702010142,0x5621221d1d181a151412,0x382028141c080405088,0x4a884807864685450443,0xe080a05070201014150b,0x1211c1e191a1514110c0,0x38202814140005888562,0x80887478646854504834,0x70201017363029154a4,0x19141610120d0e080904]
private def g63D9Page22 : Array Nat := #[0x5cac54342e21221d1d18,0x4834382024101c08040,0x49098848874746064584,0x8090407020101834150b,0xd1d1819141610120d0e0,0x405cac542d242621221,0x58404834382024101c08,0x50d0b884887474606450,0xe080904070201018341,0x211c1e1919141610110c,0xc0804050ac5534342e21,0x86468404430382024101,0x20101719150d0b4a8848,0x41610110c0e080904070,0x534342d2a21201e19191,0x30382024101c080405c5,0x84847078646450584044,0x904050001834150d0b8,0x1e1919141610120d0e08,0x58d85534342d2920221d,0x84048343820241014000,0x22150d0b4a0887478646,0xe080a05070201016362b,0x11c1d181a151610110c0,0x141c0804060d8c02e212,0x60685458404430382028,0x6194d0b4a49098848474,0x110c0e080a0507020101,0x2d2a21201d181a151610,0x82028141c0804064c064,0x47074606854584044303,0x1736294d0b49098848]
private def g63D9Page23 : Array Nat := #[0x51610120d0e080a05050,0xc882d2920221d1d181a1,0x34382028141400064d0a,0x80887474606854584048,0x1734224d0b4a49094,0x151610110c0e080a0505,0xd0ac892828211c1e191a,0x430382028141400054d8,0x22190b08864685458404,0x8090407020101436342b,0xd1d1819141610120d0e0,0x24101c0804058ae21221,0x74606450584048343820,0x2010162949098848874,0x141610120d0e08090407,0x50a5242621221d1d1819,0x4834382024101c08040,0x340d8848874746064584,0x10c0e080904070201017,0x621211c1e19191416101,0x24101c0804048ac49343,0xa8848864684044303820,0x80904070201014120d4,0x21221919141610110c0e,0x24101c080405448352a,0x47078646458404430382,0x904050001634120d8848,0xe1919141610120d0e080,0x50d849343529221d1,0x60584048343820241014,0x143629120d4a8747864,0x10110c0e080a05070201]
private def g63D9Page24 : Array Nat := #[0x54da21211c1d181a1516,0x4430382028141c08040,0x49098848474606854584,0xc0e080a050702010134a,0xa21201d181a151610110,0x30382028141c080405d2,0x84847074606854584044,0xa050500014294d49098,0x1d181a151610120d0e08,0x814140005cd0ad29221d,0x46068545840483438202,0x16344d4a490948088747,0x610110c0e080a0505000,0xaca528291c1e191a151,0x3038202814140004cd8d,0x42b29128646854584044,0xe080a05070201019363,0x21221d1d181a1514120d,0x80405c885534302d2426,0x854504834382028141c0,0x150c0b09884887474606,0xc0e080a0507020101622,0xa21211c1e191a1514110,0x28141c080405854302d2,0x70786468545044303820,0x50001722150c0b88484,0x191a1514120d0e080a05,0xc0a454302d2920221d1e,0x48343024101c0804060,0xb884887478646450584,0x40702010171a194d0d0c,0xe1919141610120d0c090]
private def g63D9Page25 : Array Nat := #[0x68686434302e21221d1,0x404834382024101c0804,0xc0b88488747460645058,0x7020101b352b150e8c0,0x18191610120d0e080904,0x3a30302d242621221d1d,0x24101c0804074d0b854,0x47460645058404834382,0x150e8c0c0b4909884887,0x80904070201019352e2b,0x21d1d18191610120d0e0,0x70d054383630302e212,0x404430382024101c0804,0xc0b88484707864645058,0x10173519150e4d0d8c0,0x1a10110c0e0809040702,0x54383630302d2a212219,0x382024101c080406864,0x4a884886464505840443,0x101a19150e4d0d8c0c0b,0x610110c0e08090407020,0x630302e21211c1e19191,0x2410140006cd06454383,0x78646450584048343820,0x50e4d0d8c0c0b4a48874,0xe0809040500018361a1,0x302d2a1d1e191a10120d,0xc04044dcd86854383630,0x48474645058443824101,0x90407010101a194d0c0b,0x4302d211d191416110e0,0x343028141c080405c686]
private def g63D9Page26 : Array Nat := #[0x84887474606854584048,0x7020101a1a190c0b098,0x181a151610120d0c0a05,0x3934302d242621221d1d,0x3028141c08040606864,0x48470786468545840443,0x2010172e1a190e0c0b88,0xa151610110c0c0a05070,0x838302d2a21211c1e191,0x4048343028141400064b,0xb4a48088747864685458,0x20101a342e2b190e0c0,0x151610110c0e080a0507,0x3a30302e21211c1d181a,0x28141c080406cd8c064,0x47460685458404430382,0xe4d8c0c0b4a49098848,0xc0e080a0507020101819,0xd2a2121181a151610110,0x1c0804074c0643a30302,0x68545840443038202814,0xc0c0b490988484707460,0x5050001a3729190e4d8,0x181a151610120d0e080a,0x88683a30302d29221d1d,0x4382028141400074d4d0,0x8874746068545840483,0x1a0e4d8c0c0b4a490948,0x916110e0907010103422,0x486454302c25211d181,0x84746064584438241c04,0x1719154d0c0b49094]
private def g63D9Page27 : Array Nat := #[0x151610110c0e080a0505,0xd088663128291c1e191a,0x430382028141400058d4,0xe8c0c0b864685458404,0xc0e09070101035342219,0x854302d211c1d1916110,0x6458443038241c040406,0x10150c0b4a4847074,0x2920211d1916110e0905,0x4101c08040586454302d,0x86064505840483434202,0x20101534330c88488747,0x41610120d0d080904070,0x54cc3221221d1e18191,0x404430382424101c0804,0x48c88484707860645058,0xc0e0909040702010123,0x50652a21221818161011,0x4430382424101c08040,0x33194a88488606450584,0x10c0e090904070201015,0x221211c1e18191416101,0x34382424101400050d23,0xc4a87478606450584048,0xe090904050001336338,0x312a1d1e18181610120d,0x42028141c0804054d8ce,0x47078606854584044303,0xa05070201014330c8848,0xe181a151610110c0d080,0x28141400054312a21211,0x78606854584048343420]
private def g63D9Page28 : Array Nat := #[0x500015340c4a4808874,0x1a151610110c0e090a05,0x50ccbe3128291c1e18,0x45840443038242814140,0x1a363433198c08860685,0x4110c0e090a050702010,0xa242621211c1e181a151,0x1c0804064645634302d2,0x60685450443038242814,0x58d0c0b8909884847078,0xd0e090a05050001a221,0x2520221d1e181a151412,0x4060b4a45634302d2a24,0x8404834342024101c080,0xc0b8909884887478606,0x8090407020101d34330d,0xd1e1819141610120d0d0,0x4543834302e242621221,0x2424101c0804058d0ccb,0x90988488606840443038,0x7020101819150d0b4a8,0x18191610110c0e090904,0xd054342e242621211c1e,0x4834382424101400054,0xd0b4a89098747860684,0xd080a0507020101b3315,0x11c1e181a151610110c0,0xcccb43a34302e2426212,0x4430342028141c080405,0xa8909884886068545840,0xa0507020101b8d0c0b4,0x1e181a151610110c0d08]
private def g63D9Page29 : Array Nat := #[0x3a34302d2a242621211c,0x342028141c0804068b4,0x48470786068545840443,0x1c36338d0c0b890988,0x51610120d0d080a05050,0xd2a242520221d1e181a1,0x1400064d0b4883a34302,0x68545840483434202814,0xd0c0b4a8909488747860,0x110d0809070101334228,0x64342c25211e18191610,0x443420241c0404cb488,0x200d0b09484786064584,0xc0e090a0505000182422,0x4251c1e181a151610110,0x140005cccbc8a35282a2,0x68545840443038242814,0x422198d0b89094808860,0x1610110c0d0907010143,0x8880342c25211c1e1819,0x840443034241c0404ca0,0xd0b4a09484707860645,0x91610110d09050001519,0x40342d282520211e181,0x2024101c0804060d8a09,0x88747860645840483434,0x101534330d0c8909884,0x1a10110c0e0909040702,0x5c64352a242621201e18,0x4430382424101c08040,0x89098848470786064584,0xe0909040500014340d8c]
private def g63D9Page30 : Array Nat := #[0xa24261d1e181a10120d0,0x28141c0804060cc36312,0x78606854584044303420,0x17338d0c89098848470,0x10110c0d080a05070201,0x242621211c1e181a1516,0x4342028141400064312a,0x8874786068545840483,0x1934228d0c4a890948,0x51610110c0e090a05050,0x631282a24251c1e181a1,0x2428141400054ccbc8a3,0x90986068545840443038,0x702010153422198d8c8,0x181a1514110c0e090a05,0x8040586454312a21201e,0x854504430382428141c0,0x22150c0b884847078606,0x4120d0e090a050500017,0x2d2920221d1e181a151,0x24101c080406cb4a4543,0x78606450584048343420,0x32d150e0d0c0b8848874,0xd080904070201014353,0x2e21221d1e181a10120d,0x42024101c080405ccc30,0x87478606450584048343,0x7020101935330c0b8848,0x8191610120d0d0809040,0x4543834302e21221d1e1,0x382424101c080405cccb,0x84707860645058404430]
private def g63D9Page31 : Array Nat := #[0x7020101435150d0b884,0x22181a10110c0e090904,0xc080405c6454342d2a21,0x45058404430382424101,0x3319150d0b4a88488606,0x10c0e090904070201016,0x42e21211c1e181916101,0x382424101400058d0543,0xa8747860645058404834,0x405000153633150d0b4,0x1d1e181a10120d0e0909,0x804060d8cc54342d2822,0x458404430342028141c0,0xe0c0b88484707860685,0xd080a05070201014332d,0xa2122181a151610110c0,0x2028141c080405c302d2,0x84786068545840443034,0x2010162d0e0c0b4a884,0x151610110c0d080a0507,0x68cc302e21211c1e181a,0x84048343420281414000,0xb4a4808874786068545,0x5050001635342d220e0c,0x81a151610120d0d080a0,0x58d4d0302d29221d1e1,0x58404430382428141400,0xf224a0a0847078606854,0xc0e090a050500014332,0xcc88642e181a15161011,0x42024101c0804060d8d4,0x87078646450584048303]
private def g63D9Page32 : Array Nat := #[0x20101633124d0d0c8848,0x91610120c0d080904070,0x4cc48343221221c1e191,0x4830382424101c080405,0xc8848870746064505840,0xe090904070201017348,0x221c1d1819141610120c,0x1c0804060a631242621,0x6450584048303824241,0x33298c49098848870746,0x20c0e090904070201015,0x63221221c1d181916101,0x30382424101400060d03,0x80887078646450584048,0x5000153733124d0d8c4,0x19181610120c0e090904,0x4054dccca44836321c1e,0x8404830342028141c080,0x330c8848870746068545,0x20c0d080a05070201019,0x621221c1d181a1516101,0x141400058a4493431242,0x64685458404830342028,0x153429120c480887078,0x1610120c0e090a050500,0xdccca631221c1d181a15,0x4830382428141400060,0x9480887074606854584,0x407020101b37334d8c49,0x919141610120c0d08090,0x93434302e2a21221c1e1,0x2024101c080405064543]
private def g63D9Page33 : Array Nat := #[0xa8848878646840483034,0x9040702010160d0c0b8,0x1e1919141610120c0d08,0xc080406434302e2a2122,0x45058404830342024101,0xe0d0c0b8a8848878646,0xe0909040702010171915,0x1221d1819141610120c0,0x1c080405c6454342e2a2,0x60645840483038242410,0x919150b8a49098848874,0x120c0e09090407020101,0x2621221c1d1819141610,0x1c080405864542e2924,0x46064584048303824241,0x101919150d0b8a884887,0x610120c0d080a0507020,0x2e2a21221c1d181a151,0x28141c0804064b464383,0x74606854584048303420,0xc190c0b8a49098848870,0x120c0d080a0507020101,0x242621221d181a151610,0x4054b464483934302e29,0x8404830342028141c080,0xc0b8a88488746068545,0x20c0d080904070201015,0x4322a212219191416101,0x342024101c0804050483,0xc8a88488646458404830,0x90904070201013120d0,0x21211819141610120c0e]
private def g63D9Page34 : Array Nat := #[0x82424101c0804058662a,0x48074606450584048303,0x4070201015198a490988,0x819141610120c0e09090,0x80404c6629242621211,0x6458404830382424101c,0x201013190d8a8848460,0x151610120c0d080a0507,0xc080405c322a2121181a,0x85458404830342028141,0x124d0c8a490988484606,0x4120c0e090a050500017,0x4302d20221c1e191a151,0x24101c080406cb4a8a45,0x78646450584048303420,0x9150e4d0d0c0b8848870,0xd080904070201015331,0x2e21221c1e191a10120c,0x24101c0804060cc3430,0x7864645058404830342,0x1019334d0d0c0b884887,0x610120c0d08090407020,0x834302e21221c1e19191,0x24101c0804058cc64543,0x74606450584048303824,0x20101735150b8848870,0x191610120c0e09090407,0xd0542d242621221c1d18,0x830382424101c0804064,0x88488707460645058404,0x702010163533150b4909,0x8191610120c0e0909040]
private def g63D9Page35 : Array Nat := #[0x5cd054342e21221c1d1,0x58404830382424101400,0x54d0d0b4887078646450,0xe090904050001437331,0x342c221c1e191a10120c,0x28141c0804064dccc54,0x7460685458404830342,0x19332d190e0c0b884887,0x120c0d080a050702010,0x42621221c1d181a15161,0x141c080407ccd34302d2,0x60685458404830342028,0xe4d0c0b4909884887074,0x201016332d291c19120,0x151610120c0d080a0507,0x64cc302e21221c1d181a,0x84048303420281414000,0xc0b4808870786468545,0xa050500015353422190e,0xe191a151610120c0d080,0x1400058d4d0302d221c1,0x68545840483038242814,0x93733220b48088707460,0x10120c0e090a05050001,0x242520221c1d181a1516,0x410180005cdccc89342d,0x86464505840483434202,0x1636124d0d0c8a888747,0x610120d0d08090406000,0x84834322a221d1e19191,0x34382424101800054dcd,0x80887474606450584048]
private def g63D9Page36 : Array Nat := #[0x909040600016368c8a8,0x1d1d1819141610120d0e,0x1800056322924262022,0x6450584048343824241,0x148c8a490988874746,0x91610120d0e090904060,0x5cd836322a221d1d181,0x58404430382424101800,0xd0d8c880847078646450,0xe090904060001437124,0x32211c1e19191610110c,0x42028141800050dc4836,0x87474606854584048343,0x80a050600018370c8a88,0xd1d181a151610120d0d0,0x54dc493432292426221,0x58404430342028141800,0x6120c0a8847078646854,0x110c0e090a0506000143,0x302a211c1d181a151610,0x43038242814180005cda,0x88084707460685458404,0x904060001c374d8c4909,0xe1919141610120d0d080,0x4393434302e2a20221d1,0x2024101800058d8a4685,0x80887478646840483434,0x60001936290d0c0b8a8,0x19141610120d0d080904,0x3434302e2a20221d1e19,0x434202410180006cd8a5,0x88088747864645840483]
private def g63D9Page37 : Array Nat := #[0x3736291a150e0d0c0b8a,0x120d0e0909040600017,0xe2a20221d1d181914161,0x2424101800060d8ac542,0x88747460645840483438,0x193629150b8a4909880,0x1610120d0e0909040600,0x29242620221d1d181914,0x424101800058aca4542e,0x87474606458404834382,0x60001936150d0b8a8808,0x9141610110c0e0909040,0x45534342e20211c1e191,0x382424101800058dcaca,0x80847078646458404430,0x5060001a3729150d0b8,0x181a151610120d0d080a,0xa46838302e2a20221d1d,0x434202814180006cdcb4,0x8874746068545840483,0x37294d0c0b8a0a490988,0x120d0d080a05060001e,0x42620221d1d181a15161,0xca47068483934302e292,0x483434202814180005cd,0xa8808874746068545840,0xa05060001a372b0c0b8,0x1e191a151610110c0d08,0xb4a46838302c2a20211c,0x43034202814180005cd8,0x88084707864685458404,0xa050600016362b290c0b]
private def g63D9Page38 : Array Nat := #[0xd181a151610110c0e090,0x64d8c02c2a20211c1,0x54584044303824281418,0xd0b49098808470746068,0xa040702010173736294,0x1d1d181a141611120d0c,0x80406868645438322122,0x850584444303028101c0,0xe8d0d0c884847078646,0xa040702010172d1a1915,0x1e191a141611110c0c0,0x68b4563434312a212,0x68505844483430281014,0xe8d0d0c4a48088747864,0x40702010182d2219150,0x181a141611110c0e080a,0x54d86454383621211c1d,0x44430382028101c08040,0x150e4a88484606850584,0x20d0e080a04050001619,0x4392a1d1d181a1416111,0x2028101400058cc88685,0x70786468505844443038,0x5000173322198d4a0a4,0x1a141611110c0e080a04,0xd4d08864543a34342219,0x430382028101c080404c,0x368c8848470746068444,0x10c0e080a04070201014,0xd29242621211d181a111,0x30382028101c0804044c,0x154a884807460684444]
private def g63D9Page39 : Array Nat := #[0x11110c0e080a04070201,0xda31242621211c1d181a,0x44834382028101400050,0x33228c4a088747460684,0x20d0e080a04050001734,0x9242520221d1d181a111,0x2810140004cd0cc8a312,0xa4707864684444303820,0xa04050001333228c4a0,0x363022191a11110c0e08,0x8101c080405cd8d0cc88,0x46068505844443038202,0x101436150d8c88484707,0x611110c0e080a0407020,0x54552a21201d181a141,0x58444834382028101400,0x322158c4a87474606850,0x110c0e080a0405000173,0x3128291c1e191a141611,0x28101400054d8cc8a36,0x8c864685058444430382,0x70201015363522158d0d,0x81a141611120d0c0a040,0x406468643221221d1d1,0x50584448343028101c08,0xd0c49098848874746068,0xa040702010181a190e0,0x1c1e191a141611110c0c,0x4054ccb4686434322121,0x584444303028101c080,0x2d0e0d0c4a8848078646,0x611120d0c0a040500018]
private def g63D9Page40 : Array Nat := #[0x4312920221d1e191a141,0x101c0804054b4ac88643,0x74606858444430382028,0x20101736190e8848470,0x1a1611110c0e080a0407,0xcc643929242621211d18,0x430382028101c0804050,0xe4a8848460685058444,0xc0e080a0407020101719,0x621211c1d181a1611110,0x28101400058dc6439242,0x74746068584448343820,0x193433221a0e4a088,0x1a1611120d0e080a0405,0x683929242520221d1d18,0x82028101400054d0cc88,0x8470786468584444303,0xa0405000133322194a0a,0x836191a1611110c0e080,0x101c080405cd0cc88643,0x60685058444430342028,0x14362b150e884847078,0x11110c0d080a04070201,0x54552a21201e181a1416,0x44430342028101c08040,0xe4a8848478606850584,0xc0d080a0407020101615,0x1211c1e181a141611110,0x2028101400064ac55322,0x74786068505844483434,0x735342b22150e4a48088,0x11120d0d080a04050001]
private def g63D9Page41 : Array Nat := #[0x312920221d1e181a1416,0x8242810140005cd48855,0x47078606850584444303,0x50001635342f2b224a0a,0xa141611110c0e090a040,0x8d8d4d0ac88645422181,0x4430342028101c080405,0x90988484707860685844,0x80a040702010142e0e8,0x2122181a141611110c0d,0x28101c080405d2a2426,0x47078606858444430342,0x2010162e0e4a89098848,0xa1611110c0d080a04070,0x4d932242621211c1e181,0x44483434202810140006,0xa8909480887478606858,0x40500017342e29220e4,0x1e181a1611120d0d080a,0x60d089312a242520221d,0x84444303824281014000,0x4a0a8909084707860685,0x90a040500014342f2922,0x42422181a1611110c0e0,0x101c0804068d0a488662,0x60685058444430342028,0xe2b150e8909884847078,0xd080a04070201015332,0x262122181a141611110c,0x28101c0804064552a24,0x7860685058444430342,0x192e150e4a8909884847]
private def g63D9Page42 : Array Nat := #[0x1110c0d080a040702010,0x42621211c1e181a14161,0x2810140006cccac55322,0x78606850584448343420,0x922150e4a89094808874,0xd080a040500018352b2,0x221d1e181a141611120d,0x400068d48855312a2425,0x85058444430382428101,0x29224a0a890947078606,0x90a04050001635332f2b,0x426181a141611110c0e0,0x804054d4aca48864562,0x6858444430342028101c,0x12360e0d88484707860,0x11110c0d080a04070201,0x804050352a2122181a16,0x858444430342028101c0,0x10150e0d4a8848478606,0x611110c0d080a0407020,0xcd8353221211c1e181a1,0x44483434202810140005,0xe0d4a480887478606858,0x80a0405000153634220,0x221d1e181a1611120d0d,0x8101400050d088353129,0x7860685844443038242,0x40500012342f224a0a47,0x6181a1611110c0e090a0,0x101c0804060d8d088643,0x60685058444830342028,0x63719150e0d884887074]
private def g63D9Page43 : Array Nat := #[0x120c0d080a0407020101,0x3221221c1d181a141611,0x342028101400068ac55,0x8870786468505844483,0x1835342219150e8d0d48,0x611120c0d080a0405000,0x4353120221c1e191a141,0x2428101400058d488563,0x70746068505844483038,0x2010143735342b22158,0x181a11120c0d080a0407,0x8040506438362a21201d,0x68444830342028101c0,0x10150d8a490988480746,0xa11120c0d080a0407020,0x6438362924262121181,0x4830342028101c080404,0x2010178a88484606844,0x141611120c0d080a0407,0xcc645438362a2121181a,0x830342028101c0804050,0x158a8848460685058444,0xc0d080a0407020101633,0x621221c1d181a1611120,0x28101c080405cdc64383,0x70746068584448303420,0x1018370d4c490988488,0x1611120c0d080a040702,0x3835242621221c1d181a,0x42028101c0804054dc64,0x87074606850584448303,0x80a040500016374c8848]
private def g63D9Page44 : Array Nat := #[0x21c1e191a1611120c0d0,0x1400050d088643835202,0x64685844483034202810,0x1334220d4c4887078,0x1a1611120c0e090a0405,0x400058dcd088221c1d18,0x6858444830382428101,0x37342249094808870746,0x1120d0d080a040600016,0x438362a1d1d181a14161,0x342028101800050cc685,0xa8747460685058444834,0x80a04060001833154c8,0x1c1e191a141611110c0d,0x60cc68543a34342a21,0x5844443034202810180,0x8d0d4c88084707864685,0xe090a040600013363315,0x91c1d181a141611110c0,0x342028101800054d8542,0xd8a08874746068444834,0xa04060001833221a0e0,0x1d1d18181611120d0d08,0x5cccac88353228292426,0x84448343420281018000,0x1a0e0d8a490987474606,0xd080a040600013332922,0x9322a1d1d181a11120d0,0x342028101800054ccac8,0xd0a08470786468444430,0xa04060001333221a0e0,0x311c1e191a11110c0d08]
private def g63D9Page45 : Array Nat := #[0x428101800048ccac8835,0x8470746068444430382,0xe090a04060001436220a,0x924251c1d181a11110c0,0x28141c0804058dcd8a48,0x70786068545844443030,0x2010142d1a0e0c88484,0x1a151611110c0c0a0507,0x40005cb4312a21201e18,0x6854584448343028141,0x2b22190c4a4808874786,0x10c0e080a0505000172d,0x828211c1e181a1516111,0x2814140004cccbc88652,0x78606854584444303820,0xa0505000193322190e0,0x1e181a151611110c0e08,0xccbc8a3631282a24251c,0x44430382028141400054,0x8d8c8909078606854584,0x110e080907010152219,0x838343025211e1819151,0x3820241c04050a470644,0xd0c09484786064544044,0x5070201019291c19130,0x1e181a151611110c0c0a,0xb4683a3432242621211c,0x444303028141c0804064,0x9884847078606854584,0x5050001a2d0e8d0c4a89,0xe181a151611120d0c0a0,0x43a34312a242520221d1]
private def g63D9Page46 : Array Nat := #[0x382028141400064b4886,0x94707860685458444430,0x17332922198d4a0a890,0x1611110c0e080a050500,0x643a3624252022181a15,0x4303820241c04050a488,0xd4a0948470786064544,0xc0e080907010151c130e,0x83425211c1e181915110,0x20241400054a47064483,0xa0948084786064544438,0x500016291c12100e0d4,0x1a151611110c0e080a05,0x4cccac8a3128291c1e18,0x84444303820281414000,0x18332b228c0886068545,0x51611120c0c0a0505000,0xc88302920221c1e191a1,0x202814140005cd8b8b4a,0x70746068545844483038,0x1a33221a0e0a48088,0x151611120c0e080a0505,0x3429242520221c1d181a,0x28141400054cc886839,0x7460685458444830382,0x50500018332b228c4887,0x81a151611120c0e080a0,0xc893631242520221c1d1,0x4430382028141800058c,0xa8808470746068545844,0x80a05060001922190e0,0x1c1d181a151611110c0e]
private def g63D9Page47 : Array Nat := #[0x50a48864393524262021,0x84444303820281418000,0x228c0a88470746068545,0x1110c0e080a050600017,0x42620211c1d181a15161,0x8936312]
def g63D9 := limbs80 #[g63D9Page0,g63D9Page1,g63D9Page2,g63D9Page3,g63D9Page4,g63D9Page5,g63D9Page6,g63D9Page7,g63D9Page8,g63D9Page9,g63D9Page10,g63D9Page11,g63D9Page12,g63D9Page13,g63D9Page14,g63D9Page15,g63D9Page16,g63D9Page17,g63D9Page18,g63D9Page19,g63D9Page20,g63D9Page21,g63D9Page22,g63D9Page23,g63D9Page24,g63D9Page25,g63D9Page26,g63D9Page27,g63D9Page28,g63D9Page29,g63D9Page30,g63D9Page31,g63D9Page32,g63D9Page33,g63D9Page34,g63D9Page35,g63D9Page36,g63D9Page37,g63D9Page38,g63D9Page39,g63D9Page40,g63D9Page41,g63D9Page42,g63D9Page43,g63D9Page44,g63D9Page45,g63D9Page46,g63D9Page47]
private def g63H9Page0 : Array Nat := #[0xb4090c01f0380104034,0x81f0502f0bc0b05015,0x4000000050040804c01,0x40011c250040006412,0x40181402c4200026,0x501d030000041b0440c,0xe80402c000901c00004,0x14150080000c0200c42,0xc4500c2a070010287a,0x3c3b03c261582b0440d,0x50003d0983202851,0x4010180104c0504007,0x2c02018000640012005,0x148001885c1100100c32,0x1b4360c8000840808400,0x809064851482914012,0x148600070058000a004,0x105c0b224210d006,0x7c030c4120003c0b402,0x383a0ec720001400436,0x1852158010002201020,0x19c030b0110680500c01,0x94551941a02c0208000,0x15c2f19c0901c6d00401,0xd40000cc00006f92c18,0x74001101845c2a06815,0x44c00098390485001800,0x758b004600086603016,0xc002201b048f706c48,0x20691b82317c5b,0x13810010601281313451,0xc898b232c68349a350a0]
private def g63H9Page1 : Array Nat := #[0x72a88a3504da0621d945,0x48054d81bce3bc028e10,0x595940e33013e8f67522,0xd8d158b625174260c2ef,0x670a0023b51f56d46960,0x5bff4329d0231aeef006,0x9eef90000f57d4ef4e9a,0x6723ef4c4f6ddbde5df6,0x2c45419e065589f2d,0xd2d83f0ceb38b25128f1,0x78000d5e569300000005,0x482c015f3e642d38db96,0x893484237f187aee1e66,0x6da8c000356245b79fb,0x78b316dd214fb5dd425b,0x22420a78b9fc335a,0x696cac98f7afca6e436c,0xbe0e557bfc16bbd00008,0x4ce4bb6cec537d5b9262,0x1828c082c41036a32e55,0xf10002bdd2b0240ac248,0xaab4143c1c65a212ee,0xca647079be8a1291836,0x61f32d76ec3ec38c25a6,0xf39e3161a1dfb3f4bc93,0x7ea2af7343f3e306c11,0x86bbba79cd3f3304133f,0x86bb2d9e24a59832de4d,0x28593e5e5774c229620e,0xd579f7066af46e9ce5bd,0xa0d13ab5c6c2386f9e8f,0xb79d87c2cb56609316f5]
private def g63H9Page2 : Array Nat := #[0xe9e18cf38ead06372ee9,0x85a181eb5acb79615e58,0x12012af6d271248538ed,0x3c8980800a6106a465b8,0x779f781dde410ee51de3,0x756796309d8b7bf839d1,0x9c252d13eb42b9479e9f,0xd043f7523b8dc416774a,0xe801b6482f84fcaec99,0x12a802d735e12ca61a21,0x8b917c8ca00994d842d2,0xda6bd8aa63c9e8a01034,0x959a9f03b59a4552601c,0xde6a04eea7e7e5325840,0xb9885060000bcfdd,0x568c083b8244d7b58,0xcb88c0fee773d7bde8,0xa84f2df00644b8988600,0x6b688066bf4759a8ab15,0xe72e3f89335c10c99e25,0xd1c38d5b4247f499c0ee,0x6b04f1a2d620ba894f9a,0x90400005132680758135,0xdb8f88c593f3b91be4a1,0xa60a8ab75daf3678ad8d,0x5172fd657669193630ec,0xbb017e4b66aff0184000,0xc373600032aea5c3fc3a,0x31ec1ccf1fadcd09fd26,0xae06d846a8926e3b0000,0x8e425c4310000e750002,0xdc58000e9968e9eba15]
private def g63H9Page3 : Array Nat := #[0x6685dd79942b254a,0xdab19aa236548eb3838a,0x1d2a00005b435a9d574,0x2929809870d867296100,0xd085094203a5ee924000,0x78b8a78f9411e5f693fb,0x71c6b81a4ac8000495c0,0x424250fd2e03d49c790c,0xe60e8a3636e76433a64a,0xdd121bde269b3f1f81bd,0x6682049d43a41599cea1,0x71ca955a3ecb9e602a8b,0xd3628af54f02543b271b,0xa5d8cdf9000190daeb69,0xd6a2fb78e66d1d92d607,0x867b2fa546a8ebf8d1e4,0x2c000bc06baa0001243c,0xd64eb4015eaec767c2ba,0xb542da1c1ff6d35aa,0x529ca8000f9347a4bb54,0x57a34f88a495bb4ce351,0x57fb0a41e31dc7d6d61e,0xdc6eee0001e05e6bf911,0x73c4aae56d7b151d3fc,0x76ebcea0f212f05fc566,0x9de1efbbb2b0bc000fa5,0x72137764b7d7c0002d90,0xc8e560d2596e55911243,0x161400067e0000c452fa,0x47a7a5a5f0db76655c0c,0x6add24d01cfa02af5edb,0x40b3d4b0e7c0decd66e3]
private def g63H9Page4 : Array Nat := #[0x311e2c99014d04228f97,0xfa9d3cfa2cb4b27fc389,0x11be35bad83c45866c96,0x5f6a8e1a337e1d4df529,0xa863224f1ab6848e2385,0xb78d4822c2bce1cbc462,0xf5924c9c6e31832d2d26,0x382c88e60a3a77f24339,0xbfb29d466270314510c2,0xf73b2391a7ec7d17fa52,0x65c92cdb0b4a3a3a268b,0xa4276626633529c56e92,0x2a134194267308c4a407,0x40738f9549565e9220d3,0x7329bf964816a83ebc84,0x80da5fe0b7bb4c762910,0xc08e5c87e45a4ad0c3b3,0xa18d54b54701a,0x260820aeaafecd6ca5,0x23ee4440bfed00ce4c80,0xc7b50000cee8b53abb7b,0xd2eb110933e59ec1fcdc,0x7400017d0b3af6340002,0x565ae390715796c11d5a,0xa7f320e00011200ac250,0xb040c3cd13b4aa6e3496,0x86d1bcc6007546981d0,0xe55300030dfe3df34643,0x8e7f7c00000015b1c05,0xda1f32b87dcd30e52b,0x1e1e4ba181c5376b4d40,0x90f9142e85cda9c1f845]
private def g63H9Page5 : Array Nat := #[0x8500008acd0e3d5e0a53,0xf0000f8731b646f3dd7a,0x476e986c0003c02fd320,0x10a6004143204c74e817,0x365a142e50002e41f2d8,0xe49b20002ad4d2b68856,0xac24c7dd27bcd9cdf301,0xc4f7571a98575bbec000,0x9893984c47459951597d,0xb2c7868b83d47d09899b,0xccb0001753e3fe714153,0x54e8beb18148e168be78,0x3367fc844f855109a90d,0x6f724350003f875131b0,0x3417b19be70421359118,0x280009afb48acc4af5eb,0xb9f3bc930fbe530f2ff,0x7d8fc5ede0fd57e6e327,0x289798000f66ecd30002,0xfd9c000072258c9ed730,0x2ab63bbc4f4b4700015f,0x7c867d14c9df1d181a1a,0x2df9d3800000001,0xf96967080c5c64dad000,0xf490000681cce00003b7,0x533f05f50d18100001,0x2a8e844c231da2a000,0x89ad4c1fda4d12000000,0xfa392ff20426a3d88000,0xa497db9840747382cb0e,0x266359c60c04373b30ee,0xf9aa10000092519aeff0]
private def g63H9Page6 : Array Nat := #[0x86539816e7c7ef9b0003,0xf2efd7deaf2d9dc71edb,0xd674e9c0003666b244e4,0x13a86f1507eb1ce5e8bb,0xf52ba99707b34ef58f4f,0x1e2e7ed91b305fc0002c,0x28c23d9e5f39e8403560,0x9ac98059080806cf147d,0xb87583198dbcd83b02d4,0x4312f3722c45c31ca39e,0x3442f5fe3c3c8abdf15c,0x597839ab134d00014bdb,0xd0be1518976b73195d15,0xfd56e83015a3eee7b1e8,0x6127e6b800015f348dc,0x6326549df0159c50000e,0xb0dcf8e0ee4000b87c48,0xc155371aa7cf3b140658,0xeda04dc6f8a90149ba77,0x76c6e88be99473dec2ac,0x2f0a13462bdb70350772,0x64a72fa640bd80000178,0xbd2f148889a4b23e9e20,0x3e721a52e5934edb5,0x85b7ae0cfd411bb0dc39,0xe4b3edeaf9ca5087b256,0x1faf492517482a163c99,0x503ca970f000000de000,0x48562c2420f348ba43d5,0x7dd05ee9c814]
def g63H9 := limbs80 #[g63H9Page0,g63H9Page1,g63H9Page2,g63H9Page3,g63H9Page4,g63H9Page5,g63H9Page6]
private def g63D10Page0 : Array Nat := #[0xc20ff887f843fa21fc10,0x61fc30ff907f883fa41f,0x3fa81fc40ff987f8c3fa,0xf087fea1fc50ffa07f90,0x98ff0c7fe43fe21fe90f,0x1fea0ff107fe63fe31fe,0xfc32ffa8ff147fe83fe4,0xa85fc42ff997f8cbfa65,0xffea5fc52ffa17f90bf,0xff14ffe87fe43fea1ff1,0x98168003fea9fc54ffa9,0xc9f08a47746445143c82,0x33d1f10a4f58e28ca4b3,0xfdacd9658356e95b946d,0x23562420f5fc5e79d2db,0xc32aca94681671e5d24a,0xf3c3293146ffaeaed7e,0x7cf3b8ba5b8f37c363f5,0x70c14203040600033e0,0x305080c1018000a1a304,0x386080c1018000a101c,0x1c305080c1018000b182,0xe1828406080c00050d10,0xe1828406080c0005080,0x80e1828406080c000508,0x80e1828406080c00058,0x4070c1420304060002c6,0x3860a10182030001830,0x1828406080c00068d122,0x80c1018000a1a304880e,0x80c1018000b101c3050,0x406080c00058c101c305]
private def g63D10Page1 : Array Nat := #[0x304060002c5080e1828,0x1820300014305080c142,0x42030404016203860a10,0x101820200a18284070c1,0x80c1018000b14203860a,0x6080c00050d101c3050,0x406080c00060c101c304,0x820300014346080e1828,0x1820300014203860a101,0x1820300016203860a10,0xc1018000b12203860a1,0x6080c000509101c30508,0x6080c0005880e182840,0x30406000246880e18284,0x8406080c00058a101820,0x20304060002868a10182,0x828406080802c4070c14,0x182030404010345080e1,0xe1828406080c00050a0e,0xe1828406080c0006880,0x5080c1018000c1a30488,0x304060002c689101c30,0x1820300014304070c142,0x1820300016203860a10,0xc1018000b18284060a1,0x6080c00058a101c30508,0x608080286080e182840,0x406080802c5080e18284,0x820300014305080e1828,0x182030001a203860a101,0x60002868a12203860a10,0x6000305080c14203040]
private def g63D10Page2 : Array Nat := #[0x200a1a244070c1420304,0x200c14203860a101820,0x2468a12203860a10182,0x10038a0e18284060808,0x305080c1]
def g63D10 := limbs80 #[g63D10Page0,g63D10Page1,g63D10Page2]
private def g63H10Page0 : Array Nat := #[0x10081200020541600,0x1020280226038041e,0x2c000200800063e08030,0x381662000e40000028,0x80501000020702d0e020,0xa04068641c0a01018000,0x140710a5400190482c2,0x642e0f03406010d01,0x60880006000089a0700,0x2809804020d060040c03,0x9a1a0105802021712522,0xd400011f01c00181a800,0x38583a000d0780013010,0x1134580202009dc02090,0x20805044285c07808000,0xaa17d549b600008000,0x1d852500c000007c0008,0xd5f5700000a68c063f8,0x431d80dd0053c0ce4000,0xc30c000922254282c9,0xd9517cd44475d2f00000,0x32f961c0002499e71e00,0x4a9a65c8e0778e483,0x8d73e64c00061f185d0,0xb0aab1ac000369892757,0x4770278005b32ede513f,0x163a9ec512e1580002,0xcb4de8b6d43a9d400000,0x65f194452ed4ec0003dd,0x380840001d54432b9f9,0xd80000000591c54f4acd,0xf881e26084e083741135]
private def g63H10Page1 : Array Nat := #[0x530061e92085d0000f0d,0xf690117f2ba9bdf499,0xc354000106d20e663c0,0x20e00001448494000000,0x6ea45bc53400015b4000,0x39196000286d00014f8b,0x8000a6f8000d4f413172,0x1a1302881824341aa722,0x1a0002c6080780000001,0xc675742d53219fcd068a,0x54addcc219addda6c102,0x3a4c30000395c634c562,0xe259bc2f5cab7298000e,0x35ad0003c58e09b9c1b5,0x18596554d8e0d8172000,0xa2000150903dd1192557,0x86f10a1e89c1030002c,0xd1348dc000000,0x21990001a0b254246a,0xc8000000289524fc0000,0x400027ea55ae3c798db4,0x9ed0000000d3d943d116,0x62614ed2d0001dbbe429,0x8496c96458d03ce1d14,0xa133a1be29d5f2e2e000,0x544a0c13240001478000,0xc000023cdcd95c00009,0x6e010002df511c7d6706,0x861c52749a94a0000957,0xae533b95b3783d0b40e8,0x71fc00027c092ea0a99,0x143c000000000063e800]
private def g63H10Page2 : Array Nat := #[0x7c696400000000003d33,0x1ce655bb99f00019a8d,0x28f2148e01c55e9daf00,0x219353898a6c09e09,0x4054a58fd0002e11051c,0x7c82a000524f449326ed,0x5e654eb2e6cfb2336c1,0x5dc0000000000c2425b1,0xc800000009a904f00004,0xc5e1000342000039d0a1,0x9599423988c0bad8051e,0x668800076dce025179,0x240d4000000259d63d40,0x4365d1000031e,0x4b87af20a8920000000,0xb344852dc608325ec2f8,0x18dd439eccf372785516,0x43e04138af000000011a,0xa000011f3131691bd1d5,0xec747846784a0d6d09e5,0x4858d5e789058a955997,0x59586e64f8d017433021,0x3c00040a3907d492cd2e,0xf99e1101008e3940d080,0x9817748c56c69d0bcb1c,0xea0002c80207400096fd,0x96312d7f2651dea33e74,0xa3b94a4c76b82924d71e,0xe422687205d9b114000,0x63e1500024b19625dfff,0x308cc10eccc6108dd868,0xdc40003625a2c0000930]
private def g63H10Page3 : Array Nat := #[0x211697c0c0344ca0716a,0xeb10400045af9e81586a,0xc01dddec37813a17dfa1,0xcc1026673d43c6db079,0x5299a406441651c0044e,0x2cfc75ef4a5f84ee2800,0xd2ac36b09c555fced000,0xeee4d80001469cdb274e,0x419dc060001d1cd802d,0xf864000315c9ce047e96,0x448bd88a44af2d7948,0x3d69e874c9142171f6b,0x6a0600009eb044f43400,0x9df000351696d000041a,0xb00009e61141ddb0003,0xcd013115e619d06f1f84,0xe11e1f40002425f5b205,0x717d4c571ae14775a1b2,0x5000072e9051b6e11fb4,0x45aa0e3535e5cfd1,0xcc200014c6c13c478681,0xab0000000d446c13388c,0xdd5065e700005718277d,0x2218000f83fc225484d7,0x529d8b97e0182a2cf07d,0x6214f00011fd0000c239,0x6c652304000817f06c76,0x252cc1028170eb16e,0x39059b9d703a24ffa27c,0xfc1d8000537fdfed21d5,0x37bd4f428240003384e1,0x1518b31fcade225dca]
private def g63H10Page4 : Array Nat := #[0x90c6f46cfd34f70f8ef0,0xc8a8f8835cbc4534bfe7,0x905f2d000060efc2b75b,0x46b64b8f30003d8cc5a0,0x2884103f14b20e200035,0xd28c5b564edd75761392,0xc959000008150234000,0x7]
def g63H10 := limbs80 #[g63H10Page0,g63H10Page1,g63H10Page2,g63H10Page3,g63H10Page4]
def g63D11 (j : Nat) := if j=0 then 0x7f else 0
private def g63H11Page0 : Array Nat := #[0x26c9f888a9014050884f,0x6ba8b7212834cc61a926,0xe8e44340000038e63dd6,0xe6ac20000000000807b0,0x850007ae5ed1c0029c55,0x55df100000e140002400,0x391001e50036000000,0xc67299725238718f0d1d,0x6d0020d000af00162,0x3808b2e402a8c]
def g63H11 := limbs80 #[g63H11Page0]
def g63L : Nat → Packing
  | 5 => (9,6,6,0,0,6,0,g63D5)
  | 6 => (44,5,6,0,0,10,0,g63D6)
  | 7 => (246,4,6,0,0,15,0,g63D7)
  | 8 => (1006,3,6,0,0,18,0,g63D8)
  | 9 => (554,2,6,0,0,17,0,g63D9)
  | 10 => (50,1,6,0,0,12,0,g63D10)
  | 11 => (1,0,6,0,0,0,0,g63D11)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 23 1 8 4 0 g63H6
  | 7 => lookupWord 11 59 4 10 6 0 g63H7
  | 8 => lookupWord 61 269 9 12 8 0 g63H8
  | 9 => lookupWord 251 1087 10 14 10 0 g63H9
  | 10 => lookupWord 138 683 9 14 10 0 g63H10
  | 11 => lookupWord 12 71 5 10 6 0 g63H11
  | _ => fun _ => none
def g63 : Forest := ⟨63,11,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 9=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 44=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 44=true := g63P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 21=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_21 : block g63 7 21 78=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_99 : block g63 7 99 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_195 : block g63 7 195 51=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 246=true := (@block_merge g63 7 0 99 147 (@block_merge g63 7 0 21 78 g63P7_0 g63P7_21) (@block_merge g63 7 99 96 51 g63P7_99 g63P7_195))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_96 : block g63 8 96 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_192 : block g63 8 192 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_288 : block g63 8 288 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_384 : block g63 8 384 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_480 : block g63 8 480 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_576 : block g63 8 576 37=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_613 : block g63 8 613 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_709 : block g63 8 709 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_805 : block g63 8 805 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_901 : block g63 8 901 74=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_975 : block g63 8 975 31=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 1006=true := (@block_merge g63 8 0 576 430 (@block_merge g63 8 0 288 288 (@block_merge g63 8 0 96 192 g63P8_0 (@block_merge g63 8 96 96 96 g63P8_96 g63P8_192)) (@block_merge g63 8 288 96 192 g63P8_288 (@block_merge g63 8 384 96 96 g63P8_384 g63P8_480))) (@block_merge g63 8 576 229 201 (@block_merge g63 8 576 37 192 g63P8_576 (@block_merge g63 8 613 96 96 g63P8_613 g63P8_709)) (@block_merge g63 8 805 96 105 g63P8_805 (@block_merge g63 8 901 74 31 g63P8_901 g63P8_975))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_10 : block g63 9 10 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_106 : block g63 9 106 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_111 : block g63 9 111 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_207 : block g63 9 207 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_303 : block g63 9 303 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_399 : block g63 9 399 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_495 : block g63 9 495 59=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 554=true := (@block_merge g63 9 0 207 347 (@block_merge g63 9 0 106 101 (@block_merge g63 9 0 10 96 g63P9_0 g63P9_10) (@block_merge g63 9 106 5 96 g63P9_106 g63P9_111)) (@block_merge g63 9 207 192 155 (@block_merge g63 9 207 96 96 g63P9_207 g63P9_303) (@block_merge g63 9 399 96 59 g63P9_399 g63P9_495)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 50=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 50=true := g63P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P11_0 : block g63 11 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B11 : block g63 11 0 1=true := g63P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
  · exact g63B10
  · exact g63B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K2110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fullLower : Impossible true graph 11 instanceInputs.toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=11) (i:=0) (before_sound K2110 V2110) g63G g63T (by decide) (by decide +kernel)

theorem sign_partition (gs : List Gate) :
    gs.countP (fun g => !isNot g) + gs.countP isNot = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases hb : isNot g <;> simp [List.countP_cons,hb] <;> omega

theorem remaining_shape (C : Circuit) (fit : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x)
    (short : C.gates.length ≤ 13) (signed : 0 < C.gates.countP isNot) :
    C.gates.length = 13 ∧ C.gates.countP (fun g => !isNot g) = 12 ∧ C.gates.countP isNot = 1 := by
  obtain ⟨k,hk,hl⟩ := physicalSigned C fit correct
  have low : 12 ≤ k := by
    by_contra h
    exact fullLower k (by omega) hl
  have sum := sign_partition C.gates
  omega

end PEqualNP.Outside.L_meta_48372

open PEqualNP.Outside.L_meta_48372 in
theorem PEqualNP.Outside.L_meta_48372 : ∀ s : ℕ, s ≠ 13 → PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677320 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677320 * 2 ^ 32 + 4007714944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro s width13 ⟨⟨gates,o⟩,fit,sz,correct⟩
  have legal : ∀ g ∈ gates, (g.op=PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op=PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op=PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g.inputs.length≤2 := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  by_cases enough : 14 ≤ s
  · exact ⟨smallCircuit,witnessMonotone,show smallCircuit.size ≤ s from (by change 14 ≤ s; exact enough),witnessCorrect⟩
  have bound : gates.length ≤ s := sz
  obtain ⟨gs,out,mono,small,ok⟩ := replaceShort fullLower gates o (by omega) legal correct
  refine ⟨⟨gs,out⟩,?_,small.trans sz,ok⟩
  intro g hg
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using mono g hg
