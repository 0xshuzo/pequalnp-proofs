import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_49179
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
def graph : Sig := (bitLimbs [0xfee8e880,0xeac8e000fee8e880eac8,0xe000fee8e880eac8e000,0xfee8e880eac8e000fee8,0xe880eac8e000fee8e880,0xeac8e000fee8e880eac8,0xe000fee8e880eac8e000])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 2 && x 3) || (x 1 && x 2 && x 3) || (x 0 && x 1 && x 4) || (x 1 && x 2 && x 4) || (x 0 && x 3 && x 4) || (x 0 && x 1 && x 2 && x 5) || (x 0 && x 1 && x 3 && x 5) || (x 0 && x 2 && x 4 && x 5) || (x 1 && x 3 && x 4 && x 5) || (x 2 && x 3 && x 4 && x 5)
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
  if m=4139 then (x 1) ||| (x 0 &&& x 3) ||| (x 0 &&& x 5) ||| (x 3 &&& x 5) else
  if m=4135 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4123 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=2110 then (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) ||| (x 1 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2109 then (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2095 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2063 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) else
  if m=63 then (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 1 &&& x 3 &&& x 5) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=62 then (x 1 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=61 then (x 0 &&& x 2 &&& x 3) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=59 then (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) else
  if m=55 then (x 0 &&& x 1 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) else
  if m=47 then (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 1 &&& x 3 &&& x 5) else
  if m=46 then (x 1 &&& x 2) ||| (x 1 &&& x 3 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=45 then (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3 &&& x 5) else
  if m=41 then (x 0 &&& x 3) ||| (x 0 &&& x 5) ||| (x 3 &&& x 5) else
  if m=39 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 5) else
  if m=38 then (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4)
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
  if m=4139 then (x 1) ||| (x 0 &&& x 3) ||| (x 0 &&& x 5) ||| (x 3 &&& x 5) else
  if m=4135 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4123 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=2110 then (x 2 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) ||| (x 1 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2109 then (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2095 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2063 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) else
  if m=63 then (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 1 &&& x 3 &&& x 5) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=62 then (x 1 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=61 then (x 0 &&& x 2 &&& x 3) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) ||| (x 2 &&& x 3 &&& x 4 &&& x 5) else
  if m=59 then (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5) else
  if m=55 then (x 0 &&& x 1 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) else
  if m=47 then (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 1 &&& x 3 &&& x 5) else
  if m=46 then (x 1 &&& x 2) ||| (x 1 &&& x 3 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=45 then (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3 &&& x 5) else
  if m=41 then (x 0 &&& x 3) ||| (x 0 &&& x 5) ||| (x 3 &&& x 5) else
  if m=39 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 5) else
  if m=38 then (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
set_option maxHeartbeats 0 in
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  by_cases h0 : m=4139
  · simp only [graphGoal,liftGoal,if_pos h0,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h1 : m=4135
  · simp only [graphGoal,liftGoal,if_neg h0,if_pos h1,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h2 : m=4126
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_pos h2,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h3 : m=4125
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_pos h3,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h4 : m=4123
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos h4,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h5 : m=4119
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_pos h5,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h6 : m=4111
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_pos h6,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h7 : m=2110
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_pos h7,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h8 : m=2109
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_pos h8,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h9 : m=2107
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_pos h9,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h10 : m=2103
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_pos h10,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h11 : m=2095
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_pos h11,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h12 : m=2063
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_pos h12,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h13 : m=63
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_pos h13,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h14 : m=62
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_pos h14,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h15 : m=61
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_pos h15,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h16 : m=59
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_pos h16,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h17 : m=55
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_pos h17,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h18 : m=47
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_pos h18,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h19 : m=46
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_pos h19,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h20 : m=45
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_pos h20,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h21 : m=43
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_pos h21,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h22 : m=41
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_pos h22,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h23 : m=39
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_pos h23,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h24 : m=38
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_pos h24,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h25 : m=14
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_pos h25,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h26 : m=13
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_pos h26,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h27 : m=11
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_pos h27,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide)]
  by_cases h28 : m=7
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_pos h28,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide)]
  simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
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



def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276676736 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.or,[1,3]⟩,⟨.and,[6,0]⟩,⟨.and,[1,2]⟩,⟨.or,[8,7]⟩,⟨.and,[2,3]⟩,⟨.or,[4,10]⟩,⟨.and,[11,9]⟩,⟨.or,[4,9]⟩,⟨.or,[0,3]⟩,⟨.and,[14,13]⟩,⟨.and,[1,3]⟩,⟨.or,[2,16]⟩,⟨.and,[17,15]⟩,⟨.and,[5,18]⟩,⟨.or,[19,12]⟩], 20⟩
theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 15 := rfl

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

def lowRow (i : Fin 6) : Row := Fin.ofNat 512 (([12, 12, 9, 5, 3, 7] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (([12, 12, 9, 5, 3, 7] : List Nat).getD i.val 0))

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
    (lower : Impossible true graph 12 instanceInputs.toFinset) (gates : List Gate) (o : Nat) (win : gates.length < 15 → gates.length ≤ 13)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 6 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 6 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 15 ≤ gates.length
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
  have small := win (by omega)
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
def K7 := extendKnown [] 4 [(7,[]),(11,[50]),(13,[33,49]),(14,[16,32,48]),(38,[16,32,80,48,67]),(41,[49,82,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V7 : Known true K7 := extend_ok (m:=7) baseKnown low7 (by decide +kernel)
def g15Y : Array (Bits × Bits) := #[((bitLimbs [0xf8ef9fedfdb7fff1df,0x3fdbfb6fffe3be7fb7f6]),(bitLimbs [0x272b10255c88124e56,0x204ab910249cac409572])),((bitLimbs [0x7fff6f7ff2eebcfffe,0xdeffe5dd79fffdbdffcb]),(bitLimbs [0x81c4284fa0d1070388,0x509f41a20e0710a13e83])),((bitLimbs [0xf79ffb9e6ffdf7ef3f,0xf73cdffbefde7fee79bf]),(bitLimbs [0x8c6583126b02a118cb,0x624d6054231960c49ac])),((bitLimbs [0xbf77fef79f5f6f7eef,0xfdef3ebedefddffbde7d]),(bitLimbs [0x1a824e809761903504,0x9d012ec3206a093a025d])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g15C : List ColumnInfo := [(0,1,14,0,4),(0,2,13,0,4),(0,4,11,0,4),(0,8,7,0,4)]
def g15A : List (List Nat) := [[],[50],[33],[33,49],[49,33],[49],[16],[16,50],[16,32],[16,32,48],[16,48,32],[16,48],[32,16],[32,16,49],[32],[32,48],[32,49],[32,49,16],[48,16,33],[48,16],[48,32],[48],[48,33,16],[48,33]]
private def g15D3Page0 : Array Nat := #[0x23ca621021e02108010,0x8028]
def g15D3 := limbs80 #[g15D3Page0]
private def g15D4Page0 : Array Nat := #[0x2f90810bc42043e08010,0x609085870]
def g15D4 := limbs80 #[g15D4Page0]
def g15H4 (j : Nat) := if j=0 then 0x3a2 else 0
def g15D5 (j : Nat) := if j=0 then 0xd1027c10 else 0
private def g15H5Page0 : Array Nat := #[0x4c10f000060058382588,0x71401e]
def g15H5 := limbs80 #[g15H5Page0]
def g15D6 (j : Nat) := if j=0 then 0x3904f else 0
private def g15H6Page0 : Array Nat := #[0x710000000880280024,0x91]
def g15H6 := limbs80 #[g15H6Page0]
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
def K15 := extendKnown K7 7 [(15,[]),(23,[67]),(27,[50,66]),(29,[33,49,65]),(30,[16,32,48,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V15 : Known true K15 := extend_ok (m:=15) V7 low15 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((bitLimbs [0xae1f3f374ff9bfbf5c,0x3e7e6e9ff37f7eb87cfc]),(bitLimbs [0x282b1c08d042632850,0x563811a084c650a0ac70])),((bitLimbs [0xf7fbc7fdffff6bffef,0xf78ffbfffed7ffdfef1f]),(bitLimbs [0x8110c302090010d102,0x218604120021a204430c])),((bitLimbs [0x5bf5f8dbbbcff7ccb7,0xebf1b7779fef996fd7e3]),(bitLimbs [0x12a928e442a20e0425,0x5251c885441c084aa4a3])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xaad4bd9e4a3ef74355,0xa97b3c947dee86ab52f6]),(bitLimbs [0x1354b5a1a5e8513226,0xa96b434bd0a2644d52d6])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g39C : List ColumnInfo := [(0,32,7,0,4)]
def g39A : List (List Nat) := [[],[32]]
def g39D4 (j : Nat) := if j=0 then 0x1f else 0
def g39L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g39D4)
  | _ => emptyPacking
def g39I (_ _ : Nat) : Option (Nat × Nat) := none
def g39 : Forest := ⟨39,4,fun i => g39Y[i]?.getD (0,0),g39C,g39A,g39L,g39I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P4_0 : block g39 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g39B4 : block g39 4 0 1=true := g39P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39T : checkedTables g39 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g39 0 0 0 = true)
  · exact (rfl : block g39 1 0 0 = true)
  · exact (rfl : block g39 2 0 0 = true)
  · exact (rfl : block g39 3 0 0 = true)
  · exact g39B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39G : graphValid g39 (boundsBefore K15) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 5 := lower_forest (g:=g39) (i:=0) (hints:=175921860968962) (before_sound K15 V15) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K15 5 [(39,[]),(43,[16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V15 low39 (by decide +kernel)
def g45Y : Array (Bits × Bits) := #[((bitLimbs [0xff7b7d9fdfff1ffff7,0xb7d9fdfff1ffff7b7d9f]),(bitLimbs [0x364015162080a62364,0x15162080a6236401516])),(0x0,0x0),((bitLimbs [0xf5d6c3f56fb9f35f5d,0x6c3f56fb9f35f5d6c3f5]),(bitLimbs [0xe80652b590149cce80,0x652b590149cce80652b5])),((bitLimbs [0xbebffe7bbeeffefbeb,0xffe7bbeeffefbebffe7b]),(bitLimbs [0x88b80a49403c01188b,0x80a49403c01188b80a49])),(0x0,0x0),((bitLimbs [0xf1f6abe675b7e5ef1f,0x6abe675b7e5ef1f6abe6]),(bitLimbs [0x131aa9e28849338131,0xaa9e28849338131aa9e2])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g45C : List ColumnInfo := [(0,4,41,0,4)]
def g45A : List (List Nat) := [[],[82],[48],[48,82]]
def g45D4 (j : Nat) := if j=0 then 0x1f else 0
def g45L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g45D4)
  | _ => emptyPacking
def g45I (_ _ : Nat) : Option (Nat × Nat) := none
def g45 : Forest := ⟨45,4,fun i => g45Y[i]?.getD (0,0),g45C,g45A,g45L,g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P4_0 : block g45 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B4 : block g45 4 0 1=true := g45P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact (rfl : block g45 3 0 0 = true)
  · exact g45B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K39) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (graphGoal 45) 5 := lower_forest (g:=g45) (i:=0) (hints:=175922003312648) (before_sound K39 V39) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K39 5 [(45,[]),(46,[16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V39 low45 (by decide +kernel)
def g2063Y : Array (Bits × Bits) := #[((bitLimbs [0xbe66fcef77bdedfdbe,0x66fcef77bdedfdbe66fc]),(bitLimbs [0x12c660108049081112,0xc660108049081112c660])),((bitLimbs [0xdddf0ffbeadfff56dd,0xdf0ffbeadfff56dddf0f]),(bitLimbs [0x81080e071100312481,0x80e071100312481080e])),((bitLimbs [0x51bbc39fabf33e4f51,0xbbc39fabf33e4f51bbc3]),(bitLimbs [0x22d3c160a488cc4a22,0xd3c160a488cc4a22d3c1])),((bitLimbs [0xeb20f7b5bf2d6cbbeb,0x20f7b5bf2d6cbbeb20f7]),(bitLimbs [0x6830974a4382752068,0x30974a43827520683097])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2063C : List ColumnInfo := []
def g2063A : List (List Nat) := [[],[16,50]]
def g2063D3 (j : Nat) := if j=0 then 0xf else 0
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
theorem g2063G : graphValid g2063 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2063 : Lower true (varsX 2063) (graphGoal 2063) 4 := lower_forest (g:=g2063) (i:=0) (hints:=134742530) (before_sound K45 V45) g2063G g2063T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2063 := extendKnown K45 4 [(2063,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2063 : Known true K2063 := extend_ok (m:=2063) V45 low2063 (by decide +kernel)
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
theorem g4111G : graphValid g4111 (boundsBefore K2063) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4111 : Lower true (varsX 4111) (graphGoal 4111) 7 := lower_forest (g:=g4111) (i:=0) (hints:=134480386) (before_sound K2063 V2063) g4111G g4111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4111 := extendKnown K2063 7 [(4111,[]),(4119,[67]),(4123,[50,66]),(4125,[33,49,65]),(4126,[16,32,48,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4111 : Known true K4111 := extend_ok (m:=4111) V2063 low4111 (by decide +kernel)
def g4135Y : Array (Bits × Bits) := #[((bitLimbs [0xc4ffcdee6badc4ffcd,0xee6badc4ffcdee6badc4]),0x0),((bitLimbs [0xb8d5f2e59eb2b8d5f2,0xe59eb2b8d5f2e59eb2b8]),(bitLimbs [0x98240c128a0098240c,0x128a0098240c128a0098])),((bitLimbs [0x13772bb9b6c713772b,0xb9b6c713772bb9b6c713]),(bitLimbs [0x1889020108f018890,0x20108f01889020108f01])),(0x0,0x0),(0x0,0x0),((bitLimbs [0x6bed357dd8546bed35,0x7dd8546bed357dd8546b]),(bitLimbs [0x6213420d0100621342,0xd01006213420d010062])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4135C : List ColumnInfo := [(1,0,38,0,4)]
def g4135A : List (List Nat) := [[],[82],[33],[33,81],[81,33],[81]]
def g4135D4 (j : Nat) := if j=0 then 0x1f else 0
def g4135L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g4135D4)
  | _ => emptyPacking
def g4135I (_ _ : Nat) : Option (Nat × Nat) := none
def g4135 : Forest := ⟨4135,4,fun i => g4135Y[i]?.getD (0,0),g4135C,g4135A,g4135L,g4135I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4135P4_0 : block g4135 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4135B4 : block g4135 4 0 1=true := g4135P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4135T : checkedTables g4135 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4135 0 0 0 = true)
  · exact (rfl : block g4135 1 0 0 = true)
  · exact (rfl : block g4135 2 0 0 = true)
  · exact (rfl : block g4135 3 0 0 = true)
  · exact g4135B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4135G : graphValid g4135 (boundsBefore K4111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4135 : Lower true (varsX 4135) (graphGoal 4135) 5 := lower_forest (g:=g4135) (i:=0) (hints:=70368744704000) (before_sound K4111 V4111) g4135G g4135T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4135 := extendKnown K4111 5 [(4135,[]),(4139,[16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4135 : Known true K4135 := extend_ok (m:=4135) V4111 low4135 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((bitLimbs [0x9b3f3effec7bffabf3,0xb7dcbfa3f7fdf378b5ff]),(bitLimbs [0x645427408e04303d99,0xf6a8bea1c908f070b5d3])),((bitLimbs [0x6ef9f39e1fbffbdfdd,0x7a6ffcfd7edf3db75eeb]),(bitLimbs [0x154287ee8cf9413430,0xa56e203a5f2cb358ea])),((bitLimbs [0xffcffffffbffbe7dfe,0xffff7fffcbf7efffeb77]),(bitLimbs [0x208b1008c64adcd009,0x1dd6609948a5870f2367])),((bitLimbs [0xfdf6fd7dfffffff6bf,0xffbfe7fefdfeffdfff9e]),(bitLimbs [0x9217eb43026028520,0x6a38034e24f271dcde1c])),(0x0,0x0),((bitLimbs [0x823dd7f2a769e5df53,0x7c4cbd9537693fee3cf9]),(bitLimbs [0x2d8129fc5bc3f08343,0xc05cd59c1742cb2e2cb9])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(0,32,15,0,7)]
def g47A : List (List Nat) := [[],[50],[16],[16,50]]
def g47D7 (j : Nat) := if j=0 then 0x3f else 0
def g47L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g47D7)
  | _ => emptyPacking
def g47I (_ _ : Nat) : Option (Nat × Nat) := none
def g47 : Forest := ⟨47,7,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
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
  · exact (rfl : block g47 4 0 0 = true)
  · exact (rfl : block g47 5 0 0 = true)
  · exact (rfl : block g47 6 0 0 = true)
  · exact g47B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K4135) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 8 := lower_forest (g:=g47) (i:=0) (hints:=246291278075916) (before_sound K4135 V4135) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K4135 8 [(47,[]),(55,[33,67]),(59,[16,48,32,66]),(61,[32,65]),(62,[48,65,33,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V4135 low47 (by decide +kernel)
def g2079Y : Array (Bits × Bits) := #[((bitLimbs [0x3dff1fdd73fd7cbfc,0x7fb47f3efcd18ff36a69]),(bitLimbs [0x7821b8031015346564,0x7a10000a34c103f36048])),((bitLimbs [0xf30c1a2efff3b6f7e1,0x7fbfead5876ff6dcc4e7]),(bitLimbs [0x16500215872408dc00,0x1f272a45820424c4c4a3])),((bitLimbs [0xefb0fefffdda8f5e1f,0xf3cff6e2bff72c1bf99e]),(bitLimbs [0x1b1491a8243d3021b,0x4180c2e020310c18389e])),((bitLimbs [0xbd77ffa0ae276df0f3,0xcfd18d7ffbfe71663f57]),(bitLimbs [0x28c401e41842ac00a0,0x80810414c9fa31061b45])),((bitLimbs [0xdeeb6753c0ce7eed7f,0xbc6f53df6abbdbad97b8]),(bitLimbs [0xc40480c84930413851,0x244c51120a02da298730])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2079C : List ColumnInfo := [(0,1,4126,0,7),(0,2,4125,0,7),(0,4,4123,0,7),(0,8,4119,0,7),(0,16,4111,0,7),(1,0,30,0,7),(2,0,29,0,7),(4,0,27,0,7),(8,0,23,0,7)]
def g2079A : List (List Nat) := [[],[67],[50],[50,66],[66,50],[66],[33],[33,67],[33,49],[33,49,65],[33,65,49],[33,65],[49,33],[49,33,66],[49],[49,65],[49,66],[49,66,33],[65,33,50],[65,33],[65,49],[65],[65,50,33],[65,50],[16],[16,67],[16,50],[16,50,66],[16,66,50],[16,66],[16,32],[16,32,67],[16,32,48],[16,32,48,64],[16,32,64,48],[16,32,64],[16,48,32],[16,48,32,66],[16,48],[16,48,64],[16,48,66],[16,48,66,32],[16,64,32,50],[16,64,32],[16,64,48],[16,64],[16,64,50,32],[16,64,50],[32,16],[32,16,67],[32,16,49],[32,16,49,65],[32,16,65,49],[32,16,65],[32],[32,67],[32,48],[32,48,64],[32,64,48],[32,64],[32,49],[32,49,65],[32,49,16],[32,49,16,64],[32,49,64,16],[32,49,64],[32,65,49],[32,65],[32,65,16,48],[32,65,16],[32,65,48],[32,65,48,16],[48,16,33],[48,16,33,66],[48,16],[48,16,65],[48,16,66],[48,16,66,33],[48,32],[48,32,66],[48],[48,64],[48,66],[48,66,32],[48,33,16],[48,33,16,65],[48,33],[48,33,64],[48,33,65],[48,33,65,16],[48,65,32,33],[48,65,32],[48,65,33],[48,65,33,32],[48,65],[48,65,16],[64,16,33,50],[64,16,33],[64,16,49],[64,16],[64,16,50,33],[64,16,50],[64,32,50],[64,32],[64,48],[64],[64,50,32],[64,50],[64,33,16,49],[64,33,16],[64,33,48],[64,33],[64,33,49,16],[64,33,49],[64,49,32],[64,49,32,33],[64,49,33,32],[64,49,33],[64,49,16],[64,49]]
def g2079D9 (j : Nat) := if j=0 then 0x43b2a190813f else 0
def g2079L : Nat → Packing
  | 9 => (1,0,4,0,0,0,0,g2079D9)
  | _ => emptyPacking
def g2079I (_ _ : Nat) : Option (Nat × Nat) := none
def g2079 : Forest := ⟨2079,9,fun i => g2079Y[i]?.getD (0,0),g2079C,g2079A,g2079L,g2079I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P9_0 : block g2079 9 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B9 : block g2079 9 0 1=true := g2079P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079T : checkedTables g2079 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2079 0 0 0 = true)
  · exact (rfl : block g2079 1 0 0 = true)
  · exact (rfl : block g2079 2 0 0 = true)
  · exact (rfl : block g2079 3 0 0 = true)
  · exact (rfl : block g2079 4 0 0 = true)
  · exact (rfl : block g2079 5 0 0 = true)
  · exact (rfl : block g2079 6 0 0 = true)
  · exact (rfl : block g2079 7 0 0 = true)
  · exact (rfl : block g2079 8 0 0 = true)
  · exact g2079B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079G : graphValid g2079 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2079 : Lower true (varsX 2079) (graphGoal 2079) 10 := lower_forest (g:=g2079) (i:=0) (hints:=206561872390) (before_sound K47 V47) g2079G g2079T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2079 := extendKnown K47 10 [(2079,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2079 : Known true K2079 := extend_ok (m:=2079) V47 low2079 (by decide +kernel)
def g2095Y : Array (Bits × Bits) := #[((bitLimbs [0xfa7ab5fb753972f3dd,0xb3e8bbcf7da4bb43cea7]),(bitLimbs [0x80d2004810c021089,0x8050090e10841b400ca2])),((bitLimbs [0xffb7a5effaeeb3df7,0xcc37c873f773bcb6752e]),(bitLimbs [0x8020006000f0440754,0x7c0200502a4a25104])),((bitLimbs [0xf5a7f96e5be65dccd3,0xf717277ca6fb52fc9c59]),(bitLimbs [0x1c0814131105b8180b,0x52102244aa3052548459])),((bitLimbs [0x4e04dee9ebd9d6ab3b,0x3fcefded980d65c923dd]),(bitLimbs [0x70d0446872100da316,0x6f0b04c108010489221d])),(0x0,0x0),((bitLimbs [0xf54f3740cbfdbd4122,0xbac6c69df59b5f2fa952]),(bitLimbs [0xa0675082ec43a3c420,0xb08c801bf60d812fa942])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2095C : List ColumnInfo := [(0,32,4111,0,7),(0,4,4139,0,5),(0,8,4135,0,5),(1,0,46,0,5),(2,0,45,0,5),(4,0,43,0,5),(8,0,39,0,5),(1,8,38,0,4),(1,32,14,0,4),(2,4,41,0,4),(32,0,2063,0,4)]
def g2095A : List (List Nat) := [[],[16,50]]
private def g2095D4Page0 : Array Nat := #[0x2c0108619c5456008430,0x21867151d81210c31d2a,0xf5d46448430c68c8a8a4,0x89510c29b3a0c4a88610,0x3087cec2a24298534745,0xb92c22a2614b1c961151,0x36c2a91e6123060297]
def g2095D4 := limbs80 #[g2095D4Page0]
private def g2095D5Page0 : Array Nat := #[0xbd58720442ac6448720,0x109f59432442f9600c91,0x4309f59731c827e650c9,0x8430cf950210c2f96008,0x48430bed81210c27d650,0x448430cf951210c37551,0x51884309fd95210c2bc6,0xd6588430cf952210c375,0x3e54c8430dd547210c27,0x3756254430dd189510c3,0xc3776254430dd989510c,0x4c27c6548530cf151214,0x14c27e6588530cf15221,0x544c33c54c8530ddd472,0x8544c33e6115130cf584,0x96218c33e6215130cf58,0xa0140027f61540329f5,0x3c8e52d48c1a8641783c,0x62d7e5c56b5954a4a114,0x83dfb79dda751ce6cd91,0x96e5593e428ba2888a15,0x20040c1020a00288042,0x70850a120e010000502,0x8228203040400c28406,0x588044142020c0e15010,0x104182000281800c54,0x4000322601860689808,0x80000820460410a0010a,0xa041100]
def g2095D5 := limbs80 #[g2095D5Page0]
private def g2095H5Page0 : Array Nat := #[0x35920cc02640001d586,0x1c,0x2900283c8000000]
def g2095H5 := limbs80 #[g2095H5Page0]
private def g2095D6Page0 : Array Nat := #[0x3e54042dca4085b54810,0xeca2185d544309f2a441,0xf95030b7290616d520c2,0xea8c213c544ca78a8984,0xd51c83da43905f54420b,0xaa3185fd4530bea88617,0xc8110bea8c657d500caf,0x29221fc52443f864887f,0x210c3f842187fcc720ff,0x42987fc8430ff10861fd,0x8630ff90a61fe214c3fa,0xe001ff21cc3fe43187f8,0x1c3a8630a21081801e01,0x9a917204390600ae1322,0x9dd3906e4cf1802d6540,0x94d495521a2841a7ecf7,0x10307012b554ca7545a7,0x501481c40d0145103c04,0x40e2c051838b01081c30,0x1850e2c05183881c0518,0x4a1e68c24062060e2405,0x40c20704002c91c20501,0x1850c2841c002491c614,0xa10700091440d2070187,0x61438820700082461430,0x700061c6143081c0020,0x7185122081c002450c2,0x51110441c50c2841c002,0x24511104518510308118,0x604081c6142045245043,0x51030818102061440c20,0x1440c18061440c180518]
private def g2095D6Page1 : Array Nat := #[0x5185081805081810109,0x32450811020422451028,0x1c614]
def g2095D6 := limbs80 #[g2095D6Page0,g2095D6Page1]
private def g2095H6Page0 : Array Nat := #[0x7421e7c110e05a11000,0x12200000000e8c000007,0x62b4d49ea3020a4abc0,0x5e84b0f0018178e00030,0xdd9600000189b8351c0,0x112a9900400506001275,0xce4282fc400068fd5d8a,0x234007200440002488,0x104132001210000]
def g2095H6 := limbs80 #[g2095H6Page0]
private def g2095D7Page0 : Array Nat := #[0xfd20fc20fe10fd10fc10,0xfe30fd30fc30ff20fe20,0xcc00fe32fd32fc32ff30,0x69a75e541438d628c6b0,0x20c418009a726e8da037,0x524e6290620c0051cc5,0x620c004a4e6290620c0,0x2527314831060028e629,0x41883001493988310600,0x498a4188300109398a,0x9483106001ce6290620c,0x31060028e6290620c004,0x849c831060021273148,0xe520c4180]
def g2095D7 := limbs80 #[g2095D7Page0]
private def g2095H7Page0 : Array Nat := #[0x4122910068a2480c1045,0x940220000001062,0x117cc280a526000002da,0x370c0fd43422a6b0de2,0x707f1dc75a95038240,0x964405000298aae500,0x5b60028271143546c00,0x33a5800000c3e6780a80,0xf500000000195800000b,0x8003179168040019ceb9,0x3af00000181]
def g2095H7 := limbs80 #[g2095H7Page0]
def g2095D8 (j : Nat) := if j=0 then 0x3f else 0
private def g2095H8Page0 : Array Nat := #[0x2998c4dccfa2943e54,0x3a27648010437a900110,0x60dcd61895a05787,0x6800009500002ac00000,0x4ac00006]
def g2095H8 := limbs80 #[g2095H8Page0]
def g2095L : Nat → Packing
  | 4 => (10,4,4,0,0,6,0,g2095D4)
  | 5 => (35,3,4,0,0,10,0,g2095D5)
  | 6 => (35,2,4,0,0,11,0,g2095D6)
  | 7 => (14,1,4,0,0,10,0,g2095D7)
  | 8 => (1,0,4,0,0,0,0,g2095D8)
  | _ => emptyPacking
def g2095I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 29 1 8 4 0 g2095H5
  | 6 => lookupWord 10 59 5 11 6 1 g2095H6
  | 7 => lookupWord 12 71 6 11 6 1 g2095H7
  | 8 => lookupWord 6 37 3 9 4 1 g2095H8
  | _ => fun _ => none
def g2095 : Forest := ⟨2095,8,fun i => g2095Y[i]?.getD (0,0),g2095C,g2095A,g2095L,g2095I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P4_0 : block g2095 4 0 10=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B4 : block g2095 4 0 10=true := g2095P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P5_0 : block g2095 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P5_1 : block g2095 5 1 34=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B5 : block g2095 5 0 35=true := (@block_merge g2095 5 0 1 34 g2095P5_0 g2095P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P6_0 : block g2095 6 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P6_11 : block g2095 6 11 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P6_20 : block g2095 6 20 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B6 : block g2095 6 0 35=true := (@block_merge g2095 6 0 11 24 g2095P6_0 (@block_merge g2095 6 11 9 15 g2095P6_11 g2095P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P7_0 : block g2095 7 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B7 : block g2095 7 0 14=true := g2095P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095P8_0 : block g2095 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2095B8 : block g2095 8 0 1=true := g2095P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095T : checkedTables g2095 8 := by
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
  · exact g2095B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2095G : graphValid g2095 (boundsBefore K2079) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2095 : Lower true (varsX 2095) (graphGoal 2095) 9 := lower_forest (g:=g2095) (i:=0) (hints:=175921995186690) (before_sound K2079 V2079) g2095G g2095T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2095 := extendKnown K2079 9 [(2095,[]),(2103,[33,67]),(2107,[16,48,32,66]),(2109,[32,65]),(2110,[48,65,33,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2095 : Known true K2095 := extend_ok (m:=2095) V2079 low2095 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((bitLimbs [0xff75d1fe76ebd3b55e,0xcecb3eb6771a18fe6f7e]),(bitLimbs [0x4b19c10a62a88aa15c,0x4fc106b2311a189c4776])),((bitLimbs [0xa9fabe15bd11db6fef,0xb57df5e7417dffa1b7e9]),(bitLimbs [0x40eab21c9021894dc8,0x950855c6417d62a1a3a8])),((bitLimbs [0xea8f86f7c3bc7ceafb,0xbbf49558aeff9d9fd8ab]),(bitLimbs [0xea0f054503547862d3,0x38b1851886959d1ad82b])),((bitLimbs [0xd6d76b88dff6bf9cf9,0x7f5adb0b9baee26f7db7]),(bitLimbs [0x84a44a88cd70b49e29,0x214a18039aaac2673d85])),((bitLimbs [0x1d697dffe8dff77f96,0xd4affafdfcd1775ab3d4]),(bitLimbs [0x16610fb021ca570e06,0x8005fa6dec40755a30d0])),((bitLimbs [0xa193bc67fc9ee53d48,0xfed44fffbd806eb58c0b]),(bitLimbs [0xa5147067de9641f005,0xd6540bfd3d802ea58c0b])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(0,32,2079,0,10),(0,1,2110,0,9),(0,2,2109,0,9),(0,4,2107,0,9),(0,8,2103,0,9),(0,16,2095,0,9),(1,0,62,0,8),(2,0,61,0,8),(4,0,59,0,8),(8,0,55,0,8),(16,0,47,0,8),(0,33,4126,0,7),(0,34,4125,0,7),(0,36,4123,0,7),(0,40,4119,0,7),(0,48,4111,0,7),(1,32,30,0,7),(2,32,29,0,7),(4,32,27,0,7),(8,32,23,0,7),(16,32,15,0,7)]
def g63A : List (List Nat) := [[],[33,67],[16,50],[16,48,32,66],[32,16,65,49],[32,65],[48,66],[48,65,33,32],[64,33,49,16],[64,49]]
private def g63D4Page0 : Array Nat := #[0x42b4ea0976103244010,0x440102c8a7651860c910,0x4c910042b3ea09760c42,0x98d424401029da4e1a64,0x25d8398910040a768f86,0x28d9620b7644010acfa8,0x690a465882dd910041a3,0x41a2289962137644010,0x4401068ca365b82dd910,0xdd910041a429196e0b76,0x13884d212c688a265b84,0x60c8c3034c0b243490b2,0xbbb948e315ee4f9662dc,0x79747cb91e5b9f2da38c,0x142030404005e5daf2e0,0xb14244070c]
def g63D4 := limbs80 #[g63D4Page0]
private def g63D5Page0 : Array Nat := #[0xc8106509461c650c810,0x211760c8106509461875,0x65094215760c81061192,0xc81065094e1e650c810,0x61e760c810e5294e1e65,0x64c9361c651081025194,0x1081064c932157610810,0xe1e651081064c93e1e65,0x24d9361e7610810e4e93,0x148106509461a7314810,0x61a721501064c9361a74,0x2a586150324401064c93,0x44010291962143244010,0x59032440106919621432,0x2568459032440102a095,0x44010ea0976103244010,0x61832440102918661032,0x68894618324401065094,0x44010a88946183244010,0x990324401029d9461832,0x66186990324401061984,0x4401029d989903244010,0xa1032440106a69899032,0x69198a183244010ea776,0x4401026094dd83244010,0x214424401026294dd832,0x68d96214424401028d96,0x44010ea09760c4244010,0x618424401028d8660c42,0x6a69898c424401064c93,0x440102a4871513244010,0x2153244010ea77621132]
private def g63D5Page1 : Array Nat := #[0xe9376215324401029376,0x440106509421d3244010,0x59132440102959421d32,0x2a48599132440102a485,0x440106a4879913244010,0x99132440106938699132,0x29098dd93244010a9386,0x44010e9098dd93244010,0xdd9324401069298dd932,0xa9794dd9324401069b94,0x4401065094e193244010,0xe19324401025d94e1932,0xa9694e19324401025e94,0x44010e5294e193244010,0x14d4244010a9794e1932,0x2a48714d424401028c87,0x440106a48714d4244010,0x21d424401064c9321d42,0xe999321d424401029593,0x4401028c879894244010,0x989424401068c8798942,0x68f8698d4244010a9293,0x44010a8f8698d4244010,0xdd94244010a9093dd942,0xe8c98dd9424401028c98,0x4401028993dd94244010,0xdd9424401068e98dd942,0x64c93e19424401069b93,0x4401025d93e194244010,0xe19424401025e93e1942,0x6509461a3244010e4e93,0x44010e529461a3244010]
private def g63D5Page2 : Array Nat := #[0x61a424401029564a0a32,0xe4e9361a424401064c93,0x4401069893dda4244010,0x60e6244010ea09760e62,0x25d8460e624401025184,0x4401028d8460e6244010,0x60e624401029d8460e62,0xea0976126244010a8e84,0x44010a5184a0e6244010,0x60a6444010ea09760a64,0x2898360a644401025d83,0x44010a8a8360a6444010,0x61b424401064c9361b42,0x6588320b7644010e4e93,0x4401028d9620b7644010,0x20b76440102919620b76,0x6919620b764401068d96,0x44010a8d9620b7644010,0x20b7644010a919620b76,0xa978420b764401065a83,0x44010289962137644010,0x21376440106899621376,0x28d96e0b7644010a8996,0x4401029196e0b7644010,0xe0b764401069196e0b76,0xa9196e0b7644010a8d96,0x44010a9784e0b7644010,0xe13764401028996e1376,0x2a295e137644010a8996,0x4c81065094a1c654c810,0xe10754c81025794a1c65,0x65094e18754c810a9386]
private def g63D5Page3 : Array Nat := #[0x4c810a93961d5644c810,0x21e654c8106509421e65,0xea584213764c810e5294,0x4c810e1292a13764c810,0xa13764c81065784a1376,0x65094a17764c810a5784,0x50810a5594a17764c810,0x21e655081064c93a1c65,0x64c93a17765081064c93,0x8c8106509461c658c810,0x211768c8106119221176,0x65094215768c81061293,0x8c81065094e1e658c810,0x61c6590810e5294e1e65,0x64c93215769081064c93,0xd081064c93e1e6590810,0x21576d081064c9361c65,0x64c93e1e65d081064c93,0xd48106509461a73d4810,0x61a72d501064c9361a74,0x6509461c650843064c93,0x8430655842117608430,0x2117608430a558421176,0x611902117608430ea584,0x8430611922117608430,0x215760843064d9221176,0xa5594215760843065094,0x843065094e1e6508430,0x61e7608430e5294e1e65,0x6509461a721443025194,0x148306509461a7114830,0xa1c65484306449161a74]
private def g63D5Page4 : Array Nat := #[0xa9386e10754843065094,0x4843065094e187548430,0xa1376484306509421e65,0xe1292a137648430e1291,0x4843065784a137648430,0xa177648430a5784a1376,0x6509461c658843065094,0x88430611912117688430,0x21576884306129221176,0x65094e1e658843065094,0x98830255846066298430,0x61c65c8430214915d171,0x6119221176c843065094,0xc84306129121176c8430,0xe1e65c84306509421576,0x6509461a72d443065094,0xd48306509461a71d4830,0x9d8540c9106449161a74,0x65094e1c650c91066094,0xc91065094a18750c910,0x212760c910295849d270,0xa9285612760c91029584,0x1491065094a16760c910,0xa1a741491065094a1a73,0x64c93a1a721511064c93,0x4c9106509421c654c910,0x610764c9106509421875,0x65094a14764c910a9285,0x50910660931d85350910,0x20c765091064c9321c65,0xa8e8560c765091060e91,0x8c91064c93a147650910]
private def g63D5Page5 : Array Nat := #[0xa1a728c91065094e1c65,0x65094a16768c91025194,0x9091064c93e1c6590910,0xa16769091024d93a1a72,0x64c93e1c65d091064c93,0xd09106518320e76d0910,0x20e76d0910a518320e76,0xa8e8560e76d0910ea583,0xd491064c93a1676d0910,0xa1a74d491065094a1a73,0x64c93a1a72d511064c93,0x1493065094a1a7214530,0xa1a741493065094a1a71,0xa4a91210654853064491,0x485306509421c6548530,0x21c6548530a809421c65,0x215842107648530a8894,0x48530e15842107648530,0xa107648530a928561076,0xa5784a10764853065784,0x48530e1784a107648530,0xa14764853065094a1476,0x65094e1c658853069295,0x8853025194a1a7188530,0xe1c65c853065094a1676,0xa928561276c853065094,0xd453065094a1676c8530,0xa1a71d493065094a1a72,0x64491a1a74d493065094,0xca1065094618750ca10,0xe11760ca106509421576,0x65094e1e650ca10a9085]
private def g63D5Page6 : Array Nat := #[0x14a106509461a7314a10,0x61a7214e1064c9361a74,0x6489261a7414e1065094,0x1521064c9361a7215210,0xe18754ca106489261a73,0x6509421e654ca1065094,0x4ca10a9285613764ca10,0x215768ca1065094a1776,0x65094e1e658ca1065094,0x90a102519461a728ca10,0x20d7690a10660935d853,0xa558320d7690a1065583,0x90a10ea58320d7690a10,0x2157690a1064c9321576,0x64c93e1e6590a10a5593,0x98210e4e93e1e6590a10,0x61e329821025194e1d32,0x24d9361e429821025194,0xcca1024d9361f4298210,0xe1e65cca106509421576,0x64c9321576d0a1065094,0xd0e1064c93e1e65d0a10,0xe0976d0e106489221576,0x64892e1e65d0e10a8885,0xd4a106509461a73d4a10,0x61a72d4e1064c9361a74,0x6489261a74d4e1065094,0xd521064c9361a72d5210,0x61a72146306489261a73,0x6489261a741463065094,0x14a306509461a7114a30,0x61a71152306449161a74]
private def g63D5Page7 : Array Nat := #[0x6449161a721523064892,0x88630650942157688630,0xe1e658863065094e1e65,0x2519461e2198230e5294,0xc86302519461f2198230,0xe1e65c86306509421576,0x261925d852d063065094,0xd0630ea58220976d0630,0xa0976d06306489221576,0xa5782a0976d063065782,0xd0630a8885e0976d0630,0xe1e65d063064892e1e65,0x6509461a72d4630a5592,0xd4a306489261a74d4630,0x61a74d4a306509461a71,0x6489261a71d523064491,0x6f02f6449161a72d5230,0x87c3d21d907c81ec0ee0,0x559274936486e42f20f8,0xa15d09e83b41ba0bd03e,0x28e946ca2e50f285d42d,0x4a9654729694aca4e51e,0xe2c6962cb0e5856a9953,0x1bc0be03ecd1658b2a58,0x1d30d985cc1e609f03b8,0x934c96647321d89cc3c6,0x68d3459a1cd0d684f271,0x7c19e07702f561a68d1c,0x996adc1fc8ce1a70b384,0x36f4a70d17adc2521860,0xe31ad038c5b40e162dc,0xc2ac4970a842dc3abdb6]
private def g63D5Page8 : Array Nat := #[0x50817ad43c62b40a4625,0xd8406cb50896adc206eb,0xba0b182dc2c59b610966,0x2dc2d06a30c41a8c2e17,0xfb20cbf2c83237ba0b24,0x62dc3e6cb50fafee432f,0x6db617b46d85c59b6141,0x1cee46290b718bd29c62,0x45eb514972d46092b719,0xb97ae4568db615a36d85,0x6cbc981b30a606ec0981,0x1a17ad46859b619afa60,0xc705bb61a972d46a59b6,0x71e04ae87217ba1c182d,0x5c7a11ba1d3025c76c6a,0x962ab0e585a2fba16302,0x2dc4e62b72a05ee8a6d1,0xab71119acc48c8971284,0x6ee84c64b7131b2d4465,0xa0b522a9ad0890087230,0x166d87ec9a91f26ed88a,0xe94b723be29c8e5bb620,0x6312609296b7241dee48,0x94be98272f2609cce982,0x2796ed89a59b625966d8,0xca412ba2806ee89e64b7,0xa20a72d48211ba28b2a9,0x60b0fcb221b0e588433b,0xb72b86ee8acbf982c2f6,0x25cb866b73306ee8ca66,0x2b92e84ae8b6c4a72d32,0x129cc066b32cb225cbc1]
private def g63D5Page9 : Array Nat := #[0x12ba313325cc662b42fb,0xc760cce6ab230b325cc8,0xd99637af6a4dd1d9333,0x51fed0d47cb4353868cd,0xd6dda434b8e8cd878b53,0x369e2d4d683b335a02cc,0xcece1a339b6658f0dfa4,0x43b9e2d4eadda43a38e8,0xcce280b338b9688e0dfa,0xb43db9e88e478b538a0e,0xee800e7a23d39688f286,0x3ba008ead40a03ba0200,0xae80c03ba0193ee4040,0x3ab43e80ee8f8a898400,0x8e6e4fc3ab54100ee902,0x8aab541aa6d5061fba3f,0x3aa6a50ca9a942936e50,0x183ab44400ee90eaaa54,0x468ead52203ba4800ee9,0x80e03ba4792ee51c4fb9,0xa040fad41407ba0481ee,0xe91407ba4481ae81607b,0xba4a01ee92407ba4581e,0xee92e07ba4a81ee92607,0x7ba0680ee81807ba4b01,0x1ee81c07ba4c80ee9300,0x3ba6135a598a07ba4d0,0xee98838b56200ee986,0x803ba642a2558ea99763,0x7aa2559c1fba6680ee99,0xaa02ba6b2a295ac03ba6,0x6881ee9a003ba6b80ee9]
private def g63D5Page10 : Array Nat := #[0x9a8ac9569a22d5a407ba,0xa6d01ee9b006ba6c81ee,0xa5babba96e01ee9b607b,0x956faeed1bcb8b46f2ee,0xee99403ba6481ee9c0ac,0x7ba6581ee9c403ba7081,0xaea2c02ba8a81ee9c60,0x3ba7f81aea3006ba8b8,0x80ee9faaa957f00ee9f8,0x2a8958407eea0c03ba83,0x500eea1602ba8600eea1,0x1a03ba8c80eea3403ba8,0x870fad62807ba8981eea,0xa1eafa987892ea1cafa9,0x588abed620acb588092e,0xea383eb38901eea22aea,0xba8080eea0007ba8d81e,0xeea3e07ba9080eea4007,0x3ba8102eea3ab2958f02,0x2eea4603ba9102eea060,0xbba8281eea083cb5820,0xee9360bba9281eea48,0x257b94f8ead54a03ba52,0xeaaea5384fb950456114,0x44abb54f2a2d53caba94,0x530ead14603ba512aa95,0x55603ba5680ee95402ba,0x957946e55c1fba560e6e,0x9564a9a958aa6a5604db,0xba5b80ee96603ba592aa,0xee96c4fb95a94ee56803,0x3b95e00ee97c03ba5d00]
private def g63D5Page11 : Array Nat := #[0xee94e03ba5e93ee5765,0x3ba542de9d7003ba5f8,0x80ee98038b56003ee952,0xe03ba742d699720fba60,0x4bca85d21fba744421dc,0xd4eaa37543651d2eea27,0x758eee9d023ba7442651,0x5da22ba762aea5d8aba9,0x977aa6a5dc39b9782a25,0x91e403ba78aaa95e2a9a,0xba7980ee9e602ba7a2a2,0xee9ec03ba7b00ee9ea1f,0x3ba7200ee9f0a8957b87,0x3ee9cc03ba7280ee9f20,0x2ba9783ee9f603ba7d0,0xead65c03ba9680aea60,0x603ba9880eea6403ba96,0xd02eea72b2a59c82aea6,0x6cb2b59a2c6d66842b29,0x9bac6a66e2bba9b2c6a6,0xa4c0bba9aaca56702bba,0xa9e00eea760bba9380ee,0xea7a0fba9480eea500bb,0xba9582eea540fba9f00e,0xeea8044b5a002eea7e0f,0x81481080c00800400003,0x3382f82982482081c818,0xf84b84784383f83b8378,0x86786385f85b85785384,0x8588187b87787386f86b,0x189d89989589188d8898,0x8b98b58b18ad8a98a58a]
private def g63D5Page12 : Array Nat := #[0xd58d18cd8c98c58c18bd,0x18ed8e98e58e18dd8d98,0x90b9079018fd8f98f58f,0x2792391f91b91791390f,0x393f93b93793392f92b9,0x95b95795394f94b94794,0x7797396f96b96796395f,0x398f98b98798397f97b9,0x9ab9a79a399f99b99799,0xc79c39bf9bb9b79b39af,0x39df9db9d79d39cf9cb9,0x9fb9f79f39ef9eb9e79e,0x17a13a0fa0ba07a039ff,0x3a2fa2ba27a23a1fa1ba,0xa4ba47a43a3fa3ba37a3,0x67a63a5fa5ba57a53a4f,0x3a7fa7ba77a73a6fa6ba,0xa9ba97a93a8fa8ba87a8,0xb7ab3aafaabaa7aa3a9f,0x3acfacbac7ac3abfabba,0xaebae7ae3adfadbad7ad,0x7b03affafbaf7af3aef,0x3b1fb1bb17b13b0fb0bb,0xb3bb37b33b2fb2bb27b2,0x57b53b4fb4bb47b43b3f,0x3b6fb6bb67b63b5fb5bb,0xb8bb87b83b7fb7bb77b7,0xa7ba3b9fb9bb97b93b8f,0x3bbfbbbbb7bb3bafbabb,0xbdbbd7bd3bcfbcbbc7bc,0xf7bf3befbebbe7be3bdf,0x3c0fc0bc07c03bffbfbb]
private def g63D5Page13 : Array Nat := #[0xc2bc27c23c1fc1bc17c1,0x47c43c3fc3bc37c33c2f,0x3c5fc5bc57c53c4fc4bc,0xc7bc77c73c6fc6bc67c6,0x97c93c8fc8bc87c83c7f,0x3cafcabca7ca3c9fc9bc,0xccbcc7cc3cbfcbbcb7cb,0xe7ce3cdfcdbcd7cd3ccf,0x3cffcfbcf7cf3cefcebc,0xd1bd17d13d0fd0bd07d0,0x37d33d2fd2bd27d23d1f,0x3d4fd4bd47d43d3fd3bd,0xd6bd67d63d5fd5bd57d5,0x87d83d7fd7bd77d73d6f,0x3d9fd9bd97d93d8fd8bd,0xdbbdb7db3dafdabda7da,0xd7dd3dcfdcbdc7dc3dbf,0x3defdebde7de3ddfddbd,0xc34172832dffdfbdf7df,0x800000172572c34,0xc09010000000,0x0,0xc840000000000,0x0,0x0,0xc8400000000000000000,0x2]
def g63D5 := limbs80 #[g63D5Page0,g63D5Page1,g63D5Page2,g63D5Page3,g63D5Page4,g63D5Page5,g63D5Page6,g63D5Page7,g63D5Page8,g63D5Page9,g63D5Page10,g63D5Page11,g63D5Page12,g63D5Page13]
private def g63H5Page0 : Array Nat := #[0xc7af100003515b07c802,0x20aa006ba1cb1]
def g63H5 := limbs80 #[g63H5Page0]
private def g63D6Page0 : Array Nat := #[0x1503204197194540c810,0x409461c650c81025576,0x61c650c8106518719432,0xc810e51871943204294,0x651861d4320409461875,0x5903204294618750c810,0x40945d9640c810e5885,0x5d9740c8102167459032,0xc810214845d83204094,0x648845d8320418421176,0x5d83204292211760c810,0x4294215760c81025085,0x611760c810255845d832,0xc810e12845d83204285,0xe41879903204085e1176,0x9943204094e1e650c810,0x4394e1e650c810a5387,0x61e760c810651879d832,0x108102557614c4204394,0x64d87194420409361c65,0x58c420429361c6510810,0x408520d761081024d76,0x215761081060c835d842,0x10810a4c855d84204093,0xa15835d8420409560d76,0x5d84204383a0d7610810,0x439061e631081021783,0xe1e651081024f8799442,0x10810e4f879944204293,0xe4d879d8420419361e76,0x9cc520409461a7314810,0x429461a731481065186]
private def g63D6Page1 : Array Nat := #[0x61a741481024d869d052,0x15010a4d869d05204193,0x64d869c8540409361a72,0xc9100429361a7215010,0x4376210324401061854,0x5903244010658850c910,0x44010619640c91004095,0xe61640c9100428459032,0xc910040976103244010,0x4286610324401061984,0x6183244010dd9840c910,0x44010255860c91004094,0xa51860c9100419461832,0xc910042956183244010,0x41849903244010e5186,0x990324401061a640c910,0x44010a12640c91004198,0x61a840c9100429899032,0xc91004376a103244010,0x4186d50324401066286,0xdd83244010253760c910,0x44010653760c91004098,0xa63760c91004294dd832,0xc91004394dd83244010,0x41962144244010e6376,0x58c42440106196310910,0x4401025d831091004283,0xdd983109100418660c42,0x10910040936184244010,0x4293618424401064d86,0x98c424401060e6310910,0x44010a62631091004198]
private def g63D6Page2 : Array Nat := #[0xdda831091004186a0c42,0x1091004093dd84244010,0x4193dd8424401026376,0xdd84244010a4f7610910,0x44010e4f761091004298,0x21c544c91004398dd842,0x4c910041962113244010,0x40942153244010dd884,0x2153244010dd8854c910,0x44010e58854c91004394,0x254874c9100409421d32,0x4c9100419421d3244010,0x429521d3244010a5087,0x21d3244010e50874c910,0x44010215644c91004396,0x255644c9100408759132,0x4c910040985913244010,0x4087991324401021664,0xd513244010e1a644c910,0x44010253764c91004087,0x653764c91004098dd932,0x4c91004294dd93244010,0x4394dd93244010a6376,0xe193244010253864c910,0x44010a53864c91004194,0x21c535091004394e1932,0x509100437620d4244010,0x409521d424401024c87,0x21d424401064c8750910,0x44010a54875091004293,0xe5887509100439321d42,0x509100408758d4244010]
private def g63D6Page3 : Array Nat := #[0x4193989424401021e62,0x98d4244010a4e6250910,0x44010e1a635091004087,0x24f765091004087d4d42,0x5091004098dd94244010,0x4293dd9424401064f76,0xdd94244010a637650910,0x4401024f865091004393,0xa4f865091004193e1942,0x5911004393e194244010,0x4392215644401024885,0x61a3244010255648c910,0x44010651868c91004094,0xe51868c9100429461a32,0x8c91004164a0a3244010,0x4376a12324401099282,0xdda3244010253768c910,0x44010a53768c91004194,0x619639091004394dda32,0x909100409361a4244010,0x429361a424401064d86,0xa0a4244010e4d8690910,0x44010dda839091004163,0x64f769091004093dda42,0x9091004293dda4244010,0x409760e6244010e4f76,0x60e62440106118398910,0x4401025d849891004284,0x24d829911004184a0e62,0x991100409760a6444010,0x428360a644401060d82,0x61b424401024d86d0910]
private def g63D6Page4 : Array Nat := #[0x44010a4d86d091004193,0xdda83d09100439361b42,0xd091004093ddb4244010,0x4293ddb424401064f76,0x20b7644010e4f76d0910,0x4401021082dd91004083,0x60c82dd9100418220b76,0xdd9100418420b7644010,0x419420b764401064c82,0x20b764401065882dd910,0x44010a0c82dd91004282,0xa4882dd9100428420b76,0xdd9100429320b7644010,0x438320b7644010a5082,0x2137644010e1082dd910,0x4401064884dd91004184,0xa1084dd9100419621376,0xdd910042922137644010,0x418360b764401021182,0x60b764401061182dd910,0x44010a1182dd91004283,0xe1182dd9100438360b76,0xdd91004084a0b7644010,0x4283a0b764401061282,0xa0b7644010a1282dd910,0x44010e0a82dd91004293,0xe1282dd91004383a0b76,0xdd91004384a137644010,0x4184e0b764401021382,0xe0b764401065b82dd910,0x44010e0f82dd91004284,0x65b84dd91004384e0b76]
private def g63D6Page5 : Array Nat := #[0x1513204295e137644010,0x4295dd8544c810a5c65,0xa1c654c810a637615132,0x4c810256871953204094,0xa52871953204194a1c65,0x1d53204394a1c654c810,0x4094e18754c810e1b84,0x1d5644c810a53861d532,0x4c810e58755913204098,0x25487591320439621564,0x591320439621d644c810,0x40981d6644c810a5376,0xdda644c810e587599132,0x4c810250879953204194,0xe5087995320429421e65,0xd513204097997544c810,0x4184213764c81025776,0x613764c81065884dd932,0x4c810a1684dd93204285,0xe1284dd93204292a1376,0xdd93204094a17764c810,0x4294a17764c81065285,0xe13764c810e5285dd932,0x50810a5784dd93204085,0x64e871954204093a1c65,0x58d4204293a1c6550810,0x4293dd96350810e5887,0x58e6250810a0d6398942,0x5081060e639894204287,0xa1e63989420428398e62,0x9954204193dda6350810,0x429321e655081024c87]
private def g63D6Page6 : Array Nat := #[0x20f7650810e4c8799542,0x50810a1583dd94204183,0xe0e83dd94204285a0f76,0xdd94204093a177650810,0x4085e0f7650810a4e85,0x2156458810255641cd62,0x58810e4c855916204093,0xa128298d6204184a0a63,0x9916204183a0a6458810,0x42932087559010a0e82,0x5d8548c810a4f821d564,0x8c810251871963204095,0xa5187196320419461c65,0x592320417620d648c810,0x4396e1d648c810e5885,0x211768c810214845da32,0x8c810648845da3204184,0xa4c845da320429221176,0x5da3204094215768c810,0x4095611768c810a5085,0xa11768c810a15845da32,0x8c810217845da3204384,0xa53879963204094e1e65,0x9ca3204394e1e658c810,0x409361c659081025564,0x2116390810a4d8719642,0x90810e5b8758e4204176,0x60c835da420408520d76,0x5da42040932157690810,0x428560d7690810a4c85,0xe0d7690810e0e835da42,0x9081024f879964204085]
private def g63D6Page7 : Array Nat := #[0xe4f879964204293e1e65,0x59262040932156498810,0x41962117398810e4c85,0x5d173988109d1645ce62,0x9881024d745ce6204084,0x9d2645ce620417499173,0x98e62042939d17398810,0x428460a639881061182,0xa0a63988106128298e62,0x9881060d829926204284,0x60e82992620428360a64,0x9ce6204283a0a6498810,0x4274592739881025564,0x9927398810a11749ce62,0x990109d2649ce6204174,0xa4a735ca64040925cd72,0x197420409361c65d0810,0x439361c65d0810a4d87,0xe1d63d08105d88258f42,0xd0810214835db4204396,0x24c855db420418320d76,0x5db420429321576d0810,0x4383a0d76d0810a1583,0xe1e65d0810217835db42,0xd0810a4f879974204093,0x251869cf5204393e1e65,0x9cf520419461a73d4810,0x409361a74d4810a5186,0x61a74d481064d869d352,0xd501024d869cb5404293,0xa4d869cb540419361a72,0x150210c0955d85408430]
private def g63D6Page8 : Array Nat := #[0xc09461c650843026176,0x61c65084306518719421,0x843025176590210c294,0x610845d8210c08521176,0x5d8210c1902117608430,0xc290211760843064884,0x2157608430a48845d821,0x8430650855d8210c094,0xe50855d8210c29421576,0x5d8210c0956117608430,0xc384a117608430a1584,0x61e6408430217845d821,0x843025387994210c390,0xe5387994210c294e1e65,0x9d8210c19461e7608430,0xc2955db5408430e5187,0x61a7214430e5e65d5021,0x14430651869c8510c094,0x251869c4520c29461a72,0x9c4520c19461a7114830,0xc09161a7414830a5186,0x61a7414830645869d052,0x48430e45869d0520c291,0x25287195210c298dd854,0x195210c194a1c6548430,0xc394a1c6548430a5287,0xe187548430e1b841d521,0x48430a53861d5210c094,0xe5887591210c3961d564,0x985210c294dd96448430,0xc3941d6614843025075,0x5926148430e587598521]
private def g63D6Page9 : Array Nat := #[0x48430a1164985210c075,0x1d664985210c28759261,0x985210c1849926148430,0xc2879926148430a1264,0x1d66448430a4a8498521,0x48430e5875991210c098,0x25087995210c194dda64,0x995210c29421e6548430,0xc0979975448430e5087,0x213764843025776d5121,0x48430a1584dd9210c184,0xa4684dd9210c285a1376,0xdd9210c292a137648430,0xc094a177648430e1284,0xa17764843065285dd921,0x48430e5285dd9210c294,0x61281989610c085e1376,0x1c5620c284a066258430,0xc282606645883066264,0x61c6588430a0a8199162,0x88430a5187196210c094,0xe5b87592210c17620964,0x5da210c0852117688430,0xc191211768843061084,0x2117688430a44845da21,0x88430250855da210c292,0xa15845da210c29421576,0x5da210c384a117688430,0xc094e1e658843021784,0xe1e6588430a538799621,0x984305d27258a610c394,0x249745ca610c2749c962]
private def g63D6Page10 : Array Nat := #[0x98a610c2929d17298430,0xc2745ca62984305d172,0x60662984306118198a61,0x984305d27298a610c284,0x6128198a610c2749ca62,0x5c6620c284a066298430,0xc0915d1719883021174,0x99171988305d2645c662,0x98830a46745c6620c274,0x5d2649c6620c2845d271,0x197210c2749927198830,0xc29461c65c843025187,0x20564c8430e518719721,0xc8430e5b87593210c176,0x610845db210c08521176,0x5db210c19221176c8430,0xc29221176c8430a4484,0x21576c8430250855db21,0xc8430a15845db210c294,0x217845db210c384a1176,0x997210c094e1e65c8430,0xc394e1e65c8430a5387,0x61a72d4430251869cb51,0xd4830a51869cb510c194,0x651869c7520c09461a71,0x9d3520c29461a71d4830,0xc19161a74d483024586,0x194540c910a45869d352,0xc910252761503244397,0xe527615032440959d854,0x1943244094e1c650c910,0x44295e1c650c910a5387]
private def g63D6Page11 : Array Nat := #[0xa18750c910e538719432,0xc910652861d43244094,0xe5c865d03244294a1875,0x9c032442949d9740c910,0x442865d2700c910a1174,0x9c6700c910245849c032,0xc910a12719c03244184,0xa12749c032441849d270,0x9c032442869d2700c910,0x441949da740c910a4684,0x612760c910610849d832,0xc910a15849d83244095,0xe12849d83244285a1276,0x9d83244094a16760c910,0x44085e12760c910a5285,0xa1a7314910252869cc52,0x1491024e869d05244294,0xa4e869d05244193a1a74,0x9c85444093a1a7215110,0x44393a1a7215110a4e86,0x1d8544c91025c6515132,0x4c910250871953244095,0xa5487195324429421c65,0x1d5324439421c654c910,0x44290210754c91021884,0x218754c910250861d532,0x4c910e50861d53244294,0x255841d9324418421076,0x1d93244285610764c910,0x44384a10764c910a1684,0xa14764c910252851d932,0x50910217841d93244294]
private def g63D6Page12 : Array Nat := #[0x24c7614d424409719453,0x14d42440951d85350910,0x4409321c6550910e4c76,0x21c6550910a4c8719542,0x50910e4c871954244295,0xa44831d9424418320c76,0x1d9424409560c7650910,0x44285a0c7650910a1583,0xa147650910e0e831d942,0x50910a4e851d94244093,0x253871963244085e0c76,0x1963244294e1c658c910,0x44194a1a728c910e5387,0x212768c910e52869ca32,0x8c910a15849da3244184,0xe12849da3244285a1276,0x9da3244094a16768c910,0x44085e12768c910a5285,0xe1c659091024f8719642,0x90910e4f871964244293,0xe4e869ca4244193a1a72,0x9da424418320e7690910,0x44285a0e7690910a1583,0xa167690910e0e839da42,0x90910a4e859da4244093,0xe5c6514f4244085e0e76,0x19742440959d853d0910,0x44293e1c65d091024f87,0xe1c65d0910a578719742,0xd091060c839db4244393,0xa15839db424409560e76,0x9db4244285a0e76d0910]
private def g63D6Page13 : Array Nat := #[0x44093a1676d0910e0e83,0xe0e76d0910a4e859db42,0xd4910252869cf5244085,0xa52869cf5244194a1a73,0x9d35244093a1a74d4910,0x44093a1a72d5110a4e86,0xa1a72d5110a4e869cb54,0x14530252869c8514c393,0xa52869c8514c194a1a72,0x9c4524c094a1a7114930,0x4c394a1a7114930a5286,0xa1a7414930246869d052,0x14930a46869d0524c191,0x608721c4654c391a1a74,0x1c4654c1841c87119530,0x4c2911c8711953064472,0x6087119530a50721c465,0x19530a11821c4654c184,0x611811c8654c294a0871,0x1c8654c2846047219530,0x4c294a04721953061281,0x1d8544853025c6515121,0x48530a6076151214c095,0xa4484195214c08721065,0x195214c2922106548530,0x4c29421c654853025087,0x21c6548530a548719521,0x4853021f84195214c394,0x214841d9214c297e1065,0x1d9214c1842107648530,0x4c2852107648530a1084,0x2147648530a50841d921]
private def g63D6Page14 : Array Nat := #[0x48530215841d9214c094,0xa15841d9214c09561076,0x1d9214c3856107648530,0x4c285a10764853021684,0xa147648530e12841d921,0x48530652851d9214c094,0xa56851d9214c294a1476,0x1d9214c394a147648530,0x4c285e10764853021784,0x1db544853025c65d5121,0x8853025387196214c095,0xe5387196214c294e1c65,0x9c6214c3941967188530,0x4c394a1a718853065286,0x6127688530610849da21,0x88530a16849da214c285,0x252859da214c384a1276,0x9da214c294a167688530,0x4c39719454c853021784,0x21065c85302567615321,0xc8530a4884197214c192,0x25387197214c38721065,0x197214c294e1c65c8530,0x4c394e1c65c8530a5787,0x61276c8530610849db21,0xc8530a15849db214c095,0xe12849db214c285a1276,0x9db214c094a1676c8530,0x4c085e1276c8530a5285,0xa1a72d4530252869cb51,0xd4930252869c7524c294,0xe52869c7524c294a1a71]
private def g63D6Page15 : Array Nat := #[0x9d3524c091a1a74d4930,0x84391a1a74d4930a4686,0x994540ca10a557615032,0xca10251861d43284397,0xe51861d4328429461875,0x5d03284176205740ca10,0x84085211760ca10e5f86,0x215760ca10610845d832,0xca10a50855d83284094,0xe12845d8328428561176,0x5d83284085e11760ca10,0x84094e1e650ca10a5784,0xe1e650ca10a538799432,0xca10e53879943284295,0x251869cc52843945da74,0x9d0528429461a7314a10,0x8429361a7414a1024d86,0x9974314a10a5586d0c52,0x14e10251869c85384398,0x249869d0538429461a72,0x9d0538429261a7414e10,0x8409361a7215210e4986,0x61a721521064d869c854,0x15210249869cc5484293,0xa49869cc548419261a73,0x1513284097994544ca10,0x84190210754ca1025776,0x210754ca10a40841d532,0x4ca10253861d53284386,0xe53861d53284294e1875,0x995328409421e654ca10,0x8429521e654ca10a5087]
private def g63D6Page16 : Array Nat := #[0x213764ca10e508799532,0x4ca1025584dd93284184,0xa1684dd9328428561376,0xdd93284384a13764ca10,0x84294a17764ca1025285,0x211768ca1021784dd932,0x8ca10610845da3284085,0xa50855da328409421576,0x5da3284285611768ca10,0x84085e11768ca10e1284,0xe1e658ca102538799632,0x8ca10e53879963284294,0xe51869ca328419461a72,0x14e42840935d85390a10,0x840985d85390a1025576,0x20d7690a10e4d7614e42,0x90a1060c835da4284085,0x64c855da428409321576,0x5da42842932157690a10,0x8409560d7690a10e4c85,0xa0d7690a10a15835da42,0x90a10217835da4284383,0xa4f879964284093e1e65,0xd4e4284393e1e6590a10,0x842955db5390a1024d76,0x2113298210e5e65d4e42,0x98210e50854ca6084197,0xe53874ca6084194e1d32,0x8ca608419461e3298210,0x8419361e4298210e5187,0x61f4298210e4d8790a60,0xcca10e4d87d0a6084193]
private def g63D6Page17 : Array Nat := #[0x610845db328408521176,0x5db328409421576cca10,0x8428561176cca10a5085,0xe1176cca10e12845db32,0xcca10253879973284085,0xe53879973284294e1e65,0x5db428408520d76d0a10,0x8409321576d0a1060c83,0x60d76d0a10a4c855db42,0xd0a10e0e835db4284285,0x24f879974284085e0d76,0x9974284293e1e65d0a10,0x8408520976d0e10e4f87,0x21576d0e10608825db43,0xd0e10a48855db4384092,0xe0a825db438428560976,0x5db4384085e0976d0e10,0x84092e1e65d0e10a5782,0xe1e65d0e10a4b8799743,0xd4a10e4b879974384295,0xa51869cf528409461a73,0x9d3528439461a73d4a10,0x8429361a74d4a1024d86,0x61a72d4e10251869cb53,0xd4e10e51869cb5384294,0xa49869d3538409261a74,0x9cb548409361a72d5210,0x8429361a72d521064d86,0x61a73d5210249869cf54,0x14630a49869cf5484192,0xa51869c8518c09461a72,0x9d0518c09261a7414630]
private def g63D6Page18 : Array Nat := #[0x8c39261a7414630a4986,0x61a7114a30251869c452,0x14a30a51869c4528c194,0x645869d0528c09161a74,0x9c4548c29161a7414a30,0x8c19261a711523024986,0x61a7215230a49869c454,0x15230645869c8548c091,0x25576152218c29161a72,0x5da218c0852117688630,0x8c094215768863061084,0x6117688630a50855da21,0x88630a15845da218c095,0x217845da218c384a1176,0x996218c094e1e6588630,0x8c394e1e6588630a5387,0x61e21982306518788660,0x9823065187c86608c394,0x214845db218c39461f21,0x5db218c18421176c8630,0x8c29421576c863025085,0xa1176c8630a15845db21,0xc8630217845db218c384,0xa5387997218c094e1e65,0x14b418c394e1e65c8630,0x8c2925d852d063064976,0x5d852d0630a557614b41,0xd0630e5e6514b418c298,0x608825db418c08520976,0x5db418c09221576d0630,0x8c28560976d0630a4885,0xe0976d0630e0a825db41]
private def g63D6Page19 : Array Nat := #[0xd0630a57825db418c085,0x64b87997418c092e1e65,0x997418c292e1e65d0630,0x8c392e1e65d0630a5787,0x5db52d063025576d4b41,0xd4630251869cb518c292,0x249869d3518c29461a72,0x9c7528c29261a74d4630,0x8c19461a71d4a3025186,0x61a74d4a30a51869c752,0xd4a30645869d3528c091,0x249869c7548c29161a74,0x9c7548c19261a71d5230,0x8c09161a72d5230a4986,0x61a72d5230645869cb54,0x1de1be0ee0de0be07e91,0x7e3f23722de2be27e1f2,0x25b24fa4f64ee4de4be4,0x87e86e85e83e6f25f25e,0x728fa8f68f28ee8de8be,0x2a76a72a6ea3e9f29b29,0xc3ebe2bd2bb2b72b32af,0xf2ce2cb2c7ac76c6ec5e,0x2e72de2dd2db2d72d3ac,0xdf0bf07f07706f03efa,0x3f1f31771730f70f30ef,0x33733332f327727326f2,0x47746f45f43f3e33d33b,0xe34db4cf4bb4b74b347b,0x35b35735674f34eb4e74,0x85f83f7336736675e35d,0xbb8b78af89f87b87786f]
private def g63D6Page20 : Array Nat := #[0x39d39b39738f38d78cf8,0xc37b33ae3ad3ab3a739e,0x629c4c94c307934950fb,0x3520a90c9710a192e208,0x5a6164eb4c2a20a94544,0x1523e9d29c464a5288c7,0x6987214528e114871fc5,0x538c877a61e1014a3c25,0xa4244eb4c371d698690c,0x48549de9893405292686,0x58dc27d49ac95a62a545,0xb1ce4ba93919b4c7adc6,0x94680f520732698f8aec,0x29a02ea42303d4a9807a,0x64305d4b0c0ba957c175,0xcf807a99780f53219629,0xa20175337172966e03d4,0x85802975c05d4d2a0ba9,0x6703d4e7a07a9cd00f53,0xe20ba9d34b94ba681ea7,0x700f52cf83ea77b05d4e,0x481ea61703d4be207a97,0x17a43d80f887afc014af,0x607a9b8c0f53643c652c,0xc0f53dc01ea7a903d4de,0xf8294393152f960fa9f1,0x995487331a90e661521c,0x33a914a6352294cea439,0x330c1e796183ece4a87d,0xce603d9dd407938a80f3,0x9d307f32a90f7c9481ec,0x586135b94e25796184a9]
private def g63D6Page21 : Array Nat := #[0xf4825f92904b98cc097e,0x29c4c285389888a7133c,0xd48742da91394d4a2747,0xa910ca15221c7ea43a8e,0x2e20cce5841545208252,0x584f8fd4081e4a410639,0x20a1e7a413fc94827cc6,0x40ee3f5228476a450ead,0x81dcca903b98d207730a,0x538e4c0a6d1a614e674,0xac8ba8155135029c7a6,0x16113502b47a60568e4c,0x2a226a05868d30b0daa5,0x46e6d30b289a915d1552,0x8d3d94111a14e233a294,0x127f2823a229c4652528,0x27965044f751089eda21,0x4994a8893095113cd282,0xfe79411d394a2327a944,0xe652a23cc254474f5208,0xa7a90454f528929ea511,0x98d20a29ea4123c52a22,0x1ca91bfa14a37cce9051,0x3f5237c7aa46f8ed48df,0xe2a47d8fd49091da9212,0xf548fd1ca91fa71503fc,0x8a9207c74c40ce294808,0xd4841f9690839dd49033,0x2a482e7d3105cca720fc,0xd49051ea920a3b524147,0xa91c63b5238f5690718f,0x4c3974dd8729c528e11f]
private def g63D6Page22 : Array Nat := #[0xd874f1530e4a5a61cbc3,0x20e6a5a61d2772c3a74d,0x41cfa54839f469073e85,0x83af4aa473e8548e7d3a,0x858e4c10ad1a62154d4,0x10f1c9821d155042c7a6,0x222393044222a0878f4c,0x4536a948a45541111e98,0x8a8f4c1151c98229a34c,0xd1da421a39484322aa0,0x26394844c7e90868f521,0x5c7e90898f521131da42,0xc8e4b9169da622e7b284,0xb3f94235114e464725c8,0x9154e46c725c8d535291,0x4725c8e4ed311ca6a523,0x45520edd6941dbab283b,0x89a61da3f2c3b22a9476,0x174c3c47e587844528f0,0x2a947945520f3d7941e5,0x5528f689a61e63f2c3ca,0xaa41dd134c3dc7e587b4,0x5483e22a907ae94a8ee8,0xea4b098cb160a4a52c11,0xd49653ba82ae632c588b,0x982cda34c59c7ea4b28e,0x505a226a0b38fcc1671d,0x60b58ecc16ae2a32d517,0x296ce2a32d913505ac7e,0x42b113505b34698b66d5,0xc56a9294ad565195b3d9,0xcaf4ed315d3f942b93f4]
private def g63D6Page23 : Array Nat := #[0x8c7e8a316fd30c2e22a9,0x190a14e322229c647053,0x2f942a45f16d48cb1ca7,0x5e99cb0bcaca3178a552,0xcf319619a3f502ec725c,0x6a61462d47ea4678ed48,0x44ce8c5a99518b531a31,0x88f4c0d11c981a1a34c3,0x71c981ad175035226a06,0x5a34c36a26a06b8f4c0d,0x226a46c45548d289a81b,0x52528c341931839b4c37,0xdc8726a8726312229c61,0xb90e4dbba909b7253935,0x768c99ee51933469826f,0xc5191fdfa3267bd464cf,0xca923fa14a47f6e8c8fe,0xf5247c7aa48f8ed491f1,0xea49e8ed493dd8a327a3,0xd193b1ea926239524c47,0xa6273994e4efaa8c9df4,0x524e476a49c8e54939cf,0xa490ecd19211fa92723d,0x313edea427e3f5248476,0x827e3d304fc72609f68d,0x50c7260a172511428aa,0xa28e4c14488a82863d3,0x148d1a629115505147a6,0x28115505247a60a48e4c,0x5047a8ca08ed19411ca3,0xa38ed19471ca328e3f46,0x4b41932963f4651c7a8c]
private def g63D6Page24 : Array Nat := #[0x9a392e534725ca54ed31,0x3c725ca7a1c994e88a72,0x18e4b9509da62a1154e5,0x28aa3247b52648f664c9,0x63f2c48a2a9491eb5212,0xc7e5893445292689a624,0x4551929db93251174c49,0x89a62523f2c4a22a9494,0x134c4b47e5896455292c,0x2a8c95e94a9248aa3249,0x7d497931962f115464ba,0xfa92f63b525efa28cb71,0xf305f47660be68d317d1,0x660c045d417e89a82fa3,0x5218289a83023f306047,0x932e1135060b4698c16f,0x265d27e98b9545217341,0x8ccf45539769da62ea87,0x31a11fa933e3b5267f6e,0x83423f306847660d068d,0x6947660d245d41a289a,0x8d373511a689a834a3f3,0x199419332d135069b469,0x336872666a7e98cc5851,0x61ab28cc3455399c9da6,0xc444539871c9730e7928,0x8d1fa830a392e622ba8c,0x17234462a229cc69f4a1,0x4a9a8ca99c499531fa83,0x95351955e1a62a7e5485,0x4b2a232a392e64ac288c,0xa3f506415698c78e4b99]
private def g63D6Page25 : Array Nat := #[0x77210d6ef419addc8335,0xee419b8e7a935bbd086b,0xde84373b9086e77a0cdc,0x39086fc7a0cdf8e419bf,0x7688d4becb1a91e8437e,0x6cb1a91e94353bd446a7,0xd96374a7526bdf658d7e,0xd286ea2a8cdd28d49bb7,0x6a4dde6cb1ba8aa43763,0xcb1c58e9338913526ec7,0x96382fb2c6cb4698e2be,0x86ac7a10e08e421c17d,0x98d5becb1abd684357ab,0x19abdea2357bb446ab46,0x4357ad286af5650d5455,0xc6c73698d5e6cb1aa8aa,0x4debecb1bc53a9362fb2,0x1bc8aa437915466f146a,0x38d13526f476a4dee6cb,0x71df658e36d529c78a94,0xdbbecb1c37d96369a34c,0xb77ea336efb466ddf28c,0x6efb486ddf290dbbfd19,0x639288eabfd21b77ea43,0x968d31d2d1a63b9cd447,0xb88943adc9447594aa4e,0xda34c77b6a94ef73511d,0x77688f272d49ea52a93b,0x68d31ed1e943cbbd4479,0xd5843c23d087a47210f4,0x15467834698f0eb421e1,0x26a4f08ed49e1cda63c1]
private def g63D6Page26 : Array Nat := #[0xf511e7dda23cf152878a,0x6943cfab2879a2a8cf3e,0xd447eb4698f76d529efd,0x658f973511f37d963f5c,0xcb1f97d963e9a34c7cdf,0xa53fb15287f39a88febe,0x467db4698febecb1fcda,0x8cfbbf519f77da33eef9,0x21f77da43eef9487ddfe,0x63a2fb2c72dfe90fbbf5,0x4735f288e66fd49c97d9,0x4f8bfd11cd7ea239afb4,0x20187a2403094480376a,0x3fefb447fdf288ffc254,0x5269000bfd11ff7ea2,0x17f4c002fd980069548,0x16fda8006954800d2690,0x28cb4e04bfe5c09d0bb0,0x140e180c3ed302f03870,0x581ca00864a500e03280,0x266a506203280c19a940,0x8cd4a0d3fa541981ca03,0x1929407335280d019401,0x80cb82a23a903a072804,0x6a9303e032c0a84ea40e,0x7308085aa4c10dcc201f,0xfa540d35d481c37a903b,0x4d482affa804cd5480a3,0x194045fd2a0b1aa90163,0x94a0dc02501b81ca0250,0xea1017e542030294070c,0xd2204ff98409f930813f]
private def g63D6Page27 : Array Nat := #[0xa540dfb508152a9102a4,0x308cbf6a118a55223066,0x990c7e4c21ab6a4435fb,0x3a1cfc97439ff4c863f6,0x4441ff2c879aaa111335,0x8a19699127fcc2266aa,0x5067e4aa0d0194410d75,0xa1066a541e0728839929,0x454cd488299a95087e4a,0x8b40e51163352a2b0194,0xad15221266a545dfd2a,0x35019646a972885d2651,0x68d34c8f8c2951b09d4a,0xe1aa911c35d4a3437a94,0xfa94aa3dbb84479f92a8,0xa69a947f452a8fe86551,0x1f950929aa91247f4aa3,0xc0e51227f4aa43019448,0x7ecc288fd86565fd2a91,0x4aa45129348a23fa6144,0xcb4ea4ed291487ed4289,0x92954680ca28a6aa4528,0x352aad019455a0728a39,0x6a5561fd2aabc0e51573,0x32caa04ea54c35d32986,0x6114eb549a9db9845360,0xd4a9837a95336b08a7ee,0xa8548d548a9bfa554b35,0x2aaa9aa915534d4aa8ff,0x601d81ca2a30194541fd,0x183b4da3075fd300ebf6,0x60aa0f0e10bf6a01da75]
private def g63D6Page28 : Array Nat := #[0x610192941f82c983c7da,0xc2c335285705930ae0f2,0x84666a50b5fd2a1641e4,0x8c775211c165c2813d4,0x131ba8c277f4a8446fa9,0x2937518526da90a1ff50,0x5d07930960b26123fa54,0xae0d2617992942e82498,0x68faa52cb44ba57c6874,0xfb54ba5dc6874bad52e9,0x6ea34a4dd50950f6a52,0xc94a93c164d2637d426,0x19a953182c9a6307934a,0x82cb26866a54ce0f2699,0x3ba94d0db4c9b85ea534,0xf92a9a9ba8d3537d4a68,0xba8d3a7f4aa6c6da94dd,0xa51ab907934e60b269c1,0x6a556a0b26ad1ba8d5dd,0xd4ab2c164d6583c9ab66,0xe995f3352acf0793598c,0xd4abf059658c2f52af9b,0xa3589fd2aaf1bea55f1d,0x2ab21ba8d6436d4ac66e,0x8d8383c9ac30593581fd,0x9b030593600dd46c2712,0x56320b26c619a958283c,0xcc319a958e83c9b1a66a,0x58682cb31417a9618df4,0xb12fe95614df52c30eea,0x62cdd46c59b6a58a3751,0x1841e4d8882c9b0efe95]
private def g63D6Page29 : Array Nat := #[0x3381ca06464a50c60328,0x6b07930d4c94a1a4164c,0x44c94ac8406518f33528,0x9bf2559282c9b2503946,0x47e4ab290793650c94ac,0x672a74fce14e9f19a959,0x11d489e24a893c7fd427,0x19a9d3d3353a78fc974f,0x39d3ae272a7504e14ea0,0x71a75d0e74eb99c69d72,0x530b7c0a616e804c2d6,0xe6997034d32d839a65b6,0xcc2f903985e8394ab50,0xfa85e4d34cbdc06617d8,0xb4eb49969d6847522d0f,0xe9d7738d3aec73a75d4c,0x5286f05930d8e34ebc1c,0xa565a0b26cac1e4c3832,0x4ca18c6994283c9b2e64,0x963c1ed32fe3da65f863,0x4c7bce868f4a7531e362,0x98eac92d1cf0a1a3928d,0xd1fd9a5a3e6a52c7c46a,0xe3b22d4c8166968ff850,0x45949a48b0a34f209469,0x8b5fd51163f6a22ca552,0x17d22562f80cc45b4895,0x373554470fd988ba0531,0x606ba8909694b211aa92,0xce07291899a963080ca4,0xac065234335246466a58,0x34652c8703948d8c94b1]
private def g63D6Page30 : Array Nat := #[0x669a791c475321c065e4,0xcd14b218dea6435a52c8,0x3f25645355248a6ba990,0x34d4c8f029591dff5122,0x194920d549253fa5646,0x954929d26925381ca493,0xf662547f544a6fda894e,0x1ca4ac66a595603292ab,0x691968cd492b99a96588,0x5492ce869259d8434b58,0x6525b5f514b6c6a096f4,0x544bb4b94970cd512dd2,0xa4980d7532f0dea65e33,0x53313fea25f7e4acc06a,0x526335524cafe95984d3,0x2cf500949ea072932406,0x59de03293bc0a527b325,0x33e19a967981ca4f066a,0x67d35524fa6ba99f06f5,0x504fe959f8d3533fbf25,0x99a072940c0652803552,0x333f6a266a751ccd4da3,0x6982cc4cf4c9599dfd51,0xd4fd989a20d3134d3256,0xb60f273599a966a82c9c,0x7f260e6f3351cd866a59,0xe1dd4cdcb8a59bac5293,0x26ea39c4df53371b2966,0xe0d2b39bfea2707e4ace,0x1ba8e767f4ace46da99c,0x8249d0d07939d60b273a,0x66a5a0e0b2741c1a4e87]
private def g63D6Page31 : Array Nat := #[0x77534419a968583c9d08,0xf256893751d126fa9a20,0x751d1cfe95a28db5345b,0xda3a3e0f2746c164e8c3,0xd5147bf6a28fa751d1f4,0xa969182c9d22fd98a41f,0x51d2666a5a520f274919,0x94a576b294a8eea69533,0x2b4b9ba8e9737d4d2bb6,0x569836d4d32ffa8a59f9,0x9d370593a68dd474e3fa,0x3936072926406524b83c,0x94ec1e4e4f3252c9d059,0xea081ca53e64a5a7a032,0xca305939420f2750c164,0xa8e0b275119a965283c9,0xaebf2975c3352d490793,0x5f804a6bc65a7d75ff2f,0xc06ca3d80cd4bafc0a53,0x8a0529b09929760804a6,0x241a4f6334526c50493d,0x48349ecb0493d90e145b,0x8fda8c12954982526930,0x77949843fe63037f5460,0x40653125b52e2c6aa4c2,0x3352e2b0394c4ccd4b89,0x394c1a03298299a9314,0x4753859ae9f0b3352e0f,0xaea70b1bd4e170197c3c,0x4d4e1e6aa4c39fd2b851,0xca8c45fd2b881aa93103,0x3499440e530d80ca618f]
private def g63D6Page32 : Array Nat := #[0xaa3287ed46514aa4ca29,0x52e610194cc1fb3194bf,0xa4cc8cd4b99c0e533133,0x49966ce1b2bd9c365466,0xa32da4ca65ba2a4cb343,0x4e6866a8cbe97299719a,0x5cd8d5499b1aea7341bd,0xb9b9a6a7387fd466afc9,0x33a80ca6726aa4cedfd2,0x68f0094d18f143a340e5,0xd0e0329a199a9747814a,0x9e99a974581ca68866a5,0x407f4ae786ba9cf46f53,0x846aa4d08d353a09aa93,0xb607299fc06533e7f4ae,0x7c0e536e3352edb0194d,0x635d4ece37a9d9ccd4bb,0x869a9dacd549b53fa576,0x60329b43fa576c35526d,0xc166348a64ae910394da,0x7ecc6930698d2e992ba5,0x4ea3d269b47a4bfa6349,0x9d47ad99a974a7ed4693,0xfe635aa74aeb2fda8d6e,0x3c9eae66a5d5a0b27ab3,0x8a5d34cd4bac3fa57578,0xd2ba6e96574d1dd4e9ab,0xa574c37d4e9a6ca5d374,0x4aea8ffa8d48dd47a9bf,0x95d54dd47aa9b6a75483,0x27a83fa574f82c9e9cfe,0x977782c9eeefe95d460f]
private def g63D6Page33 : Array Nat := #[0x4ee266a5de60f27bc19a,0x3dd1fd2bb81bea7711dd,0xbbb1ba8f7636d4eea6ea,0xb1c83c9ee70593dc9fd2,0xe38fda7c724d458e4968,0xc6203298bbfe5f1b7f53,0x8d4164f193352e310394,0x8781ca70f0194e1a0f27,0x150593e24cd4bc419a97,0xccd4bc14264b8283c9f,0xd99a8b843352f0b0b92e,0xe7f4aef473a9dec7f53b,0x72a2e00e353bf9ca8b7,0x61325be3f2a3817f4af0,0xc0e531e80ca63b0b92df,0x3352e430b92c8213258f,0x66a5e360729c6406538b,0xb279142e4b8f84c971c,0x1e4f243252e4666a5c8a,0x5c964e64a5c9a132592c,0x793e48c94bc8c164f908,0x725ca992979484c97270,0x691987f4c330fd986621,0x52b32fda86629548cc52,0x986c9fb50d9d2a91b333,0x28cd1f699ac81c3b3aff,0x519c3252b3666a566a03,0xa35c66a56b60328d6c0e,0x967ccd4ad7bfa55ae81c,0x4d05f645a080cbb5423a,0x5a0e0c23416e93682f32,0xb457a9268afd22d156a5]
private def g63D6Page34 : Array Nat := #[0x68b8308d15ba4da2b6c9,0xd0ee611a1b4c9b435a95,0xa3dcc23476a9368ea52a,0x3fa19567c6f52cfd4a55,0xa5fd2acf1aea59fd14ab,0x59a6a5aa7fd43506aa46,0x580ca348fe956acd548d,0xfe9569e0728d33fa55a,0x60528d899295b0804a36,0x5825dcddf43b9bf47573,0xfa3aba042a973aa952e6,0xbe87747e8eae8d8a5dd0,0xaf52e7d52a5cfb14bba3,0x699c9c03aba641a974a,0x152396c1a672aaf2ce53,0xaa4768cd4adf55e61cb6,0xd48e33f661db7ed43b54,0xa91c73554390fc987196,0xd43ac65a6751ff30ea9a,0xa5701f92ae040651bf35,0x2ae119a95c181ca38264,0x51d83352baf019475df9,0xa389a2a470ccd4aecc0e,0x9772032cee52e51c5a4c,0x2ee0dea5dc34d33c213a,0x1df7e4abba6aa4774d75,0xbc1bb84782ad2aefefe1,0x787452af0e8655e1a94a,0xf11aa91e67f4abbc69a9,0xe581ca3c8fe9578e0328,0xd86aa47bf7148f73fa55,0xea0328fd40e51ed80ca3]
private def g63D6Page35 : Array Nat := #[0x899a95fc81ca3f666a57,0x280cb3f013a97c4d74cf,0x9bd847ceed24f9ef611f,0xd752f88dea5f1dcc23e,0x9a6a5f835523eefe957c,0x80ca3eafe957e4d548fc,0x6aa485779490a40e51f6,0xcd4b09c0e521280ca422,0xe52213352c410194880,0x9d4c2e6ba685ccd4b114,0xd84866ed250cc065a1e0,0xf530bee6121adcc2431b,0xa921d7f4ac2c6ba985c6,0x4ac3e6aa487cd3530f1a,0x946d207290e406521b7f,0x2911c0e51b63252b6b01,0x52253252c4866a588e03,0x43fa7aa77a0f14ef3c0e,0x780e592b019caa1fe385,0xf039e69e04964ac087ba,0x20239d440279a7820f74,0x3fe71a8818e751029c6a,0x6e20328db8f69a001ed3,0xddc4645ba81ca37264a5,0x263352b7b13916f0c94a,0x5064a589ccd4b1340652,0xacc94b15446462981ca4,0x53f295e93252bd313918,0xb854bbd708977aa492af,0x9a085832053105e82160,0x4834d05462160a814c41,0x406620f20d341a69a682]
private def g63D6Page36 : Array Nat := #[0xa4d257669a683a033108,0xfda8aedf9515dd2a92bb,0xff315e3f662bc7f54576,0xf6a2dba5525b666a5af5,0xca582ff98b71fb316e3,0x6a5b1207296119a96c18,0x90f5fe5a4abf33525866,0xa92bed0d257da887b035,0x50582fca8b1b454962e8,0xa3b057d4560b0a86c163,0x296119aa2c1a4ca582ba,0x8ac1d95058266a8b1297,0x2583a294b07432960eaa,0x5b23410b6468e52c2335,0xb649aea6c81bd4d91a38,0x2c7d0d258efc85b2f410,0xd9a32a9b34cd4b6568a9,0xb3df92b679aa92cf7f54,0x69bfea2ce1954da066a5,0xd3d0cada7a385b4f410b,0xa2fda9b44d35369e8a56,0x64d5496cbfa56d232d4d,0x631a82cc3352db5a2a4b,0x580ca5a94994b317d456,0xefe95b6207296b3fa56d,0x1ff31703fe92d77ed25a,0xc0a52e2804a5c265a8b8,0x81ca5bc66a5b7603296e,0x66a8b7693296e99a96df,0x6f537199aa2dfa5ca5bc,0xf256e435525c86ba9b8c,0x5525d2fe95b94d353733]
private def g63D6Page37 : Array Nat := #[0x9a4baa07297440652e73,0xd51753f6a2eaa5525d54,0xa96ef80ca5defd98badf,0x525e266a5bca07297819,0xa4bbb570f76eae1eec33,0x5177d2652efd1525dda1,0xa6f333545e54b94bc0cd,0xadea6aa4bd4d753798de,0x5bd8d3537bbfea2f47e4,0x97cc0652f835525f4fe9,0x2a73252d4d0194a96072,0xdf90394bf203297dc0e5,0xaaa072954c0652a83352,0x5699296ac88c8d5666a5,0xfe80ca5fa66a5aba2723,0x66a5bfccd4b7f40e52,0x8cd4b80c4e470188c8e,0x930ea2b1aaca56266a5c,0xfd54255fa984abead295,0x633a9ac29529582fea6a,0x925455aa428ab418d456,0x48252b74c50d6e32a7ad,0x1953d752294ae535435c,0x294ed20129d99c28bb3,0x529db40253b53c50f6b,0x2693a77f4c74efd98e9e,0xca760fda8e9e9549d3d,0xe95ec60729d899a97b08,0x753d48dea7a93352f64f,0xea3ac355275afe95ea0d,0x4af5e6aa4ebcd353d73f,0x94efa0729d5c0653aa7f]
private def g63D6Page38 : Array Nat := #[0x4be040e53bf3352f7d01,0x57b735d4f7037a9ee0cd,0x277a69a9ef0d549ddbfa,0x4eea0329dcbfa57bd355,0x1e2d4a8bc5a8d178b039,0x3c1a94af82fea8f15fb5,0x7870b98f0aa52be14226,0xf4ea12bea19a97c47fcc,0xe73f6a3d3a9517a6fd98,0xd07f4af9e66a5f3a1325,0xa266a5f49fd2be942e4b,0x1e152be38fea7c733517,0x59ca8bca7f4af8c73a9f,0xbd54af97a995f2d7d4be,0x872a2f30e353e59ca97c,0x61325e43f2a3cd7f4af9,0x40e539780ca72d0b92f2,0x3352f330b92e661325cc,0x394f5a0329ea99a979a,0xcd4bec42e4bd884c97af,0xe539d3252f390194e6c,0x9c8f4064a5e7e2323cf4,0x394f6cc94bed40653d98,0x723ef19297dd88c8fb90,0xe4ba33252f450992e862,0xc8f4c64a5e962323d242,0x92f84c94bf04264bdf89,0x23f219297e388c8fc50b,0x16801d002d0032000227,0x17002b004e808e00fe0,0x98138023803f807000cc,0x6900cc018c02fe05a40a]
private def g63D6Page39 : Array Nat := #[0x42007ec0f001cb03620,0x253048c08d81158220,0xa20140027804e009a013,0x5600aa0150029805200,0xc02f005d00b8016c02b8,0xc8018c031006100c0017,0x6900d0019c033006500,0x9037006d00d801ac0350,0xee81d903aa07440e681c,0x7fa0fd41eb83ca07840,0xd842d083a10542068405,0x238243046d08ca114021,0x9b8131825884a5092c1,0x805200a26141c27f84f1,0x5d02b6055c0a9814e029,0xb7216982cc85890af81,0x85f90be217a42eb05c1,0x95032606440c6c185430,0xd101a00339066a0cb81,0x506c20d741ac83520696,0xc4038186f60dd01b6436,0xe941cd039607200e301,0x507820ef41dac3ae8755,0xf243dd87b30f341e483c,0xfee1fbc3f087d90fa21,0x58863108820a840e8815,0x29c449088310f621cc43,0x11b8235046288b7115e2,0xf0916121223ec47988eb,0x5584a70946127c24d848,0x135c26784c1897b12d42,0x209dc13a827304df09b6]
private def g63D6Page40 : Array Nat := #[0x88850a0a0c13f827b04f,0x14b029405228a3d14642,0xe0a8c150229d85370a63,0xb8456c8acc157c2ab054,0x16322c1c57f8af115d22,0xa0b46167c2cc45948b21,0xeec5cf8b7e16e02da05a,0x17fe2fc45f48bd717922,0x70c33185630786078c07,0x1fc63b8c6f18ce317c62,0x197632cc6530c9819203,0x50d1b19f6337c6688cc9,0x5706aa0d461a7c34d869,0x1b1236046bc8d711ac83,0xf0db61b5c36986cf0d96,0x7b06ef0dd61b9c37186d,0x1c4838707070e021be83,0x48e611ca4390c71d8e33,0xa9474e8e8e1d0039c473,0x1dce3b647650ebb1d663,0x8f141e183bfc77b8eef,0xd4c7a58f3e1e623ca479,0x1f0e3dfc7b98f6b1eb63,0x20fbc1f683e947ce8f8f,0x308020fe81fb43f487e,0x20a440e4815102220284,0x2109c211c421883f1076,0x36886610c4217842d085,0x2242446488890fb21d24,0xf1150229045008989129,0x6308c0917922e245988a,0x237a46d48d5119f232e4]
private def g63D6Page41 : Array Nat := #[0xc91f123d2476c8e811c8,0x89c90e1214241248048f,0x24cc4948922123c245e4,0x892a925384a3893b126e,0xbc896d92d3258e4afc95,0x268e4cfc991130725fe4,0x9138426f84dac9b1935b,0xf5c9e493b5274e4e7c9c,0x28184ff49fa93ed27ca4,0x31439286250a4a0e1414,0x1b8a33145e28ac5138a2,0x29445250a46147e28ec5,0xe14f429bc533ca6014b1,0x4a8a9115172a1e541ca7,0x2ac05560aa8153a2a645,0x1159a2b1855f8abb1568,0x788ae615c42b7056a8ad,0x2c30582caff15f22bd45,0xd16722cd45938b1b962f,0xac0b54169c2d1e5a1cb3,0x2db65b40b6416c02d705,0x717032df65bccb7596e3,0xd00b9c17302e425c58b8,0x2ed65d8cbad97532e905,0xf17962f1c5e18bbf1773,0xfb0bf097c52f6c5e98bc,0x30286030c0217fc2fe85,0xd185230946108c1d1823,0x228c41187530d46188c2,0x316a62a8c51189a31246,0xc18e331b66334c6298bd,0x534c9b19223234643cc7]
private def g63D6Page42 : Array Nat := #[0x3316660ccb6195d32aa6,0xd99b33356668cccd9993,0x78cced99d33396670ccd,0x3416680ccfd99f333d66,0xd9a333456688cd0d9a13,0x98cd2d9a533496690cd1,0x35166a0cd3d9a7334d66,0x99ac4356e6aa0d4d9a93,0xc44d819af635dc6b98d6,0x36b86d24da09b2e36326,0x41ba037306e04db61b64,0xfa4de91bca377a6ed4dd,0x38327044e009bf937e26,0xe1c5438987110e189c29,0x238e421c7c38e47198e2,0x39987310e569c9e392c7,0xf1cf439d87390e6e1cd4,0x4a0e8f9d173a1e7418e7,0x3aa07520ea01d383a607,0x1d783ae075a0eb01d58,0x6a4ed09d983b207620ec,0x3ba6772cee09db93b627,0x49e013be677acef19ddb,0x8e4f189e273c3e784cf0,0x3cce797cf289e493c827,0xf1eb63d4e7a5cf439e77,0xbf0f769edd3d9c7b18f5,0x3e747cc4f949f203e087,0xe1f743ed67d8cfab9f46,0xea4fd09f993f227e20fb,0x3fb67f4cfe31fbe3f6c7,0x6a0053ffa7fd4ff59fe3]
private def g63D6Page43 : Array Nat := #[0x11501ea0354058805500,0x41108201031a05b409a8,0xf20b6415c829904f2094,0x39906f20d6419c831905,0x4220841d07fa0f741dc8,0x2138426084a10902118,0x5a50b0a15842a085210a,0x432486290c0a17942e28,0x8a1c9437a86d50d4a19a,0x7e50f8a1e943c287650e,0x44468869109220a44028,0xa224c448688ed119a22b,0xa0113c226c44c8897112,0x45508a8114c229045108,0x522d945a28b25160a2b9,0xc9118c231046028bc917,0x469c8d1519ea33446588,0x4238046f08dc11b1a35b,0xed51d6a3a547388e511c,0x47ba8f551e6a3c5477a8,0x9240a47fc8fd91f6a3e5,0xed219242a4844906920,0x48c89171229a44b48869,0xa248c490891f123a246c,0x2f925b24ad494a927124,0x49ce937926b24ce498c9,0xda5134a1693fd27ba4ef,0x51129da5334a56948d28,0x4ada95952aea5554a989,0x3a59e4b1c96192bea575,0x74d2e5a5c34b7696cd2d,0x4c1498092fd25f24bd49]
private def g63D6Page44 : Array Nat := #[0xf26364c5c989930f2616,0x9c133426604ca6991931,0x4d309a4134426804cf09,0x426c04d709ac135426a0,0xbc137426e04db09b4136,0x4e389c4138427004df09,0x1a75b4e969d0d399a724,0xebd3d3a79f4f049de93b,0x4fee9fbd3efa7c84f6e9,0xea8335056a07d403a7ff,0x22943a285c50a8a11541,0x5178a2cd455a8a25134a,0xaa8e651bca35946628c4,0x49948f29165218a3f547,0x52b0a5414a02936525ca,0x4a98152f2a5c54b4a960,0x70d4dda9a35332a6454c,0x53eca7954eea9d45398a,0x7aa27543ea85d507aa07,0x99552eaa55548ca8f951,0x5520aa1d53faa7754daa,0x12aba5560aaa15502a98,0xbb15722adb55a6ab2956,0x562cac35582aafc55e8a,0x32b3e566cacb95932b1e,0xe095bd2b6e56c2ad495a,0x5772aec15d42b9f572ea,0x6abe557baaf455e4abc1,0x9d60fac175816b00d5f,0x58aeb13d623ac3f585eb,0x62c8058f0b1bd633ac5f,0x2d5656aca45938b25164]
private def g63D6Page45 : Array Nat := #[0x59bcb3596672cc6597cb,0xd2d115a12b3e96772ce6,0x50d69dad335a56b48968,0x5adeb59d6adad535a96b,0x2d985b20b6216c02d77,0x7216e02db85b60b6a16d,0x5be0b7a16f02dd85ba0b,0x4ae185c20b8217002df8,0x95d727ae475c7eb8dd71,0x5cfeb9dd737ae675cbeb,0x7aea75d3eba5d747ae87,0xb7576aaec95d7ebadd75,0x5e0cbbf977aaeed5dcab,0xbaf2f5e4ebc7d78baf0f,0xd817abaf4f5e8ebcfd79,0x5f22be057bc2f705ed0b,0x1afb95f62bea57d0af99,0xfc57f42fe05faebf3d7e,0x6042c065808b0095ff2b,0x305860a0c10181c3029,0x229840b07960e2c1a183,0x6164c2a9851309a6124c,0x2b0db61a6c32986130ba,0x43988330fe61eac3b587,0x626ec4bd893b11f622cc,0x5316162b2c5458a43140,0x64d8c5b18262f4c5c98b,0x6396c70d8dbb1aa6336c,0x6320463f8c7d18f631e0,0x91191e322c6438c85190,0x64f2c9b5930b255649ac,0x532a16532ca45944b281]
private def g63D6Page46 : Array Nat := #[0xb4996532c26574cac995,0x6612cbe5978b2e365b6c,0xf3336665ccc8998d3311,0xda19afb357669ecd1d99,0x672ace359c0337866e0c,0x933ca6784cee99d933a2,0xfe99f933ea67c4cf699e,0x6846d06da09340a6804c,0xcb4516890d101a1c3430,0x209a3d347268d2d185a2,0x6954d289a4d34926914d,0xd34d26994d309a5d34b2,0x419a7f34f669d4d389a6,0x6a64d4a9a8f35166a1cd,0x435606aacd529aa1353a,0x641ac435806af0d5c1ab,0x6b7cd6d9ad735a66b3cd,0x9b5e76bbed759ae735c6,0x875b0ab60d6c0ad7f5af,0x6c8ad8f5b1ab62d6c4ad,0xe36746ccad975b2ab64d,0xa91b4e36946d18da11b3,0x6d9adb15b5e36b46d58d,0x236f66ddcdb95b6eb6d5,0xccdb95b7236e36dc31b8,0x6edcdd99bacb74a6e84d,0x2b79d6f2ade35bbf3776,0xfbdbefb7d76f8cded5bd,0x7050e081c0c38076feed,0xab86670bce139c233830,0x2e5c51b89b7118e211c3,0x71c6e36dc69b8ca7184e]
private def g63D6Page47 : Array Nat := #[0xab90d720ae3f5c7a38ec,0x535ca2b93d725ae495c8,0x72ece5b9cb3395e72aae,0xeb9b57358e655cc3397e,0x7e5cf539d5739ae715cd,0x7444e865d08ba097402e,0x9ba4b7486e8edd19ba2a,0x9edd39ba6b74c6e96dd2,0x754aea71d4a3a8c7508e,0xabacd758aeaf5d5abaad,0xbfdd7b3aee75caeb75d6,0x764eec7dd8bbb0f760ee,0xc3b50768eecfdd9bbb2f,0xe05dbcbb7176d0ed81da,0x7752ee85dccbb917712e,0x23bdc779aef15ddcbbb1,0x81e0c3c107800efd1df,0x789ef11de1fbc377850f,0x3bc7f78eef1bde33bc5f,0x2bde53bc9f792ef23de4,0x79b2f345e64bcc17972f,0xabd0d7a0af3f5e7abce1,0x555ea23d337a56f475e8,0x7b08f5f1eba3d6c7ac8f,0x1bdd77b9af715ed0bd8c,0x875f07be077bfef7cdef,0x7c92f8fdf1bbe2e7c4cf,0xabe817cf2f9a9f2cbe51,0xb19f5f3eb67d5cfa75f4,0x7e16fbb5f72bed67d9cf,0x63f647eb8fd41fa43f2a,0xe79fc83f887f00fde1fb]
private def g63D6Page48 : Array Nat := #[0x7fb6ff29fe13fb47f58f,0xb4028802effe5ff5bfe3,0x19202e40548099011201,0x813d025a047407a80d90,0xa40cc818902da05740a6,0x48608841088201037206,0x8295050609cc13182530,0x4c17a82e5058e0adc152,0x6ca0d541a1833306460c,0x83b7074e0e5c1c383770,0x94209840307d60f5c1e3,0x8ee119c22b8447086a10,0x84d5098a129c24b84870,0x1429a85230a26140c279,0xb2e161c2bb85670aaa15,0x85e70bae171c2db85a70,0x1c31b86270c2e181c2fb,0xd2e1a1c33b86670cae19,0x86e70dae1b1c35b86a70,0xe43ac87490e4e1c5c37b,0xfd21f643d487990f121d,0x886910b2212441488090,0x6446488b911522264444,0x272249448a890111d223,0x898b12f625ac4ac89491,0xbc4ef89cf137a26b44ce,0x48628cc5118a0f13fe27,0x8a97150e29d45328a531,0xf45748ad915922ae4553,0x69a2cf45968b1d161a2b,0x8bc117562e445c08b671,0x746268c3d183a2ff45f6]
private def g63D6Page49 : Array Nat := #[0x992329c64b8c7f18da31,0x8d231a26340c6798cdb1,0x3c6bf8d6f1abe351469a,0xbd237646e48daf1b3e36,0x8e391c5238647048df91,0x647448e791cd23964724,0xdd23b647648eb91d523a,0x8f391e523c647848ef91,0x647c48f791ed23d647a4,0xff23fa47ec8fc91f523e,0xe300a00240a480c90091,0x1d05900a0040ca580b18,0x61b318031cab9743063,0x82f03e02ca1a3c08601c,0x348ea3c09a807c630c8b,0x9e5d02e04053015c89a4,0x14a100d198100298f91,0xda8f517412d47927282,0x1a851813a8c419432600,0x932744ccad91b196d8d1,0x40c228203ab2a6850281,0x1cc979636c690045199,0x8c9d813688110dc97a17,0x3119b28e9a0c5a6b1c81,0x883160b48c04863009d8,0xc3581e0d61ac847201ab,0x9e32d11960306a90c5bd,0x58a04a8858ef1c91bc76,0x4808cd2d47e48d822394,0x30521308083827041c23,0xf912a3644089e15c1482,0x38a2746d2593b4660d19]
private def g63D6Page50 : Array Nat := #[0x27a8948aa0e22c826a0d,0x69b050dd683010b8db11,0x20c2ee216d96ee213683,0x4db623215702ae055c0e,0xeb7b5913f80d6428f62,0x42ff4102dcd83f70cd83,0xd07d61321321da08bfd0,0x66c16dea6a317f41020f,0xb0d5864e8580b0193a1d,0xa,0x3a3b84000,0x0,0x2a00dcf65000000000,0x288c2458400000000000,0x46c3764400000000014c,0x358870600ef18247dc1,0x77ea085ed05643568400,0xb42da0d90804302afb82,0x33a1b9c1b4b82001,0x7040098d8a2c25743161,0xcb2e30400000098d8a98,0x2b6100000086043be346,0x2b61ad86b6100ad840,0xa0ed073615702ae04000,0x14840e8a200b210000d,0x63910000000019c0eb02,0x2006b02000001ac0804f,0x84e320e0e2c20009eb9b,0x60bcd08000000063e054,0x5da100f3429b080003bc,0x6d4d10022c34c08000,0xc1804dd0a5c608000000]
private def g63D6Page51 : Array Nat := #[0xd840002f7041ce0,0xe8436100bba1bba10000,0x840290d2100a42014870,0xed877e42c3a1c1c1a434,0x13f210066c2000000702,0x8fa62a6040268200000,0xbbfda41bbce47611b610,0x6b0201bda126c2db0,0xdd0bdc8ec1804d059c08,0x4361001ba1000000000,0x59b255186c201ac0804d,0x40002c86ad0f39088c2,0x6820000003410000c6,0x4d840000000000000000,0x75a1008d86c8658100,0x361170200012e065c080,0x28e041c08026c2002e05,0x341001a0800000430,0x908015d080000d046820,0x6100008702012c080001,0x810000de27344ad8402b,0xd6299794e3062e04021,0xdba10086040000023f,0xc531e74c42e069810000,0xb6100000702000000019,0x69080521a42000148402,0x15b0d2100a420148,0x81009a08052100a42000,0x4d8531a58c00001960a9,0xe0d100590806b0201b41,0x3f07a0fdc8ec18075846,0x61001ba100005b541002]
private def g63D6Page52 : Array Nat := #[0x86c36d505ac0804d043,0x341000007020000011b,0x682000,0x38107030685361004d84,0x8000521009b42881c0c,0x10000009b42880000029,0x1960400025814d840136,0xd586c8400006f2a200b2,0x168e2e5510015c1a2ab0,0xb219a0804d040003e99,0x301000000000,0x10000009884c04018080,0x1808000000030,0x603a6d8947310bce8400,0x7ce21cc420000000000,0x2ac2c0400000000000,0x7302000000c040000000,0xa0801808f9c435e62180,0x7c4398840001bdf10f9c,0x6f,0x0,0x0,0xcc425a0800000000000,0xc0ad0400003ab14c425a,0x86504001d5897988601c,0x100006c4ac6ae4820000,0xd0d58c02ac20156,0x6cec401db8201d3820,0x10100407505010000,0xd385458684,0x8000004010100,0x0]
private def g63D6Page53 : Array Nat := #[0x2020000000001000,0x806a0a02016c0800000,0xfdd0805b02000000008,0x2dc0fae09dd09dd,0x30cea300a343f3838e04,0x8019080f04c84020001f,0x32c2000000013210000,0x80800000658400,0x16c200000001cb3b4400,0x101d410043a86d180,0x40000000000000000,0x800,0x40000020000000001000,0x128201283a68,0x400000200000,0x941000000000080,0x2000000001bc10000000,0x94100a343ae0400478,0xcb080658402000100,0x100941000,0x2504000200000000,0x80000000400000,0x20001000000000000,0x4a080000000400000000,0x10000800000000000,0x8050e84000200000000,0x32d6d10000000059,0x84000000000002c84000,0xcb0e5,0x0,0xd0c9a100941000000000,0x68c018f2d10025d08025]
private def g63D6Page54 : Array Nat := #[0xd53a225e080000000d79,0x190a5e15100000029d0f,0xa20b53a2002644008080,0x80004021707ec2,0x1019702012e04000101,0x100005ba1404000000,0x15e75120200000000000,0x1ef04e7820001000080,0x18e04031c0800000000,0x80002020000,0x800040001010,0x4000000000000020001,0x2ba208025046834c8a5,0x12820000000100008,0x4e08000004a080013744,0x94100008000000000004,0x20001000000,0x4000201a6865040000,0x80004a0800000000000,0x0,0x20000000000000000000,0x6c3384,0x0,0x4000200000001a82808,0x8000000000000000000,0xb742010000000,0x200010000806a0a02000,0xdc100c702000000011b8,0x20000010000008,0x808000400000000000,0x8000000040000000200,0x400000002000001000]
private def g63D6Page55 : Array Nat := #[0x7441004a08d069910000,0x43a10000000000009415,0x128328264200010043a1,0x2000000000,0x2011382005b0800040,0x80000000400025040,0x247072c20196100000,0x0,0x1000000cb0800040,0x2000,0x2504000000000000000,0x40000000250400000000,0xd8100000000000040750,0x8000400000000000002,0x8099,0x37020000000000,0x1000000000000,0x1b81002d84000200,0x22c36e0402dc080,0x507832b820000016e04,0x49e0b1d08031d08022f,0x8403ee84012f6a200000,0x386751004da100c703b6,0x100008000004000,0x2000000d74200c74200,0xad9d84ee040000000000,0x1b685537040000000001,0x400020000000,0x800000000000,0x2000000000000000001,0x400,0x100000000800]
private def g63D6Page56 : Array Nat := #[0xd7020164200000000000,0x1000000eba1b21dba100,0x35d08000006b8,0x808000000000000,0x19e0c400000,0xbb42abc151e08016c2,0x53edf088e28200000000,0x1909dd0ea0a020000,0x20000808000400036c08,0xa782010d70401b685978,0x6b4601ce040000000001,0xce04fd932a0dfb200d7,0xb61000000d4100003210,0x80002f50800b6100b604,0x4b6188b101579d465b0,0xb2d88b610000000000b6,0xb6040000000000,0x113c10000000db8da4,0x4039c080004000200000,0x40002000001ce0,0x4000201a828080000000,0x4039c080000000000000,0x4000002000001ce0,0x0,0x0,0x8de0804ce080000000,0xc100d3d2a200000099c1,0x9dc10000a1c1a1c19d,0x4040101d410000000000,0x40000020000010000,0x40002000000808000000,0x10100000000800000]
private def g63D6Page57 : Array Nat := #[0x4270200cb0e584000000,0x29706970403ec8a2a,0x6420195e08019080400,0x6584000200000,0xcb0800,0x0,0x0,0x6ba1000000]
def g63D6 := limbs80 #[g63D6Page0,g63D6Page1,g63D6Page2,g63D6Page3,g63D6Page4,g63D6Page5,g63D6Page6,g63D6Page7,g63D6Page8,g63D6Page9,g63D6Page10,g63D6Page11,g63D6Page12,g63D6Page13,g63D6Page14,g63D6Page15,g63D6Page16,g63D6Page17,g63D6Page18,g63D6Page19,g63D6Page20,g63D6Page21,g63D6Page22,g63D6Page23,g63D6Page24,g63D6Page25,g63D6Page26,g63D6Page27,g63D6Page28,g63D6Page29,g63D6Page30,g63D6Page31,g63D6Page32,g63D6Page33,g63D6Page34,g63D6Page35,g63D6Page36,g63D6Page37,g63D6Page38,g63D6Page39,g63D6Page40,g63D6Page41,g63D6Page42,g63D6Page43,g63D6Page44,g63D6Page45,g63D6Page46,g63D6Page47,g63D6Page48,g63D6Page49,g63D6Page50,g63D6Page51,g63D6Page52,g63D6Page53,g63D6Page54,g63D6Page55,g63D6Page56,g63D6Page57]
private def g63H6Page0 : Array Nat := #[0x10000020000000810020,0x42040101800114003041,0x18405440,0x9300000000715f00000,0xb,0x0,0x0,0x0,0x0,0xa0440,0x0,0x0,0x0,0x0,0x0,0xd14100000,0x0,0x0,0x412f0,0x0,0x0,0x0,0x90780000000000000,0x840000c05ce0ea00000,0x6047000000001,0x215b00000,0x1100000000000,0x4e00000000000060ee0,0x7,0x80aa000000000,0x0,0x5a00000000000000000]
private def g63H6Page1 : Array Nat := #[0xe,0x51000000000000c0c60,0x411000002,0x0,0x0,0x0,0x11d00000000000000000,0x3,0x107f0000000000000,0xe035000091580,0x0,0x0,0x3104000000000,0xb12d0,0x0,0x0,0x210500000,0x0,0xf0eb000000000,0x649e0000000000000,0x0,0x7031000000000,0x0,0x0,0x7e20593114a16d00000,0xa,0xb900000000000000000,0xf,0x0,0x0,0x308a000000000,0x6700000000000000000]
private def g63H6Page2 : Array Nat := #[0x60870000000700005,0x60ba913f00000,0x0,0x0,0x100ff04c00000,0x10f00000000000000000,0x1,0x0,0x0,0x0,0x0,0x98304f0000000000000,0x2,0x0,0x0,0xc1560000000000000,0x0,0x0,0x1230000000000000,0x0,0x301d413a10190,0x0,0x0,0x0,0x705e00000,0x0,0x0,0x1350000e037000000000,0x9,0xd0fa0000000060490,0xb04d00000000aad00,0xf0f0000000000]
private def g63H6Page3 : Array Nat := #[0x0,0x10da3160000000000,0xd02c0000000000000,0x0,0x1720000213e000000000,0xb,0x0,0x0,0x0,0x0,0xf07a0000000000000,0x0,0x0,0x0,0x0,0xe0d60,0x68e1390000000000000,0x54400000000000000007,0xa,0x0,0x0,0x41900000000000000000,0x13b306b0000000000003,0x414000000000000a01cb,0x60064,0x0,0x0,0x9014000000000,0x0,0xa14c000000000,0x0,0x0]
private def g63H6Page4 : Array Nat := #[0x0,0x0,0x0,0x20f5000020fd00000,0x71320,0x0,0x130000000000000e0e80,0x90f960dd00004,0x0,0x53e00000000000000000,0xe,0x0,0xae00000000000000000,0xf02e710d0000d,0x0,0x0,0x30edb00500000,0x0,0xd070000000000,0x0,0x412500000,0x0,0x0,0x0,0x903a000000000,0x0,0x0,0x0,0x0,0x2020000011060,0x0,0xb40000e03c000000000]
private def g63H6Page5 : Array Nat := #[0x2,0x0,0x0,0x0,0x0,0x703290610,0x0,0x0,0x0,0x0,0xd800000000000000000,0x5,0x0,0x0,0x0,0x0,0x0,0xc0a200000,0x0,0x83000070520,0x60f700000,0xca00000000000000000,0x5,0xe1180,0x0,0x0,0x60c20,0x0,0x0,0xa0c800000,0x0,0x0]
private def g63H6Page6 : Array Nat := #[0x0,0xf06260a400000,0x0,0x0,0x120000000000000d1220,0xe0890000f,0x0,0x50571013000000000,0x0,0x0,0x6129814a000000000,0x0,0x60630,0x51510,0x60b6000000000,0x8900e0000000000000,0xa,0x0,0x0,0x0,0x7bc026611a000000000,0x3,0x510890b80,0x0,0x11600000000000000000,0x0,0x0,0x3300000000000000000,0x3,0x90e70000f06900000,0x0,0x0]
private def g63H6Page7 : Array Nat := #[0x0,0x11020,0x0,0x0,0xff200d0000000080d00,0x7128000000000000c,0x0,0x90df000000000,0x0,0x50450000000000000,0x121000000cf000000000,0xd,0x111c0000b09500000,0x0,0x0,0x71520000000000000,0x205f60d40,0x0,0xb0a1780000000000000,0x8,0x0,0xb0cc0,0xf0fb00000,0xc0dc0000000000000,0x0,0x80b1000060a000000,0x0,0x12e00000000000000000,0x9,0x0,0x0,0x0]
private def g63H6Page8 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0xd04a00000,0xa03800000,0x7c00000000000000000,0x0,0x51700000000a09600000,0x61794,0x161000000000,0x0,0x0,0x806d0,0x0,0x0,0x15000000000000000000,0x806a00002,0xe01100000,0x0,0x0,0x0,0x712b0,0x5300000000000000000,0xa,0x0,0x0,0x0,0x0,0x0,0x0]
private def g63H6Page9 : Array Nat := #[0xe0a90000000000000,0x0,0xd0390000000000000,0xb2000010e4a0bd00000,0x21000000000000e0c77,0xe,0x0,0x0,0x0,0x0,0x0,0x101220d3000000000,0x0,0x0,0x0,0xc06000000,0x0,0x0,0x610a0000d0580,0x0,0x0,0x10ec0000000000000,0x0,0x9f00000000000000000,0x2,0x0,0x7064c1030,0xd900000000000000000,0xf,0x0,0x0,0x0]
private def g63H6Page10 : Array Nat := #[0x60f10,0xf300000000000000000,0x0,0xb0000,0x0,0x20e50,0x0,0x0,0x441800000,0x0,0xd0a10,0x30234094301b00000,0x0,0xc1480000000000000,0x9b00000000000000000,0x145d1670000000000004,0x90bb9,0x0,0x701800000,0x0,0x0,0x0,0xad00000000000000000,0x17e00001166000000002,0x5,0x0,0x0,0x0,0x0,0xaf40900000000000000,0x220000000000000000b,0x1060e3000000000000e]
private def g63H6Page11 : Array Nat := #[0x30ef00007,0x11300000000000000000,0x215900003,0x0,0x0,0x0,0x1074000000000,0x0,0xb0a60000000000000,0x0,0x6ea0090,0x17de17a0000b11b00000,0xa,0x0,0x82000000007163b16f0,0x4112000000002,0x0,0xc000000000000000000,0xd03600003,0x0,0xab0000000000000,0x0,0x0,0x0,0xc0480000000000000,0xc06c0,0x16900000000000040170,0x0,0x0,0x0,0x10460000000000000,0x0]
private def g63H6Page12 : Array Nat := #[0xd1530,0x0,0x3142d004000070430,0x0,0xf0fc0,0x13400000000000020410,0xe0715003000000002,0x8fe17400000000b0d20,0x7,0x50f80000000000000,0x915e0000000000000,0x0,0x0,0x60990,0x0,0x0,0x43e00000000000000000,0xb0ac0000e1540000a,0x31430000000000000,0x0,0x5500000000000000000,0xc,0x88f0240000000000000,0x0,0xb0a3000000000,0xc091514d0,0xcd0000a0c5000000000,0x0,0x0,0xf0020000000000000,0x0,0x0]
private def g63H6Page13 : Array Nat := #[0x60560,0x0,0xe0e00,0x0,0xd03d000000000,0xd100000000000000000,0x403b00002,0x0,0x0,0x0,0x0,0xa138000000000,0x71700,0x0,0x1470000f0fe000000000,0x9,0x51110,0xa14e0000000000000,0xa10b0000000000000,0x0,0x8081000000000,0xc028000000000,0x0,0x0,0x0,0x0,0x0,0xc400000000000000000,0x515000000000000d08d0,0xe,0xa0e600000,0x0]
private def g63H6Page14 : Array Nat := #[0x0,0x0,0xbf0000e02900000,0xd14f0,0xc16b0,0x0,0x40f200000,0x0,0x909d00000,0x0,0x0,0x0,0x80c300000,0x11f0042915c000000000,0xf,0x0,0x0,0x0,0x41010,0x0,0x0,0x0,0xa11e0000000000000,0xb03f8542000000000,0x0,0xb07d80d50,0x908b0000009e00000,0x0,0x0,0x175413c00000,0x401600000,0x6500000000d0f400000]
private def g63H6Page15 : Array Nat := #[0xe900003,0x0,0x0,0x0,0xa0b700000,0x0,0xc040000000000,0xb1760000000000000,0xde00000000000000000,0xc90000000000000000f,0xb1310000a,0x0,0x0,0x15000030b3000000000,0x9a20e10000214b201a6,0xc140000000007,0x311700000,0x0,0xa10c00000,0x812400000,0x30250,0x0,0x0,0x0,0x0,0x0,0x17300000000000000000,0x80000000000000f1158,0xb,0x0,0x0,0x0]
private def g63H6Page16 : Array Nat := #[0x0,0x0,0x0,0xa085000000000,0x0,0xa0d7000000000,0x0,0x0,0x808e00000,0xd17120db0,0xd0300,0x0,0x0,0xd0b5000000000,0x0,0x0,0x505d00000,0x50e20000000000000,0x760,0x41260,0xb1370000305000000,0x0,0xd1090000000000000,0x7146000000000,0x0,0xf0270,0x0,0x0,0xa00000000000000000,0x16200000000d,0x0,0x7177000000000]
private def g63H6Page17 : Array Nat := #[0x0,0x0,0x0,0x40ce0000000000000,0x0,0x903e00000,0x716e00000,0x0,0x0,0x0,0x0,0x0,0x100c0,0x0,0x16400000000000000000,0x6,0x0,0xe15700000,0x30a700000,0x0,0xc100000000000000000,0xe0a500005,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x715da066000000000,0x0]
private def g63H6Page18 : Array Nat := #[0x0,0x0,0x0,0x0,0x0,0x16a000000000000213d0,0x2,0x0,0x0,0x0,0x0,0x414900000,0x0,0x0,0x2f00000000000000000,0x8,0x0,0x602b000000000,0x0,0x515500000,0x30bc00000,0x0,0x0,0x0,0x0,0x417b000000000,0x2d00000000609200000,0x5,0x0,0x0,0xb0cb0,0x0]
private def g63H6Page19 : Array Nat := #[0x0,0xa15a0000000000000,0x0,0x9700000000316c00000,0x71650000000000008,0xf0be0000000000000,0x0,0x402a00000,0xe08c000010860,0xc1330,0x0,0x0,0xf05b0000000000000,0x0,0x0,0x0,0x0,0x79000000000000b0340,0xf1075,0xf1680,0x1f00000000000000000,0x11270000000000008,0x409c0,0x0,0x0,0x0,0x40540000000000000,0x0,0x17c00000000000000000,0x2,0x11900000000000000000,0x7]
private def g63H6Page20 : Array Nat := #[0x0,0xd10e000000000,0xc04b00000,0x0,0x4072612a00000,0x12c00000000000000000,0x5,0x20f60,0x0,0x0,0x0,0x75b001814400a810730,0xe1369492000000001,0x7700000000800b00000,0xa06f0000f,0x0,0x0,0x0,0x701e00000]
def g63H6 := limbs80 #[g63H6Page0,g63H6Page1,g63H6Page2,g63H6Page3,g63H6Page4,g63H6Page5,g63H6Page6,g63H6Page7,g63H6Page8,g63H6Page9,g63H6Page10,g63H6Page11,g63H6Page12,g63H6Page13,g63H6Page14,g63H6Page15,g63H6Page16,g63H6Page17,g63H6Page18,g63H6Page19,g63H6Page20]
private def g63D7Page0 : Array Nat := #[0x5d8540c810194540c810,0x618750c81061c650c810,0x5d9640c810215640c810,0xe1d640c8109d1640c810,0xe19740c8105d9740c810,0x215760c810211760c810,0xa11760c810611760c810,0xe11760c810a15760c810,0x5da640c8105d2640c810,0x9d2640c81061e640c810,0xe1e640c810a1e640c810,0x5da740c810e1e650c810,0x61e760c81061a740c810,0x5d853108105db540c810,0x5d9631081061c6510810,0xe1d63108109cd6310810,0x215761081020d7610810,0xa0d761081060d7610810,0xe0d7610810a157610810,0x61e63108105da6310810,0xa1e63108109ce6310810,0x61e7610810e1e6510810,0x61a73148105db5310810,0x61a721501061a7414810,0x21032440101503244010,0x59032440102143244010,0x61832440106103244010,0xa1032440109903244010,0xd503244010a183244010,0x2144244010dd83244010,0x60c424401058c4244010,0x98c42440106184244010]
private def g63D7Page1 : Array Nat := #[0xdd84244010a0c4244010,0x21132440101513244010,0x21d32440102153244010,0x99132440105913244010,0xdd93244010d513244010,0x14d4244010e193244010,0x21d424401020d4244010,0x989424401058d4244010,0xd4d424401098d4244010,0xe194244010dd94244010,0x59232440102156444010,0x992324401061a3244010,0xa123244010a0a3244010,0x58a4244010dda3244010,0x61a424401058e4244010,0xa0a424401098e4244010,0xd4e4244010a0e4244010,0x60e6244010dda4244010,0xa0e62440106126244010,0x60a6444010a126244010,0x14f4244010a0a6444010,0x61b424401058f4244010,0xa0f424401098f4244010,0x20b7644010ddb4244010,0x60b76440102137644010,0xa0b76440106137644010,0xe0b7644010a137644010,0x194544c810e137644010,0x1d4644c810dd8544c810,0xa1c654c810a1c644c810,0x210754c810618744c810,0xe10754c810218754c810]
private def g63D7Page2 : Array Nat := #[0x1d5644c810e18754c810,0x21d644c810215644c810,0x1d6644c810dd9644c810,0x21e654c810dda644c810,0xddb544c810997544c810,0x217764c810213764c810,0xa13764c810613764c810,0xe13764c810a17764c810,0xa1c6550810dd85350810,0xdd9635081021d6350810,0x98e625081058e6250810,0xdda6350810a0e6250810,0xddb535081021e6550810,0x217765081020f7650810,0xa0f765081060f7650810,0xe0f7650810a177650810,0x99073588105907358810,0x20963588101d16358810,0x215645881020d6458810,0x61263588101d26358810,0xa126358810a0a6358810,0xa0a645881060e6458810,0x2087559010a0e6458810,0xe187559010e087559010,0x61c648c8105d8548c810,0x20d648c81061c658c810,0x5d9648c810215648c810,0x211768c810e1d648c810,0x611768c810215768c810,0xa15768c810a11768c810,0x5da648c810e11768c810,0x192728c810e1e658c810]
private def g63D7Page3 : Array Nat := #[0x992728c810592728c810,0x5d853908105db548c810,0x58d629081061c6590810,0x211639081098d6290810,0xe1d63908105d96390810,0x215769081020d7690810,0xa0d769081060d7690810,0xe0d7690810a157690810,0x98e629081058e6290810,0xe1e65908105da6390810,0x58e729081018e7290810,0x5db539081098e7290810,0x215649881020d6498810,0x21173988109d16498810,0x5d173988105917398810,0x9d173988109917398810,0x5d2639881020d7498810,0x9d2639881060a6398810,0x5d26498810a0a6398810,0x60e649881060a6498810,0xa0e6498810a0a6498810,0x5d273988105927398810,0xa1273988109927398810,0x20d7299010a0e7498810,0x9cd72990105cd7299010,0x5d853d0810a0e7299010,0x20963d081061c65d0810,0xe1d63d08105d963d0810,0x21576d081020d76d0810,0xa0d76d081060d76d0810,0xe0d76d0810a1576d0810,0xe1e65d08105da63d0810]
private def g63D7Page4 : Array Nat := #[0x61a73d48105db53d0810,0x61a72d501061a74d4810,0x61c65084305d85408430,0x9d164084305d96408430,0x2117608430e1d6408430,0x61176084302157608430,0xa157608430a117608430,0x5da6408430e117608430,0x9d2640843061e6408430,0xe1e6508430a1e6408430,0x5db540843061e7608430,0xa1052144309975408430,0x61a711483061a7214430,0xdd8544843061a7414830,0x2107548430a1c6548430,0xe1075484302187548430,0x1d56448430e187548430,0xdd9644843021d6448430,0x59261484301d66148430,0x99261484306126148430,0x1d66448430a126148430,0x21e6548430dda6448430,0xddb54484309975448430,0x21776484302137648430,0xa1376484306137648430,0xe137648430a177648430,0x1d162584301c96258430,0x21162584302056258430,0x61262584301d26258430,0xa126258430a066258430,0x99071588305907158830,0xa0664588306066458830]
private def g63D7Page5 : Array Nat := #[0x5d85488430a0a6458830,0x591618843061c6588430,0x20964884309916188430,0xe1d64884305d96488430,0x21576884302117688430,0xa1176884306117688430,0xe117688430a157688430,0x99261884305926188430,0xe1e65884305da6488430,0x99271884305927188430,0x21162984305db5488430,0x9c962984305d16298430,0x21172984309d16298430,0x9d172984305d17298430,0x5d262984305ca6298430,0x61262984306066298430,0x9d262984309ca6298430,0xa126298430a066298430,0x2117198830a127298430,0x5d171988302157198830,0x9d171988309917198830,0x60a64988302057498830,0x99271988305d27198830,0xa067498830a127198830,0x61c65c84305d854c8430,0x5d964c843020564c8430,0x21176c8430e1d64c8430,0x61176c843021576c8430,0xa1576c8430a1176c8430,0x5da64c8430e1176c8430,0x5db54c8430e1e65c8430,0x61a71d483061a72d4430]
private def g63D7Page6 : Array Nat := #[0x194540c91061a74d4830,0xe1c650c9109d8540c910,0x219740c910a18750c910,0x5d2700c9109d9740c910,0x9c6700c910612700c910,0xa12700c9109d2700c910,0x212760c9109da740c910,0x612760c910216760c910,0xa16760c910a12760c910,0x9db540c910e12760c910,0xa1a7414910a1a7314910,0x194544c910a1a7215110,0x1d4644c9101d8544c910,0x210754c91021c654c910,0xe10754c910218754c910,0x214764c910210764c910,0xa10764c910610764c910,0xe10764c910a14764c910,0x19453509101db544c910,0x21c65509101d85350910,0x214765091020c7650910,0xa0c765091060c7650910,0xe0c7650910a147650910,0x9d8548c9101db5350910,0x192728c910e1c658c910,0x212768c910a1a728c910,0x612768c910216768c910,0xa16768c910a12768c910,0x9db548c910e12768c910,0xe1c65909109d85390910,0xa1a729091018e7290910,0x216769091020e7690910]
private def g63D7Page7 : Array Nat := #[0xa0e769091060e7690910,0xe0e7690910a167690910,0x19453d09109db5390910,0xe1c65d09109d853d0910,0x21676d091020e76d0910,0xa0e76d091060e76d0910,0xe0e76d0910a1676d0910,0xa1a73d49109db53d0910,0xa1a72d5110a1a74d4910,0xa1a7214530a105214530,0xa1a7414930a1a7114930,0x60871195301c87119530,0x6047219530a087119530,0xa0472195306107219530,0x1945448530a107219530,0x1d464485301d85448530,0x21c65485302106548530,0x2107648530e106548530,0x61076485302147648530,0xa147648530a107648530,0x1975448530e107648530,0x9d854885301db5448530,0xe1065885302106588530,0x1927188530e1c6588530,0xa1a71885301967188530,0x21276885301967488530,0x61276885302167688530,0xa167688530a127688530,0x9db5488530e127688530,0x9d854c853019454c8530,0xe1065c853021065c8530,0x19674c8530e1c65c8530]
private def g63D7Page8 : Array Nat := #[0x21676c853021276c8530,0xa1276c853061276c8530,0xe1276c8530a1676c8530,0xa1a72d45309db54c8530,0xa1a74d4930a1a71d4930,0x994540ca105d8540ca10,0x5d1700ca10618750ca10,0x205740ca109d1700ca10,0x981740ca105d9740ca10,0x211760ca10e19740ca10,0x611760ca10215760ca10,0xa15760ca10a11760ca10,0xe1e650ca10e11760ca10,0x9d2700ca105d2700ca10,0x982740ca105da740ca10,0x61a7314a105db540ca10,0x61b4314a1061a7414a10,0x61a7214e109974314a10,0x61a721521061a7414e10,0x994544ca1061a7315210,0x210754ca10dd8544ca10,0xe18754ca10e10754ca10,0x21e654ca101d6644ca10,0x213764ca10ddb544ca10,0x613764ca10217764ca10,0xa17764ca10a13764ca10,0x5d8548ca10e13764ca10,0x215768ca10211768ca10,0xa11768ca10611768ca10,0xe11768ca10a15768ca10,0x61a728ca10e1e658ca10,0x5db548ca10992728ca10]
private def g63D7Page9 : Array Nat := #[0x20d7690a105d85390a10,0x60d7690a102157690a10,0xa157690a10a0d7690a10,0xe1e6590a10e0d7690a10,0x9975390a105db5390a10,0x21532982102113298210,0x61e3298210e1d3298210,0xa123298210a0a3298210,0xa0a429821061e4298210,0x61f4298210a0e4298210,0x5d854cca10a0f4298210,0x21576cca1021176cca10,0xa1176cca1061176cca10,0xe1176cca10a1576cca10,0x5db54cca10e1e65cca10,0x20d76d0a105d853d0a10,0x60d76d0a1021576d0a10,0xa1576d0a10a0d76d0a10,0xe1e65d0a10e0d76d0a10,0x20976d0e105db53d0a10,0x60976d0e1021576d0e10,0xa1576d0e10a0976d0e10,0xe1e65d0e10e0976d0e10,0x61a74d4a1061a73d4a10,0x61a72d4e1061b43d4a10,0x61a72d521061a74d4e10,0x61a721463061a73d5210,0x61a7114a3061a7414630,0x61a711523061a7414a30,0x5d8548863061a7215230,0x21576886302117688630,0xa1176886306117688630]
private def g63D7Page10 : Array Nat := #[0xe117688630a157688630,0x5db5488630e1e6588630,0xa06219823061e2198230,0x61f2198230a122198230,0x5d854c8630a132198230,0x21576c863021176c8630,0xa1176c863061176c8630,0xe1176c8630a1576c8630,0x5db54c8630e1e65c8630,0x99452d06305d852d0630,0x21576d063020976d0630,0xa0976d063060976d0630,0xe0976d0630a1576d0630,0x5db52d0630e1e65d0630,0x61a74d463061a72d4630,0x61a74d4a3061a71d4a30,0x61a72d523061a71d5230,0xf2f24fc7f8f917e1fc1f,0xf69e53ba3f43e7e4df97,0xb7d5fabd572a7d3fa7d4,0xd9fb3b66ebed7caf75de,0xebb96f6dddb9b6f6bed5,0x3f7f2fcdf8be97b2f5dd,0x97327e3fc7b8ef1be2fc,0xb3ee7ccf79e33be6fcbf,0xf6bdd79aef5beafd3f9f,0xfdf9be37a6ecdb9b3f5,0xe79cef9bf2fe3fc778df,0x1dbbb675eebbd3f9f73d,0xf3dc7b3f5be77cdf7cef,0xb06419960c7fc7f4fd9e,0x812596ec2206660380cc]
private def g63D7Page11 : Array Nat := #[0xe27866583b074c0920c9,0x86f074c0a40c98149b10,0x8ec35961c06b2c3a8d65,0x1f007303c8d65876254a,0xf38aa511e154a0fc0095,0x397ec30610e850c0052a,0x668c950ce250819bf618,0xd9fb0c1b09e60337ec30,0xa096583171bb06225980,0x7304b868fe860d1fb0c1,0xee3760ddfd0c1bbf6183,0x9c3301d382603a12cb06,0xbf2503571cc074e2980e,0x7fca06afe940d5fb281a,0xc85109fd2a1abf25435,0xc10e2443214487043885,0x821c46464a88d0c85119,0xfc308f0c8511c4930233,0x37610c4d3023b821c477,0xf2822432504412cb086e,0xa6049704c0930f961121,0xca08ae094115c12e2538,0x95115c72822b8a504570,0xec2c38e5845714a88ae0,0x54554e498aa2596161c6,0xb0b2259815c4f302aa32,0x8169c3302d096585971b,0x1e3f6183c8b41878e39,0x840304b87a25980fc4f3,0x82e0981044b2c2038dd,0x13dc73020b8a604170cc,0x28b821c4b86428971a98]
private def g63D7Page12 : Array Nat := #[0x50124c09ce087139c10e,0x982698141c10e283fe18,0x49c13029096584c71bb0,0x6b824c4d704b8a6e2981,0xd71c989ae293135c3262,0x6e396135c52a26b82544,0x44b2c2fb8dd85fbab18b,0x3f6185c4c4a0b90e8518,0x71bb0c025981784f302e,0xe398189c330310965860,0x2d0635282486a87428d2,0x8dd86d12cc0d827981aa,0x1cc0dce1981b84b2c36b,0xc92150c12e321825c637,0xb04379825c6787c90a90,0x20c6f31490df5e821beb,0x420de62931bdc50637b8,0x961bcc52837b8a106f70,0x439982507130498e33d,0x4c7371418e662921cebf,0xa0e6e2841cdc1083998a,0x21c0c5283a98a4c75314,0x83855a1070aac20e0629,0x87430490e53d961c0c52,0xec62941d2af083a18a4,0x18592a008b65c003149,0xb2bdd80456bb008c485,0xd164a818b1840295d2a,0x102e951e05d2e3bace10,0x5592a3d2be6079164b9,0xe2be608557bb10408982,0x7564a8f6ac951f0112a3]
private def g63D7Page13 : Array Nat := #[0xe2d961f5590c3eaba548,0x56308450b6587f57c30f,0x8ba548f174a91ab38423,0x2cc18205982fc5d2a5f,0xb5762cd7524588b254b0,0x63085baba54be56bb168,0xb2541b59c21742c952e5,0x64a844b5830815d2a150,0x297254612e4a2de0c231,0xf064ead60c9a574a9303,0x65cc619cb98a74943156,0xcb9a23397340e928680c,0x7631c0b306b01660d418,0x666ad60cca574a9a6b1,0xcf8574a9feb9763d56f,0xaa04ac950b96f067dad6,0x82980d30512e1d0a3564,0xa500c248a0034b952059,0xa402cc1420798280592,0x958ac972940d2e522c1d,0x3a8592a7501660e3034b,0x6c8165cd802cc1d80798,0xad234a15a05973a55f2e,0x122e922bc5b2c570b658,0x47d2cc50f259879f433,0x7ac6118d574ab062f976,0x9164bb2eb384640592ac,0x6ae956695f30ccc8e519,0x45d2ccdab2199b274833,0x8b255a058c233c2e9667,0x574ab6005986c56708d0,0x2c976956708db2c611b3]
private def g63D7Page14 : Array Nat := #[0x6b06d40ea45a8574ab4e,0x1661bc5bc1b562c956a9,0xbc1b82b5836f95d2add8,0x5837215d2ae38be5dc55,0xb2f252de0dcb164ab94b,0x65e4f02cbc9caf9792c0,0xcbca805979480b2f2881,0x968387f2d06982460d02,0x2d0d8fe5a1a3048c343d,0x621d5ebb41e2f9782c7b,0x242cb18484d5d2b0c816,0x88b0592f138ba561859c,0xd14abe1a29574ac5aaf9,0x63158c245e2d968a85b2,0xc7805988f96709190b25,0x97167091cac61236574a,0x202ce125958c24acae95,0x41574ac8e2f97924592b,0x882c9590c5d2b20ad60e,0x896b072faba56655bc1c,0x3aba566d0bcc444b7839,0x4174acd8bb829a973053,0x2ae9544c5f2e8b0b2550,0x592a858ba550958c221,0x8e25d25943aa4ab38443,0x95cb2483a9749e50ea93,0x2c974b25728924a25124,0x5d2a95ab2551c57cc252,0xb6591f57c323e2d96475,0x74aa62b3844c56308970,0x997510772ea1a0249431,0x32ea78ee5d4e404929c3]
private def g63D7Page15 : Array Nat := #[0xa55515cbb28a059854c7,0xbb2e4b38452d6308a42b,0x845e16308baaba557c5e,0x89a2f1d1360acb22eb3,0x6138034ba6e06984d571,0xbaaa06985600d2e9d816,0x758c0b30b09b2555e02c,0x9e81e613c1849278059,0xddd02cc2da06974fc0b3,0xbc2af9877c592ef48b25,0x780d524f01ba45e0574a,0xf12b21de2174bbc0ac87,0xe156ca3c2ac947845d2e,0xc6b18478d5f28f0aba51,0x98592af2ab215e55642b,0x40ba55e65642bccb3847,0x2cc3de2e9579d590af,0x8ae957b95f30f92be61f,0x96308f98b65ded16cbbd,0xc8e51ff17cbbf4b3847d,0x57c3bf8ae957f95f30ff,0xb1848005b2efe8b65dfc,0x2d2ce92ce1203164ac04,0x9609d69548bad2991758,0x2cbd0a2e9475a4d04eb4,0xc959ec0b2f440165e860,0x92b3f2c6127c574ad042,0x6128a574ad20b3849fc5,0x4ad362f97a4d670946ac,0x82a5d73054a2ba569a16,0x8198ba5699174ad2ebb,0x103655cc06779860cefd]
private def g63D7Page16 : Array Nat := #[0xc06d79860dafd081b5f6,0x80da3d301b2a660368ec,0xc1a4761834b1bb068ab9,0x8378ec306f63760dd572,0x7561940eac1281d2a65,0xeac3301d58e503ab14a,0x1ade25035544a06b6398,0x35bdca06b7a940d6f328,0x6b1e940d63b281ac7250,0x26c12824c7a60478fca0,0x558e5049b14a09361941,0xa8f4a0951d9412a39282,0xf1e641623ac82c47e504,0xac3282d582505a8ecc0a,0x4725056b1ca0b5629416,0x8fca0ad1e9415a3b282b,0xab980f2f30c1e60a0c3c,0x3b301fe0a0c3fc0c187e,0xae603f8f4c07ea9980fe,0x5cb07b1d860f6c6ec1ea,0x9961023b0c2058dd8405,0x52620d864c41b049882a,0xe6041b0cc0836393106c,0xc987d1c930f951261f58,0x9313e3f261f47a4c3e8e,0x262947a6050c34989f85,0x4c52b1498a5619314ac1,0x98a71d9314e392629d8e,0x317e3ac62fc7e4c538f4,0x6315824c628ecc0bd1e6,0xc5db1c98c5629318ac32,0x8bb1e931763b262ec724]
private def g63D7Page17 : Array Nat := #[0x1bac12637476606c8fc9,0x35d8e4c6eb1498dd6193,0x6b8f498d71d931ae3926,0xc71e8418e3b0831c7e4c,0x963d0832c761065544a0,0x3aaa4c6654498c8aa941,0x854498cf1e8319e3b063,0xf60831bd55263447a0c6,0xec70637d8a0c6fb0c18d,0xd82106fb1498df61931b,0xb1c20df62841bec30837,0x61831c6c52837d86506f,0xc10838d8e0c71b1418e3,0x8e1071b1420e361841c6,0xc98e763831cec50639d,0x1841cec10839d8a4c73b,0x32839d8e1073b1420e76,0x21075b1c18eb62941cec,0xc20eb62841d6c3083ad8,0x921d2c524385864870b1,0x3000cb25401b1490e961,0x6001614c002c19800581,0x280cc39806983300d30e,0x6011daec024c5d806844,0x802b3e5c04664b808ef9,0x5984a00ac387014f12,0x20c39601d832c03b0a6,0x45830e08cc5d81398bb,0x93ae401299ca0233094,0x1508cc0285295051872c,0x10c386020a9280407658,0x5d830c0bb0e5c09984a0]
private def g63D7Page18 : Array Nat := #[0x13ee481899ca02f30940,0x2614a004c19400981280,0xcc19405981280b30e500,0xd812801b0e5016614a02,0x30e5003614a006c19400,0x384a818f18402982ec05,0x5095031a308053ce100d,0x7524054e6480a69c201a,0x2140a9942015318402a,0x428184295029850a053,0x384034812a0630a140c6,0x52a06b0a140d604281b3,0xa540f614281ec08503c8,0x4a0172e8502c85280590,0x9402d852805b06500b60,0x280cb065019214a01cc3,0x6078604c0f12e951e187,0xa912c3981e185303c306,0x6205873044b066089964,0xe413be5882664c1032f9,0x483604c1093294211992,0x10b2f96215872c41b325,0x21a63284333e6085664c,0x3db02507b664a8f93294,0x8761ca0f6c2941ed8328,0xec29421d832843b0250,0xf4a32c3ecb6587d61ca1,0x146587f67c30ff2e961,0x96ca1012c94200a5284,0x4d18422a5f28404ba508,0xca52a46b4e108d20cb11,0x4c6108a20cb11e529523]
private def g63D7Page19 : Array Nat := #[0x6042914429422a650845,0xc085230852a4530a148a,0x752446902548c6142918,0xa148d604291b3384236,0x14a91b2e952365b2a46b,0x29523d850a47b02148f2,0x528474ba148b214a1164,0xa508e60ca11cc0942388,0xc3180509530187284730,0x952c1830c6084e60c060,0x305830660b0604c1612c,0x60c260cc184c3982c185,0xa16acf972d1df2c5a30e,0x42f5872c5b30a60b5984,0x85930250b299ca17b309,0xbe61ca164c2942c9832,0x17cc2942f983285f3025,0x2e4b1265cb4610b761ca,0x5d34e10ba21cb1725095,0xb79d4916f39922dc832c,0x6f32842de63085bcda4c,0xe4852a5bb0a14b760429,0xd10254b96142972c0852,0xa604297442942ea67085,0x8c0852f0852a5d30a14b,0x85285c10a54bc614297,0x30650b8604a1712e852e,0x214a176c3942e185285c,0xc19806d81300dcb2541b,0x83301630e601b614c036,0xf24c1d9abb03cc3980b1,0x14c03b3493075870e0e9]
private def g63D7Page20 : Array Nat := #[0x5760a1872c0fb06581f6,0xf26134d24c2660c384d3,0x6602973c884eeb9009e6,0x49838c19307181260e04,0x930a981261530e4c1c61,0xec1030e4c2a6149854c1,0xc23384a844f58308182,0x284136830826b06103de,0x5088852a1030a1420604,0x61190254226142844c08,0x4236142846c08508e6f0,0x84ac285095810a1290a5,0x865d0a1090a4c21214a,0x10b0a4c2160c9842c093,0x2b60c985642930918726,0x2b3a87252e5064a30e4c,0x56750e4adca0c95b8c19,0x837a1c964b4a12d3a972,0x614c120c19824181304,0x6c39826583304cb0e609,0xd872c4930260939b4992,0xb024c919b4992f359325,0x61c9922c293245832648,0xc29326183264c3024c98,0x832c4d3560c9a61c9930,0xd60c9a20cb13ed783274,0x42934429326a6d064d4,0x85270852a4d30a149a6,0xf064e902549c6142938c,0xa549d614293ac0852766,0x4a93ec28527d810a4f90,0x9327a5d0a4d90a4c9b21]
private def g63D7Page21 : Array Nat := #[0x264f3064c9e604993c42,0x5cd19ccb98cc39327985,0x31ac1398355830c6ace6,0x830d833061b0260c360c,0x6bb0660d761cc186c29,0x8c9614c1913493321873,0x989379334a69266930e5,0x3118526623064cc46049,0x69b064cd360499a6c393,0xcc6ac1994c39334d8526,0x9ad783334872c6615250,0x2a6d06654d60cca20cb1,0x610a54ca6142994c0853,0xd204a998c285331810a6,0xac085334852666cde0cc,0xd810a6790a54cd614299,0x90a4ccb214a99ec28533,0x60c9996c09332e5d0a65,0x4293339872665b0a4ccb,0x853079b0660f3604c1e6,0xe610060cc200c3983cd,0x1cb1eec2983da69267b3,0x933d26f267f4d24cfe6,0x7267a30a4cf460c99e8c,0xa4cff60c99fec0933fd8,0x491f4d5833e187267fb0,0x963edaf067d90e58fa2e,0xa7c4da0cf89ac19f041,0x14fa214a9f0c2853e181,0x19f640953e9850a7d302,0x53ed810a7d90a4cfb9bc,0xa7eb0214fd214a9f6c28]
private def g63D7Page22 : Array Nat := #[0x4f921499f242953f5850,0x9f2c1933e581267ccba1,0xb485267e30e4cf96149,0x16b0a502d60ca05ac094,0x2e60c985cc0930b98728,0x2c09440587261730a4c,0x9872880b0a510160ca2,0x130a4d0260c9a04c0934,0x87d42150f9842a187268,0x2409729c8330534ea5ca,0x583305090a5ca9434915,0xbe60cab77c994aec9329,0x204b9553a972adf50655,0xfa84389f3087110a5cac,0xf508723e610e443cb9c4,0x660e30ecc1c61f98385,0xe4c1b8709537264e86e1,0xe9837a64e86f4c5d0de0,0x5266fb4210dd2c499ba1,0x254ea993a1d41d9636cb,0x3a1d931743b03f30751c,0x963b5a5087587660ec99,0x306d0765cd860cc1d81d,0x5cd977c99b2ec93365e5,0xb9ccfa83399f306733be,0x739df506743e60ce843c,0x728765ce920cb9d2439,0xc2f0ecb1dc1d96380f73,0x85ec2930bd832617b024,0x40d832681b024d0361c9,0x56b320cad61c9a06c293,0xae96cb15b4a942b4a526]
private def g63D7Page23 : Array Nat := #[0xde5e923c4b9247814a4c,0x26c308c487658f20ecb1,0x551a1987ad4230f62846,0xaa3433155a8462ab308c,0x690956215122c451a598,0xa6128c141a198b5548b1,0x3026182964ab05339460,0x61cc304c2986098330c1,0xc39864d8330c9cc25193,0x872ec2b026186994a30c,0x25183994a3193194631,0x1ca306c29460d8328c1b,0x2946118328c230251846,0x32ec6bc6118d61ca308c,0x65d9279c2320709563c8,0x4a31b32846366308c690,0x95635850ac6b02158d21,0x2ac7b0a158f6042b1e42,0x15906042b21338464081,0x2b24c085648852ac830a,0x56388528c710a5592614,0x8c8b025191214a3232e8,0x59861ca322c294645832,0x330c1986618130cc4b25,0x6918330d230e6198614c,0xcd306519a604a334c398,0x9ba948336c3946698528,0x392d946725928ce4ba59,0x7a6308cf4be519c974a3,0xf302159e214a33d32846,0x6042b404295679850ac,0x33384684812ad030a15a]
private def g63D7Page24 : Array Nat := #[0x5850ad0b0215a1214a34,0xb0a15a36042b46429568,0x9742b3e429467c852ad1,0xc1946898128d110a51a2,0x8328d930e51a2614a344,0x661af604c35ec3946c9,0xcc372c3986bd8530d7b,0x1946c18128d830e61b96,0x308d9b0e51b0614a360c,0x215b3214a36732846ce6,0x42b6a42956cd850ad9b0,0x846d8812adab0a15b560,0xadb30215b6214a36d33,0x15b86042b7042956d985,0x2b6842946d0852adc30a,0x46dd8128db90a51b7974,0x6d330e51b7614a36ec19,0x1a6964ab4d379369a692,0x34cc2986998330d33026,0x6b98330d74d24dae61cc,0xd3b064da76049b4ec398,0xa8a148b50c39369d8526,0x5042936a26d06d44d60d,0xa8852ad430a15a86042b,0x590255aa6142b54c0856,0xb6042b5642936ae6f06d,0xac0856b4852ad5b0a15a,0x48526d490a55ad6142b5,0x3024dac2149b592e856a,0x61c9b58c2936b18326d6,0xc0986e98726deb064dbd,0x8730dd30a61ba60cc374]
private def g63D7Page25 : Array Nat := #[0x24dbb61cc388c198711,0x1c9b76c2936ed8326ddb,0x2936fa6d06df4d60dbe6,0x52adf30a15be6042b7c4,0x255c06142b80c0857008,0x42b8242937066f06e090,0x8570c852ae0b0a15c160,0x26df90a55c36142b86c0,0x4dc22149b852e856fc85,0x9b84c2937098326e1302,0x87198130e34b255c661c,0xe730e61c6614c38cc19,0xdc76049b8ec398739833,0xb90c39371d8526e3b064,0x7208526e44da0dc89ac1,0xe430215c8994a3913194,0xca6042b944295721850a,0x97378372c812ae530a15,0x2d850ae5b0215cb2149b,0x6b0a15cd6042b9a42957,0xc9742b924293724852ae,0x8c1937318126e610a4dc,0x18128ca30e4dcc6149b9,0xb0e5194614a328c19465,0x6149b2ac1936558126ca,0xc19473d8128e7b0e4d95,0x8126e830e51cf614a39e,0xe4dd06149ba0c193741,0x149b2cc1936598126cb3,0x1937458126e8b0e4d966,0x92925b0e4dd16149ba2c,0xe524c60ca498ef9492dd]
private def g63D7Page26 : Array Nat := #[0xc9ca0c394935832926b0,0x9394d832729b0e4e5060,0x2b055165a1ba2cb41cc3,0x620a60cc414c09882a5d,0xc43cc19887987310530a,0x48403d31089065e1161c,0xf0eb0e5e12614c421309,0x21999ca4393094870832,0x432c29486583290cb025,0x831832906302520c61ca,0xabc6121361ca418c294,0x1679c242c43978551123,0x27318484ce52b0c1065e,0x4d850b09b02161399424,0xab0a16156042c2a42958,0x6214a42d3384858812b0,0x4295859850b0b302161,0x852b0c30a16186042c3,0x30252149742c28429485,0x61ca428c29485183290a,0xc0988a2592b1410a5217,0x87311430a622860cc450,0x2522d61cc45cc1988b9,0x1ca45ac2948b5832916b,0xd968a6a52114d4642296,0xd2915cb6522b964a4572,0xa122f98c245f2f948ae5,0x42c5ec0858bc852917cc,0x858c5810b1890a562f61,0x29194ce1232204ac62c2,0x56326142c64c0858c885,0xac68c2858d1810b1a10a]
private def g63D7Page27 : Array Nat := #[0x48ce5d0b1810a5230214,0x919b065233604a466429,0x23d60ca47ac3948cd852,0x46ac1988d581311ab0e5,0x8fd83311fb0e6235614c,0x1e306523c604a478c398,0x3698c246cc3948f18529,0x6cc0858d885291b4ca12,0xe1810b1c10a56366142c,0xccce1239204ac70c2858,0x96142c72c0858e485291,0x6c2858ed810b1d90a563,0xe5d0b1b90a5237214ac7,0xb0a523760ca46ec0948d,0x604c4aa42948e987291b,0xc39895585312ab066255,0x81292e30e625d60cc4ba,0xe525c614a4b8c194971,0x14a4ad328495a63092b3,0x295959850b2b30216562,0x12b2c30a16586042cb04,0x21659214a4b333849648,0x42cb64295965850b2cb0,0x9495c852b2db0a165b60,0x292bb0252579742cae42,0x525a61ca4aec29495d83,0xac81379390269272010a,0x89018331203026240964,0xb244d24e4861cc480c29,0xe4761cc490c1989225d2,0xc8ec29391d832723b024,0x9066d0720cd60e4161c9]
private def g63D7Page28 : Array Nat := #[0x20b0a16416042c824293,0x43214ac832e959065b2b,0x88409590d850b21b0216,0x11810b2210a4e449bc1c,0x33021646214ac88c2859,0x22149c844295919850b2,0x4c1939098127214ba164,0x8852722b0e4e426149c8,0x30a625e60cc4bcc09897,0x61cc4ccc19899987312f,0xc293995832732b024e65,0x6d072fcd60e5f61c9cca,0xa165f6042cbe429397e,0x142cc2c085984852b2fb,0x29398a6f073110256616,0x52b3130a16626042cc44,0xa56646142cc8c0859908,0x49cc12e8598085273010,0x939818527303064e6060,0x2f10bba56212149cc6c3,0x5e21614bc42c19788581,0xa43ec19487d81290fb0e,0x388181271030e521f614,0xf3830e4e206149c40c19,0x26e604a4dcc3979c1832,0xcdec3949b98529373065,0x9bd852737b064e6f6049,0x36b064a6d60494dac393,0x679cc14cec3929b58525,0xcec08599c852533cea0a,0xa5810b3490a56676142c,0x54ee0a6a204acd2c2859]
private def g63D7Page29 : Array Nat := #[0xa6142cd4c0859a885253,0x8c2859b1810b3610a566,0x25d0b3410a4a68214acd,0x30a4a6860c94d0c0929a,0x604a44642929ad872534,0xc39488d852911b065223,0x8525123064a246049448,0x65271604a4e2c392891,0x494e4c3949c5852938b,0x3929c98525393064a726,0x52712b064e256049c4ac,0x64a26604944cc3938958,0x49ce6c39289985251330,0x939cd852739b064e7360,0x253a3064a7460494e8c3,0x6104964aa08c3929d185,0xc208c298411833082302,0x845583308acba551561c,0xe831e2510698bb20ec39,0x908614c20d3094419870,0xa1f3176445872c843065,0x442672887cc2510f60c3,0x8284661126bc9a20eb90,0x5614a20ac1944158128,0x26c19444d812889b0e51,0x24452a84b0e5113614a2,0x59ca550978c2212c1764,0x9a2c8212f384430e12a8,0x33a92426732484d1a410,0x5810a84cca110998c221,0xcba550996caa12c28542,0x6142a16c08542c852a84]
private def g63D7Page30 : Array Nat := #[0xc085432670886102550b,0x810a8710a550c6142a18,0xa510a214aa1cc285439,0xca214c09442a5d0a851,0x29443587288530a510a6,0xd0892b0e511460ca2284,0xa1127b6c224f4287496d,0x3aa4d429749e850e93db,0x874a298ea9429a4928a6,0x309253e5124a64a248e6,0x611b60cc236c09846e9f,0xc25b2c954b587308db0a,0x84865f2c90b0e612d60c,0xc913026123994a246cc9,0x129664c2532f964a5872,0x23932944aa63289533e6,0x47185288e306511c604a,0x95b06512b604a256c394,0x1d96cb23ac3944ad8528,0x3ecf8647e5d2c8e94659,0x8259289014a512028cb2,0x74be5120974a2412d944,0x169c226241964b9a3089,0xd31844b8832c9994a553,0x9810a9710a512e994225,0x3021530214aa5cc2854b,0xa148a6240954c1850a98,0xc0854c6670898cea4931,0x5d2a98cb655316142a62,0xa15336042a6642954c6,0x742a5e42944bc852a99b,0x1944c981289910a51329]
private def g63D7Page31 : Array Nat := #[0x32ea230e5132614a264c,0xe615260c32a5419753e8,0xcc282c098505830ca984,0x985518730a0b0a614160,0x30a34c2514661cc2a8c1,0x5150984a2a0c39651d85,0xa284c1945098128a14ce,0x45458128a8b0e5142614,0x8a430e5151614a2a2c19,0x14b21cb2945c92529a30,0xa914191520832ca5b4e1,0x5226308a44ea4948a148,0xa430a15486042a913284,0x4a6142a94c085528852a,0x96429452e6708a590255,0x34852aa5b0a154b6042a,0x490a554d6142a9ac0855,0x9604a2932e855248528a,0x8c3945258528a4b06514,0x18330b83026170214a29,0xb06617d61cc2e0c2985c,0x614c2e730945cd8730be,0x33945ee6128bdb0e5974,0x8528b8b065171604a2e3,0x6517c604a2f8c3945c5,0x8c22eac3945f18528be3,0x3845e0872cbb99245776,0x324bad0a457520cb2f0d,0xa117598c22eb3a925d67,0x4aaeac2855d5810abacc,0x955dd850abbb02157721,0xabc10a517899c22f040]
private def g63D7Page32 : Array Nat := #[0x157a214aaf0c2855e181,0xa2ec42955e9850abd302,0x45d98128bb4ba1576214,0x8bcb0e5176614a2ecc19,0x11860ca230c094460852,0x2fcc0945f987288c30a5,0x4e98728bf30a517e60ca,0x9c50a5d3a81422750184,0x3b4548a7640974e48330,0xaf3a7455e72e8ab90a5d,0x610d24ac07261567d4c2,0xf406115e0ecbaaa1e985,0x280c22c48b9757a0508a,0x93a7457272e8ae40a116,0x674e8b04e5d16043cc2b,0x90661610ecc2c21f9857,0xecbac6419758c872eaf,0x1d96564bd24ad972495a,0x83288cb0251190ecb2c8,0x2451a61ca232c294465,0x1c8a34c29146983228d3,0x2945fd8328bfb02517f6,0x322c0302458061ca2fec,0x6613d61c8b00c2916018,0x4ba7c70954f9f5049f30,0x97500852e9fbea093f20,0xab44c9d16898ba2d13a,0x11673248ace1e985a1d9,0x2ad266915a5990ab3b42,0x7599df2cb30765965664,0xb6cc9d16d98ba2dacf9,0x16d0ecb2dcd2845b03b3]
private def g63D7Page33 : Array Nat := #[0x2de1d965a90f2eb5b066,0x7798130ef4b255de0ecb,0xf530e61de614c3bcc198,0xe161cc3d4c1987aa592a,0xc2c2947858328f0b0251,0x82cd24f05aa45e061ca3,0xcb651e1964a3c32e977,0x398c23c72f947865d28f,0x72c8578c8528f1cca11e,0xe5f0af1b0a15e36042bc,0xb0215e59642bca429578,0x204abcb2f85795850af2,0x2c857988528f34ce11e6,0x5f0af330a15e66042bcd,0xa55e6974abcd2d9579a,0x142bd0c0857a2590af41,0x294790852af44be15e86,0xb28f24b251e49742bc84,0xa51e797ca3c92e947925,0x4a3cec19479d8128f390,0x947c25928f830e51e761,0x30f5b0e51f160ca3e32f,0x61eb614c3d6c1987ad81,0xa3dcc3987e58330fcb0e,0x47b98528f730651ee604,0xef65aa45ecb4c8bd8c39,0x1ee96ca3dd2c947ba5b2,0x3e731847ce5f28f74ba5,0x7cd810af990a51f39942,0xfab0215f5214abe6c285,0xf699c23ec40957d5850a,0xecc2857d9810afb10a51]
private def g63D7Page34 : Array Nat := #[0xe1850afc30215f8214ab,0xbcba15f4214a3e842957,0x760ca3eec0947dc8528f,0x72c957ed8728fbb0a51f,0xd8530fdb0661fb604c3f,0x30e620660cc40cc3987e,0x614a3fcc1947f98128ff,0x66927f2cb24fe30e51fe,0x5b28ff4b251fe96cbbf9,0xc6120097ca3fd2e947fa,0x42c0042948026509004,0x85808852b0030a16006,0x7090190256026142c04c,0xa16036042c06429480e6,0x42c0ac085814852b01b0,0x8580485290090a560561,0x29023025204214a4092e,0x51d361ca408c29481183,0xa3a6c29474d8328e9b02,0x481d832903b02520761c,0x8ea30251d461ca40ec29,0x5d561ca3a8c294751832,0xbaac2917558322eab024,0x821832904302520861c8,0x4b02460961ca410c294,0xd661c8c12c2918258323,0xad2d9475a5d08eb4b611,0x5ddb08ebcb661d6974a3,0xc3ba11d8384a3aeee847,0x977423b2ed84764e528e,0x6ee8476ddb08ed9c251d,0xe522ee1c245da394a3b]
private def g63D7Page35 : Array Nat := #[0xb06528761ca508c194a1,0x604c4f72c959ed872943,0xc3989ed85313db06627b,0x81294130e628360cc506,0xe5282614a504c194a09,0x14a4f932849f263093e3,0x2959f1850b3e302167c2,0x12b3f30a167e6042cfc4,0x2167f214a4ff33849fc8,0x42d0242959fd850b3fb0,0x949f4852b40b0a168160,0x293eb02527d9742cfa42,0x528061ca4fac2949f583,0xc512c198a2581314490a,0x8a45833148b0e6289614,0x9483065290604a520c39,0x28a98c2514c394a41852,0xd14c085a288529454ca1,0xa31810b4610a568a6142,0x46cce128d204ad18c285,0x8d6142d1ac085a348529,0x1ec285a3d810b4790a56,0x2e5d0b4590a528b214ad,0x5b0a528b60ca516c094a,0x29cc95244294a3987294,0x4c098a4a5d2b494ea4a9,0xd87314930a629260cc52,0xb06629b964ad373a92a6,0x60c9534c092a6987314d,0x3982a5187254d30a4a9a,0x810b4a10a4a949d41529,0x21696214ad28c285a51]
private def g63D7Page36 : Array Nat := #[0xdc152e4095a59850b4b3,0x285a5d810b4b90a4a979,0x52b4bcba569796cad2ec,0xa56996142d32c085a648,0x4952b2e85a5485254a90,0x92a5585254ab064a9560,0x293ab0252752149530c3,0x4a7661ca4eac2949d583,0x94ecc2929d983253b302,0x4a7183294e302529c61c,0x54eb024a9d61ca538c29,0x27761c953ac292a75832,0x4eec2949dd83293bb025,0x9e183233c302467861ca,0x4f302529e61c8cf0c291,0x9f61ca53cc294a798329,0x3ec291a7d83234fb0246,0xe583253cb024a7961c8d,0xd302467a61c94f2c2929,0x61c8cf4c2919e983233,0xc292a818325503024aa,0x5832350b0246a161c954,0x25000061c8d42c291a8,0xb0009a0084005e003c0,0x144011c010500ee00c90,0x21501f001c70195016c0,0x2dc02b20294026c02450,0x3a60377034a032c03040,0x459043a041903f703c80,0x50d04f104cd04a304830,0x5d705b3057e055a05370,0x6a2067d065d063d060c0]
private def g63D7Page37 : Array Nat := #[0x74d0727070d06e706c70,0x80007e407ca079d07670,0x8ac088c0872085808320,0x9670943091e08f908cc0,0xa0d09f009c809a4098b0,0xab30a8e0a700a520a310,0xb6a0b480b2d0b000ada0,0xc360c090be10bb90b8f0,0xcfd0cd30ca80c840c640,0xddb0da60d830d4e0d2b0,0xe7d0e5c0e3b0e1a0df40,0xf190ef80edf0ebe0e980,0xfc00f9b0f810f5e0f3b0,0x6e104e102d10080fe80,0x12710ff10d510af108e1,0x1dd11b7118e1174114d1,0x29f127a1255122e12071,0x345131d12f812dd12c21,0x3fd13d313b31393136c1,0x4a7147d1464144714271,0x54d1528150f14e514c01,0x61415fb15d5159e15811,0x6f616cb16a6167216471,0x7e917c61792175e172a1,0x8eb18b71890185e18151,0x9b919961969193719041,0xa821a761a671a3319f61,0xb3e1b1c1af51acf1ac31,0xc211bf31bc51b941b631,0xcde1cb91c9e1c821c4d1,0xda51d7e1d631d391d1c1,0xe7f1e531e291df41dcc1]
private def g63D7Page38 : Array Nat := #[0xf2d1f121ee21ec51eaa1,0xfe71fbd1f841f6f1f421,0x8a2068204220361ff31,0x12e210d20f120c820a72,0x1d121a721862165214f2,0x265224e2237221a21fd2,0x2ee22cb22bc22ad22882,0x3a5237a2357233823132,0x45e2443241723fb23bf2,0x53124fd24dd24b324802,0x5fd25d3259b2575255a2,0x6e926c92699266a262e2,0x7b72790276b273f271a2,0x88d28682839280e27e52,0x94d292228fa28c528aa2,0x9e029bf2998298c29692,0xa6f2a492a3a2a1829f72,0xb012aec2aca2abe2a942,0xb822b6c2b582b312b142,0xc542c292bf32bce2bb12,0xd0c2cef2ccc2ca42c7a2,0xd9a2d7c2d5e2d462d292,0xe3a2e262e112de12dc12,0xefa2edd2eb32e812e4e2,0xfb92f942f822f592f282,0x343028301c30012fd22,0xa3307f305a304e30423,0x129311d30f330c930bd3,0x1a5318531553149313d3,0x233321231ef31c131b33,0x2f732eb32a93267324f3,0x3d033a933863356332d3]
private def g63D7Page39 : Array Nat := #[0x4b6349a346c344034083,0x580355e3534350c34d83,0x63a361635f235d335a73,0x6ed36cf36a0367c36583,0x75a374a3729371937093,0x7ee37ca37a03780376d3,0x8ae387e3853383138103,0x988396e3943392338d83,0xa4e3a2239fa39d039a73,0xafd3ae03ac33a9f3a793,0xbd03b943b6f3b4d3b283,0xc6f3c4d3c363c143bf23,0xd253cfc3cd53cc93c9f3,0xdf33dc73d913d6d3d4b3,0xe973e7e3e683e3d3e093,0xf503f2b3f153eea3ebf3,0x23fe63fbd3faa3f7f3,0xb0408c4062404b40274,0x18d41574128410540d64,0x21641f641ea41bb41af4,0x2864270424f422e42224,0x31e430042d142a242944,0x3ad4399437f436643474,0x423440d43fe43e643c94,0x4b644954479446344464,0x5404530450944e144cc4,0x5be45af458b456d45504,0x6574638462645fe45dc4,0x6d746bf46a0468a46704,0x78547594739471446f34,0x7eb47d547c547af47a04,0x865484a4838481f47fd4]
private def g63D7Page40 : Array Nat := #[0x8e748d348c148a848834,0x952493c4934492049084,0x9e449c449a8499249754,0xa594a494a254a0f49fa4,0xada4ac64a9f4a834a694,0xb3a4b254b0c4aff4af04,0xbb54b934b764b654b4b4,0xc414c2b4c134be94bcc4,0xcb14c954c854c704c564,0xd2a4d0b4cf84cdc4cc84,0xd8f4d754d614d504d3b4,0xe2c4e074de04dbe4da34,0xec04ea94e874e714e4c4,0xf604f3e4f274f044ee24,0xfc54fa64f8f4f874f7f4,0x22500850004ff84fdc4,0x965086506c5052503b5,0xf250d350c850af509e5,0x14f51385130511950fa5,0x1c051a6518f5176516b5,0x21451fc51e951e151d95,0x29a5274525e5245522d5,0x2dc52d252c852bf52ad5,0x37b535c5336532052fc5,0x3d553cb53c153ae539b5,0x44f542b541553f353e45,0x4b3549c548d5469545f5,0x533551354f954e954cb5,0x5a85589557f556055415,0x63d5633561b561155d95,0x6c256aa567d565156475,0x71c570c570456d656cc5]
private def g63D7Page41 : Array Nat := #[0x76a574f5747572c57245,0x7d657ba57945788577e5,0x84f58455839580b57e25,0x89258845878586c585e5,0x8fa58eb58be58b2589e5,0x96059565927591359095,0x9c559b25991598859765,0xa2d5a0f59f159e759d55,0xaaf5a905a7c5a725a525,0xb2d5b065aee5ade5ac05,0xbd65ba85b785b625b425,0xc2c5c225c0a5bf65bec5,0xcaa5c9a5c835c725c505,0xd355d215cfe5cea5cc75,0xdaf5d955d7b5d645d4a5,0xe255e175df15de55dc55,0xea85e9c5e6b5e405e345,0xf375f105ef35eda5ed05,0xf8e5f825f6f5f635f575,0xffa5feb5fc25fae5fa25,0x9d60896055603260095,0x10960f760e460c360b36,0x15961436126611c61126,0x1ab61a1618b617b61636,0x218620e620461fa61d46,0x26b625a6252622c62226,0x2cd62ac6297628f627a6,0x33c631f6313630962e76,0x398638c6372635c63506,0x3e963dd63cf63c063a26,0x42f6423640f640363f56,0x49464806476646764586]
private def g63D7Page42 : Array Nat := #[0x50164f664e264d064aa6,0x56e6552653f6519650d6,0x5be65a665976588657b6,0x63f662165fd65f065e06,0x6c166b466a7668166576,0x71f671266e866db66ce6,0x76167556748674067276,0x7ee67bb678d678067716,0x838682b681b680767fa6,0x88168756861685568456,0x8e868d468c768b868a96,0x95f69476933692369166,0x9bd69ae69a1698c697d6,0xa296a1d6a1269f369cc6,0xa926a6b6a5c6a4c6a356,0xb106b036ae26ab26aa56,0xb596b446b376b2a6b1d6,0xbcd6bc16ba16b8a6b736,0xc236c086bfb6bec6bdc6,0xc816c716c626c556c496,0xccb6cb76cab6c9b6c8e6,0xd2c6d1f6d126ceb6cd76,0xdb46da06d726d636d546,0xe0f6e046df56dea6dcb6,0xe516e416e346e276e1b6,0xeb26ea56e986e766e696,0xf0d6ee66ed96ecc6ebf6,0xf566f3b6f336f256f156,0xf9b6f8e6f7f6f6f6f636,0xffa6fe36fd66fca6fb06,0x4370337026701970096,0xa27095706f7063704f7]
private def g63D7Page43 : Array Nat := #[0xfa70ef70d070bc70af7,0x139712c7120711471097,0x19d717e7171715b714c7,0x1fe71f171e471cc71bf7,0x25b72447235722d720b7,0x2a272927286727972637,0x30172f572d472be72b17,0x34a733d732d731e730e7,0x39373877373736773577,0x3f173dd73d073c373b67,0x4657447743d743374117,0x50f74e974c974ab748d7,0x59075727541752375197,0x60e75f175e275c175ae7,0x6a17683766c764a76307,0x70576e976da76c676b77,0x780776f7758773c77217,0x810780377e777c3779c7,0x87c78607851784478287,0x90078f078cb78b9789a7,0x96a794e793f793279167,0x9c679b879a1799279787,0xa3f7a327a197a0179ea7,0xaba7aa37a877a6e7a557,0xb217b147afa7ae07aca7,0xb927b677b5a7b4d7b407,0xbf07bd37bbd7bac7b9f7,0xc797c517c437c257c0f7,0xd017ce57cd07cc27ca37,0xd9c7d777d607d4b7d267,0xe207e107dfa7de47dcd7,0xea27e997e677e3d7e307]
private def g63D7Page44 : Array Nat := #[0xef27edc7ed27ec87eb57,0xf647f4c7f427f257f017,0xfdb7fb47f907f867f7c7,0x4f803780147ffc7fe57,0xb680a88096808a80668,0x11b810f80ee80d380c78,0x15a814e8142813481258,0x1ad8199818d8179816d8,0x226821081e881de81d48,0x29d8293828a8278824e8,0x313830982f182d982a78,0x3b3839883758349832e8,0x3fe83f083de83d283c88,0x47e847284418417840b8,0x4c384b784a9849a84888,0x50984fd84e984dd84cf8,0x569853b85318527851d8,0x5e285d585b3859b85918,0x628861e85ff85f585eb8,0x67286608654863c86328,0x6db86b48699868d86808,0x71e8710870386f186e78,0x764875087448736872a8,0x7a28798878e878487708,0x82f880b87f587e187cb8,0x8b4889e8888887d88658,0x92e8921890988f188c08,0x9a1897789658959894c8,0xa2b8a1e89f889d889cb8,0xa968a898a798a658a388,0xae58ad98ac58ab98aa38,0xb698b3d8b308b238b168]
private def g63D7Page45 : Array Nat := #[0xbe28bd38bb18b998b8c8,0xc308c238c058bf98bed8,0xc808c6e8c628c4a8c3d8,0xcef8cc88cac8c9f8c908,0xd398d298d1a8d088cfb8,0xd838d6f8d638d538d468,0xdca8dbd8db08da38d8f8,0xe638e4f8e248e078df18,0xebf8ea78e868e7a8e6e8,0xf1d8f0b8eff8ee48ed78,0xf958f888f718f4e8f328,0x88fea8fdd8fd18fb08,0x5690469039902c901c9,0xb290a59082907690629,0x12a910a90ef90cc90bf9,0x189917c9159913e91349,0x1d891ce91c491a091969,0x23a921f9212920591e59,0x2ac928d9280926692599,0x346931792f292d392b99,0x38f93829370936693529,0x3e893d893c793b693a99,0x448943e942b941e94159,0x4ba94a29498948194529,0x513950994ff94e894cb9,0x59a959095699543952b9,0x5eb95d495c495bc95a49,0x6359629961f960b95f39,0x6a9967d965e965296439,0x6ee96e096d396bf96b59,0x73997259719970696fa9,0x78a97809776976c97459]
private def g63D7Page46 : Array Nat := #[0x7f797e597cf97b4979e9,0x84898309814980a98009,0x8aa98959880986a98609,0x933991c990798ec98ca9,0x97a996e99619953993f9,0x9f199dd99d399c7999d9,0xa349a269a1a9a0e9a009,0xa7e9a749a609a549a409,0xadd9ad19ab99a929a889,0xb139b099b009af39aea9,0xb459b3b9b319b279b1d9,0xb8a9b7d9b6f9b5b9b4f9,0xbc69bbc9bb09ba49b969,0xc0d9c019bf59be79bda9,0xc519c479c3b9c279c1b9,0xc909c839c6f9c659c5b9,0xcc39cb99caf9ca69c999,0xcf59ceb9ce19cd79ccd9,0xd3c9d309d239d159d019,0xd809d6c9d629d569d4a9,0xdc19db39da79d9b9d8d9,0xe019df79ded9de19dcd9,0xe539e3f9e299e159e0b9,0xeb79eac9e949e789e699,0xf1e9f119eff9ee99ed19,0xf739f679f5a9f4d9f359,0xfe69fca9fb39f979f879,0x30a023a016a0099ff39,0x87a07aa06da05da049a,0xd6a0c9a0bda0a9a09da,0x124a115a101a0f4a0e5a,0x161a155a149a13ea12fa]
private def g63D7Page47 : Array Nat := #[0x1a2a195a188a17ba16ea,0x1eea1e1a1d2a1c2a1aea,0x238a224a217a20ba1fea,0x281a271a264a257a247a,0x2c7a2baa2ada2a1a28da,0x321a30aa2f5a2e1a2d4a,0x36fa365a35ba33ea32ea,0x3baa3ada3a0a393a389a,0x410a3eba3e1a3d4a3c7a,0x483a476a451a444a42aa,0x4e2a4d1a4b9a4a1a490a,0x53fa528a515a501a4f3a,0x593a582a573a560a54fa,0x5eda5daa5caa5b7a5a7a,0x645a634a628a614a605a,0x696a68ca678a667a656a,0x6d6a6c5a6b4a6aaa6a0a,0x739a72fa70aa700a6e7a,0x7aaa799a788a764a753a,0x809a7f8a7eba7dea7c4a,0x876a851a844a833a822a,0x8d6a8c5a8a1a890a883a,0x95ea94ca91ea8f7a8e7a,0x9c5a9a2a981a977a967a,0xa30aa21aa17a9f4a9dca,0xaa5aa9baa79aa55aa3fa,0xb44ab22aaf6aadeaac4a,0xb8eab76ab62ab58ab4ea,0xc23ac0dac05abd4abbca,0xcbdac90ac72ac41ac39a,0xd54ad29acf9acedace3a,0xe03add3ada8ad9cad86a]
private def g63D7Page48 : Array Nat := #[0xe42ae36ae28ae19ae0fa,0xe8dae81ae6dae61ae4ea,0xf13aee0aed6aec7aeb8a,0xf8baf73af5daf4faf45a,0xaff1afcfafb9afa9a,0x79b060b044b02bb01bb,0xc8b0b8b0afb08fb086b,0x147b127b10fb0f2b0e8b,0x1aeb196b186b167b157b,0x25bb231b205b1efb1d5b,0x2b1b2a7b28fb27bb271b,0x340b32ab30cb2f3b2d0b,0x3c4b3b0b395b381b363b,0x43bb425b408b3f1b3dbb,0x4aeb4a1b493b472b45eb,0x52eb507b4fbb4d7b4bab,0x5deb5b7b592b572b556b,0x62eb622b614b608b5fcb,0x692b688b662b64eb642b,0x70eb6e1b6d2b6c3b69cb,0x783b776b75ab73ab724b,0x7deb7cab7b2b796b78cb,0x83db833b80cb802b7edb,0x86fb865b85bb851b847b,0x8c7b8bfb8a9b89ab892b,0x956b93ab91db901b8dcb,0x9b8b9a3b997b983b966b,0xa1aba0db9edb9e3b9d7b,0xa5aba4eba40ba34ba28b,0xab4baaabaa0ba7aba6eb,0xb16bb09bb00bae0babeb,0xb70bb59bb44bb29bb1fb]
private def g63D7Page49 : Array Nat := #[0xbefbbcabba4bb9abb80b,0xc2fbc25bc1bbc11bbf9b,0xc8abc82bc6cbc5cbc54b,0xd00bcf6bcdebcc0bca0b,0xd71bd5abd4ebd32bd0cb,0xdd4bdc7bdabbda1bd95b,0xe14be08bdfabdeebde2b,0xe6dbe63be59be34be28b,0xed6beccbea7be8bbe77b,0xf42bf38bf2ebf01bee0b,0xfc4bfa3bf88bf78bf57b,0x44c034c013bffebfddb,0xe5c0c5c0a7c082c069c,0x16bc145c129c117c101c,0x1f0c1cfc1b3c19ec187c,0x277c25cc244c228c20cc,0x31ac2f7c2cec2a9c295c,0x385c364c351c347c33dc,0x412c408c3dac3b1c398c,0x491c47ec46bc43fc41cc,0x514c500c4e4c4c4c4b0c,0x590c571c55cc53fc530c,0x62cc614c5e9c5cac5acc,0x6ccc6bfc6a0c67ac64ec,0x74bc73cc70cc6fec6dbc,0x7dbc7b1c79bc77ec761c,0x838c826c816c803c7f1c,0x8b6c8acc894c87cc84ac,0x956c931c903c8eec8d0c,0x9b8c9a1c98ec984c970c,0x9fcc9f0c9dec9d1c9c3c,0xab3caa7ca77ca4eca2cc]
private def g63D7Page50 : Array Nat := #[0xaf8caeacadbcad0cabdc,0xb52cb40cb34cb1fcb0ac,0xb9ecb8acb7ecb6ccb5ec,0xc0acbfccbebcbd3cbaac,0xc6acc3ccc32cc28cc1ec,0xcfecce2ccd8ccb3cc8ec,0xd31cd27cd1dcd14cd07c,0xd88cd71cd67cd5dcd53c,0xdf6cde2cdcecdadcd9ec,0xe52ce44ce32ce26ce0ac,0xec0ceb4ce89ce6bce5fc,0xf03cef7cee9cedccecac,0xf49cf3dcf29cf1dcf0fc,0xfa0cf7bcf71cf67cf5dc,0x3cffacfe8cfd2cfb6c,0x66d04ed036d017d00dd,0xd0d0b2d099d085d070d,0x146d13ad122d10ed0f5d,0x19ad17fd173d166d158d,0x1f2d1e3d1d1d1c7d1bbd,0x232d226d218d20cd200d,0x27ad270d266d252d246d,0x2f6d2ecd2cad2a9d284d,0x34dd343d329d30ad300d,0x3d0d3b5d39bd391d370d,0x451d430d426d40dd3fad,0x501d4d8d4a8d495d47bd,0x57cd568d54fd538d51ad,0x636d611d5ecd5c8d59fd,0x70ad6ecd6b5d689d663d,0x7c9d7acd78ed75cd73ed,0x81ed811d7fbd7f1d7d3d]
private def g63D7Page51 : Array Nat := #[0x863d859d84fd846d834d,0x895d88bd881d877d86dd,0x8d8d8ccd8bfd8b1d8a1d,0x91dd90dd903d8f7d8ebd,0x960d952d946d93ad92cd,0x9a5d996d98cd980d96cd,0x9e8d9dfd9d2d9bed9b4d,0xa1cda12da08d9fed9f5d,0xa50da44da3ada30da26d,0xa98da8ada7eda71da63d,0xadadacddabadab0daa4d,0xb1adb0edb00daf4dae8d,0xb58db4edb44db3adb2ed,0xbb9dba3db8ddb76db62d,0xc31dc13dbf2dbe2dbd5d,0xc9adc82dc71dc59dc47d,0xcf9dce2dcd4dcc3dcb2d,0xd61dd4edd36dd23dd0cd,0xdc9ddb6dd95dd81dd70d,0xe3ade22de0fddffdde1d,0xe97de7ede6dde61de4dd,0xee3ded9decfdebbdeaad,0xf32df19df08def7deedd,0xf8edf84df7adf55df4bd,0xff7dfeddfdcdfc3df9fd,0x51e038e025e01be011d,0xcae0c0e09be077e064e,0x142e12fe11ce0f8e0d4e,0x1a1e18ee17de16ce153e,0x224e200e1e0e1cde1bae,0x29de28ae266e246e235e,0x90e039404780090140ae]
private def g63D7Page52 : Array Nat := #[0xf81591635972303c083,0x94071946968c68b80e30,0x52a3a406a51846d8341b,0x90284a3223a0a398c020,0x40aa7952303806705601,0x91a008e463ab0664342c,0x9a2294ca992c1a1bc1c,0xa34430463a88a821b467,0x4290952a3a6655a42a5,0x641f0ba3000135056ac,0xa12249c2788c22315476,0xa986b0ae441b2831aa49,0x95a552824035e428b659,0xb669242c4495a4d8e28c,0x80475894929d42106471,0x8a8131e2a12532309a89,0x18870b2494a46fe80508,0x806219c45713a2f12067,0x92e32902d2b4c9b1910f,0xa25e9081d9042049674,0xa78664d9198944312509,0xb327c1e07a972aca7476,0x5011c8e212a0bc25312,0xb224e0a293422d515828,0x1c328255012ea789da78,0xcf849100cd26a041de3b,0x9c7aa0015b672546084,0xca878bd876aba5aa888c,0x2ccb123204b18a614a98,0xc4d1c21340804f0bf620,0xa4ef9b484b886ca25090,0x810280853180449464aa]
private def g63D7Page53 : Array Nat := #[0xa201f38a7291534220a4,0xf53905a407e237211093,0x2ac49d13a1163e8458ec,0x478da18f1b43e4f3cb6b,0x40efe7932140efe79321,0x43e188435301df0f02a1,0xd2e4b6140ef878150a57,0x463a42aba36f063a4361,0x76d52121d1bb2d214da3,0xeb8849d1ddfef815c851,0x62f53ec997eb8849d1d7,0x964411b90f0c2ef4e0a8,0x2d8023721e39721a6597,0x5e3b58bc2472d072cb2f,0xe8b6ff2c8ae42c7c4d96,0x4e522dbbe45954abf8b4,0x1b9785c34726cb26dd89,0xc22f96d651f90b4e8dc7,0x5f2dacb5fe117fa00d68,0x59a2bfc22ff401ad184,0xf22cfe00f2297c39300,0x5801e471fac00f23cfe0,0xbdf60350b3f803c8a3f,0x3a20b5f80350aab03a2,0x5431bfd717000310eab,0x702551556074486177a7,0x2b0588517fe2e000621a,0xc2e127007445581d135e,0x34f5cf218bd8ae596dcb,0xd3d73c85069eb9e42b38,0x69ff401aca9ff401aca0,0xda9a169eada9a16536b0]
private def g63D7Page54 : Array Nat := #[0x3d5b5342d5b5d9921fea,0xbd90acd2f64b791b5c25,0x3334e8ee461f0b852b34,0xbd382a192de1415665ee,0x5cf4b05596786aa2c30b,0x32bc9191b90ce372f0b8,0x384bfd006b304bfd006b,0xbfca085167efe3f13673,0x17be7f665973fb33995b,0xf1c8c3e170d6d9fef7ba,0xc22ff6acbdfca9e26cb3,0x2ff6acb5fe117fa00d68,0xdb2c75fe117fa00d68c2,0x8cf04168416bc5672173,0x36a2b3c105a119e082d0,0xcf04168407c6125a1674,0x1acb2db87c2e12743688,0x7fa00d656ff401aca1fb,0x9a14d6c3d4d0b0cdac1b,0x7a9a17d87a9a125fd87a,0xf61f0b84c7b08bc21ad8,0x170a26793c84f61f0b84,0xb90a1cb5126cb3b26e5e,0x4b42a4b4d51acc8822f9,0x3d2c8d669e9b514117cc,0x1c446e43328c3e170bdf,0x7fa00d6622ff401accce,0xbd7cc874616be9ae4291,0x43a2cf21d458fd451ccc,0xfd8eacb372dcbc2e1766,0xdfe80359b1bfd006b367,0x94ae772d509ddfdfcc98]
private def g63D7Page55 : Array Nat := #[0x857f5d1ae5295fd746b,0xe530d8e6f24147e77c83,0x3a90bc3cc7db35309533,0x34c7db35309533ade150,0x73c602a52de1542a90bd,0x678c054ba3c9051edf13,0x986c7db67095336df106,0x5c1d0bb7f6e78c0592b2,0xa4dbe26e78c054a05bfc,0x4a05bfc5d150ac78550a,0x6e78c054adbe26e78c05,0x54adbe26e78c054adbe2,0x3bbedd6a84dbe26e78c0,0x8980002345b700f48133,0xefb71804687c7f99d35,0x4dcf180a94dda984a998,0xf6e78c0592823f4c7b7c,0x7794361fcdcf180a93b7,0x743c463e1662846794c9,0x10a8e528916ee0f980d,0x20f3874103e50fafa45,0x94ff8837d9f6a6ab2187,0xcb1142f35f5ca50b6420,0x74b92d85f1b9b82131f0,0x4a4da1cefb96d5a0d4d8,0xb0dafa690f294353d117,0xa3cf1063a432bd78763d,0x1babca35737e20c6c343,0x5d890b62ae5d24b92d83,0x28d4bba8ed275737b00f,0xa85c75550607b5a8a55,0x1a99a3877d14b303c92d]
private def g63D7Page56 : Array Nat := #[0x2db89bedf69021e3847c,0xef9b651050dafff2d204,0xd1eba4783d7cc3e6450c,0xd83d5228038b287e2aa9,0x106e15f6a67175413bc6,0xdbf66787da522205d505,0xb06dd15a83076f6790d2,0xe0c6e85d41f62d7e006b,0x9a7c76a3943811e1250,0xa41eb37cb23a169c735d,0x6f36d484379b6a427b9b,0x47198437a38cc24d7344,0xd9441436bffcb3890a6f,0x45a7c76a3130b6d1bbe6,0x914f8648521dcea23b9d,0x6cf09350a6a121e259f2,0x44ad5496784b54a400bb,0x62e1f170cb92e0d5964f,0x95115e7d31e7f87cc686,0xd2762a8b4c80c1e8f01,0xe2466711b06ef92465a9,0x6cca46ef29a3361e75c9,0x65438fd7d122877f92a3,0x52ff4cc2d33101eb77c0,0x39b10af4c2cf42cafa24,0xc3c2ca1810c2f9eb9aa3,0x51260e88f43f195252c3,0x3053d17a61e6727e29b2,0x357e9d2320197a5d6c75,0x254f2fda412a7840ca55,0xaf752e1496969a26c50c,0xe6dde1950c0c3b7eaa15]
private def g63D7Page57 : Array Nat := #[0x4d98a286e2cddc855283,0xaa861702a709c9b43e31,0x445a1c783870e1c1e3d8,0xe915ce966a5d9aa76b9a,0x3657c53223d1ae50a862,0x8c3111de16c873ba8353,0xde950981e98ec28a0f09,0x4e242c38147b3e22121c,0x9d5399b9ddd11d0b467f,0xb86089953a784d41cff0,0x567c44281dfba0ebf314,0x4e88e8647ba09586089c,0x7a4f05a4cb887518bfd0,0x5280debc1a78f90e9,0x84a5286185059a6f0ad,0xbc118386185059a6f7b8,0x267f69190acce147b85e,0x1bd3a4642303a2cfed23,0x4e1ca6ed362856f4e919,0xd143fe5754014354cb1,0x9cccca87a6a82a6a828a,0xecdeca6f00c514383e6b,0x5f78663d1b51c7bf8b46,0x32bca43031d21e5e35ba,0xbc1a99aba622f488fc53,0x5f1a7e288a664fd31872,0xb21e606c86c875676c1e,0xff84c909e7e0348a4b21,0x1785f03c36a08a8db07c,0x8b9c16a0c4bfb0dfccd4,0xc263f849962d436a0ea0,0x67a0c306c21b0fb1136]
private def g63D7Page58 : Array Nat := #[0x866e084c7c2cc508cfa7,0x173b14b7954526c6d474,0x1aee66545626c1cf46ba,0x5df034d4f64389b073d,0x81a6a6b45d9fa542d932,0x96c2ed14ce6a4f36a97,0x205a81b724d4e6201e7f,0x93ad82185a81e79a84b6,0xabca3953f39e4b618dcb,0x2fc03c521e1c1b2d84bb,0xa482a961d4cf876155c5,0xfa542a17de0aaa84e86f,0xe1b6c90f9a876290cef,0x31be0804a41be0804a48,0x12914d2e012926e475a,0x8987aff523800a194d2e,0x21d911d9101c7e51face,0x3d3167a621ba1d026ecc,0x5cb2f696aa940ba8fe8f,0x9195b4fe2465f70ad7b8,0x298890ccdf78a32e6b1c,0x84a5a7ff86b84486141f,0x37e2c17d67d9b30f680e,0xf7404cc1f2204ca1957b,0xcd1758511abcfa632ffc,0x60efdbe49198bf5a7448,0xa2b9998a2866fd23a026,0xcc88d50c2da599992086,0xe68d9abe706670296148,0x66d988f3804b352bdcc,0xad2a74cdd5e0cdb2f76b,0x1d941eed08ad0ca8627b]
private def g63D7Page59 : Array Nat := #[0xf341d952bcd07654af34,0x5d4c5edab632b53a634a,0x97b6a0814cf97b24180,0xc6045b19c1fd6e0942d9,0x17b6ad8ca5ed08b63317,0x2a80ee4a538de57aa52,0x3f1f945ab208bee90d97,0xeeb8ad332bdbe1c5506c,0x26c50a1b8ac2bb2a8a3f,0x8f6683e23392d4a0f32,0xf180eb48027c177e2e3,0xbb5a74cd9f5e0cd61d9d,0x836e5edcb53377a628ff,0xcb1b4805d47fba4b7f2a,0x32db27be0a5f18d85b71,0x86aa67bc3692af1e4829,0x1b70bd58a34bf9391000,0xc3b55664d12fe2c0a322,0x1950d6436fd4bcc2174f,0x21d1004f84b21f7ea570,0x9ae9e109457e7e84b21b,0xd56a3860d8436121be08,0x4d919e8d569a0c302477,0x65d6c83c6b882f476f02,0x769b137a26c78c898349,0x24eb6353f1c51cf527a2,0xa347a343b0877dd165a1,0x424bd9541d0a745d52f8,0x6b35bda0a0ef8217c585,0xee848bf8073336117f00,0xbd1e49b247e24d90ee84,0x79a9d364cb43adb040d0]
private def g63D7Page60 : Array Nat := #[0x624ff9c016668fc024d9,0x620cdc3106d8654d932b,0xdc88cf805a1071b4367c,0x99923f332cb1f332c838,0x29f2447cc4b3297a8c2d,0xf504ee06b889b22fe4e4,0x89b2d7a464fd412da113,0xb1583cad8a463c885d38,0xcd2fa9130a5a4a9b253,0x8893091a6c4a7a173d3a,0x3ee88013bd89efa28a5c,0xda2eb174518b278d184b,0xe0a5f2a3a105fc3a0c6e,0xc00b4289df052fa8213b,0x9478c44c19dd09dd0c25,0x24e362efa7c1cccd5614,0x410b4e20f6822e06ae8a,0x6403a15b831060742d7b,0x2a31b1a174eb2ca5a759,0x6c6bf9390a7a3969d659,0x5c1883d7b4139d544992,0x8b1d181451ada16bda0a,0x9ae20a413a28d38d893e,0x1d0b1f104074265b8ad0,0x3069c6c58928c1a71b10,0xde8caa179fb15584f64a,0x45e0c3a13bf00a34cc4e,0xc93ccab9ea1e7ff44a99,0xe84e64e2ee113cd31c74,0xa3ee4927214f51c5fef0,0x1de9879923a6c1e65,0x130f31f7a61e644c3cc6]
private def g63D7Page61 : Array Nat := #[0x3639f359100003a9a699,0x83a0f9e0e834d34c7d4c,0x853d34c73542007ba1a7,0x1f7a61e6400ef4c3cc94,0x3d4d34c89a698c0130f3,0x9e0e834d34c7d4c363a4,0x5e98e6b21800027a698f,0x4f4d31f6bd31a7a698fb,0x7062f6eec0ca15df682,0x1ef600e8d0140403d2b1,0x4d63a4c14e895e6ccce1,0x4e7d8c746d7b18e8d0e7,0xe069c08040173682e6d0,0xe2d49110b1c193121494,0x95e074b520053085c46e,0x50946da5ac6740e8a9c0,0xf1e00c8cfcb41c1a12de,0xee9a021142e9b425303d,0xeb98800298af88851804,0x601353fac2b858034d5d,0xd658033004010059e00c,0xf0063364bb46004327f5,0x4039eecc0c008600802c,0xf088018c61e0c00000e8,0x2220216504022f062dc9,0x9c3bc6650217a328317c,0x1301457b74e400cf15e,0x602f60500d4096039284,0x64e4f2940086941dc043,0xa400cfb8086013c03780,0x7a56277da08024febaf,0x314dd08706267a419420]
private def g63D7Page62 : Array Nat := #[0x35620746e4843d1a03d9,0x802959601c343edc3352,0x5a8e63c39384f30cbc18,0x84008594dbc203a16a17,0x43cba08fa3e7cc17be6,0xd0021b3fd790ec019f7c,0x3c608200b7c043a7f701,0x86924d50bba9002cf006,0x3cba1482f447bc1cb80d,0xe6b8243f78e348271f1a,0x3e3b51735c13ba3e6b84,0x41e3ae90637468b5ccc8,0xa0e3ca004213e9058eba,0x40a4a12c062ff8c8142c,0xd07e400ce4d35230b219,0x30081f16ac821580934f,0xfb8902173e480c89f4c6,0xf8c4806a05de2d40ca0f,0xa5dc043941dc0436020,0xb80333c0378072783200,0xa3e143d85a3af840f5d4,0x7438f0414783153fc285,0xf4ac41c1895f6065093,0x158c74551563a3405010,0xa0148d7456383c781440,0x21bf88002929f7708010,0xbf880029002008020080,0x440155da2bb42fbc1001,0x919783186d4cc1960bb,0xb3e480c9282010be4641,0xa7e80440ef18d40a9ca0,0x2c072508368726400980]
private def g63D7Page63 : Array Nat := #[0x283b8086c05ec0a01a81,0x27806f00e5fe528010b,0x5f145a98557ea0b7010c,0x2190990b0116582cd189,0x87e3a83c750597fa18cd,0x896163a7034e05604b02,0xcd522c0a710906ff1a84,0xcd86ac79a61ab215e06,0x4af4782242db369e089,0xe49199604b025812c096,0x80216038400b02cfd75,0xd6431c0adc0b981ca0ac,0xd7d3b6500090faf25db5,0xce04e6071f8c4b02302,0x2334a08ea2198149d08c,0x10d604ac0d581b73cb99,0x382b02cfd75e40119c75,0xc68573871907858e1057,0x6dc0d5a19a0811e0b1c0,0xb017640d308686cee921,0xb568671097ea21990990,0x46758107562f7cca8890,0x6049fab2465cff5856b2,0x1f1da89604b025812c09,0x24205d4a21ba344aeba4,0x56e05cc0e6a16a0e3b22,0x1535700090b25da68ce0,0x23033813981db8158118,0xa3a8872823a886605274,0xc9199604b026782c8890,0xb16886eb43d6843d75c,0xb53089712893d18a9f85]
private def g63D7Page64 : Array Nat := #[0x4642642c06dc0b01168,0x655814acd6135d0ac096,0x9604b025812c0a13eb24,0xe08001fdc084a45812c0,0x282b0202bdd060171166,0x11126f944702b702e607,0x1db81539144b023025f8,0xa8866052742303381398,0xb025816be4c8890b2823,0x16024c81a6107510d604,0x7ba312c08c84c8580db8,0x6f57d44558135f945568,0xc09bc918d605efea2242,0xc0807bfa88908b025812,0x415811be9040017528b1,0x211093a23815b8173039,0xdb81b32258118133e001,0x88660527423033813981,0x604b02ee1e648cb2823a,0x3283ec00420ea21ac09,0x4291e109460100419658,0x1094647842519bf17822,0x3e6ff602303ec004211e,0xd58224391e1094601005,0x23c2128c8f084a397924,0x5c1938107e2424206b62,0x42f26d8e50f92084266d,0x1b3cd4777368a50f8a28,0x193812f0622703e73511,0xf5eed419bfc441cdc025,0x2a0faac58393095f72a0,0xaff448c35afe0c11d5f7]
private def g63D7Page65 : Array Nat := #[0xce6270a683cc1c70635,0xcbdc09934a14d071f212,0x8b9a131fe38a313faa28,0x8353768a3c8b4fc9f554,0x12d74264d285341c7c08,0x87ae251138127d560f18,0x7d13527a222931e6a4ad,0x61559345b4115cb61680,0x98507f09463396c219cb,0x3874ee0c2c9a2cdc1e98,0x2c0bbff12322c0a1d3b8,0xb026feb8fc48ccb02581,0x5cb3707217c10f509604,0x7fd251c85f051b49730e,0xf21338063a7a13326c22,0xb60a181efac6cc81dd53,0xa451af1bb5265a14d19b,0x48841e8a2fb44a35e376,0x6d1b81da42a9b6cd63e1,0xf08b7c043cbf6898f851,0xf4dde3d00432d066e84,0xb136d6200c3078e2f401,0x32e9a147820802405b6,0xc018c02cb98cd1b6dc78,0x9e3c01940200b3c018f3,0xa565610056fca3002143,0x9b838507b642a9226c30,0x6294157e6c0084dbe144,0x6785906a054c23580f32,0x80e4a10048064f880084,0xee021b01572624034035,0xa1db360042ee021ca0]
private def g63D7Page66 : Array Nat := #[0x8577da0a5ed9b0021402,0x8b0cf6ea8086272790b2,0x2f07f8010c80a0201e95,0x70601678031e780318a9,0xecd87b1c3624cb838499,0x34588a9e0c4e6438d26a,0x4b41580d3a62b2100b8e,0x7c4004329c8b38194aa0,0x1c9424e98802602a7e82,0xee021b017b02806a04b0,0x8010c01004016e021ca0,0x601073a79003323868e9,0x2015a0e15eac10951cac,0xc0200802cf9600c880a0,0x2d056034e98ac85bc018,0x5293e2002172b3f51a81,0x3502580d6829d31004c0,0x10e5077010d80bd8140,0x7afb66c00850080200b7,0x95b0aafd41432410fa88,0x31c3b6ec85b50911606a,0xc851fa8247ea0980979a,0x1b79231e8c25f5c21298,0xac0a4b1c4a358137923,0x242839ff30090a1f316a,0x9506b7b210e040a7f368,0xa0ba1960430382ffc011,0x3181b981c7e3162efca,0x43ca08ea219816bd1043,0x2c09604b02c5df9c7022,0x933979232e17c7f79233,0x7036d99b2420467b1ac0]
private def g63D7Page67 : Array Nat := #[0x6059fc9232190990b01b,0x3e62d410f24635812c09,0x1721a4e8ce056e05cc0c,0x10f98960460528be0012,0x60527423033813981db8,0x2c096043a8872823a886,0x6afd410bb60c4485581,0xcb040e4db6a1219dea57,0xc7ef2c44843213216022,0xef1120d604de48c6de48,0x674e483f724107cc5a82,0x419c0b0d6d163f980484,0x45811810be001210d6f6,0x19c09cc0e3f18a23c3e6,0x4659411d44330293a118,0xc9195604b0258125bf12,0x281bc0084dfd80891dfb,0x9325f9232afe54440080,0x8398fc0194025812c0,0xb02581207f92322c0802,0x63581672f24645fea888,0x1ac0b39792322c08bf24,0x22edca4dbf7b9465f923,0x244038b66afa0014dd7,0x17b88906b02bc48c023e,0xf4a1a6e8417820bc158,0x5010e0c4b4100cbd8ce,0x80e0511b0cdfec22864,0xb2f2814713c103c0a20,0xe00c79e00c6010057257,0xda7460042bdf3a001499,0x30ba704033c018c0200b]
private def g63D7Page68 : Array Nat := #[0x8054d50453c184011b8,0xedfd3ea35029284b01ca,0xc504013016dfb2100052,0x107c62403502580d683c,0x91f94a0042ca0ee021b0,0xa0ddf682dc0430080200,0x140403d2b12f3086ce0c,0x3c018f3c018ea5c01910,0x4cbed1431e088f1a200b,0x71e0f43bc71a47624cb8,0xd505642bf010f8e3456c,0xadedc0ca45025a0ac074,0x3541004c056f77c40042,0x80bd81403502580e4a15,0x80200b7010e5077010d,0xa01f78031ebc19400850,0x40120280805682015a0,0xac074d50564201004010,0x8200980900fd815025a0,0x5ec0a01a812c06b41a6a,0x100401005283b8086c0,0xa02015a0805683b8086,0x54159080401004010048,0x2403f605409682b01d3,0x6a04b01ad069aa08026,0x4014a0ee021b017b028,0xc9043ea21ee021804010,0x18d7ee7112dc0abf5050,0x13dcdd143db506c04bcd,0x319dc4a2581470c48fd4,0x70dd05a82b025813792,0xcc4830b8945bfc6888e6]
private def g63D7Page69 : Array Nat := #[0x604303181dbd904702d7,0x3181b981c7e3107c318d,0x14a08ea2198145274430,0xc08ea21ac09581ab0358,0x581190990b01b702c06d,0x6e82d415812c09604b02,0x430393a13815b8173038,0x4e6076e061ba0960460,0x4a08ea2198149d08c0ce,0x510ea21ac09604b02581,0x10a3adc11a0f4b7a2fb3,0x6040147e00c601005575,0x8017587ac2b025812c09,0xf00638fc018c4f3a0014,0x604b0213c8842522c0a3,0x1a107c0b187c0b1c8d09,0x8b4721fa0c106c323429,0xa452390e1783bc844732,0x2d1c875b83e830523423,0xd0ce9169e65148e43de4,0x85234291a148d0a50548,0xd08020080200948d0e46,0x400b3f02c7234291a148,0x6851f8031804279d000a,0x391a148d084fc8c42924,0x9604b022fc918cbf246,0xc0a46852342cfc0b1c8d,0x8d09604b0213c8842522,0x43234291a109f9188524,0x464c208666af60650b37,0x142203374201e958adf8,0xfb36b1dd8a319a41781d]
private def g63D7Page70 : Array Nat := #[0x9c08050fe100210b3b58,0x25d43b8b5260be874e06,0x20d0ff8b51805564e405,0x43bb840086ce14634781,0x820080200ab8cb00657,0x91f455140086cf0063c6,0x67d7ed6e0019f54070,0xc258053004c0745301d1,0xd88c82184c8c0a38beaa,0x3ca080477c60a0523b8f,0xe16a2464303c2d844404,0x87a84361095c1ec02981,0x910010e0f0a40eb21940,0x2580e4a1004c040f0b6,0x4a0ee021b0107c624035,0x27806f00f97794a0043,0xe10010eaf1f303e0021c,0x7843765136c20123e8ab,0x568d179d0f1e3cd47e10,0x36f4760d1c0eb978bb08,0xaf0bee2da8e976d85a74,0x84028e906508015a0d29,0xf1087a3407dc0e8a126e,0x4330841e1e00c84b6b85,0x25bbc21ba14b0bad47a7,0x80860d9b41fbc3840085,0xc1d80334bcf03a00436f,0xc78c104016f80879ff,0x634c4690ae977518059e,0x891a2c9f1230e148f854,0x5c135f8e346c41dc4692,0x407da8b9ae091f35c1f3]
private def g63D7Page71 : Array Nat := #[0xc161cc468eee8d11b470,0xa65cfa6207f2801090d1,0xc0ca35025a0ac06195b0,0xc4810ac046ff10010877,0x7c008327c1c32085d64f,0xb9f9f24065674c8c849,0xd40871f284537f8c481,0xc043941dc043602f6050,0x214020085c1940085d,0x45a314313812703a93e5,0x83284c7820b8c0a2a602,0x8340402b418746083674,0x55a12f0620f0063153e2,0x50fba10021402e7cc1,0x7e380108010040100401,0x75e904004fa416381003,0x983273f20418bc989021,0xf24064dba197c00834e9,0xc80190dfb04a054e5059,0x35a08bfd0142004c05df,0xdc043602f60500d40960,0x8020081c1940085941,0x804dec0ca122dfd0065,0x12f010fde1141a02015a,0x2140297b360f4e850e05,0x1804e677000a466ee100,0xcee00148010040167803,0xda38200868e0bce8401c,0xf0634b93e117dc8c8210,0x283b7e62202165040222,0xfc400421dfea2502b7a7,0x80d682963f488013011b]
private def g63D7Page72 : Array Nat := #[0x77010d80bd814035025,0x86010040143ca5002165,0xb3f47e00cabf98089b80,0xc68004374ba401940200,0xf91509ad582008024747,0xc11c109545568e970554,0x8b820703714243a520c1,0xad602908e851bb055096,0x86f76b502a485dc41bdd,0x3ec541c4e40c61dae895,0xd233ec541862c5e64d13,0xfb93448e1d507479103a,0xde0a01088e1d5060d782,0xd201901b95e0dde88a0d,0xff4947ad9560dbf098db,0x92662fbd2d932969b119,0xc0084074f801085f7a42,0x546d94b9b1004013be6,0x68e0042d65cd8cb9b107,0x2009507c8ec0086d75,0x4cfc90952d0c649d2b29,0x2d8a974b361973622e6c,0xc18a0c49a8f0fd28e8c3,0xecee29464e059f8360cb,0xcad8c9932f99751cfa50,0x19752fdfe38a38d13930,0x37d2c76114f528b6e37a,0xccb63e6a4d793eab4286,0xe4509a50a6835ad40f0d,0x53cb4fbd5499f18197f6,0xd5a3ca66ad1d593444e0,0x7cbbc85e9433bed0594c]
private def g63D7Page73 : Array Nat := #[0x629ba10e0c5d2b12f308,0xfacd540f000a6ec98bb2,0x5f738300b3c018e3bc18,0x796270ccdd821bac268d,0x106b830be901ad203dd3,0x843853197a6200b9ce09,0x69a1940bbb625a0ac074,0x858367032935f6d1ce,0x5afb686773b0c0e4f88,0x896039285484bd31004c,0xf90940b7c087be043eed,0xdc043602eed8bd81403d,0x4dd38c76fc23a4585941,0x80200802dc0432d86728,0xbc1949a4b7e11d30021,0xb3cf1e00cbb7a94c9a4,0x28080568201113f2830,0xcd1004010058f8e00422,0xc70739c21381d2e6898d,0xc0083e7382e7382e7382,0x6a04b41580d3a62b21b7,0x80a4f26100052c9ecfd4,0x806a04b01ad053a62009,0x6e021ca0ee021b017b02,0xda0ac8e98010a0100401,0x1e958979843072728377,0xcf0063cf9600c880a020,0x1d89c11bce0802cf0063,0xd6b8e692329db640739c,0x16f0063e73825739c185,0x5906a04b41580d3a62b2,0xd31004c044f880084678]
private def g63D7Page74 : Array Nat := #[0x2f60500d40960392849,0x200802dc043941dc0436,0x507e8004262d9b002140,0xf00640080200b3d8f006,0x1d3e00420051f8031e78,0xa247e00c601326f00210,0x973624c870546d9c573d,0x42b26f0021002acb9b1,0x18b9b147e00c78f568e0,0x1e2a92b2955fe486d266,0xbb9b09413d7a3acb9b18,0x272e482908bd8ba45ec7,0xd80bec2a9300e1f9ab0a,0x86efc424d336f3314d51,0x291e8eb55480fbb6228a,0xa21fd9e54381e1e45855,0x43fb3ca87993b6b0fdc5,0x601ef2a9bef4a4a311b0,0x16dc0028c4f60aa3fa14,0x5a0bbed040151e001460,0x480a0201e958979843,0xb019d915908040100401,0x4c048061f189409682,0xd81403502580e4a11d91,0x1bc0300a5077010d80b,0xad0402b41dc043009e,0xc8402008020080240501,0xfd815025a0ac079e98a,0x96035a0e7a620098090,0x2941dc043602f60500d4,0x89d0a2dc043008020080,0xa0c5c0851b3f104b91a1]
private def g63D7Page75 : Array Nat := #[0xdec31462fe0d084adc11,0x1a151ec5117ac5d4dd11,0x68523420f81630f81639,0x7328b4721b65c630d864,0xe9148e4313cfa291c864,0x43a7dc2642361b148d08,0xbc855784651d5e85168e,0x91a1c8e43d3cca291c87,0x2952863b90c291a14a0a,0x840100401004a4687234,0x59f8163cfc0b1c8d0a46,0x2342008021bce8005200,0x48d0b3f02c637e462149,0x8cb9b10040147e00c601,0x6001485cd88b9b1565cd,0x290020086f3a00148c7a,0x5cd886f412b2900e752b,0x48d0b3f02c723422e6c4,0x17362acb9b19736291a1,0xfc8c4291de564210b9b1,0xa47784998491a148d086,0xb9b1173621bd04ac]
def g63D7 := limbs80 #[g63D7Page0,g63D7Page1,g63D7Page2,g63D7Page3,g63D7Page4,g63D7Page5,g63D7Page6,g63D7Page7,g63D7Page8,g63D7Page9,g63D7Page10,g63D7Page11,g63D7Page12,g63D7Page13,g63D7Page14,g63D7Page15,g63D7Page16,g63D7Page17,g63D7Page18,g63D7Page19,g63D7Page20,g63D7Page21,g63D7Page22,g63D7Page23,g63D7Page24,g63D7Page25,g63D7Page26,g63D7Page27,g63D7Page28,g63D7Page29,g63D7Page30,g63D7Page31,g63D7Page32,g63D7Page33,g63D7Page34,g63D7Page35,g63D7Page36,g63D7Page37,g63D7Page38,g63D7Page39,g63D7Page40,g63D7Page41,g63D7Page42,g63D7Page43,g63D7Page44,g63D7Page45,g63D7Page46,g63D7Page47,g63D7Page48,g63D7Page49,g63D7Page50,g63D7Page51,g63D7Page52,g63D7Page53,g63D7Page54,g63D7Page55,g63D7Page56,g63D7Page57,g63D7Page58,g63D7Page59,g63D7Page60,g63D7Page61,g63D7Page62,g63D7Page63,g63D7Page64,g63D7Page65,g63D7Page66,g63D7Page67,g63D7Page68,g63D7Page69,g63D7Page70,g63D7Page71,g63D7Page72,g63D7Page73,g63D7Page74,g63D7Page75]
private def g63H7Page0 : Array Nat := #[0x140201f00004c04800,0x682f81e0640040480700,0xf0001000300a0020,0x8330342a0268da010014,0x90060f40280501200407,0x14000010000480384,0x5400848004000210040,0x1380401600c0200a020,0x483a00a1500081f06600,0x201e090160050180f00,0x7e054030000045d0000,0xa0740601100607801858,0x48008000020540203800,0x305302e0a40000a0040,0x8010281ec0500014c000,0xd1ca0000f80203a0001e,0x5a01c2680708e0200680,0x6872074098060030,0x880000000803802000,0xa86b0120388500200001,0x1004010038000120381,0x2c4a4018010000ac4e0,0x60140010100e40000b,0x10060040120101902b00,0x1802d0001240e81d0100,0x8d400a01c0100100e0a0,0xa00e0400080000021008,0x8018040180000381,0xd81085e10a0800607b0,0x87805402647016806074,0x383c0100640397702448,0x1701a004218760003740]
private def g63H7Page1 : Array Nat := #[0x40040c800042064038,0x20004102c00202000000,0x70018000000440280400,0x1f83b0040540f0030620,0x50a40240800a000018,0x703009c0380100e0a418,0x80d80b8050001ac7980,0x3ec150020d61244882d0,0x710a07c0b800821000,0xd80900a0fc1c80808803,0x240040901600e0486,0x40000303d0800100a8,0x80502480407a00001001,0x6c109910740100187605,0xb8500ccbb0050000040,0x2503e04c0281002c0e0,0x4c0080f0cf01643800,0x40200880e13a0340000,0x4241a02800623c100390,0x8050090682d000802052,0xc80000421c0900e0961b,0x1f0000840003a3a012c0,0x11c0001e0000000dc280,0xc004210090ac0e0f5861,0x2802f0505980901200,0x1a8f901c0e09201a0140,0x8e30360bc201ed14a3d8,0x2d090201e0040e830,0x60300a9fe1a40301a02,0x2c5d80200010c118010,0x278000160009c0ca004,0x1b000004360440cc00]
private def g63H7Page2 : Array Nat := #[0xdc0500080105201e5380,0x220b01383a0681fc074,0x86d127782b010d4d0081,0x46b5f0aa4056a70b2043,0xd40000018294186c17de,0x13c4037a20dd3c19031b,0x350b4004a22038285c28,0x207a023b0119a08dd42b,0x3447c00001803f914334,0x348c40f00000000050a4,0xc0153833ab118a80dc21,0x919d4060ea10450027,0xc53490bb64274318ec00,0x57443b605cc000000000,0x9cd413d30eae4476313,0x501085c538f17bc75cac,0x6870000041549aa8b064,0x2019370e9ec65d354958,0x110051df477400000000,0xb0c4e86ddf02800000f1,0x405dc0000000018376,0xc2ccb0a3000eae184000,0xac857220fb0015a00002,0xeff821b81ac78261d44,0x91a23064e10b8a43bc3,0x1d0403ff123c60bd8000,0x4113360709c2b1b44361,0x83454bb09580000f196,0x30f8b002a817d1408bc1,0x8394de701ba20d240000,0x4510a18d20087b060f44,0x1c62c71340000000000]
private def g63H7Page3 : Array Nat := #[0x54784c490b3cc59f000,0xd3062c4686614020360b,0xa12f68077000d7d1a,0x8c15ee1411925d015480,0x41ac0bf1ae4705993097,0x4af700dda186b46afe0,0x8d000008436d14728343,0x84a8710fa810a514ef02,0xd1c6a051b68409531a40,0x55c000000000000040c,0x7714848094608d486319,0x4d700003853ea1b1881b,0x643a2002080000000028,0x38639b013d00886058,0x60829c4bb710d2c59000,0x5a3121cc21640c62c111,0x425c000034175115c340,0x341b2000ac000030117,0x17770472a146c869f000,0x5815fec5c0547e346668,0x201eb44f5812db42b,0xd43dc017c2802d60e000,0x8fc4263f0e2c831b40dc,0x60e2bc68090f62c68161,0x5ff128f06143011e4558,0x1275084bc48aa157386,0x202ae604fb40f8a0ab2,0x3cf44747000b0574000,0x5a135a415d648b0035c3,0x31f70fc7c2ca90b00052,0x180eba04e891b6312954,0x2b704ed00003001e802d]
private def g63H7Page4 : Array Nat := #[0xc0d3b452400003c4bf20,0x15508ac05fd61392424f,0xc19fa40f083450000302,0x38550817400000506a1,0xe104502b495c8057000,0xaa018e059b00b7804539,0x4ce516f48408a1a9dc6b,0x342f5d03ed466a017cf8,0x5800000a0c30c14400d6,0x412b4046520df38265d1,0x9f20e68c07801239c54e,0x41bc215b54101e479743,0x9681f98018540e7b0b34,0x325c1d770b0ac16b403,0xea0b4b419c61592c69a2,0x309a1090406bf0f07423,0x842a6b10d5426e30d030,0x613c0da9483d152e10ca,0xe18880000302d4014f51,0xc34494b4606d05a082b8,0x46a3903171103c1279c6,0x3c840740a4fc63890703,0x80015b9175c821e21b,0x7502b00000100458641c,0x35a31063c6498100d85e,0xa0249348ed91e0910acc,0x9bc0567f00ee45b820c5,0x910e2c2f1a0ec6c698b0,0xaf91174c55640c5701ff,0x84bc41afb06b4106ff03,0xc6c00640b470162010cd,0x38529300f4038cc08]
private def g63H7Page5 : Array Nat := #[0xaf122c4352c0c78c0690,0x6dcb48d98300b0baf051,0xb920244423c6b8c08648,0x234039210f3c00009034,0xd05ab83ba34af10307a0,0x7b80787c27c016308036,0xb67cb1b2146a92019182,0x4b525bd02b8d1ec40b5b,0x219c2fe8185f46b6f00,0x260a09453a306fa05fbb,0x51ac00000a18bdc03,0x7c12861b0606d0f44300,0x458c64890b658479701d,0xe0271041c71798c56e30,0xde001a20004d15f80000,0x86e9f187400006055744,0xa8c17ee0b4c0628e08e1,0x61d0611308b1c197601,0x6817ea845b21068013b4,0x443b47ca453200003c0b,0xc865b0000345a55da0a4,0x28586511091ac478a08b,0x650d028f82d731,0x1d702874523e0057c2f2,0xc097d1517c44cd185404,0x2ec344905418539d162f,0x17ad4692c47a4057d5ae,0x40000182e78ae5a01765,0x4d3c12cb816df0ff7c0f,0x155602488d807160e08c,0xba2006da12bd467ef0bf,0x61198832861a13419dd0]
private def g63H7Page6 : Array Nat := #[0x65402880000f014746c0,0xd52c60cc2416eb189fc1,0x38c0fa41a0c000061255,0x1114017f00003819460c,0x1b13e6434a1079800006,0x693f0e24c31a31a30460,0xc1e0310514073a105bc,0xea1d1fdb1ae6860b0000,0xd08a7466d00000c357f0,0x2e0000046264086886e4,0xc6e500f968058310e801,0xe2c0e3e0202915c114b6,0xf284490148b7c1b0017,0x670e86019a4059bc6e2c,0x587a19c0805e61bbd033,0xa0658811a1121c10aa20,0x84c0000c0f9fc05d1009,0x119e74406e116053cc71,0x50b0f8703b9b0ff3c449,0x85a1300598195d11f942,0x7fc30a91434043c60c75,0x128c07eb02900000f15,0xc016d00000819d88276f,0x43970fcf0287e1699c16,0xc05540132906e8613cb8,0xc368025a0f398452d001,0x34652a097d0356f0,0xf7a0a0e860340fa8c1db,0x4432a0bf7c2a250e0ec1,0xd6c093d07f8c4ef11bd2,0x113802bf503890298612,0x3517d504848080702532]
private def g63H7Page7 : Array Nat := #[0x1f3804fe82f8b0d2dc04,0x9c391e16248110d03338,0xf25915d811af863a8053,0x91235404690524012d34,0xdd309af8494403e7c323,0x8379703c905ab70dad03,0xf645c871489c3242008d,0x1bb385b01da0e0459207,0x1f0303c64d31576c5d89,0x1b8c0c1341d2811c3859,0x7936310765848514786c,0xa03d684c65115,0xd1682c0b800000000000,0x3a51a37d21b00c4a4056,0x42d890a3a81c5b069552,0x8544a4507cac21cd03f3,0x7da437190dfdc66ef06,0x945a202bd917e600996,0x20d60797c05020c2ec20,0x602a4f1648c5f200cf79,0x6d4c4ba60c04c4260072,0xa15e585e061206c55920,0xff718ab424c606c6811c,0x444830a78c17b310dec2,0x2443bb01264029b01396,0x49fe0454e070c418f5d7,0x8802a6c6697102f46a1c,0x4fca0b240594211e945e,0xd42c5c0f0d01e8216e88,0x1f7c2dc25824d208803d,0x90a3c854710e4c0674f1,0x1d5195d8066110c0017a]
private def g63H7Page8 : Array Nat := #[0x851130f69d25c900e080,0x9285bc7055b822da48c1,0x155491d4f0a238145503,0xcf08a2c5131075bc32c7,0x3e0009fe85979054f41a,0x54220204030463b00034,0xfc0c08fa44c7c3b45167,0x715294311e079c0000e0,0x2f044c181af30f23c277,0x960a5069351dad1bc640,0x680d871a7153891022a,0x125dc152e12df8134c0a,0xc81860836e90afa43322,0x10eb1375c637e0bd2029,0x78320d0891c279244b48,0x3af8171748a4804bc0fa,0x7170704d1b16cd83d121,0x21a493c000051981412a,0x44640087ec32b70e7203,0x5d8471b0480c493018af,0x1b7fc2e62136e05b9203,0xd908948624b1733414b6,0x338a0f08c5e3d01bc834,0x98067012fb461e2020d0,0x6ae4148e04cb85207488,0x418c9c059c0e1ec64300,0x8e9092c42ef118b8c377,0x2e9f47e803a5d003281,0x8805e9c0b6a82b7d1181,0xfd08362d031c44e0f47,0xcc1224000050f9a400f9,0xbd64db0c42900e3ac2b]
private def g63H7Page9 : Array Nat := #[0x7c1d4110bd0251a13850,0xa19453520a7e4159e17b,0x10a764409d09b745e270,0x154a842b421712800e,0xe60102a80f0f0e3c00,0xc303c090aae4699412e1,0x1547439d50462459c901,0xf709b18390f071f42fb4,0x19a0f6d4677c05c391c,0xb0540347380000000004,0x27e1362e4918c2044067,0x40d07d36b70259c4f341,0x7d607e181ad1107dc36f,0xa0d1bc3a900003d2,0x64c105119b1854dc05f4,0xcff41f1c123140c2a0a,0x28059dc6957005e81799,0x65e10fd8211a06db805,0x385832041e449ca07208,0x5eec5b2800e64398803b,0xd0a178213e15da112cf1,0x18719880000609c50691,0xc850f7c823a0000345,0xa70565907bac076e1995,0x10640505a0d440147212,0xcb04f2c021d54ae83cb3,0x1d9c1759c23084477c52,0x20169c04c48048b05615,0xa39c23f80f1085b67084,0x10492036141298c23241,0x3c20106c3b5802ca8412,0xe042004b4c02c402]
private def g63H7Page10 : Array Nat := #[0xf81a3e12cc0000b1128,0x1b360126103a441d8317,0x3007a54203d173400003,0x1da84875c018f0155400,0x5409fa030c82ba30be74,0xdabc3d49132000006053,0x613b9844710347822a94,0x27a0665c68270f5e0296,0x46b2714528575407d212,0x3783085099cc2df01689,0x88c03b6317c4000090e,0xc5074d82b61117d05440,0x369d1bad403af1369812,0x2820fa48e68506d0f909,0x72543bd254c882eeb18f,0xa02ee43ad24f37c51791,0x6c201f6460d64957064f,0x2b8de042546d861b13c3,0x8fabfac0d55c527b1b54,0x17ba43330000100f1a0e,0xe00000458da090a84221,0x226817ff445c00000846,0xa8044e03ba8306000028,0x8bd44cbe068840ca6037,0xf477d437e5139f03e334,0x446066184f7301378427,0x444000e20852f21b2f06,0xb867fb13e103edb02e5,0x1867458a7181f868bf08,0x9717fa42c690431c1a7b,0x3fe0078c4262c0fa185d,0x944f0200dcc325e1979c]
private def g63H7Page11 : Array Nat := #[0x20bc531207b50008e0d9,0x6189700cf70d0b81a651,0xfd7153f0530206cdc10d,0xc2f700e91c3b0a155fc4,0x5382a101801c28ad1745,0x453103d80902826630b,0xa40a1351e4914a082482,0x6f7e1b3b025421038c2e,0xa8033c16b84689f02ea0,0xc446d1d0def86cc8144,0x703f546081168ec67dd0,0x3e10f4186a5316d6800a,0x458f60f55c6d9601fe86,0xf2c62341006c69431001,0x4560685c092945c7a1a,0xcc191bc5ca10f6645636,0x503000000000b075784c,0x2434c31a9b05d3c192dc,0x4a785150000000006128,0xb026b81c4609344257a5,0xfb509a9813901159c42c,0xc3f700003c0cd21b8cc1,0xef4098f046942e0e0993,0x2f3827eb096ad22ed0a,0xa000008553a0c0f86e61,0x89f0d740562d105e05a,0x46c9111bf86ed619cbd,0x2c7814200001412f0000,0x1362033ce1107448f01,0xe12ab435400002463d,0x809b0000080aba064400,0x4c44c5f0621c239b02bd]
private def g63H7Page12 : Array Nat := #[0x1a6ec5e1f079385bea0f,0x460f3240e860d3d04ab8,0x967866420014c08,0x380d56177942ad000000,0x14d02a3400f186216091,0xdc3152600001c6a800,0x700000040d6a0b90c234,0x4596e1795046a8040e82,0x7c0000f1055c2aa4d7e9,0x129d51e3d130bebc8c07,0xef14db43271137ec3594,0x58511364000030ca643e,0xe42ce3138b0280c00360,0x72c0000000034595a1ac,0xa7580433b41b4a5226d1,0x2900cb5c09e3164e84b0,0xc0895121a851f1106cc6,0x6e4185b4963c59810960,0xc89825bb0e0602ec404,0xf804080205a13aa01c6f,0xdb60e9982973169d84f,0xbc67c4171b444d3093a8,0x7be406071bdbc0cbe09e,0x34868414c34911435ee0,0xef31bc284c3506594542,0x3c9b12b2c35f5153200,0x7384690176d05ce70d42,0x5bf41b4919c40000218,0xfb050e80b0b03534268c,0x1d0404ac000080a9ec66,0x3c53d000b804e31107bc,0x8588130b19e384cf3007]
private def g63H7Page13 : Array Nat := #[0x20fd8d25a3090405a941,0xdd6198ec6c7446d48640,0xc3c531811850fb180a81,0x79044b2060886ab54684,0x15074292eae5d418181b,0x9818d7028b719860335c,0x46c80fe0430f60f3604b,0x64480219e9c612f0088c,0xa6a8295d1b53c3648063,0x50e7bc571f07d54222d0,0xdd000000000306334647,0x460cf0836022e60590c2,0xf9c395e1a7ac1c170cdc,0x9f74331d466580c6003,0xcd13ec00000126804dc0,0xd300818861f708f6404,0x2857a704760133000038,0xb8e45a420d6e45010061,0x914980000006e5c1bd80,0x8d14cd0137114dc0000,0x810b61b5c0410d0da502,0x7d44050000000008142b,0xfed46960000203b8d00,0xc50f5bc5786549041cb0,0x1cc3010ac65384584415,0x902a5d01e443ae900f84,0x4c49088b1a75c5bf31aa,0xd0cbf8581713fa819285,0x862012703b30468a83f9,0xc47710601456bc06a805,0x4805d590ea8442d50243,0x33a04f6711cd85fcf0f]
private def g63H7Page14 : Array Nat := #[0x380831123f64e22467b1,0x6bd7004103bee0e51d25,0x3405b70b1f051960e670,0xfcb462d20ede4189149f,0xb0b8482a0603068367d0,0x8820e81030251a5f4260,0x8569d051ac47fd54be85,0x988654f0ae7008cd0b04,0x1957407be088683c7302,0x2143b459a310344425e,0x25290c724413b0c1701f,0x20085302aa4013214a84,0x1c428d1b2885a8f07f,0xe101344c9c1b08000000,0x2a306a7054300e16c40c,0x40d9e1678c113c009056,0x481ea000024275d156e,0xb2e818ac126d832e913,0xf41bcfc2c4a14f001358,0x6142f002800c5d83f,0xd821d216dd510e213000,0xab1c15f6160801fab07a,0x142f3603d940b721,0x80219308630514af0431,0x27280bc08348958acc5,0xccc6a20174906bf217da,0x5040072a002f75dbc19,0xc50fe9061bf1ba8c64a3,0x4cd51971c1d1115ce85d,0xc49871909058e805800,0x31228e122000000000,0xe038400002173e833900]
private def g63H7Page15 : Array Nat := #[0x9200002c566d01380000,0x2c39085d05480000004,0xf9466b906ef0507d0c99,0x3805c709a60074f02,0xa81186845ae16be44c70,0x4515043dc1384147b865,0xb031450d94406c000008,0x5b04319d183d437dd12b,0x7002500ed805e0c54681,0x618cfc55ab0851c475,0xc508b0a2701124100800,0x4001ae2000480c4d0248,0x77204e9e13e9c125303,0x201ce9,0x23bd1b6f405fc090c000,0x3811fb0d1e41cac1adcc,0x485023681a2a444f0000,0x10cfa8091b0e5c43c6b0,0xcf01814000000003c42e,0x85e4016b40000617b201,0xa7436d815df053f80a47,0xd380a760be8809d004,0x92188251f7000020227e,0xb108f83de31bc9c02,0x84915115f8209413d00,0xb86c667a066c017c0000,0x4125ac5d400001c02c31,0xdf0000303b230da104e8,0xb3717a8000000002c5,0xd1846700d8d85bb0058f,0x13b0c45e607780000905,0x800002857ca0eb006d32]
private def g63H7Page16 : Array Nat := #[0x5b1814b8000000003856,0xd4442804da8656e49404,0x6b46ee7182641cd515b,0x64950000031a9106ae70,0xefae280000a006c0375,0x70aca04e6e082d02,0xe283eb61a3e83f521aec,0x97542afd16b2406ec0d,0x70915c247f157882948,0x46d701f284d4005c8000,0xf0233d18d9811eb0dcac,0x9a0c2d52114101ec21b9,0x94800c5da015840396f1,0x7be0052c1e2e0188c2e5,0xc6d6d152746c5c0b6e44,0x1fc12270411421801717,0x14240446d02a00117e48,0x59479d80300000243efe,0x43d6037e414a9145b425,0x14278f0500042ae048dc,0xc6ad00294000020c4,0x50da8c04040e6f06e000,0x181a0]
def g63H7 := limbs80 #[g63H7Page0,g63H7Page1,g63H7Page2,g63H7Page3,g63H7Page4,g63H7Page5,g63H7Page6,g63H7Page7,g63H7Page8,g63H7Page9,g63H7Page10,g63H7Page11,g63H7Page12,g63H7Page13,g63H7Page14,g63H7Page15,g63H7Page16]
private def g63D8Page0 : Array Nat := #[0xc81019032040540c810,0x40750c8101d03204065,0x5d832041740c81059032,0xc81099432042640c810,0x43540c8109d83204274,0x58c42040651081014c42,0x1081098c420417610810,0x4353108109d84204265,0x9c85404274148109cc52,0x44010109100403244010,0x4132440101511004052,0x59110041624401050910,0x44010909100423244010,0x4342440109911004262,0xdd9100435444010d4910,0x4c81019132040544c810,0x40754c8101d13204065,0x99532042644c81059132,0x50810dd932043544c810,0x40655081018d4204053,0x9894204163508101cd42,0x50810995420426350810,0x407358810dd94204353,0x98d62041645881058d62,0x8c8101d5640426458810,0x40658c8101923204054,0x99232041768c81059232,0x8c8109ca32042658c810,0x405390810d523204274,0x58a42040659081018e42,0x908105da420416390810,0x42659081098e4204262]
private def g63D8Page1 : Array Nat := #[0xd4e4204273908109ca42,0x988105ce620416498810,0x42649881098e6204174,0x5ca6404274988109ce62,0xd081014f420427299010,0x4176d081058f4204065,0x9cf4204265d081098f42,0xd48109cf5204353d0810,0xc054084309cb5404274,0x5d8210c1640843019421,0x8430994210c26408430,0xc05214430d50210c276,0x9d0520c271148309c851,0x48430195210c05448430,0xc164484301d5210c074,0x995210c2644843098521,0x58430dd9210c35448430,0xc07158830989610c162,0x152210c2645883059162,0x88430586210c06588430,0xc261884305da210c164,0x9c6210c2658843099221,0x98430d52210c27488430,0xc262984305ca610c162,0x5d2620c171988309ca61,0x988309c6620c26498830,0xc065c8430153210c274,0x993210c176c843059321,0xc84309d3210c265c8430,0xc271d48309cb510c354,0x19032440540c9109d352,0xc9101d432440650c910]
private def g63D8Page2 : Array Nat := #[0x442740c9109c03244174,0x9cc52443540c9109d832,0x4c9109c8544427414910,0x440654c9101913244054,0x1d932440754c9101d132,0x5091014d42443544c910,0x44076509101954244063,0x18e32440548c910d4d42,0x8c91019632440648c910,0x442768c9109d23244272,0x18e424405390910d5232,0x909109ca424406590910,0x44353909109da4244273,0x18f4244062d091014f42,0xd09109cf4244065d0910,0x44273d4910d4f4244276,0x148514c272d51109d352,0x149309c4524c27214530,0x4c072195301c4654c274,0x151214c37219530dc465,0x48530195214c06448530,0x4c05488530d51214c076,0x196214c0648853018a21,0x885309d2214c27188530,0x4c054c8530d52214c276,0x197214c064c853018721,0xc85309db214c274c8530,0x4c271d49309cb514c354,0x1d432840540ca109d352,0xca105d032841700ca10,0x842650ca109903284176,0xd5032842740ca109c032]
private def g63D8Page3 : Array Nat := #[0x14a109d0528427314a10,0x8427414e109c85384343,0x1513284273152109c854,0x4ca101d132840714ca10,0x842654ca109913284075,0x15232843764ca10d5132,0x8ca1099232841768ca10,0x842748ca109ca3284265,0x5da428405390a10d5232,0x90a10996428426390a10,0x84232982104ca6084353,0xd0e62843429821090a60,0xcca105db3284054cca10,0x84274cca109973284264,0x5db4284053d0a10d5332,0xd0a109974284263d0a10,0x84176d0e10d4f4284273,0x9d35284273d4a1099743,0xd4e109cb5384343d4a10,0x8c273d52109cb5484274,0x9c8518c0541463014851,0x14a309c4528c27414630,0x8c272152309c4548c274,0x992218c1768863015221,0x98230d52218c26588630,0x8c054c8630c86608c221,0x997218c264c86305db21,0xd0630d53218c274c8630,0x8c262d06305db418c052,0x9cb518c352d063099741,0xd4a309c7528c274d4630,0x87e72d52309c7548c274]
private def g63D8Page4 : Array Nat := #[0xafebdaf2bba7e7f9f23f,0xbfefdbf2fbbdeefb7edc,0xd773fcf73bcdf2fc7f1d,0xdff7edf77cdef77dbf5f,0xf73bfefbbdef3bbebf9f,0x63feff7fcfeff8fdfef,0x1c3a110e1c24850e0cc3,0x10ee144753e924287c22,0x38850c1d42060e210300,0xc48c3061ddd830750a18,0x70ee1831250c1839860,0x1838eeec1c38850e1c42,0x50a203a84101d41080ee,0x3a830c9cc3081ddd8407,0xcbbbb064ea1432710a19,0x876b9883a770c1939860,0x183aeeec1d38850e9c41,0x50421ae6210d6b1084ee,0x7776109d42884ea0c427,0x21d42890ea0c48730c21,0x86a814c34730c2477761,0x104a7506253a840d1d41,0x1081e38830f48b1878ea,0x3a820d9d42088ea0c447,0x39d4108ce2083e750426,0x9dda084eeb042774821,0x104eeb0827748413bbc1,0xb0e01128500bbc209dda,0x5860502c300c161c100,0x203c382529d4120b0e02,0x8a4161c16090a0705860,0xd45c0d0e29128514a43a]
private def g63D8Page5 : Array Nat := #[0xea2a05861583438b921,0x48717a43a8bc1a1c549,0x183428c52e1858910c2c,0x128161c8e0b0e4312852,0x148c0f0e4805872202c3,0x4ea1205870702c384412,0x5870982428401e1c249,0xa02c30d41a1c700d0e33,0x8ec121c720d0e3448751,0x18ac0b0e530587268342,0xf0e54058727253a93816,0x5863382c39941214a20,0x203c399929d4cc0b0e62,0x1a416182c0b0c1504853,0x87e29043d05863502c3,0x10a3e4c741f0a410f85a,0x10852c273a1605a08802,0x5a5c31041618d60b0c17,0xaa01a19580b0ea776715,0x155a0d0ca9078754243a,0xd0cb5068759a43aacc1a,0x48865b0243ad121d5680,0x293a2fc1a19840d0ab7,0xb0529d5820d0cc305876,0xd5760d0eba06856203c3,0xd0cc906855e0243aed21,0x686652632328161d8e0,0x70342b2c1e1d9094eac8,0xb401a19a20b0ecf56736,0x955e0d0ad2078768253a,0xd0cb048655803432bd21,0x48655883433541a19a80]
private def g63D8Page6 : Array Nat := #[0xd8842c6c1a19ac0d0cb1,0xc78161e3a0b0f1c07878,0xd5f80b0cfe05877d82c3,0x90afa05867b83c3bf129,0x68785a43ac2d6992100,0x50243c3121d6180b0d09,0xc44161a260d0b0e4b868,0x16200f0f1205868a02c3,0x4eb2305869202c3c8812,0x5878c0242c841e1e469,0x40242c5c1e1e3294eb19,0xca529d6520b0d2a05879,0x96020b0d0004859383c3,0xb0d2f05869702c340529,0x4859603c3cb4161e3e0,0x8a532cc4161a080b0d03,0xc14161a6494cb3205869,0x1a660b0d06058682a532,0xb0e6d05873802c34d016,0x4853783c39c529d4e20,0xf243a9f981d4fa0b0e72,0x9e521d4f20b0c7a06873,0x18f6090e7f48753f8343,0xb0e8d068540a5c31ed22,0x7874702c3a201619200,0xe02c3284161d3e090a8b,0xa781e1d4094eaa005874,0x5040b0ca305863a8242,0xce4921e8141aa3920872,0x4a655202c31dc1618eca,0x30a4121416194a0b0ca4,0xb841a1dc090eae016824]
private def g63D8Page7 : Array Nat := #[0x15c4910ee1048770a43a,0xcae84b85710342b8922,0x587732b3a3941a19d09,0x3a53ab9c1a19d290cae9,0x3b41a15d4970ee707877,0x19e090caf00587772d3a,0x70eef078777a53abbc1a,0x6866c2432b601a15e29,0xca432b641a19e690caf3,0xbd01a19b490cada06866,0x19ea90caf506867a2432,0x504dd12826da43936c1a,0x12816f09423704a05b82,0xf82c3d0c161e842508de,0xcf81e1e8094eb4005879,0x1e8e0b0d480587a30242,0xf0f4d0587a60242d141e,0x5869c02c34dc1216960,0xd02c34e4161aa00b0d4f,0x4ec161aa40b0d5105869,0x1aa80b0d5305869e02c3,0xac818b7540c5a2a06016,0xb6840c5ac2062d990316,0xe5baa072d150396b0c18,0x82d150416cc81cb5640,0x4c336cc820b564105baa,0xcc619b5630cdba9866d1,0xb5860cdb41866d60c336,0xedab1876dd4c3b68a61d,0x886dd4c4368a621b6630,0x4c4968a624b66310dab1,0xb0622b663125ab1892dd]
private def g63D8Page8 : Array Nat := #[0xb684115ac208ada0c456,0x4232802da08476b0423,0x32199418baec0066750,0x140ad4e805218700aebb,0xf0e055f7602aebb014a2,0xd87042fbb02175d8101,0x306c300c861c1112e808,0x288e180cbcec065d760,0x1814430c0a5e76052ebb,0xd08075d8403ae4201c36,0x5e8503ae4281d7e100eb,0x82fbb0a191d45108ca28,0x8b57dd860c8ea3086651,0x1c5abeec2d288516b23a,0xd0e2e5f7617323a8b832,0x67841632420b03618561,0x8aec20c5721062cf0c2c,0x8c5721462bf08315e841,0x1892bcc8495c6424af42,0xcca4b5d7621423290836,0x288522984191575d8970,0x3aebb11c3e1c8abaec45,0x11972108c1b0c4a0d872,0x148cbf08465e84232ec2,0xaec145d7606af4291972,0x5f7607aebb03db9cc1eb,0x8afbb04575d8221f0e0f,0x841720c20430e110d870,0x1420bf06105e83082ec1,0xcc6378d631baf4284172,0x5f7619323a8c9ca1c6f1,0xc06438d97dd86cbeec3a]
private def g63D8Page9 : Array Nat := #[0x8ec36186a1d0e385f761,0xc76bd063b5d831dae41,0xac64f5e851dae428ed7e,0x8e632946b194a398c9f1,0x606c3155798caab8c655,0x14175d8aeccea575d762,0xd8a61f0e505d76281642,0x906510d862b06c394d75,0x5f8328af41945760ca2b,0xb33a9857a14a2b90a51,0x98cd208c6baec685d763,0xd8ca1f0e635d7631b739,0x906640d863386c399575,0x5f83322f41991760cc8b,0xfae3a0f57a14c8b90a64,0xf08a107eb8e83f8e821,0x88041063e5e641e2eb2,0xd045b8d822d91419023a,0x5e642eaeb217579d0b71,0xe46c117229d0b0410658,0x17225d0b845065c8e822,0xd156cf0441648220c53a,0x8caa69a8655bf3a2adf5,0x5e76572f3b29999d54d0,0x610432a979d954430ea7,0x2b572115a450cac5e765,0x155abf08ad5e8456aec2,0x8eab28465592f42ab572,0x5c765c323aae171d964c,0xbae422dd9e116cc908b6,0xadd7e116ebd08b75d845,0x957cb8c8c25e855bae42]
private def g63D8Page10 : Array Nat := #[0x908c45e7662af3b2fa11,0x5f84622f42311761188b,0xcc232ae57a1588b90ac4,0xaf1720d78b8ecbd5c765,0x1578bf06bc5e835e2ec1,0x8cac65c6364af42af172,0x5e7666333ab3179d98d0,0x5af41b2d760d96b906cb,0xb357a1596b90acb5f836,0xd9a6bceccd667566c232,0xd06d25d83692e41b4979,0x5e85692e42b497e0da4b,0xe91424708a0a3841091b,0x3e08a0e3c45071d22828,0xd1fafae8fd7e747c3eba,0xaecf666757b4332bd9f9,0x21877dc4ba3ed75d9feb,0xf11c33e575d9f27902f9,0x3e97981fc430cfe5d767,0x11f4bd08fa5d847d2e42,0xccb075e857d2e42be97e,0x647586afbb41d91d60f0,0x733c2429921214beed0d,0x4397a121cbb090e5c848,0x9226bd0b0e5c85872fc2,0xaed155d7687c332c3d79,0x5e84882ec2441721220b,0x2f42c41721620bf0910,0x48575da4abaed2086659,0x1242bd09215d8490ae42,0xaed165e8590ae42c857e,0x5c838baebb46a199634b]
private def g63D8Page11 : Array Nat := #[0xbafc1c5d7a0e2ebb0717,0x49999d64cbd0b175c858,0xe4ebaed2b866595aebb,0xf07275e8393aec1c9d72,0x8665812f42c9d72164eb,0x62e414b0861a60430d02,0xcb17e0a58bd052c5d829,0x94e6baec6c5e85962e42,0xaec6e6a74372ebb1ce19,0x5d763807c39b97dd8dcb,0x790c39c0361ce0beec70,0x1bd7a10debb086f5c843,0x90fabd0a6f5c8537afc2,0x8ea787a873ecb321f655,0x6475404332a017dd8f0c,0xe2fbb1f191d4f8beec80,0x9f97dd8fcc8ea7e0c873,0x10f6c9087b0d863d0743,0xb08815c8440b3c31ed9e,0x5c8540afc22057a1102b,0x64b32226559112bd0a81,0x23d79911f2cc88c95644,0xd9230cca915d764386c3,0xf0e8a5d76451a4122975,0xd864806c3a3575d91a1,0x5af4222d761116b9088b,0xa6d7a1516b90a8b5f844,0xd9450ccaa25d764db33a,0xaec9d6a744e9e40a7575,0xd874faebb27c3e1d3ab,0xf2ec227972113c1b0ca1,0xa7972153cbf089e5e844]
private def g63D8Page12 : Array Nat := #[0x1104b8e8822a843a2f42,0x508835c7441cb40a0c82,0x2084492f3a24a39c9244,0xa46b92525a05292b0294,0x2108a1128bce8948e724,0x90c4502865e64422eb2,0xb04985e644c9442a5a3a,0x5c766fc232b7e3a09311,0xc24238571d9c708cae3,0x3897611c4b908e287847,0x15c4b90ae25f84712f42,0xcece48465722e323a17a,0x848473af3b3ae1195d6b,0x52ec23a97211d50f08e7,0xba97215d4bf08ea5e847,0xd9d8cceaec8465762f42,0x908ef5e76794232bc979,0x5d8478ae423c61e11df0,0x8ae42bc57e11e2bd08f1,0x36e1609b65508d75e857,0x11b90d02dc85816e4341,0x509422281a1434237216,0x5d76a0aebb4f48a12864,0xf2f424f976127cb9093e,0xd117a167cb90b3e5f849,0x128abaed495d76a2333a,0xf09455e84a2aec251572,0x8665a52f42d1572168ab,0x5ae4152d75da9cbaed4a,0xd2d7e0a96bd054b5d82a,0xa6c5509355e85a5ae42,0x70e059d7602d33a014aa]
private def g63D8Page13 : Array Nat := #[0x9d7604533a02295d0108,0x44143821061c11030e08,0x290e180d02ec0643870,0x1814830c0a9d860540bb,0xb08079c8403a04201e7a,0x808403cfc201e7a100f3,0x741c201e0a100f030807,0xc606106301083182871,0x909302c849838418c142,0x3084680842340c391e09,0xaa7307c1c211a0a108d0,0x8d5398450e1c1f3aec0f,0x845061c23030e119d760,0xc20810610438708c143,0xf06109e83084ec184272,0x82871c59418dec60c6f3,0xdc1418ee060c7701063b,0x94e098cab02c65583831,0xca3030651808328c0c3,0x10664818732c1c19460a,0x8383324141992060cc90,0x4ec19027a107f3b083f,0x96e79d0b73ae85b9e832,0xd0b33cc8599d642ccec3,0xac85d40842cc13a16605,0x82742ec0ba1767990bb3,0xe4ec19727618ba85085d,0x979020cb53b0e5c9e832,0xccbf02e65f9d862f2141,0x50660827330204197e09,0xbe8455dec22ae7618c08,0x6cec22b672115b3d0cac]
private def g63D8Page14 : Array Nat := #[0x3fa7981f33f08ad9e845,0x11f53908fa9d867f4f30,0xce86e9f847d4f423ea76,0xa6743821c39ba75d8dd4,0x820c39c2061ce13aec70,0x1bd0210de870e7082873,0x10df3d086f9d8437ce42,0x50e7eba843edcc21f67e,0x828440c0c22060211030,0x6c13223e05911f070881,0x22e06111701088b81874,0x113d030e9f838445c142,0x7089e82844f40c227a02,0x9d74494f4220e7611070,0xa4f3a25275d1293ce892,0x24e761d293d08949d844,0xd12a810893827449c0ba,0xb02869d864aa14225609,0x81744b4f3225a7a050d3,0xccf3226502112d04e896,0x2650a113304e89981744,0x5348102979d874c4ec3,0x25001180004ec32690a,0x78006a0054004080330,0xe380cb00b480a3008a8,0x13b01278116010800f38,0x19d81878171815f81518,0x20581f401dc01c981b60,0x269025982480234021b8,0x2c102b302a10293027c8,0x325831202f982e302ce8,0x38e037b0366834e03388]
private def g63D8Page15 : Array Nat := #[0x3f083df03cd83ba83a78,0x46c04590446042584048,0x4df84c384b10490047e8,0x56b854f0532851a04fc0,0x5d985c385b305a2858a0,0x6510634061c060205eb8,0x6bf06ae8693868406698,0x7310715070106eb06cf8,0x7a5078b8772875d07440,0x80787f307dd87cb87bb0,0x878086108490831881b0,0x8e208d208bf88a5888b8,0x94c09350921090f88fa0,0x9b489a0898a897289630,0xa298a1389fb89e309ca8,0xa9f0a850a6c8a540a3f0,0xb128afe0aeb0ad20ab98,0xb700b5c8b4a0b348b238,0xc0a0be20bbc8ba40b8a0,0xc720c610c470c350c1f0,0xcdd0cc50cb30ca08c8a0,0xd3f0d2a0d168d050cef8,0xda08d8e8d7b0d648d510,0xe148df00ddb8dc78db38,0xe7e0e680e520e3c8e278,0xee78ed18ebc0ea90e940,0xf520f3c8f280f128efd0,0xfbb0fa50f900f7b8f680,0x2a10138ffc8fe78fcf0,0xa11085106b905590411,0x11110fc90e390cd10b39,0x17a91689150913c91231]
private def g63D8Page16 : Array Nat := #[0x1e091cd91b891a491901,0x253923b1221120911f51,0x2c792b2129a928312691,0x33a9324930d92f692dd1,0x3ab1394137e936a13531,0x426141013f693de93c51,0x499148214699451943b9,0x50c94f694e014c894b29,0x57e156b9558953f15259,0x5f215de95c495af95999,0x66d1655963b9622160b1,0x6dd16c516ac969716831,0x74a9732971b170716f31,0x7c197ad979a177f97639,0x8399825180817ec17d71,0x8aa18931880186e98539,0x90a18fb98e818d598bc1,0x98a9972994e1931991b9,0x9f399de19c919b5199c9,0xa5b1a439a321a1d9a089,0xac19aaf9a9a1a869a6e9,0xb319b191b051aef1ada1,0xba49b8f9b799b611b479,0xc291c141bef1bd19bba9,0xcb41c9c9c881c731c4f1,0xd211d0a9cf39cde1cca1,0xd899d721d5e9d499d359,0xe021ded1dd31dbd1da31,0xe7d1e641e4d9e329e1a9,0xefc1ee01ec79eb01e961,0xf699f571f429f2c9f169,0xfca1fb89fa89f921f799]
private def g63D8Page17 : Array Nat := #[0x39a01e200a9ff89fe29,0xa5a092a07e206920532,0x103a0f2a0e3a0cea0b6a,0x1702154a1422131211ba,0x1df21c1a1aea19aa189a,0x258a240a221a20e21f02,0x2eb22d922b42299a2772,0x372a357233f2329a306a,0x40723eaa3cca39aa3862,0x482a46ba44ea436241c2,0x52aa50aa4e6a4cc24972,0x5ac2592a579a560a545a,0x631a613a5fca5e3a5c82,0x6a6268f267c266b264ca,0x71026faa6dba6c926b82,0x77ea7682749a7372721a,0x7f5a7dfa7c027a42792a,0x87fa8652842a82c280ba,0x8f128daa8c828b0289da,0x951293e292d291c29082,0x9da29c1299829742963a,0xa46aa342a1caa03a9f02,0xae22ac9aaae2a95aa792,0xb4a2b3b2b28ab11aafaa,0xbcbabbaab9bab7cab5ea,0xc2dac17ac032bf22bde2,0xc8eac7d2c68ac52ac402,0xcd9acc72cba2cab2c9da,0xd732d4ead322d0facf92,0xde62dcc2db7ad9f2d8da,0xe4a2e372e23ae102dfd2,0xed82eb5ae92ae722e5c2]
private def g63D8Page18 : Array Nat := #[0xf4d2f37af1faf0c2ef42,0xfb7afa32f8eaf7a2f63a,0x433021aff4afdfafcc2,0xd230bf30a4b090b078b,0x15db147b11bb0f730e13,0x1c6b1b5b1a6318c3174b,0x23db21031ff31ebb1d7b,0x2be32a5328eb27bb2663,0x342332eb31b32fcb2dcb,0x3e3b3ce33b5b3863372b,0x450343ab427b410b3f83,0x4d234a93493347f34673,0x5213512350334f334e43,0x581b566b551353e352fb,0x5dbb5cbb5bc35abb59bb,0x644362c3612b5fab5eb3,0x6ac369cb68bb67ab6693,0x71eb702b6e6b6ce36bbb,0x780b76eb75db74c373a3,0x7fa37dd37bdb7a13791b,0x85db84b383ab8293815b,0x8c438abb890b87db86eb,0x9363926391438f938e03,0x9ae398cb971b95639473,0xa36ba21ba0539ecb9cfb,0xab23a9cba80ba673a523,0xb1f3b09baf53adf3ac8b,0xb983b7e3b6a3b503b393,0xbf8bbe9bbd83bc8bbb53,0xc593c3fbc26bc17bc083,0xcc0bcb0bca0bc923c75b,0xd253d08bced3cddbccf3]
private def g63D8Page19 : Array Nat := #[0xd9b3d85bd6e3d56bd413,0xe19bdfb3de23dc4bdae3,0xe713e61be50be3e3e2b3,0xefa3edbbebf3ea03e833,0xf523f433f32bf1ebf0ab,0xfdabfc5bfa4bf83bf64b,0x4c40354021c00abff2b,0xe1c0c940afc08ac06fc,0x16b4139c127c11040f6c,0x20041e641cc41ad418a4,0x26d4255c245c2314218c,0x2fcc2e042c242a9c28d4,0x36343504339c326c315c,0x3cd43bac3a44386c3744,0x43f44294411c3fac3e4c,0x494c4844473c463c453c,0x527450444ed44cb44b4c,0x597c581456dc555c542c,0x60e45f6c5dfc5c8c5ae4,0x69146764657c63a46244,0x710c6f846e3c6cb46b0c,0x783476bc753473c47254,0x7fe47de47c847b2479ac,0x8c6c8ae487b4856482a4,0x987495a493248ff48e64,0xa14c9ffc9e949d249a94,0xa924a7aca574a47ca2f4,0xb22cb0ecaf6cae0cab54,0xb8bcb73cb5dcb4c4b38c,0xbee4bd9cbc9cbb9cba1c,0xc6acc4d4c344c1f4c05c,0xcd44cbeccaacc93cc7e4]
private def g63D8Page20 : Array Nat := #[0xd4c4d30cd154cfa4ce84,0xdbecdac4d98cd7f4d654,0xe16ce06cdf54de2cdd14,0xecc4ea1ce7bce584e354,0xf634f48cf30cf15cef1c,0xfdd4fc6cfaf4f9b4f7ec,0x53d037501b50064ff14,0xb6d0a5d0935080d06fd,0x13dd11c50fad0da50c85,0x1b0d19cd185516bd1535,0x224d20f51fe51e351c7d,0x277d266d257d2485237d,0x2ccd2b6529f529652855,0x31ed30dd300d2f052df5,0x3785365d354d347d331d,0x3c553b653ad539dd38ed,0x429d41753fdd3ed53d5d,0x46b545d5451d444d4365,0x4ca54b254a1d491547bd,0x51f5500d4f7d4ead4db5,0x58a55775560d5505535d,0x5d9d5c955b8d5a7d59b5,0x62ad61f56135602d5ead,0x66ad65fd6535644d637d,0x6b2d6a2d692d684d677d,0x714d70556ec56ced6c0d,0x78ed774d757d738d725d,0x7f6d7e557c7d7a8d79cd,0x847582f58205812d800d,0x8bd58a3d8865866d85e5,0x931d91b58fe58f158dad,0x991d980d96cd957d946d]
private def g63D8Page21 : Array Nat := #[0x9e159d459c759bdd9abd,0xa3c5a27da115a00d9ee5,0xa8fda845a745a62da4bd,0xb085af8dae0dac2da9a5,0xb5e5b4fdb43db305b1d5,0xbc35bb05b97db895b71d,0xc045bf45be8dbdd5bcc5,0xc465c365c2adc1f5c105,0xc9c5c885c77dc66dc565,0xd035ce4dcd4dcc25caed,0xd7edd745d58dd3bdd1fd,0xe055de25dbf5da15d915,0xe8ade70de4dde34de1ed,0x3e0ded35ec05ea65e98d,0x3e0e14a1460a72c8e8da,0x54c21430413657050a8,0xa4d524722a0cb816358,0x12d100b259511f892223,0x6451692206852d8f4a50,0x886324d1f4469b229120,0x2808060429e0d2755681,0x341c4e45948904607a49,0xb71b1e123240e185b504,0x80f17a20680343e12944,0x59422421c9522c31050a,0x1051283c119c04016832,0x62cc8999085c05044f22,0x130702d1633a29806253,0xdd683a1b7506f50588e6,0x31d183212c89d8506c20,0x843207c6450b9d587712,0x7094160440102b314ad0]
private def g63D8Page22 : Array Nat := #[0x211c4c110a00b55a687a,0x5960c4944a671368ba66,0x2c4a3aa6071f5252b3c4,0x6144a5fb5a310dcf2036,0xbe59476eed706eeab9d5,0x85fdb1033b3cd821885d,0x872f6e715b2843b63257,0x7833e0be8d0f28182155,0x7b44c9750f5f026d82b6,0x4287c17d21966d561358,0x56160cf82fa324375b20,0x5911f012602b0d0eab9d,0x360ad9e44fc17d18b0bd,0xad9e1f530855619baf5,0xd1d1f1325d42f7ff0516,0x327e5e518eab38c87c17,0x1ebe809c7559e0d38afa,0x190e3aba4730f68992ea,0xb0b90df55960d38afa34,0xc82f900c815862757902,0x1faac9a09f0be8c585ea,0xcd976cc2b6686faac98,0xfd0188bad9c9c588102b,0x321e17d1d1f1325d42f7,0x138eab393ab4a1da868,0x8eae8e6fe264ba852ffd,0x7d1c91402d7faac3e827,0x17d1b408715f479087c1,0xe12d285da6e2be8da77c,0x17cffc769ba436b4c07f,0x2fa3969f8664eb03621b,0x3aba3e810e2be8f210f8]
private def g63D8Page23 : Array Nat := #[0x260d2b6682785f46d04e,0xa74138eae8e5c75c3320,0x5b5221ab3e7afa5b5221,0x2c75f4b6a44351634d3a,0xd48869cf5f4b6a443467,0xa69d2da910d49f9ebe96,0x3427963afa5b5221a8b1,0xcadd557265cf5f4b6a44,0x1973f93e80019dbaaae4,0x34961d3c28019cbf0978,0xbf22470b427e14486ab1,0xd33ffd1cf4e40025b60,0x1afe0a0012e3f9809c90,0x93b07d91a24d39aa30fd,0xa5a0f8cadd55726508fd,0x4c40cf9ff9db3c9881a3,0x3e8d395fc0680cd9ed9e,0x40f20c70a8f9af662e1a,0xcf34220935fd9b62470b,0x3781a0bc9e80fe2368c3,0xca3c63e8820925a701fc,0x8819fa5aeac999baaae4,0xc9223f861400cd9edde6,0x12b0f3d39000943c8397,0xff1af4000ce3c63e0a00,0x88470b32af9838474925,0x8012d4479f0aa8012e38,0x3287a891659a63aaf580,0x4317fa7b931033b5283e,0x8ce58a6bd1965ebc0240,0x4ce63e2ab2093585031d,0x67cd7564cb35f3d61082]
private def g63D8Page24 : Array Nat := #[0x7e102800862ff4879a20,0x1c1c23a488feb6302667,0x40095398fc2aa004a5f,0x9a3fc27c98819e6be7ac,0xabe60c765213ffaee101,0xe78aac82517a2211c2ce,0xb009531d57ac2104a511,0xccff59428095be3f33b0,0xca3024ef8fccee281247,0x2e339746e8b8cc3e67fa,0xb371963b745c65ac29ba,0x2a66334be388a22868ed,0xa491144474c1832668fd,0x48f91ebbc97425025f1c,0x1822ce06e0f2b8b15703,0x281306013707e766eee6,0xc9fed0093347ff26887d,0x8841dad0a5872e5d44ce,0xf05f64e9f852dc10c4d3,0xc066430fc6be0459249e,0x89acca9f6f06c6557266,0x60a8f5e18585bdacf1ff,0xea4e5f61ff1759879f4,0xec0a42a7c3c45a663cfc,0xc5d44cd4ddb0290a8fe0,0x40e4902f841da42868ff,0x880cc853cfc0d6281e7b,0xe101b19e385ee3b59b1f,0x90453368ff3d01391eb8,0x5fb0202852ff01decc7e,0xffd2ea266949fe273a17,0xc300d245657dad2933f7]
private def g63D8Page25 : Array Nat := #[0x60a428ff3d0115242f8f,0x5634363e301990a0fabc,0xa522385e2d3b59c9f570,0x86df55e809c90abe78c1,0x61f95ad59242b9be4942,0x8ff84255242b9be49428,0x8ff842791c7e5696b23c,0xd67004e90afaab927434,0x8aaed70f95f40032cf23,0x47a674ff0131e9981553,0xb397fb041f659cbf8314,0xf3fdc2000cc5f0e36d0a,0x23887c81a0b0f9a16899,0x8513ffc73dab00094db6,0xe3f1af8ca00128e720f9,0x3dbe18819d3d7e13480c,0xe12acca9f6f862066afd,0x11048aefc5863e40d11f,0x8282fb0fe1030671e7d1,0x3327c308d80673cfcb8,0x498ff085a2664ff6d09,0x663cfcb100a479ed580,0xce587cd2acccd9ff862,0x873d00840d2db65c43e4,0x102187e35f0a820929f,0x925c3ed6c6000d18f06d,0xf3d0c200495f1f860c00,0xac4d1a1b1f1a0c20430f,0x9049ef2f042de40d04fa,0x9df55e868412557cf183,0xd88c2800871f998b5804,0x9b50244cff424a8093cf]
private def g63D8Page26 : Array Nat := #[0x650434cff424e0481f99,0x23fc31cfd1a092efc752,0x5e0988490f5d6440240d,0x4307d0dcc8030691f63,0x187c6304c42473f6230c,0xc578200c1a39fb118602,0x25c24c3f531186021c3,0x480f01d462060d323d77,0x78aeb10306895f1e04b8,0xa8e5f2492f56db800338,0x12cabfed332b26895b,0x9df2f150009623df4e5e,0x47c4fd9194bca169a669,0xed8819e1e29ba74c2044,0xcc488c43c0120218bb75,0x346ad4638547e534a325,0x5e98e220929d25f699de,0xd01a0308a4efe1b346f,0xebfe03e504124308cfe5,0x1f1b4e80cc5e23f6c40c,0xf4c71104a95ba8c70a91,0x640cf33be5f28209423d,0xe491df857400cc5dbae4,0x4a497da66564d1ab51cb,0xc078a8004adebd397800,0x1a4be51d62b2601a97f,0xb8309379b337e3600b26,0xc5c8083cd9c3848bb0d9,0xc589300352749c5d86cf,0xc85e50e524d003547cc6,0x6362e4901a65d304a4d0,0x5c6542f287296501a63e]
private def g63D8Page27 : Array Nat := #[0x9990cdfd2a663337b74,0x23e346b8426642f3eae1,0xe330c4e3c151d3a403f6,0xfe3a93a8f539143b5a23,0x1b1a20abfa0cb199c33,0x3f9b8ad31336bbf80888,0x65b7915c841287cfa603,0xc5fe8c586d667cfd876c,0x66528b0decf1d193dacc,0xd28b11f19c7389c782a4,0xfa36c5216670be85648a,0xf5a57a899f5c2d8a42d3,0xec36b268ee1ebd44cd1f,0x1b59338c4f0c72484807,0x601f99c33fe358a03b5a,0x7ccc86dd785aa407fa30,0x4ce3788e16a8edff1825,0x71be7eac9203fd2300f4,0xe9d44d09fad2b4ae89a2,0x591c1e444189a1a3ca0d,0x670791524a6869c6f9eb,0xe604a7d56263ca0de8d6,0x431c5f2b73e0be9caf86,0x8b056dc6c25f0ccc34e3,0x1f01e29ddc2410c784d2,0xdd693330c34318fcada,0xd7c6c7a678521ad34c34,0x3b1033063e0a23d33f6d,0xc44127df90f6204367ee,0xcd3385f9410491ce271,0x127b870c6899abe16c64,0x43067f9c4029189e5e00]
private def g63D8Page28 : Array Nat := #[0xdb59b8f41271fed00620,0x310923f5f920f5a0923f,0x3f8865fd2f09286dd7d,0x1c2458340de23d3109,0x9a00699c6f5c7580490f,0x44e37af3a81223ca05e4,0x1da6b60d31e502f2ca03,0x83447943b4d6e834e4b0,0x794238b741a325808e2d,0x61c3417d7c0b2301c34c,0x9c10c978f1498faf8161,0xd97ce038660850f80f14,0x19d21b0e194d96d0510a,0x7c4c14144307fe59180e,0x339646038662c2c38653,0x7cc50828862fcf93701c,0xa14388f14742978f1464,0x92755a33ebe99124eab4,0xe932287486ae939c3fc8,0x656cbe6495b34190ea6a,0xd56719d4d5d19b0fc92b,0x97dece11da868ffd3329,0xa7559e4cf35746cca755,0xe8dc83aa476a1b3ebe95,0x9d56982a79aba38a9e6a,0x87f9124eab467d7d3224,0x814753574891d4d5d1b3,0x814f0704536429e0f147,0x80e08a689d41e28d3c1d,0xd3abc32495b34f06614e,0x4b53268d3c1989d21a22,0x95804778053e06b09717]
private def g63D8Page29 : Array Nat := #[0x9a472bdffe844831409c,0x12c82302796585f545b4,0xd4dd57564cc2319c7ff8,0x75a0006b8fab6c18b800,0xb5ca5499929bf8e30dbc,0x2a8c00d41fea8a20acd0,0x5d330768f7952a8fab6c,0x4bd9535e0a00550fe11c,0x3eaa0006a5fff123ea02,0x5ff4de4fa000696ffb7a,0xc0ba0b42507fc25dc0cd,0x6a8fade94204b42fbf,0xf404d201a1bdbe32aa46,0xc0280ae8ca5d28a86ea,0x48f1feafaac2803c6bab,0x24008035ee1f0b285003,0xfe240080303fed3c92f0,0xc7eaff0104004b3fedbf,0x844004a1fabfc0410012,0x881fb3fe11001287ecff,0xd8bdc703573094b4b122,0xa17bfcfc2a182a5072ec,0xb17b8e0682c83f545b49,0x1a13cc7ea06881b1afb9,0x611a0006bcffecd8bf19,0xe853316a3198cd1d0dbc,0xc2a32bf30b61890d5b07,0xff32ccb5b17e632ac08f,0x67164ee83a2c6302263a,0x12603f8ec32c07f0d660,0x13c9bf840852bfd4b801,0x93002250dfe49aa41008]
private def g63D8Page30 : Array Nat := #[0xf684285fea9a04485fea,0xeb51be2c295e8c744127,0x70bb819d3ed14d3e9842,0x1593425c5d2d8d9fbfa,0xbea8bab3eeb77f9f891,0x2be98ffbc1c884e4e6f,0xd68001a83f976e2b800d,0x24ad7445791e38c36f1,0x68581d5eb23eafdf0bcc,0x7ff0a1400cfc5f658c00,0x4feb62605b6ff7e2605a,0x524dfc208153faf8981,0xc87275e26600a493fa12,0x1514337cf1ff7eb9d806,0xd3c80941fcc476e5c408,0xf245e5a9f5e69568e733,0x9d1ce67a79012b6796db,0x4a75c1cb30fe1474b664,0x7ea0403845a1d70a0055,0xf3f7e11af4000d2bffe3,0xc440a0181fddef30300a,0x159fddef30300acfd773,0x5dde02004a3fbbde6060,0x85607661d77780801287,0xc00fdf70338591fc8b55,0x6c6befe50914f7a206a,0xa0781b1afbedf829084,0x5fb19b62e1f946c97b7e,0x717e32a7c941f633d750,0x501511263afd7680cd5a,0xbcc3214c6de6190a578e,0x2a0c4485e3940544498d]
private def g63D8Page31 : Array Nat := #[0x2c8fe458dbf4c850bc7,0x15df320591fa8a177f91,0x6d2f8a175a806eb95d0a,0x19b43cbe93dc0ce9f66b,0xf51034a71dbf07902103,0xff4707044e4e8fc1bd3b,0xc3fb78acb800d138af9e,0x7788f1ac8093b176df91,0xf47cf20254fe2e8e791f,0x160549ff49850033a803,0xc2c0a8f3c18581546de6,0xfa5814c6de61605479e0,0x32f035af1ca822124c6d,0xccc0d0694d2867fc48d5,0x72e204301b1b47fe7bf5,0x4fbfb58ab84a0446734b,0x61761dca468e7339e942,0xba1bb1a34739df54a125,0xe1019f83c5ae540d11c2,0x642ab0dbcc321557fa84,0x90aaee7830c855773c18,0x3926c36fd3214d86de61,0x5ab38cd1801541d7654c,0x33c6212c13d78fc62b04,0x979e20c10002aebae087,0x343a499febc7e31cb04,0x44688ed601f06665fd37,0x325650dc64cdafe5410e,0xa8635e0723cc4d11fade,0x12c14efcca47967fcf32,0x99207ffe2305142cf1a8,0x8ef573c0819a34d79e3d]
private def g63D8Page32 : Array Nat := #[0xa494379b476b2c700266,0x8fd40f1963a619b227f8,0x9a2939d8d59e3f503c65,0x42947ea066cb1d300d89,0xd783ffe3619bef8314a7,0x57f8334237a0608b381b,0xd45c951216b97e9b1233,0x74e7a4d3dfe9b4ca267,0xcee998407c29f0356370,0x4566b1cafffe9500b564,0xc7c9b8290a18efe54400,0xae280a592a55bca45566,0xa45a661e3fd5df70a87c,0xdc2a1e31e80c9529f17c,0xfeff0100052478ff577,0xf310308926fe7e814315,0x81021481fdfe02000a4e,0x73d267de780589207e7f,0x14d09f93a5bf033e34ba,0xcfd4e5f1c0cc5f6e4458,0x3fc58c080dedf6e44598,0x387e1b30328756cbef00,0x850a4e7e050a517e1429,0x9498fc2ca4d7e14293df,0xe9c96ce0c3dc2f429f85,0x9256ffefd00b564ac6e2,0xa6fc200ca36ffefd0097,0x200ca2fc283141e61418,0x873f024c4e7e048c9efc,0xfa3220ec68674e3547c2,0x5336c7ffa3220e33b7f,0xf80ba501e1f62e812900]
private def g63D8Page33 : Array Nat := #[0x63ef21749cfbc85d273e,0xe17a147b027230f604e4,0x96696749a1aa22c3f85f,0x67f7ee0696fff06c440,0x9457e7f46400d669ecba,0x15c9cfbc42b941f79083,0xb0209473ef2107283ef2,0xb06bd67a4d23d8135187,0x4d2867fc4af9781ab3d3,0x20e34c7e7e6a0041d8d,0xa537bdd2174a6bf3f350,0x5c917bc85d27bdd80b,0x77604e46ddd81391f757,0x614e6e19988813b89a61,0x12cc423813b8dca61c17,0xe04e6712cc3b3c111663,0x93432eb83a998c4d3108,0x5f4f34328b82284217e1,0xa78ba5209934eba3a109,0xaa04d4cc23bc02985a4b,0x2a1170268e57fff42109,0xb71f204001a4633f7fe1,0x1116f37d80000876ff,0xab7e234419d1cbf45125,0x46c033f7fc6488160069,0x66aeffcd101a00d1c5fc,0xcf9d4802a864e0df9c56,0xf10802ab7fff8840155f,0x800937f3f4a900576fff,0x64d13fc6090012779e12,0x7e4e5ee02ce5d32e9482,0x7b80b32ffe7e16982a4a]
private def g63D8Page34 : Array Nat := #[0x34cf1fcf1ad34a4f539,0xfe1acc0cc9ff61fc4633,0x49c9f950094df6a01280,0xf21c093df6a0128bfa80,0xa35fd3085d683f0e049a,0x120ac965d3c5d2908da1,0xc7f3c6849392d6ffcfc2,0x129bed01129bfa8893e9,0xfca624d7f51127bed01,0xe9e2e948264d3792944a,0x4d296b7ffe842d3054b2,0x1fffac0088fa7dff84ab,0xfcb002248feff9600449,0x8008cc3fff580111c7f7,0x6c66a1fdfe09022477e1,0xf1d94b95b437ff834024,0x4a2bf3df3424158cd791,0x14949e791452547df146,0xd8c3118fbcd19273cf0d,0xc2524ca11279e4a52503,0x1f9f98800233635c81ce,0x31b1af23e3b2d36364d5,0x29bde6b093d7e7bcc040,0x27bdcf0d6129bdcf0d61,0xc1a2246ec6888d7bcd61,0xb2bee72efad944e6bdd1,0x1d26befed84c6c620749,0xbe54b119fbff0d31b188,0x794c49dfbf65794c496d,0x199b6f9102c468dfbf65,0x777f6150028d1dfc8805,0x49a47c71f2be06248392]
private def g63D8Page35 : Array Nat := #[0xf007241a4f6b699ca3db,0x8f7c8d8701284633aaf5,0x44579217ececd45a494b,0x924ae3df2361c04a99f5,0x15732112e9997ec891e7,0xffb7e50010d75a463480,0x1aabfa01836d0001133f,0x10061673577daf84c040,0x1f48200259cdbbf3f930,0x254cef1f4820025ccef,0x3bd78c4004a99debc620,0x33c1d0997bc721e84cd3,0x3e07940d5da572f7a81a,0xdfd1ce1660a96dffa92d,0x58a044b699ca3db49a07,0x7c1c0d23635dbc92d2c0,0x3319a1e29bcb0c4878cf,0x2c312182dd7d0a66ec4e,0xcf98cbb227e42a3d3e6f,0xcbd0406902be9c34285b,0x85acfe5e8203397e119f,0x958fd75c00892a87f806,0xc0de60204a5f027e0204,0xf340890b1faeb8011257,0x1d09957c0df44090b1fa,0x2c643d09977377e9173c,0xda0df2fb0d66a86a3793,0x8c14db5cbe9b940674ef,0xcf9eda4cf1c43c0e8214,0xb8ceaaf1ea06b34a7373,0x98cc67efff36fa8b40d0,0xc299d71efddd0212733c]
private def g63D8Page36 : Array Nat := #[0x19ea16fa1940d1990cc,0xc56f53f01025a7f1b6e5,0xeb80812a6df3ae0204a1,0x10248adea7e0204a9b7c,0x354cdbe79a3248adeb7d,0x1241c937bf6a23e155e8,0x6d33947b69348eefe8e7,0x6819ddfd1c8e48349ad,0x5e46c380921fd0bd7a30,0x1a3c024ceccf5369207f,0xa00d13b237cf2481fd79,0x575fe094d0033c7ae041,0x175484012affc2f9e820,0x21004adf0baa420095be,0x24af81b8c8024af813d,0xe69f8258b8356f85e0c8,0xa78b6a61e45840aa26a3,0x3914d4b8c8c0aa2fd672,0x2e821ee238284c08f43a,0x36a61e0e102b1be3e00,0x421e7f248afd57a58c00,0xc8f9019bbdc4704ed5af,0x8cca02ac3acda8b1c7a4,0x292ffe617b423e914d4b,0x2a0cf1f00046821ee238,0x3fcf1f00221a087ba838,0xa53b18003377b88e0a1,0xb40fff63203344e62a0e,0x38e60514eceda046946b,0xe92e44688d13a4b01a19,0xf1903b78723cc4d0ef44,0x3fd8038f971400d6dfd6]
private def g63D8Page37 : Array Nat := #[0x68042887e92c7262676f,0x6812010a73b10b7de834,0x5a6d2675fffb10a0fbd0,0xd2664f28762c0a68c4ec,0x2668f28762cc6784ed1e,0x8199f3e73a13287ace74,0x9ebfa0ca0019a3bfa0ca,0xfa4c18019a3bfa0ca819,0xa1547a5191947a5191ab,0x6be27ad36933bbedb3b1,0xa61d850d5e03958b029a,0xe84d395e872b16634fa8,0x561ce74266effd69541c,0x7c7e301920718fc60324,0x1f8c06485f1f8c06471d,0x99503330e39f4a3238e3,0x7a0d35f1b962c3d134d7,0xeb1fc0b564aefda8afd5,0x8acd3de13b47d51340af,0xfaac763d449395ca1d00,0xb3fe4019467cb5342661,0x28b3fe5064f67f628329,0x4146b3fe2464f67fc803,0xb4d146e6f434a08951ea,0xc36e98e70e69fdef1e29,0xb0e1bb2c90e3051b3ee1,0x8b0e1be3487183919348,0x1c3757e348718391934,0x300e1b634f6391934a2c,0xbad26662234f63919348,0x988c72a435a698705d91,0xc2148c14d5e468c35b72]
private def g63D8Page38 : Array Nat := #[0x8f3b5b8fc0d6694baf01,0x1c7be4c00894bebfc008,0xebfc0088e38f7ae00449,0xf7cd02244cf3fa02090b,0xac97dfb511f0aa86d238,0x7b8e49392c57f5ef8920,0xf701129bbff4449e76bd,0xbbff4449eefee0225377,0x455df93289459fe66227,0x21c96c4736d895b499a7,0x15010e4b5b7ed6d162a0,0x92d87446f119dbfed2cb,0x8c8bc9312b7ef1917598,0x65466de3f907c9891bf7,0xa623be112a854688fa20,0x49c1435311451b938286,0xd2c8bc909c2d1a32aa1a,0x7f475194113c634664bf,0x94652af0cd903e31a325,0x5becd0909a36f1163b68,0x47430ff16282d0931a31,0x5ccb5e445e06606ac1c5,0x7bfae636f828f3287ea1,0x12293c1354666f0a6119,0xd2465563920d775fd45d,0x91a16155c3eb870a13da,0x77d70d09d7ac48453f7f,0x4df7d084ebe70822ce88,0x57a8c208d3f8c5ae1812,0xfe151d0b9c2b870aa39a,0x95164d9287a297a518fd,0xe3a8cb24ae28a9c4d8d3]
private def g63D8Page39 : Array Nat := #[0x95c68ca3cb19d0f92331,0xc3b33381b443b689212b,0x835f61f88a41f7aa32e7,0xec0c121846b8d1889d64,0x991a7bfa95baa8ce1fa0,0x46777d1b24277ed28c92,0x32c53a346ccddfd4add5,0xfec08194bec8c712fb1b,0x19609b8c08f04dc6047e,0x65ee15c3849e68efec08,0x83a40ec7d5e8c714f91e,0xc6a083f4516ab60c5aad,0xd98fbfb66383f90cbec8,0x45cc234265820fe45efe,0x6e07264ee07264dbe0fa,0x1f32514b7267fdc7c52e,0x286500cbf6c8226208f,0xb0c864e46afc1199bbf8,0xb1f1d2321937630d7b9e,0x2325188fc63653a4a186,0xc18d686864d5e26443f3,0xb046b8318eda19376235,0xf71b366afe62ae99724c,0x74935ca9db2371b36466,0x716c10c464d1a07797ce,0xec61abc28e56134ecf31,0x343d280e8e21566889a6,0x347442acd1e9babbd286,0x9369707a07da67bf4882,0x11910c1fcbf04b113434,0xa265af6fc8ab99a1c5c5,0x56247dfbcf258922a3f4]
private def g63D8Page40 : Array Nat := #[0x263b9a2a3f4a265dfbcd,0x9750eabc63b99b3feb38,0x28ded06a37b41b7f90c7,0x490d9b754656f4b06433,0x26746ccbd19a56fe3c5a,0x6519243fe3e920b997a3,0x34a31e576ea3297d6094,0x40961df5725e2943920b,0xcfaf7fbe1ba22e985cfc,0x47f026451ac7f8b82492,0x7598770cc149fd90133d,0x41173a518db2d3994333,0x2d761257c05af823ccf7,0x7d220da267ba08abeea0,0x2ce8874e8f844c28670c,0x29796632f2cc65fc5cb3,0x21687a2e74a31f65a833,0xe605ac32e25363c4a6c7,0x7865839f3f2287358332,0x9e758a3e580b5d950328,0xe7dac647a0a026bb329b,0xce582cb8451c9f3f236e,0x4aa298deabab09958a86,0xa6a56620da9575715ce,0x36a8ba23193396c536b8,0x828532bc1570d14a9599,0xe810c994ec84508af66a,0xb586d0c40cdb3f89bf58,0xf55bdff06e4326c614ea,0x86481c23f5eca7494bfc,0x6ad935bf2066859bf5f0,0x269af01a136bab34819b]
private def g63D8Page41 : Array Nat := #[0x944a1b0f8380f3cacc59,0x932d4070d11fc934ae0f,0x33cc555c7f1]
def g63D8 := limbs80 #[g63D8Page0,g63D8Page1,g63D8Page2,g63D8Page3,g63D8Page4,g63D8Page5,g63D8Page6,g63D8Page7,g63D8Page8,g63D8Page9,g63D8Page10,g63D8Page11,g63D8Page12,g63D8Page13,g63D8Page14,g63D8Page15,g63D8Page16,g63D8Page17,g63D8Page18,g63D8Page19,g63D8Page20,g63D8Page21,g63D8Page22,g63D8Page23,g63D8Page24,g63D8Page25,g63D8Page26,g63D8Page27,g63D8Page28,g63D8Page29,g63D8Page30,g63D8Page31,g63D8Page32,g63D8Page33,g63D8Page34,g63D8Page35,g63D8Page36,g63D8Page37,g63D8Page38,g63D8Page39,g63D8Page40,g63D8Page41]
private def g63H8Page0 : Array Nat := #[0xa0048402001860400201,0x2c083020018306002120,0x4009040c0030a04c1002,0x300000061400107060,0x8e0200007021c0840010,0x1020030d240408500280,0x120c0010220000061818,0x60010d02003861a04804,0x38300160460002000960,0xc000021c2800e0468200,0xd000c0070004380081,0x20408102000840000,0x10008201000c00002147,0x2001830810202040888,0x18208080800210000,0x400704100840a000000,0x828b064010a0a0808202,0x3022c0832800180060,0x8202040860000281023c,0xe04003060c8,0x14105000028984000400,0x41890e0878d0c00081,0x400a0004085022c18a0,0x83002418500080850e,0x800c04000042c009040,0x9120000104140801214,0x1000488204040060e080,0x20400300541810e0800,0x4140850a103030a3c090,0x38603061c704020c2800,0x4100c482404c00722,0x1010204182040c0800e0]
private def g63H8Page1 : Array Nat := #[0x8b0a6890006040800608,0x80869d040c48b16081,0x182c00f080818b000c00,0xc48001062830b080c603,0x801072c1421202041030,0xc5000c0041e1a1028204,0x1173000187000003d082,0x820a10082002d3800428,0x404284169814302007,0xa104030240b0500000a,0x40590204043830600282,0x180080204a1b1e0c00c0,0x8200006c686222468602,0x30800106801410093000,0x1c100810e0c084002c,0x314041a2003038000080,0x3c18193042c188080ce8,0x1010c048090c04201,0x3030d0a6000510000000,0x40010610482020038002,0x20f1a300030804483001,0x2054083081828b0218,0x40000083247408018681,0x808081000c004080010,0x811300101c282540c104,0xc434e039fd0d8d3490d1,0x285890000000001,0xac000000000000000000,0x3900000100fa00000e04,0x1f20c4bc50180c02df60,0x406d300001c,0x80000000006811400000]
private def g63H8Page2 : Array Nat := #[0x809f8004e70d2,0xf0600000000000000000,0x9140000000005000610,0x8237788685,0x5a00ee00001433de03fe,0x3ed02da00000c41eb837,0x6be80395c09b00000689,0x85d9000006098cc3c9c8,0x0,0x4d868100001208180000,0x57a81a1000006073a83d,0x2b26072dd080400000c3,0x809b403d700000a05c14,0x102e850f4c00000,0x2583b08000040d120000,0x978d11f8000000001620,0x2c32fd8175e0cef41,0x3c34060102000000,0xf20899842508805a0310,0x60a14016d00000d0e4,0x4e30209c03ff50736000,0xf21e07b1d2311049080,0x80fad4049a01b4f035fb,0xd0498e1d41c16c6074c,0x4f80d6c00003c42b8000,0x6e6a01c128ace01ad401,0x1d500000407e282e450,0x3057ab117580d9bc2fdb,0x4831ba03c201e5c0000,0x3829300001402e4000,0xce00000602c20000000,0x1871a00000000034]
private def g63H8Page3 : Array Nat := #[0x414e00000303de00000,0x2c39258113000000000,0x2a8c25680000a011c000,0xc139f245cc0d77a0,0x305cce0f500,0x4004700000002f000000,0x6e000000000785c9e12d,0xbad40ec10013187ee20e,0x120000003c17f483a810,0x2124e00003800f284085,0x3f04a67a27c000000000,0xe59067121363448f1a26,0x81a300000280,0xf126d01cc9003b00,0xf097030919a0554c25c0,0x710c200003f0be,0xe03cc00000000,0x7000000000014217c00,0xc428403fa0d1ac000005,0x10164502b00000000001,0xa7407820219407400000,0xa340000082fc1101761a,0x24b88050801933076d61,0x4081401a3e0484d00d94,0xa2014673f9f040cd0f58,0xc18f40000600592072,0xbea60b7b8006904bb000,0x97d8261c40444834580,0xb092ae066883bbc013ad,0x40820421c400a5c8743,0x86e0c240000000000000,0x1aa90e2ca09b44083306]
private def g63H8Page4 : Array Nat := #[0x859d30926000014379d0,0x80000b0c28c260400007,0x18796b0210000038179,0x4a00000e0df720ee0000,0x277d00cfb0afc0000201,0x4307800000000000000c,0x3c1a3107c40000000003,0x7030ae11ede054,0x1881610320000,0x3400000004610000000,0x8262302ef00000709aac,0xf00c10000008331a0d36,0x121c500000404c6d012,0xee6e9d59006300000000,0x244400000005720,0xc0e1a000000000000000,0x7212fec07b4c19a00000,0x4290e740000000001223,0x32890890409580000783,0x8f20000000000000070,0xa03a6000000000000002,0x88000000001822fcc1ae,0xb06a200002012,0xcc0000000bb400,0x82c88000000000c15c80,0x38074f02960000000000,0x4400000000040950a1c0,0x2d342aaa85c721096e23,0x3c3768000040279a0,0x9d1ae0,0x181917f4501828e90848,0x43409d3c191800000000]
private def g63H8Page5 : Array Nat := #[0x1802147501d95093030d,0xdbe00000000060699d1,0x1a0d0f402e00000e,0x5d0c4400000000070215,0x5f00000c2262040f9833,0x8115c000000000101,0x15e20a0e00002121f80,0x582a710ded014cc00005,0xa8039300000e012000b5,0x220000020d31c1f2781f,0x1e02847f00001282a6c4,0xd11580000d0ece000000,0x1838c48721412ca35217,0x8833f5c86adc0cf341c4,0xe3ac347383c400001215,0x60705a14028781,0x340bd00000401f60,0xd61d7800000000000000,0x19e1040b80000b06a,0x162194b43b00000000,0x2bc9838800,0x30fb0000000000000000,0x0,0xa4861c910d819d8000,0x520802b8000000000000,0x32d2127a00002c39008,0xf08b69055361303c3756,0xa186268090be192bc234,0xfc9056ca0e6600003810,0x108950000000001c0,0x0,0xf8151000002111800000]
private def g63H8Page6 : Array Nat := #[0x3424b8000060d35a1d4,0x300f900000000,0xda8033e504509096400,0x1f3790000000000a,0x30065cc2a88000000c7e,0x7560c9f42808859bf076,0x6203f820f80000c07,0x59ce898400000000000,0xb0aeec0ede40a1003246,0x180083c1e680000,0x357115b216cc00000000,0x6de00001151f14342788,0x1c100001415a8000060,0x308d0b049dc0759f412e,0xd800005036c0000240d0,0x10475f04ee2106dc44,0x3039092080faba0f4400,0x70100dd200002c,0x381f720d2762234,0xec000000000000000000,0x111dd602,0xe1882300000060adc00,0x2229901b0c846280f30a,0x880fc602a70000050854,0xf2e1d584024f865a5026,0x273203a0839dd00b0308,0xed3602ac0000326ead1,0x42fff82355,0x4e0367023634474c8896,0x1815a303f6e87d,0x3bbc0679215f24256000,0x85df10cd1005c4000078]
private def g63H8Page7 : Array Nat := #[0x80dba,0x601b9e04540000,0x40bc4000,0xe800000f021c0000000,0xf020a000028,0x80000622620000000000,0x1025420116e90e,0x42160000000000000,0x151680bde038ac041600,0x3c07f00000000004,0xa60c36018f0000000000,0x16620e381d4f08b580cb,0x998e1e2b833700000c08,0x72ce151a294b184fee0,0x40f64000000000504bfd,0x1000000000000006895c,0x7893,0x7500000000000000000,0xa0a39c90e143dbe0,0x701d7f08240000204af0,0x7816cd0cc4000000000,0x800000000000000000,0x305810000000003c4,0x41b880000500e8000000,0xd015000003,0xc882a400000000000000,0xd7803d00823200001802,0x13d800001021f00b2974,0x2488000008515302706,0xa0000000000897700000,0x2a00001c16600000a00a,0x8da0000000002831fd0f]
private def g63H8Page8 : Array Nat := #[0xa92410dc0000006f5d0,0x281f27,0x2441300000,0x9b000000000142f98000,0x209dc000000000280,0xc216a83df80,0x80000807ef40abb425a8,0xc0000000000a256b440a,0x88f80387017540bf7420,0x13a82a83109a00003c0,0x18009a06de000018,0xc0000000000000000000,0x68000000000000000184,0xfb00000202fb106ff618,0x15300ef588f38443f20,0xc1655c21380000411b3c,0xbe0fffc2cf00683810b6,0x100caf826530322c0ec,0xb9a00000409380000000,0x48f640c26c05000000d0,0x102269c0d3509184,0x1433f80000,0x32000000000241f70000,0x12800000000000000001,0x5e300000c8a78000060,0x903160000000002,0xed0781108f4e1ec2c13b,0x6086fe0e4a0000201c,0x4ba00000a010f6019c00,0x18,0x2c228f84e6304a561a54,0x840000708533d04c0000]
private def g63H8Page9 : Array Nat := #[0x72403a91866100000815,0x1c6fc44be2109306e8c0,0xc23f000001081b411114,0x201608841e0000000000,0xcf60ebc8047f8592a12a,0x11d000001cf,0x12faa00f6c2994009300,0xd0bb441b90837f282b5a,0x0,0x1c2ae8000,0x6909015c000000000000,0xc095200000000068,0xc0377000000130800000,0x860a000000000103f2,0x90cfd4842f511,0x26e381ab000000000000,0x221285a900000a0be98,0xf02f5f025f00fffe9174,0xf8c34b80000c07c1c227,0x56c0000085db00001e0c,0x18dbc47150073309a9c1,0x187a500000e,0x474a08b4,0xf761b8f433e800000000,0x8ba00003c27478600b0e,0x506c061000007068fd0,0xa252241af624402,0x990c38824d4000000000,0xf07b9414f00000300c,0x566a0128000000000000,0x8522d12e400000000010,0x5803c9014ee078080981]
private def g63H8Page10 : Array Nat := #[0x6003f000017545600ad,0x8d88299f02d041610000,0x40ac181d7504,0x43fd8821800000000000,0x70421981c20000000000,0x200cc581b5312bb215a,0xaa800005876400000000,0x1bac8120a0912a086a60,0x623739218b04061027c4,0x7a1dbe036ba049400001,0x6b41eac000050352d01d,0x755a0e440000186e550c,0xa84408760068d892630,0x4118721dcb031c7010ca,0x9006f380d4001ae58928,0x2900001009fc843c3034,0x22ac0793018080000001,0x895430085012b8000000,0x32279f08060000380182,0x400000309db4157c0000,0x1064cb0a7320adb401,0x2be9076e248be0000000,0x683b5e009400304c,0x1c4432003a000004211c,0xc00000000060bb80000,0xc7c415c6059030b16143,0x2540113760506103fc21,0xc09a8000000000103e34,0x660353827b8000090dd1,0xde000000000106faa07f,0xa20a1f8c00000053f60d,0xd228036c00005849990]
private def g63H8Page11 : Array Nat := #[0x9101400003022e584914,0xf0ee800000000000000,0x4dc09ba00000020b8000,0x784,0x3096000000000000,0xd821700001422cb82ae0,0xe0085d507c3005cb0496,0x4859990207c10fe435,0x1c480000000000000000,0x5a27850f9401c9a8,0x208a70000000000,0x181a3000000000,0x38919604d6000,0x1fc783cdf8179d093400,0x2534b409e01b8f10dc6,0xe00000000000000a05a1,0xbc00000000010914606a,0xdc2000014327b0173411,0x2c03d00000c0,0xa0a24001b6c221903e50,0x9e09a1c0060c12e852ec,0xe029081a0800004881,0x94000001c02280000000,0x81c3f071e79c7e037028,0xe013dc070f6084942344,0x2087113094881e0ac268,0x27c00920073c0000103a,0x18d00000709d509b9404,0x666000014,0xb446a000003051ae07ac,0xec448200000e06cb0128,0x1]
private def g63H8Page12 : Array Nat := #[0xb720418800000000000,0x6018b02bd8000090d3fc,0x0,0x42000000000000000000,0xc42a0f14000020894900,0xf3c0000000000000080,0xd48f0a20700000000008,0x2c2f558803,0xb700000c043403db0000,0xed0000021e3043dc908,0x81040000000000000048,0x58272905c6000014041f,0xf8000000000825d80000,0xcdb88cce11820000043a,0x108ef30ab180afe00,0xc35598650103f8220500,0x2c20e308fd044d8c03b1,0x4a292000000000,0x4351e86c9e0c78000,0x40000030619b0aac00,0x21459c4696046a00000a,0x2e243c00007031400b50,0x30da,0xddc0000003aa0084e000,0xb62e2274c0394844794,0x30a70408fe1046880536,0x3c018822487029098204,0x10000010095f414bb047,0x74710aae000000000082,0x409c5e1bc000006b,0xd87e840e1e0000144a28,0x30248200911a030e8263]
private def g63H8Page13 : Array Nat := #[0x51180310000000000c2e,0x30fd02b4606ed01439c4,0x3ad005a371011420b68,0xc04564882ab111cc0d92,0x9181508a079811c0c0c1,0xc0edb82e6a0de281f,0x1c2ec2acc843d0000000,0x60190aaed183ebb05b30,0x2422052240d0865,0x6096c0000284d20000,0xc1dcc897a000,0x1278410ad44408000000,0x8118b09524,0xee0513c0009c054d007c,0x7b0102600000112ee05b,0x5d2509be0000241a5d89,0xc0f13a14d3036d10,0x60d88e2060c4810,0xa06e681e4bc0b1,0x15483d0d016c01444000,0x24c3027c3100dc15c200,0xc2978000090f3a000034,0x3036000000e0c2d21d19,0x1511c00000000000000,0xa0402000,0xeac01b588071648ee00,0x61ab8000000000e0bec6,0xc0000000000000000001,0x1b0cf8000050a5,0x181b000000000,0x1883f00,0x1e173dc0a6085d10]
private def g63H8Page14 : Array Nat := #[0x6810bcd520fd21c906ff,0x8c71168022f303c43064,0x23e000000000183cfba0,0x7054801b2c000040,0xa86ce000000000000000,0xe077a00003424f,0x1003b505d3a1a88000,0x43380000d101a0000000,0x500d9e0263c1b710,0x3830080000007d200000,0x61d136985d7c05220000,0x103fe401fdd0da920d,0x18820155e84450000000,0x21ac0000000000c02cdc,0xba004b82c3dd5db00001,0xdf41efa43a69069cb08c,0x4bcc1d24037c00000c12,0x3e020c30836298528b0,0x280ed706235,0x1f09000100400006845f,0xd7602ace052400c3a08e,0x912d1c10580000407,0x0,0x800000000080d4c00000,0x8e8336000d4224eec39c,0x2c096270ca600000c3a,0x5a47c0000000000c3,0x817c00000000000,0xb8302381ea0000021660,0x470040803551025d40ce,0xcf8c1fc806d5b0401a07,0x243b5800006030581]
private def g63H8Page15 : Array Nat := #[0x816da423852239012fc0,0x361618c47f8000060652,0xf600000000078433b04b,0x73940f67806b00000308,0xa0896e812e0000040,0x20e9e223f80000303859,0x35016380f49c2a960842,0xc0afe00001ea62d822,0xa049400003c270800,0x2094a00000000000,0x200234001dc0520,0x904c3a0bb80000,0xe079cc1c0c000,0x8080000f065f2105000,0xc42ad854b000014006e8,0xc0f1be06a0,0x600000000009121400c7,0x589244d033221,0x0,0xe067c0000207ce6053a0,0x8e0e10038cd866031065,0x9c0109400007853120d9,0x38274a816b011,0x1c28d0000000,0x141ea94089600a50,0xd0dce41e51406500000,0x0,0x2af0000040e940000000,0x80a2c000030,0xb0b780000030cf0,0x51017d000006013c0000,0xc3e009f0000000002035]
private def g63H8Page16 : Array Nat := #[0x8044000001d1,0x8057883ccd094dc0bfc0,0x40000281c410c9b425b7,0xc4030680000b0ee240b1,0x949028df05bbf083a006,0x240e00ba7a4c50000061,0x419b3e9cb00000212cfc,0x1c8826c0018095320876,0x9fc07eac10778624212c,0x730a25900000308d6703,0x7020000280eea083750,0xa062e0000044289e722b,0x1b030360378000008839,0x2c0000041066429a9065,0xa0a8e000000000322,0x8269f0f0a00000000000,0x206dd7029ca003084658,0xf00000905c2000000000,0x7188f450fcda15bc804,0x929811700000a038f84,0x43dc3879a306e1284238,0x4000000000109fe00003,0xc304848000000001618c,0x9400000283c1e044fa06,0x6bf806430109a0504e0,0x217a7420d00000a1121a,0x5c894042553854000001,0x43c01f9030f680ee10b6,0x38083882e4408,0x2ec0000380c90000000,0xe230903b4605095,0x70122b21bf702ec40877]
private def g63H8Page17 : Array Nat := #[0x83d0b69a89dc0000482e,0x682006ec1d8c0000303,0x81264e89710005d8,0x3808490def8150400000,0x50000000000822e182d6,0x1100000d0f8c405e0434,0x502d2000000000100,0xc3b6f029fb0aa6000000,0x704ba60ecd804b0,0xd90313f84ebd0c600000,0x301bc7098200001a10,0x1839a3888ac09f400,0x81f06402d708a8510ea0,0x98143e80560000041246,0xf800003012ac8312503e,0x80c38000000000d07,0x2c961c1c00003045900,0x8034a0000040bbb022fa,0x9000014190b44a11073f,0xad30508a069ec3fbe819,0x3014d4245c0000281,0x804868169c000000,0x405d0906892005400000,0xaa011f0000000001c030,0xf5985cb3008a00001417,0x11c28859c100e0000343,0x815ba8472e440e000038,0xc000028153f02fd800b8,0x81eb00000000014121,0xc4588000030a2e000,0x834829dc08c77064200,0x58078000012]
private def g63H8Page18 : Array Nat := #[0xab4d58340d00000d0294,0x1c609e48207802348059,0x45aa21170251f092c80e,0xb5d4065a42f7e80dda0,0xd12dc61ff78033705f7e,0xb50eb32251f0473f862b,0x808144064400002850,0x66ae04f08169b434e800,0x139401f92895600c498,0x8000000001c132484b5f,0x284c40000140a1b4156,0x9f8341e0704c1400000,0x414800000000108179c2,0x814d8000000000000008,0x38150280ea708bc00003,0x5183c0100f7ca8fa0000,0x2400000086fc3021680f,0x14b400003001700000a0,0xc073903e260ccaa,0xfa185fc11d8000060efa,0xf1012c78030e8852108e,0xd6a1cf1c43e00519a07,0xefc620b000000000010,0xb,0xc00000000024439b064e,0x900a4a1b21c04d7820,0x20113a18a801d3800,0xb091e00000000000,0x40242c0a6c621c940e58,0x0,0x607d10000020d00000,0x41400000f0e8a0000000]
private def g63H8Page19 : Array Nat := #[0x187158113da82808,0x101acc,0x644ea0000,0x2c25c886acf0064000,0x3f642b6e05270000000,0x300b3902c6213098,0xf824d2c09bb01953003a,0xfd0080b834f607e7b0d4,0xe1ae0000000000c10,0x1cd41cb800000000000,0xf01c200001c45200000c,0x3084420e68000040247,0x903520000000000000,0x89230f97c0f7c0000000,0xf00001a1198000040,0x415d682841,0x6862e00000000004153,0x0,0x1006f00001215cc00,0xd0a04c14140,0x876200b4800000,0xb510e80000000000000,0x7072f0000141f,0x23000002a2082d02c00,0x14069b80d220b564,0x0,0x8e0000043657024bc061,0x827bb05,0xe832251800000828800,0xa0ff522094000000000d,0x900c9000001801a005d3,0x50d8f0165a4031a88f]
private def g63H8Page20 : Array Nat := #[0x1a0518004b000,0x30baa00002001480,0x102f90000000002023b0,0x1057400001618b5c3ee,0x1b000000000000000000,0x169800009057a0000381,0x45cf0674b0081816bd8,0xa030620975d0758e0355,0x38048e87e1103c8a162,0xfdc00004039400000000,0x2e0000060899c0d8739,0x22119c1648814d70f75a,0x9c0c41402b0000000000,0x800002425e500254106,0x868135800000000040e,0x1e3e1c5d82f11882480,0xd,0x61039b80878000048863,0x85211bfa20bc4394b878,0x23cb02a4e1b66f40a180,0x202a3b4ea3821e28,0x108d31a8fe00000c3588,0x1a6e660da4000024071,0x7804b644e7408ac000,0x707570000160f7800,0x582ef20ee1023240,0x642c600000201bf406c8,0x1407d,0x7e9408cba05c00000000,0x256fc17bf842f0000181,0x6212481f680000f11ca4,0xf00e85424b0000031295]
private def g63H8Page21 : Array Nat := #[0x5cc03bd84010000050f9,0x5dc0fa0000000000c08,0x2057681,0xe14a64032885c30,0x271270e119c0000007d3,0xfa208df223998455a03f,0x28c00000a0efd84c2e08,0x6db0000140050000070,0xa81be301ed21fe000002,0xcd01f3c00bb017164211,0xec487918087d806fd42f,0x44158489c04520000181,0x84a0d00ad407c9616d48,0x84090000000003,0xc00000404f0000000000,0xd40000086f4e0f38814,0x1da84270000000000000,0x21c70000000000000008,0xb403d3504b6844e00001,0xd52026402072003310d4,0x943c077243de8000040f,0xca8216f7c23e8000080,0xb09a60000003d3d84e3d,0x5a085b207ee435b80000,0x6b4019a41d6c0000602d,0x2bc305a2204000000422,0x84820000080218000050,0x80000d003580cc000004,0x228481000006165ec063,0x79485c4010e8e1973823,0x588ed00001c135fc2,0x707b4f064ca1eec0]
private def g63H8Page22 : Array Nat := #[0x4059c0000000000,0x6cc28628641b11e2c0fc,0x3c20ae672600000c19,0x0,0x2055a103800,0x605944109c025800000,0x616140000600a20000,0x2f8e19c8000058870000,0x200003c17000000f1,0x2022c000000,0x840b9540fd142b2c02c2,0x340000081d380000500d,0x266000000000100a0004,0x66600001820edc43550,0x83f7b,0x58036101afe10980000,0x5d800000000000000000,0x3d15825a90f636842b01,0x5120a0441808adc1f1cc,0x1198000000001a1f03,0xb44260800004124ba89d,0x21000000096c0000160d,0x179800003029e7023cd5,0x60e6ce9b100209000012,0x3418b30185d129e,0x221014389000000000,0x41234000040116000,0x234820fa02a51886b00,0x20bc360d9ec48e68606f,0x5b8000038966,0x506a80000182f80000,0x38070feb80902833d000]
private def g63H8Page23 : Array Nat := #[0x3d38005800001835fb8,0x30d4c2051d443fe,0xbb04ce00000000038338,0x4280000f0ef12079d419,0x4ace012a000000000044,0x81604884800001e136dc,0x99903ad7069142227,0xbc0000184b4005be0000,0x7fd4295800003072461e,0x1d0a8059800000000080,0x38008000016,0x104e400566,0x60a480000000000000,0xb712178100cf00000000,0xc81e0d6400000000010,0xd0d4000002006d3833f7,0x4890bc202904a7,0xc3fa26c00002b41d8000,0x262400000000243d7502,0x9cffc00000000078,0xe017e0000281790,0xff84540000000003c394,0x90ff2212dd000,0x3848032c71306a0b5000,0x82fe9a075f027620a974,0x5af0122c0fec42089,0xd6014560248000000000,0xae483840a362711f7003,0x14175d2266311c7c0,0x0,0x5c148c000048224b0caa,0x1860e5c0000480be70e1]
private def g63H8Page24 : Array Nat := #[0x698000000000081d9312,0x4e02218edc2e0f83c790,0xf11540000140f46843aa,0x140990000000000,0x589c2f5c227000000000,0x1b0400005d3,0x40e00003c1d180,0x687de606220000283f60,0x0,0x2780000b067aa158c000,0x1609e8c2,0x8126985ba0000121de40,0x2c25ee847c844b4e0131,0xf800007005f000000000,0x61a83388000090bbba22,0x16c00006860ba0406a0,0x86fd3778837e000016,0xc0133dc408d80f371042,0x648168ac2af60267103e,0x1ff42192434580000545,0xf08c0ac703cc98755c0,0x8127f85ce2,0x18056680dd0075c,0x1d000000000101830000,0x81,0x2160000120338000000,0x506f881f3100385,0x300c500000000000000,0x4018d0000041394000,0x52236000000000000,0x5005e39c840,0xac3b000000b1216c2414]
private def g63H8Page25 : Array Nat := #[0xec000000000510cd4091,0xecc00003877c00001013,0x24065e800af09e201,0x215c4000040705000000,0x40000000000000000000,0x7c00000000000000d4de,0xad60000003c7f8157700,0x380ce8000060,0xa44c9221e80000000000,0xb09b221c8fd38100000,0xc0967a24ac00000000,0xa04500000180bf800,0x55430345624dfc21480,0x4a22d0000001ce0c43ce,0x609fbc472,0xf62683a0000000000000,0x35900000e00ff4104702,0x50747e0fc502294c,0x400000a2680000000000,0x9000006015420d68211c,0x6045700000a82,0x0,0xa258c03d0a08caf118c0,0x4422bc0000006cff044b,0x8a00000538220239a043,0xc50000014180a835b40f,0x315682b400005070250,0x810c1010a282c75015b2,0x2b0d480000000003a6e8,0x63000000000000004512,0x6d0ea209940000124,0x84c500001817c4405e80]
private def g63H8Page26 : Array Nat := #[0x488c4600720000242931,0x4d018e0111741961c104,0x487f4d005ae163d030,0x1873d00001e03c800,0x1e22800,0x2c48b000000000060234,0x284de000000000,0x30336a05e400000000,0x200ec405f8f079600,0x11700000000000,0xd41602800b00000b0800,0x4a81ddb91171084ca0bd,0x13e819cc43c5d01e2e06,0x2416d80000e4,0x302105848e0,0x6c008c0000102fe00000,0x767100861f6400006087,0x1418a60034d06,0x20c0000000,0x0,0xc10583e0358000000000,0xe25c4014,0x4b9f067500001401e400,0x40158000030938000028,0xe1381800000000000003,0x1426d00000d409c8140,0x3817c1083691046000,0xf68000070141f415400,0x506f9000014,0x40000000000000000000,0x40409bc8436801c5d06f,0x1a0b2d0218584e7209]
private def g63H8Page27 : Array Nat := #[0x89920eb94478307a400,0x6440c82083433180000e,0x590a2800000000008439,0x651003280b9400000535,0x8dbe0acfc05a5c3490a2,0xb022121f4380ac30,0x300f8c121a2025400000,0x6d048b0000141ed542cd,0xe04fa00003402,0x45e8000020c7c40af800,0x846d0000000000e0ff4c,0xc829ba885690fa400002,0x6d0e241,0xb5bc31780000c44ac000,0x127481898000070a74a0,0xa0c3d01fb4891a000000,0x0,0x41610790332088000000,0x12262501d100000f0b,0x120ce207800004053d00,0xe120381533c342b062c1,0xe00000000034165488c8,0xf400001a19a400000005,0x50c93a07a68322405,0x21298806e5c1a680,0x80000d0a7ca25a5c17b0,0xe80000000004116d4462,0x2a000006080822374830,0xc4,0x423580000d0894000000,0xe41df00000e03c600000,0xd7288af0633b0b810179]
private def g63H8Page28 : Array Nat := #[0x831500000423,0x87e90000000,0x2003be89ce829a211420,0x9023ae418c2895760348,0x60983017608929603a,0x241f7d2435000,0x101fc0c0918000000,0x80082000000354000000,0x20000000000830898455,0x14261c886,0x5d4810200000082c9800,0x12dc092400000000018,0x93fb04222895c00001,0x5211500000000000000,0x38118fd1b8010e0000,0x33780000000000000000,0xc0b038163c09f8021ec0,0x2,0x240d7006d0000000000,0x4112700a,0x1ae800007858d0000000,0xf9fd8000008643c0c64a,0x380163c0e9b87a3508fc,0x4a623b1810798730a067,0x77800f08c3ed7887d60c,0x18245f0,0x7b781622c30c000000,0x8076780208000000000,0x531090600002e9ad6827,0xc0cb3221b00000784,0x70f9a00000000000,0x72095b0c36000006a400]
private def g63H8Page29 : Array Nat := #[0xf086360f3c0000,0xf52892fa0415c1a1c000,0x4c370044000000000001,0x4466c06570000180f288,0xa0b4a00000,0x3800003d47b000000000,0x2bc00001009d10e27a0e,0x2c2a1d034f0000121,0xe1a20000038656000000,0x103860000000000,0x240ca305c20000,0x3a00000435e80000000,0x1e0f1802d68000071,0x8495000000,0x50000000000428f00000,0xff20d2c0000084a5f03d,0xe409a0000000002e7,0x247122000000000000,0x6036280eb00000000004,0xb0088f00001e0b880000,0x7cd84f39106600003d13,0x223a882,0x91c56822100000000000,0x688f70000000000,0x0,0x925c3c3807dd00000000,0x6064720893a0,0x486ec000000,0xa8132c0000404b6a0184,0x9400000009a80550f060,0x1a118c44af8000060e,0x1c255b9139006c200]
private def g63H8Page30 : Array Nat := #[0x40c740000003e1a091d0,0x3f039041db000000828f,0x3d00000000014090d888,0x1e14940000082,0xa4e6d813b3428680,0x7093ab025f80fcc00000,0x43871e6037a000000000,0x1d020e3f0ef401512430,0x28504e01300000044,0xc27c00000c08f040c2c0,0x2011b80000e0e6b41c77,0x25c160b03e30442a622c,0xc8a44c0508d7c038de25,0x153dc3edf86ee00000e1,0xa242141180839910655e,0x28167e874b24876,0xdbc228ec011a221e0000,0x9e80000300a24006e90b,0x991c028c000000000e0,0x8123f811b24156783038,0x5024900a8c000000000,0x7da11f101caf11818000,0x3e6b06d941bcb0395483,0x7f20000000000000050,0x1,0xf8000000001c0cb80000,0x9c0320007cfe0f2002d,0x408a94045800002c0,0x7859f30fbec13f40,0xc00000000000000a126c,0x4081ad050f00d8,0x5140000000000000000c]
private def g63H8Page31 : Array Nat := #[0xae80000000000000120,0x140f28000000000e,0x1006ef42960000010694,0x7200003431b800000000,0x6640000042f2c094460b,0x889e18d000000895500,0x3028c00000c,0x84ab,0xbc905640000000002839,0x3dd000006011c0000507,0xc13d480c660,0x2389911aa00002c3a40,0x585130000021ae4c04e,0x86d66129c00000000,0x16e800000000161cc400,0x30c96000000,0xc00007d35f9112200000,0x1c16200000402154063,0xc2f9606e2a110e000,0x9b80000006030000000,0xba800005038c00001a,0xe00000c4060837b00000,0x40ae800005038,0x71b4233e8229086cd000,0x12c3416c1c36c70880e0,0xf090d80c640000309131,0xd0038a16a8904980000,0xb450b6f60e9244870000,0x30237815e241b7683,0x90a5461118000000,0x7840700000c0c7400000,0x50000000000000000000]
private def g63H8Page32 : Array Nat := #[0x15e02442cfd000dc8028,0x387ad000000000104,0x7840d00000018e40,0x687e00000061534,0x0,0x7b8c307507f3603a4000,0x381813018300001c0,0x40e2c00006834e000000,0x2112c00005851f00000,0x689330000,0x402dc0000008e8000,0xe22cd81408000000,0x12910b442e007750,0xd0cce00003438300000,0x103a00000,0x12074104000000000000,0x70,0x70c20222ec00000,0xf80000010836077c0000,0x38884803980000243b,0xda102755021e8256000,0x816bf861500000000014,0x425e6,0x85fef0cd60000,0x1c1e18000031024000,0x9a000001231f7010000,0x80873414a80000b093c4,0x80000000007822240379,0xa080bd0435a80000e000,0xe58c0a41c05e40524500,0x1286a17a10266e807d80,0x8]
def g63H8 := limbs80 #[g63H8Page0,g63H8Page1,g63H8Page2,g63H8Page3,g63H8Page4,g63H8Page5,g63H8Page6,g63H8Page7,g63H8Page8,g63H8Page9,g63H8Page10,g63H8Page11,g63H8Page12,g63H8Page13,g63H8Page14,g63H8Page15,g63H8Page16,g63H8Page17,g63H8Page18,g63H8Page19,g63H8Page20,g63H8Page21,g63H8Page22,g63H8Page23,g63H8Page24,g63H8Page25,g63H8Page26,g63H8Page27,g63H8Page28,g63H8Page29,g63H8Page30,g63H8Page31,g63H8Page32]
private def g63D9Page0 : Array Nat := #[0x1501014810108100c810,0x508104c8104401019010,0x908108c8105901058810,0xd4810d08109901098810,0x148301443008430d5010,0x88430588305843048430,0xd4430c84309883098430,0x149100c91098450d4830,0x8c910509104c91015110,0xd5110d4910d091090910,0x48530195301493014530,0xd4930d4530c853088530,0x1521014e1014a100ca10,0x9821090a108ca104ca10,0xd0e10d0a10cca1098a10,0x14630d5210d4e10d4a10,0x98230886301523014a30,0xd4a30d4630d0630c8630,0xfafb7cafcfe771fd5230,0xdf7f7fbdddedf5f9fbfd,0xce4109bb05ffffbfbfcf,0x4160990580641413a840,0x61210582841602105846,0xb10586a4160290586841,0x586a81602a0584c4160,0x18ea184bb0084c8160b2,0xc41c4bb0112ec285bb06,0xc4bb0e12ec2c5bb075c,0xd381e18ea251329040ca,0x1a310ec8463aa114ec78,0x448c89043b2214ec8d43,0xca7c53b2558c49453b2]
private def g63D9Page1 : Array Nat := #[0xad0a38b412ecc1032a04,0x84bb3912ecd45bb3418e,0xbb3b44cac44bb3a12ecd,0x9412ec45132b344caf44,0x12ec5c5bb1418ea51930,0xcaad1329c44ca484bb1a,0xb1032ac58c4b043b2b40,0x53b2d40cab5830ad14ec,0x2af40caa5032ae40caa0,0xa40e4a91b8aa40e2a903,0x2ed144bb4412ed091b92,0x801a320040a875132c01,0x1a32803ce800e3a006cc,0xbb003cea00e3a806cca0,0x63eec01b3b003aec01a,0x68ca18e3a066cc819a32,0xe428fbb0638ea19b3286,0x28f3a0a6cc829a320a3c,0xebb0a3cea29b328a68ca,0xb016cca05a32816cc604,0x768c61df31076cec05ab,0xcca1da328738e61db318,0x42deb10b3eec1ce3a876,0xdb318b68c62cf390b7cc,0x3a8b6cca2da328b3ce62,0x8e3ce639b318e3aec2cf,0x3aec38f3a8e6cca39a32,0xe63cf3a023ce609c2982,0x21b31886ac620f3a0f3c,0xe3a086cc821ab20838e6,0x20c6ac830f398c6cc630,0x93ce440f39033ce831b3]
private def g63D9Page2 : Array Nat := #[0x8c87a5381e3ce434e390,0xa78e3a9e68ca78f3a1e6,0x4e3a2168c885b3b1e3ce,0x32233ce48ce3aa168ca8,0xa23cea8da32a33ce88da,0x68c690f392468ca89a31,0xc694f3aa468ca90f39a4,0x7cf3aa568ca94f39a568,0xf39a63ce87cf399f70a6,0x9373ce49cf39203ce898,0x6e84ddb21376c64dda9,0xce8c1b323094e0c24b83,0xcc0f3ab038eac1b32b03,0x1b32b438e8d1b32346ae,0x3a356cc8d4f393538ead,0x396cc8e4f3ab56ccad4f,0x6cc6d8f3ab96ccae4f3a,0xcae8f39ba6cc6e9b32b6,0xc4f39b170a6c4f3aba6c,0xba1b83ce8f0f39bc3ce8,0x93d3ce8c8f39326ccaed,0xe3ce6ccf39333ce8f4f3,0x8ca45b32113ce6f8f393,0x251b3b116aec45b32916,0x1a329438e851b32148cc,0xb0973eec50e3a946cca5,0x176cc85cf38978cc25e2,0x3cea5db329768ca5cf3a,0xca68f3a1a6cc868ebb17,0x48ebb1a3cea69b329a68,0xab1153ce46cf391270a4,0x1186ac460e39156cc455]
private def g63D9Page3 : Array Nat := #[0xc3ce84cf38933ce461b3,0xac858e38963ce870f389,0x864f389938e859b32166,0x1a32ab68c8acf3a196cc,0x32ac3ce8b1a322c3ce2b,0xad3ce8b5a322d3ceab1a,0x3ce4a1c29283ceab5a32,0xe2bcf3a293ce2a4f392e,0x9b90c36c430cf3a2f3c,0xf3a446cc911b32c26cc9,0x2c56cc514f3ac46ccb10,0xf70a8fcf393f70a4fdb3,0xce300f3a463ce518f3a3,0x304f3a473ce31cf3a403,0xf39483ce320f39413ce,0x32009ac8027aa0098a80,0x69aec0273a009ae8027,0x9cc81a6b2069ea81a62a,0xc82a6b20a9ea82a62a0a,0x66b1819ea606629819c,0x7a98798a61e6bb019cc6,0x98b98a62e731879ac61e,0xe98a63a7318b9ac62e7a,0xae6327318e9ac63a7a98,0x43673a0c9ae8327398c9,0xa7aa1e98a87a7390d9ae,0xaa2198a88673a1e9ae87,0xa298a68a7aa2398a88e7,0x98a6967a9a498a6927a9,0xe8c27aa3098a8c27a9a5,0xd67aa3498a8d273a309a,0x7aa3998a8e67aa3598a8]
private def g63D9Page4 : Array Nat := #[0x9ba98a6ea7a9b698a6da,0x198a8467a1bc9e86c67a,0xaec46732119ac8467aa1,0x8526b2149ea85262a149,0xe6b2179ea85e62a179cc,0xb21a9ea86a62a1a9cc85,0x999ce4626b9189cc86a6,0x9ce8666ba199ce2666b8,0xa8b262a2c9ea8ae62a2b,0xa62a429ea8b662a2d9e,0x629459ea91262a449ea9,0xc200ec01000009ea516,0x1210206035c05900920,0xb00fd81d1034e05ac0a3,0x6340bb815e029204d008,0x83ef07900e5c1b683450,0x26604a308ea111c20c,0xb7216442b7054a0a4614,0x6780ca418a830185de0,0x2c3b1873c0e241b68350,0xb220b840187da0f641e,0x8959125c23c4460889a1,0xe451b8a0e13ca26f84c1,0x6b22cb85840ad9154829,0x8c3117e62f3c5d20b7f1,0xd06a00d0e19ac3290631,0xcbc38706fa8dce1b4c35,0x8f431e263bc87640e981,0x4481b10131fc43ec87bc,0x22e43a485e108920e041,0x11db235c46508b291412,0x3c94d127624a048b4904]
private def g63D9Page5 : Array Nat := #[0x7da4eb89bd134925d44b,0x14cd294051b8a21142a2,0xdcacf95812acc54d4a81,0xd1e5980b1b160b2bce56,0x17622e6c5c24b7716bb2,0x30c2a981e30045f38bcd,0x372659cc9698f7318c62,0x9af2353a6980d0c19f63,0x48e0e9be137486d64d97,0xa9c7464e731ccc391e71,0x9e303c2277c8ede9d843,0x58f7a1ed03d4e79f4f27,0xff67f4cfd29f7e3e887c,0xa0d9415881e102520223,0x610efa1a742d284d5080,0x6608bf5161a286449c88,0x23ea47a68ee51c7235e4,0x7d25f249948de90d5208,0xb6a96192aea5294a0293,0xa67f4cba98b52fca5d84,0xc93d7a77b4e729c35369,0x1daa2f5441a85550349f,0x2a0d53a6a6054a929265,0x2158a2adb554ea9bd51e,0x8d0b0e16052ba956f2ad,0xad635a64b4096712ca55,0x117122e055bccb6b96c5,0xe78bc45773aec25d3eb9,0xb0195fc8bef97cc2f765,0xa589a30f96146c205824,0x56ec9b591431e96346c5,0x33de674ccdb1997b2f66]
private def g63D9Page6 : Array Nat := #[0xf9a99b4ec695ad195a11,0xcc8d8e9b05b5dd6b7ad5,0xb7266e08db7db59b6866,0xc9c20b80b6fb4de31bac,0x2f0e521c87b8d87152e1,0xba8a74a6e8c5cf739bd7,0x8dde7bba1769aec55d5e,0xa2af385e593c8378acf0,0x3e087bb0f691eb83d407,0x1df8b3edf7d4cf9c9f1c,0x48fff5fe5bf917eeefd,0x40f2819f02ae03f404a8,0x6210b41e9834505be09a,0x6a70c7e171c2bc852909,0x444288330f7a1ce43788,0xb62b9c52f89e912a6237,0xe291afe335c6308be116,0xc8238f9f1e823b4c7458,0x8a49548f19165220e427,0x491286a4f349bb932725,0xcb2b95f52b3254bca769,0x266444c5297df2ef25c1,0xc13372a6cdcd519a3f33,0x4eff9d9b3a527364e449,0x5e7f8cfce9f253d46794,0x2bd447a8685090a0a140,0x528ba4bb48aa8f2d19fa,0x129c8d358a6634c0e965,0x2528a52ac2a3c1a8534f,0x4146a4e006292350c465,0x4264814a3290244947a2,0x822c545540709346044]
private def g63D9Page7 : Array Nat := #[0xa0018220a805630a2703,0x2f318933870484028610,0x83a7944faa40c653c72d,0x934b11c9128a6a2e6268,0xc34892432c0b144e88,0xc00d13804c699185a90c,0xd0b1b26f6d52720e670f,0x4724776420f211654d8d,0x29fe41031cd1bb37d482,0x33a7c825799b7045f518,0xbccd388bea2d7af904af,0xd8ea5d7c82579993e412,0x10ee0d8ea4cff9e10ee0,0x7704c0ea521dc1303a92,0x490fac0a1a80d8e6bde8,0xa43b8260752421dc1b1d,0xf215900ae7d0ee0981d4,0x8c6f05284faebd41223f,0xb80015c7fe35c80551ff,0xc824d7e89220663ffbe6,0x250fee291000943fb8a6,0x8ea7e4d20923fb8a2808,0x646b62069db1e4d4824a,0xbe2bb148ff8b02460fb3,0x875d24d1f3a978819a3f,0xd0eba6e490dff69b24cc,0x223fa52c1330fe5c9a51,0x482b796aa1987f2e48c9,0xf72033993a4c1fcb9146,0x40a957ace4a75ec52d67,0x823d4be8a50668fcf857,0x40a63fb38de1449f5d7a]
private def g63D9Page8 : Array Nat := #[0x24c7e7c22f0a63fb3af,0x9c3fa6a2881247f4d48c,0x1e10a40ffaa067382980,0xe09b5f41a409a0d05f67,0xfea3340ac6facaa9e616,0x55eb42667ed8c800cf07,0x8555bfd8d70a57479ed0,0x2856ff63340aa0ffd46b,0xda009537dd61e7253680,0xd03bea3c2c6e24ac3cf4,0xf2bca149668f93725112,0x21358926905af2835099,0x7e4a0d4267ef9c9c933,0xacb7ca371272db39b924,0x1270feab758dc49304eb,0xac6e24959f5540563037,0x4b6860c11d0f9a87f55b,0x3b8fd4ad8f180ee3f52,0xa763c603b8fd49d8dc6,0x8535bdfaf40a60fdf46f,0xd740ac724c04d0bdf8f0,0x4a9ef287a77d7212c71f,0xfaf92f402a5ae16470ea,0xfd29e2c00251f797209e,0x4504973fff9468171254,0x7d0fa810412a7fff28d8,0x29a7c146fa5ec520412f,0x952658caca8ced6402af,0x1f02b1faaa070c149678,0x15a1fa435ea0937c3ac9,0x956ce99c452481992f3,0xe4126b84d2613eb73902]
private def g63D9Page9 : Array Nat := #[0x28df0b2387524adf834b,0xf3298fb9c80516fc97c0,0x80012ed9699c4a6db292,0x5e00ee3c9513cf7d4fc0,0x957ffff91fd141942844,0x18308a092c6bf18205c4,0x37fede52441c000c86bf,0xe50c96ffdbb70c1a0006,0x4b26c012ccdfa07998aa,0xbcc5a857f0fd90499c71,0x9fd2653388b0f3370984,0x1c09c9801ff1a0b20947,0xe2c8255ca192afd0228b,0xa002401e063123a9f8d0,0xb14a5f9ea2001227d7c9,0x5afc60c22a24ad563040,0x931e2589c2dfe3424002,0x7f4e94041277cf526800,0x8a092c7b5303040b8935,0x1ff1a180412c6bf1830,0x5cc2c777f412a381949c,0x4c5df95588400099b,0xf8eb1a0412978ff60722,0x30064bc7fc0c2108252e,0x41690cc01ad23d982e43,0x7b9f87642b7ffffc8e19,0x194035dd672a9189af9e,0xcfc332153ff91c1982f0,0xca0b49130070cd54f7f,0x3cf73f0e405efffff4a3,0x1280702a2b3d1524935f,0xfc310173ff9450660bc1]
private def g63D9Page10 : Array Nat := #[0x7fc0e4002098cd54f7fc,0x685178ff81c422094abc,0xe7e1c10bb3533dff3f0e,0x4ba09a6ca792566a27bf,0xb75d40c6b000975f2931,0x84104d1d7ffa41ab892,0x7dd2dd8302099bee84dc,0x5046bbeb9c4d3028ed1b,0x2090bffd20d712461af,0x8a4724bd7b2415cfadaf,0x6ac5230e7800475aad6,0xc7f3fd2fc20004a5ffe9,0x65c320a84d1bc75db891,0x7eebb7123c7fae1ac155,0xb8324161a17e3e20011c,0x6e249df37f8e48004aac,0xc494bf1ea0208f17a1d7,0x1ff1cc0209438d7e3415,0x266db5bb9f671ea09a3a,0x3910002625eb53e21000,0xf57ee6dc68104c5ef5ee,0x80041332fc71c6108412,0xebfd11088260ebfccf1c,0x5e682cb83069abcd322f,0x7cba09e5f528b6cdb2d,0x492dd0f24bbe5d3e5f52,0xff164029b53e5cc0a4ea,0x4224e9fffca242e00974,0xa611ebee624253343ea0,0xc35ea08f67cb9813cc13,0x208909fdab80a800d33f,0x8f3cf6b560412a7d6e7]
private def g63D9Page11 : Array Nat := #[0xac0d27dce4027cb3038,0xf3fd4fc0804929fda830,0xa90fb003441b54f87e04,0xff2890b8025dffffbcb5,0x17206b3e97c520893a7f,0x84602b034d79a52e8509,0xaf2747a14245c81ae797,0xe3305c012c7fe940411c,0x625a1ff1a180892bf8d7,0xeb1080493bb5ed63b38f,0x1207cfff81c880494bf8,0x9f8040a011a17f1d6341,0xf673ff14c6e4b923606b,0x10893ab78e7f90b8025d,0x157fc408204695fc7982,0xc10234c74d310a810235,0xf3ffe072002257157f02,0xc424492afe5080004691,0x7655fca0c088d13fef81,0xfff4f8698a049608a060,0xd1a24b1c797253892aff,0x67cb76c114d0321c7972,0x891af9f293da821a0637,0xa126ff893a27c0ae6eb1,0x49a0ed1f3158e3f504f5,0x4ffa5f014812eddae531,0x246db58c48db8c4991a4,0xb58c8247f2a24379bac6,0x70a0bf4738145e7ff3f3,0x4492bbe5da7124dcbe75,0x1d720be85204d5fcb963,0x69fd1e30299ea44991f7]
private def g63D9Page12 : Array Nat := #[0x61a1da3e62d887fd340a,0x9009638f2e5a344967e,0xe1bdfef2544fb3fea7c2,0x997315dc64c64261fe7a,0x3a0a04a18d7f87c34140,0x164f04e128686431fc0e,0x2a7f9174c8270941a1a9,0x94343569ad8e7fbf952c,0x9c25068707f22cd48270,0x9feee54b0b47f22c8520,0xd7fb4474120131e6b43,0x5204b1f3fe2d8f100026,0xf8bcd08412b78d7f879a,0xfcc18ca87dca890d07cf,0x6b7f90e9e09c252c0ca,0x46c2b5fe43c5c1384a06,0x7dca8a0366daa0f7fbf9,0xe09c250181c5f9863028,0x41eff7f28505abfc94a2,0xf2ca3c49077979c4cfb5,0x16099d474be9290252ff,0xb4f892076e568470f828,0xc523cfca71a9024ef5fc,0x947892961f9804758ac2,0x39ffd6fa090093bc71e5,0x2b620b6b4744103e5685,0xc2fd050252fdc3c68281,0x1297ee5fa090094bd7c,0xbb774a4095bffd93f880,0xaf356fff629f42104a5f,0x32a75e680968580425,0x36f89e3292c20c30352d]
private def g63D9Page13 : Array Nat := #[0xb0830c0d67d7f2ece009,0x25a8fd3008f7c698a64,0xa9f08249267c71e55538,0xcbe2604f2708ae86d3ff,0xab6f23fc54e00967fd7f,0x7315f8c9990987f9eb86,0x7d9e161b2ff0f8682c93,0xf4a8b24df53e33b684bd,0x3340fe071d059210ffe3,0xbfc38e824924bbf54921,0xe694c90dfa56284004d2,0x6496fd2a92804685fe1,0xd2b1400046943ff8f9a8,0x20446828f869220a686f,0xe8fffe5cd5002e6fd2b1,0x12c92ebfe4f69a300b4,0xffdfc28049252ffebeb4,0xec28252dff64361412d7,0x3cea005c7a8c13a1fac4,0x17be4ee9c60161d6f7fc,0x2f7ae159248de070a549,0x3b0a1412850ff1a2b041,0x7f0ac923cf1c29523ef9,0x4d943e7f2094200013f,0xd1000925ed44fe618800,0xfeaffd83a906006b78f9,0x850013dfd3f4930024ff,0xf0a314004d583f678112,0x862489e040c62481d46c,0x8e2f3f904a14826cf0b2,0xa063123ca89fcc314825,0x25080004f1f32862471e]
private def g63D9Page14 : Array Nat := #[0x13f986200013650f9fc8,0x54a189223e803084cfb5,0xa54ff314a403100c87fc,0x329ffc3e21868145000,0xc910201953fcc5324420,0x98a64a804195ff4ff314,0x3fdb9e62992a010676e7,0x4ed92b4df1b3600050,0x58821001b6ef49e4ecc2,0xc410201b5fffdfefc9ab,0xce0004abfffbfdf9344a,0xc040d44bf3980513bf11,0x57f4cec82068cf81e1d8,0xf3c99fe1fc0284cb401b,0xe4d9482528fe0fa00241,0x13b7aefe2f482401eff,0x2f000098a10ffe49b200,0xf5fff85cd508b46d47f2,0xcf60823dff93ae68c8ac,0x2b0092a7eb13c28242ff,0x492fa660a009a2723fc6,0x2649d14311e47f8d1584,0x4ec48424a953f8d89601,0x8401d0f7ff26a151257e,0x1265f3e759d0fe015430,0xf0710024a95bff935080,0x745f60114321001e6d77,0xf7e805f0092afefe7cfa,0x3cbc813fe5a024804f5f,0xbff7be55cf698de8f038,0xe89028353fa6ea425925,0x3fa242e093fff7776b4d]
private def g63D9Page15 : Array Nat := #[0x9b39597e32d032013dbb,0xcb52a48df97c115a0280,0xde1602d5f8ad592485f8,0x97df37de1605670bcffe,0xbffad592475ffe5a9523,0x13579027fcb4049009e,0x3f2d4a91d7c2fc5ad016,0xe3d0944618cfad422491,0x3fbbc4e3d0941c31bbc4,0x8052bfbbc9c732515031,0x280c57f5d570548c0905,0x3250140c6feeff8e64a0,0xf184b2e0301b57f77fc7,0xd978204e5c0606863bb2,0x400d0391bfce320128cf,0x44fc546124027079a461,0x924c9f3f04c61601324e,0x4c9f9bc0548f237f5c0c,0xbd016494bc8dfd740492,0xa13384e0610043c5f9f9,0x971c0c0cd47fce3f7d8e,0xafdc]
def g63D9 := limbs80 #[g63D9Page0,g63D9Page1,g63D9Page2,g63D9Page3,g63D9Page4,g63D9Page5,g63D9Page6,g63D9Page7,g63D9Page8,g63D9Page9,g63D9Page10,g63D9Page11,g63D9Page12,g63D9Page13,g63D9Page14,g63D9Page15]
private def g63H9Page0 : Array Nat := #[0x3801008000180000408,0x1c001580200c0502015,0x38000780402802,0x8080700b008120e405,0x2506c0101c0301826,0x30000040306c010000e,0x343301c000084000040,0x300502827008000045c,0x2c0405c010700000452,0x6812008030088200431,0x2402004000382205008,0xe0a40602c0901800,0x14050380002c0600000,0x180105000000810cc30,0xec010a80a0000303834,0x14070000d0080100000,0xd819030260142000c15,0x1809000010402108000,0x6067024120584108805,0xc1200830188040e425,0x8030352201c400040b,0x1812238070189e00001,0x544a02c13008000b806,0x14171483511c0413c19,0xd8000005d0240000012,0x3c190081206c7f00004,0x180f0b423010391140a,0x700501c230240201810,0x6558000222300032c0b,0xa00002c3e0700d0d401,0x243302c0610c1e088ca,0x8f00347a0795908007]
private def g63H9Page1 : Array Nat := #[0x2c0801c080340b14801,0xe00a09c001142d01980,0x24d6010780000302401,0x8050d4b53900e12400,0xb543178150002a27000,0xc0a0c404286281dc00,0x103202b12c250202f,0x540102c5a0804f2e803,0x4d42709c0f0fc2600496,0x610849e062ec81f800bc,0x1d0243601140081e922,0x24f00001a0ccb015ff80,0x241001f7c0da4000000,0xd833b00000a08305a10c,0xb80000f05bc6d017806d,0x4b600b960561e0d9280d,0xf72808d253b6e063700,0x412bf830700000000014,0x508bf482f3d029a00002,0x7fc0cb201bf507e660ba,0x86201239aa99a024f204,0xa9f94173502c830592a0,0x4104b416c280de700bda,0x80ae780b3cab933079c,0x3e248a85427f82971549,0x16500ef140d72026e901,0x734a018a81b1c81e4d0,0xc056800000402b000f9d,0x5623060042c802e500bb,0x9d400982006e408c5122,0x3127018600ef401d1d00,0x83a82080260f5f01bf30]
private def g63H9Page2 : Array Nat := #[0x403c4506132cc8800007,0xc0325f00612012c004a,0x9d68073406192080701f,0x136f29c410639803a118,0x132800008001720a58c,0x4c03ee83e500001e0a8b,0x99885ce004f605acc092,0xda001e5b2a68f0152a02,0xb1ac010d81357001000,0x607454161111719035bc,0x8c046b41bd0019070517,0x1f00008597dc82e5e66a,0x497202bf01ccf008e905,0x16a4016e09e7d000020,0x105b6c0f680000780243,0x7d6608c0cf10160e9227,0xcb00001c0569c0ab132d,0x58c0457009980000300,0x92315003e00f49010140,0x30153c0250c40b5c0f78,0xc50390a025ee06ad80b0,0x5980000604b9605e3c1f,0x90e3029d302e2800b141,0x1e980317465fc806aa4,0x394ec539c150111a0576,0x42c1f780000407c40afa,0x3f00000282fb066c1803,0xb6880921018e5065ce0,0x205a1410fe9b67c069c4,0xd4a75e41bc6b336d2207,0x660000080d1b81a8b056,0x1c1c0110808980000706]
private def g63H9Page3 : Array Nat := #[0x372e00940000181eb30,0xc013b41440812ea,0xc70288809c340a4480cc,0xe1b02bd20b0c00006a9d,0x263807ee8014a5997182,0x8186e0366e0fd2887fd8,0x183fc005780d06800003,0xb01022903afa6b98c1e3,0x36c02b79059ba0280019,0xf8e839fd067a00c0a5c,0xb0142000030,0x9c082601cf335e6e0900,0x44010c8000010752c421,0x782f6d052a205,0x3e14c98315704bc00,0xc51640c54042f000000,0x7c0a30000022a81a0822,0xba80057c15480000c040,0x5eac09f188b820371406,0x84720db501a60000020,0x8049de45ee80ade84176,0x8c072e202fc000038131,0x95023ec00003c0a07807,0x206e42044a08b7b83,0x81628010e00002409d00,0xd0003c02000000000003,0xb2810c00000e09930190,0x61381772014960079411,0x1029c60154403aa00,0x8071c03a602400c07380,0x841dd7ab210086020fc5,0x460076f8061c00ea24b5]
private def g63H9Page4 : Array Nat := #[0xfe800000000050856606,0xe9640196808650113e4,0x60ab0c121502a0000006,0x1205bed4ff183fe50331,0x201ff0070,0x3a94069e4844f00fa000,0x3444081c00e5329aea0,0x10546a45cfc1fed8388d,0xe707c740c1780da6021c,0x47c57d3c07ee4198ba99,0x335b00bf8060041a8400,0x1edb25a7a031f808333,0x7040cf04eb405f3d42b3,0x4102d400000000038078,0x18205e014b008d6c10,0x1d600000953b20000000,0x80396333d3208020e810,0x80000081cdf081a4ccde,0x215d6800006667080b4,0x1f200c2612dab047c000,0x240cbd91f975536e0,0x301ecd81e1502020,0xac0d2259a2c00c16047e,0x2c907aaa4a202d,0x5da0000080547b34a000,0x79120881c1289003fb0,0x3000788323b,0xb50da00000000000000,0x469065f60a53c0e0b817,0x35fe047b80620c8fc403,0x117a000006095b40e5ab,0x8000022670210c40149e]
private def g63H9Page5 : Array Nat := #[0xdf01ea8033e404ac4121,0x3853641062801,0xec7aa3700000e104c00,0xc09ed02d100000000018,0x40000012d502675c0fe4,0x5d813c780641074e2aa1,0x48c0000482af72392208,0x80,0x600240000202690001a0,0xa0000000000000000001,0x8100169c0df582ae4063,0x81fe0607018c00000705,0x5f40000000006c28520,0x806a8c0f59017c184199,0xd4038fc09a341c2d32da,0x1ea0535402d801b0402d,0x266905e04070c0000782,0x8099c00a9a417600e499,0x58310a0159a0b5e018ff,0xc29224a0105006e80000,0x2fb014,0xe28000020609e018c00,0x2ba90000140d458,0x34174703240000000000,0xb400000000045755a0d1,0x28000052a346076320f,0x8a3802ee2a8300000c0,0x2301e,0x2000024919a02a1724f8,0xf960617cc81982248230,0x801e035c0000600e9965,0x2d800000000000000a0]
private def g63H9Page6 : Array Nat := #[0x1608ba4178c84286,0xf066e0000041c680000,0x770a1403e100ce8000,0x20318c0a37c9b3000,0x8434300e9208c200b580,0x30211e062800001417f7,0x4833570000180d98004d,0x451040e1077ca088cc20,0x1c378341d052000000a1,0x281faf22e5e05d40,0x519941014b6079240934,0x7fc064680b350632a004,0x9e4c0409027a807b7c05,0xc0e480be008b3076be0,0xc01a70037d003a90146c,0xa00041c1423817f50055,0x3920976006d000006207,0x21ba08b580ff40422c62,0x7e100c040000103bb40,0x2059ca0e0600b480000a,0x2b27600088a94dc18183,0x821060c00d7dc0799118,0x17b703bd6024e800be90,0x812c00001c0eaa091728,0x683ccf362000000c015b,0xd1041f60434a085201f3,0xee00172c00dd00f0bc11,0x3ceb33300000e0af541,0xc1ef000202049440d1d0,0xdc16ad04043033dc0bbf,0xff9969d83b830294a09f,0xd1581402842ca23b300d]
private def g63H9Page7 : Array Nat := #[0x586c006111dcb021c80,0x66bc8c0e05012d301caa,0x3210988058602e07031f,0xd80000101980039c5021,0xc07f4000030226e04,0x8216cc500000013cb00,0x9042720d7b955bf03a48,0x21064020aee890ec8210,0x50c0726e001b40bee82e,0x70363204528007680,0x82d33010760c7b407b80,0x10059c01fe40ac7817ca,0x5b81a560556009bf8060,0x79383c7a06eb40d62420,0x1a94921fb000b40477c1,0x543a280f6f00468081a0,0x90077d83c0107874cd47,0xc9c013683e0d024ae01d,0xdc2413ea03bf00409806,0x254c841e01f4b06df66,0x20a3b00aaf0199400d00,0xc00fb00c9680704531b,0xad00afa01f6100040000,0x10040a6c000028031103,0x120311413098392c0,0x160ec21540681cc0,0x3504664096000001007a,0x27202ed20fd8000003b8,0x3c5c0555a0c980000504,0x80e7d00a200eba40f380,0x6820b204eda039149196,0xcf03d090853c04a80000]
private def g63H9Page8 : Array Nat := #[0x8b00000a07c8402e8006,0x3890105003d3c100dc1,0x8133b00f22279ac494fc,0x1d974001074024420eb5,0x3980572babf5082940cb,0x6300000482b500000208,0xe840000281dd702406a,0x2028ac09c3035c101d7a,0xa8074d804dd0174c0728,0x2a60f3c4019a333cc01e,0x72002d00165c83e9902,0x215e05bac1cc48117d0,0xb083640848c148cb2e3a,0x3a66042ae08c20440137,0x29b05e8e08b088f33825,0x1b8004e7400580000580,0x341b503346e7a1414150,0x733306057480572811cb,0x960227206c4000024011,0x36b01113552e8032a815,0x8a2102e4604a00000180,0xd7a0018c047100f77d,0xf41fd8aa4690024c0884,0x4117ff00d64083,0xd3e88f2a3426903b6000,0xe3e0115000006080e20,0x601aa81c7003cd022ebc,0xc8076a418d600bd7005a,0xe0204d9c06941176a034,0x6f8404cc0000002fd506,0x5a1a00d680f10836570,0x6b24cff40000101b6a]
private def g63H9Page9 : Array Nat := #[0x900000e40e78219b0382,0x80834e031800004102,0x28a407dde101480d6000,0x7669280b1e4144b8,0xd82ee0064e4aa72810d8,0xc383eba0091a07d54216,0xbc80000527ba80966c1e,0x184493cee04c00a92f01,0xc19d101f6a03f140d548,0x300a7a80b7d023800003,0xd002ad011ec03bf4497,0xb5c8153403d430193c0e,0xce081d17c297803ca44,0x203c70114b817a002cc2,0xfc10a94033a01fc79592,0x3a6044100847429c0028,0x337c0b7149fbe0353200,0x6b600001c09fb314690,0x905d9000d94186d01871,0xd200cb8cbf48210701ec,0x32303408d01040237021,0x3f50066a80a95c8be002,0x3568083a0d09c01bd88,0xb8432f22fa6019a810af,0xbd83ff10795c09fa0066,0x1e481c220600a0608013,0xaa5833fa06dc00000c1,0x40b55825ff028b6cc494,0xc16248090007cf0c474,0x7ec1c54103ca071300ae,0x211c0a1c1234103e4803,0x52481efc80d42034200]
private def g63H9Page10 : Array Nat := #[0xe04080118b808aa2034e,0x90cd5a81bed12d9600f6,0x760000200e97288d1007,0x41306d4bc191103d1520,0x68500ddc00004814e10,0xf0131c029ec021a0286a,0x6e03b2a0780c189980d6,0xf3303ab20bffc135213f,0x401cc4462b0154481,0x27b00029a0f5540fb80,0xe80e1902fd80ca282171,0x8f82dfa044a602e340fc,0xb3eb325d075e00001418,0x81f191c430162803f5c1,0x888f28292d2308000024,0x6020508158b03cde4078,0x1594d5e030f4053ec091,0xe881db203e825342a46,0x3409cbba7f000d9c4,0xa0ca8093800000506ae0,0xf40b6600b1d00dde0039,0x4c80713409a301643012,0x1b184f31c01438085302,0x1a22d0a000003015210,0x5505c09d040179809ee,0x5008380ad79420301ae9,0x403006ea0a0688e43025,0x36a8055b72de79519f03,0x81e350081008bd40d238,0x9031bc065300950d52e3,0xd302ebb0092000008143,0x3f503c1d012580d35012]
private def g63H9Page11 : Array Nat := #[0x7a603ab406e6a024500,0x482a4801aa6033a4,0x80176841ec059800000,0x37c1cec032d553720000,0x14d5302a7102ae608,0x96f942d381308069200,0x280bcc82fcd06144,0xb803b100ddb83b710804,0x33a0564813960216402c,0x1182cb9240e360173c02,0x37820db34171a009c20,0x1018a2d0649a16793dc6,0xc106b5206d780254808f,0x5200001a0c2e08e32ba0,0x14c504c540e7b4055902,0x82370009a00001c09f78,0x203b3505d580e32c0a87,0x78001300000e093040ee,0x8b60189a0084808d3806,0x195c0376f0717404a500,0x1c8e03fa00773e01824,0x3c9e54b33a705ce409ad,0x8c000000000e048d404f,0x71c210801b0e06c324f,0x488b0071683b4706688d,0x4010601cb2014150327a,0x1004eec1c3e02caf007b,0xa7045d34162a8038b03d,0x4ea462ec0a3381c8700,0x765809c7811de00dcc0,0x400ef8e9c741c2602487,0xb804014001dc0ca8830e]
private def g63H9Page12 : Array Nat := #[0xf2401fd8006ac0770836,0x7f207d400e6e80f8703,0x8285e0687e0d2a080e48,0x80000000000000181227,0x10019c103a000001408d,0xaf8057b0329e1058c0a,0xc900d3000018cd1e02,0x19f60425b31ff6ccc88,0x7014c80000c021f204ca,0xe54056800001053c806a,0x3817b80000f0069a0c,0xdd0989c782cf4050600,0x406f6810500000906974,0x1]
def g63H9 := limbs80 #[g63H9Page0,g63H9Page1,g63H9Page2,g63H9Page3,g63H9Page4,g63H9Page5,g63H9Page6,g63H9Page7,g63H9Page8,g63H9Page9,g63H9Page10,g63H9Page11,g63H9Page12]
private def g63D10Page0 : Array Nat := #[0xd423084130440500c010,0x10032c6880fffcdfbf9f,0x28232833202320331023,0x153305232b2323231333,0x113309332d3325331d33,0x2c2314230c3329232933,0x2e33263316330e330623,0x1f330f331a429a330a33,0x10821091908990819033,0x109a9082909a1092108a,0x208b209aa082a093108b,0x138a1391938993819393,0xa382a39a9382939a1392,0x1599959195899581959a,0x9d9a1d9a9582959a1592,0x981099aa582a59a9d82,0x99a8982899909910989,0x118b119a91829193098b,0x8c828c990c910c890c93,0xe990e910e9a9482949a,0xa69a9682969a8e828e9a,0x700500320170009aa682,0x31291080e80ca0af08e0,0x22a2041d51b619117115,0x102f22c92a928326524a,0x53f33c93a73773563363,0x5064d54ae48645943741,0x165f35d55ad57f55652e,0x57056e96b868f6716496,0x8107dd7b878a76774772,0x1c8f38d08a4883866835,0xba269f39ce99896f94a9]
private def g63D10Page1 : Array Nat := #[0xb63b38b03ad8aada82a4,0x69c47c24c05bdabacb82,0x9d5fd39d0bce5cb0c8ec,0xe84e5ee30e0add5dacd8,0x308801064a8c0c1eb7,0x468a284850e904608510,0xa8f4089386a201424888,0x1c3d7b2182c6ad53253a,0x6e7082641ec488c572c,0x288cc1af08a901ec22b5,0x6078562e0b7ca22207b,0xdf398aa16f19ab216c2a,0x358cc0d0dbfe068058a,0xc8a143fe2333035e3352,0x9098207fe0680040b4f4,0x3c2d4705bc2424083f70,0x16431fba4c5d0c616030,0x260686dff8a8058ade93,0x6bd2624073f7498981cd,0xd3ffe2a00102d7da6220,0xd327fb3ac0a5b85c6c0,0xcdd0b6e171f42df81ccc,0xbc0071d0fc49c20b1f81,0xa005ca599384159efb9,0x1069eff99e006bf8e7a8,0x171ef511400a1cffc97,0x39b91cc20050f6ac7108,0x8c00bbdf26800e7c1a00,0x399938c60050ff33a51,0xc2024ffde27800e689e0,0x1720a1e9ec821eff3eb0,0x8bf01c8287fa8a4034e7]
private def g63D10Page2 : Array Nat := #[0xe7f57bc848095ff01c82,0xfb9deac64049cef61201,0xe796180050cfd63201e7,0x2361c5c8293d3d904bdf,0x113dd050022ffbcb4c00,0x1fd58f21002afdeaa280,0xaf5eaa70011723d84009,0x3da80092fefec8b6a002,0x9f9851fee74ab1801532,0x93ff9b9a54a001732fd,0x86f695a80051ded2f500,0xf6057900177734b94002,0x6b000e7ac0bf20028f79,0xba0402effcef580071d,0x288039ef02f8100a17b5,0x5b7ea100d73bd4401c77,0x241278e414dc93c720a,0x58dfe4403defbec6ef22,0x8dfc0c03cfdab7d03012,0x69f280045fda76a00117,0xd81de40055eb55d60022,0xfa0402ab03fc80093df7,0xe2402af03f810091fb50,0x160ef120123fdae15]
def g63D10 := limbs80 #[g63D10Page0,g63D10Page1,g63D10Page2]
private def g63H10Page0 : Array Nat := #[0x1d0180032011d8980609,0x40f83082050000c0c,0x30c8e4000300000,0x2848a4000000c3e00008,0xd80000210301cc4381,0x40a0c808001013000020,0xc1200070900600000040,0x840021c0703806000000,0x22810320200000200702,0x390c8007e020386c0e1b,0xa00002000192812,0x99be0000088023004838,0x21c93600000940c000c8,0xb000105407058c42e030,0xa1c8602803128001c1,0xc1c050d800060f0000c1,0x416330a07d4a852480,0x928001018199b8121602,0x143d1440200010400611,0x42550112484021c1190a,0x40e080912c960705060,0x104e1b149f29829361,0xb0205000ec0624c6a070,0x7c02cb9402b45c1c0e1,0xc420346847c00010a8c7,0x60000d0cef8400d57c64,0x80f24714104cdb69b4f2,0x909a2640df567c90171,0x30823400006b6240c708,0xa8bf6835c8a5700e2806,0xcf162c7e29cb40962706,0x96010f00000844a02b4e]
private def g63H10Page1 : Array Nat := #[0x75d83c736c036eb44821,0x366000014d9e306b4006,0x30314000087a8f20f2,0x30000494a81cf10ac900,0x693005c50a3e0d9,0x236404dd05a09ca4c03a,0x2f82d5f0d2c6961942d8,0x300035555cae26290885,0xac8b9a00000812bc08c,0x9f4037b1bf89597c08eb,0x4568f0b6215b401fce0,0x16fde03c05aa70219898,0x1a882cf0005b7766158f,0xa9c606c81260a3f0ac60,0x406e4828342630475708,0x9750b33845d82af2d9d,0x140577e048685e31a1e2,0x8a1c3c73882ab22a3b03,0x41ac1d34a13d072502a,0x9b2312455a400009385f,0x6d6cb9010b155b617000,0x35a0a9205d141c6cac,0xab74cf540751298c4177,0x44debdc11633cdd00858,0xf81d34204807cc054d81,0x536b81e094d40422f084,0x1b00002a96d570200001,0x26b5a8535d066c4817c0,0x1004d02e5a6b2d8441e,0x58a0e5ea0e5a25700000,0x37901b8819c188806238,0xe2b13028889824576c0d]
private def g63H10Page2 : Array Nat := #[0x57cf5a7400e1811e8163,0x39cf46253102a808a63e,0x1c2deaf8a98c2bb10a41,0x33a827827ace3c91050,0xd1fb3da829db0e9a61f7,0x1752a781669d742180a0,0xb6cfc127c927c840,0x5aed8f12904126a9688,0xfd1dbd2e60000000000e,0xc21fc0001b2ef00aad00,0x5a4f056e8c73eae3353a,0x70c200412833ec0dad,0x80000421c80002801800,0xd9fa4d202079a1028dca,0x1545d3accfce75932c55,0x2dae0c0160e4b5803208,0x16c96049ada20c107129,0x6f1d27c31c1e80c2057b,0x1d0cc4570dc36300726,0x881fb2a810000305b400,0x395bc04e6010100e5436,0x7fa069040800177107e6,0x303c7786244e128007c6,0xa743e6cb501c80001650,0x157800bc538446024060,0x14f5093df0792b3c98,0x5830580592028c00d003,0x1d60051545b416160cf,0x9a47aec11a642730a8f3,0x660adb867f84b4c1fe87,0x88d98043706668382496,0x4fc0122a1320000481dd]
private def g63H10Page3 : Array Nat := #[0x4f816315ac210a80b281,0x32c8004941599aad446d,0x1683241cadfc000164f4,0x1bc48090172346a4172e,0x680ea60cb0000302b3da,0x3e279a0fe561c02d100b,0x38c018da2fac08aa073b,0xb2001182cbda48aa58c0,0x2494507ceab3c8354005,0x15345354142dd1c0a9,0x201ef4124a04c001800,0x3b128dc36e10cb05ad2e,0xb157c94ca6501a07a,0xe5bb2bb03834421497,0xaf17fb061d0540000000,0x81ea2181b04d9007cc81,0xc2eb0b7d206ed853e,0xfb2aff9d15052c105b00,0xd99d711a31562c46b868,0x10c38000242c88041,0x9af2e7000000000267a0,0x1c4c500004808d58,0xb4cbc34ee0d589340000,0x4a0000281356b5bb07b6,0xd838b2850501d7055450,0xa10e406db820f00e0450,0x178447e42cb78617d9e0,0x2941e06482401980001c,0x102be0abde1969022e80,0x90405f400012ec50000,0x69f7be484d28b4c00002,0x600001875092c501f421]
private def g63H10Page4 : Array Nat := #[0x49414198608880002c02,0x476c056ad220000506be,0x701431a57a062629a78,0x209f2033c00004026000,0x504480000d5c9aabc,0xf5ceb82214800008df40,0x2e1a26153405e89e3709,0xaa88c2b9401856d46812,0xb38000000004b42c001b,0x470092c0b10210b2ed62,0x2d9500000834c0000a00,0x3420000000028221017e,0x780001617c000000002c,0x2824a82996a5e0096704,0xd4013c7c07d2e701552,0x570000602fad6e0a12a3,0xb00b80000000001d1025,0x9b38e1a5e6cc80000588,0x1b80003,0x138648d576017f353780,0x6ab4756a24194501,0x55a1042a84ce400c6ab6,0xcc0000009b8000181034,0x748f34036d56d8000140,0x55b49e4000000002866,0x2822cc960a1ab208a6,0xcc0c7cba70c01c000000,0x218d702f382080001e49,0xacd013a0000685e916e6,0xd9db36eb30000002aae0,0x303b4c2be01727559781,0xa3c127b893224b942bd]
private def g63H10Page5 : Array Nat := #[0x5df0884831d01d1214d4,0xa0000a068f2c5d82bd25,0x811c17b3202a83ef007,0x59356f5613b000070078,0x1db4a80000621b07bdb9,0xf03ef039a0dee814ad29,0x75388000182ed8056,0xac740c12bd2342a20,0x2727c2acfa95800,0x1cb4deccc13f00005aa4,0xc8c11d9814ba5a7f0c61,0xc0227b43049e0409640,0x4105b0bf50233816e000,0x57b8d08c3d288387815d,0x3432a00000000000039,0x15cf4e500c091ba5,0x2b9840e084b649d0000,0x97b0d72851842dc0000f,0x40ef200b691e30022e5,0x96ea4e8700a41a9fc000,0x3240000000000001065e,0xa80001401ad182000030,0x70c8129e000000000e00,0x72ad244d955642ba4186,0xab80ba05bc802cc00010,0xa80d84eeeb014e0148d6,0x48400002128325ba00c,0x90800010010a05300006,0xbc80000c0f70b8253,0xf558100276672000,0x26000000000228810068,0xa700940000000000000c]
private def g63H10Page6 : Array Nat := #[0x902904041804cd23fe01,0x6224959400ba00006682,0xb14875c1218427a80d04,0xfe74152bcc366a824f40,0x48e30b710000680c6d55,0x256e400004017faa94,0x992a34892aee77309700,0x22b7514f0c14ec1a9003,0x5333680a813e42332da7,0xd21ac8085d04bc00004,0xc01d9f34723d48000323,0x85ac4338c19ab0770062,0x37800025a5024ac85399,0x9d2ac2017e408f8aa8c2,0xe734091113cf14ae40d,0x327aa1eb2497819d4e76,0xcd94b46065c0533034a8,0x2d29d870202ab065005,0x2443894e80d62d110000,0xd485424030ac253a7a4d,0x701601973715d5898660,0xe64809d821fa3d940a7,0x25700fceb6fa03fc0516,0x23003c5b21eee0a050f0,0xe2bc1ab10c21be11ce5c,0x11ad027231380001e1a0,0x3caa67d729c811a42848,0x3004acd942698c31fe01,0x101c0000e06e500b8000,0x44f4077c101961fd,0x4123870360d568cae500,0xc6f41043d0210c151815]
private def g63H10Page7 : Array Nat := #[0x1d0a0c8a0498000055b9,0x38c30700dec09aa8336e,0x606b74093cd0b95a8034,0x9c333e30a18b0c9503d,0x60f3d68050fcdf121441,0x25]
def g63H10 := limbs80 #[g63H10Page0,g63H10Page1,g63H10Page2,g63H10Page3,g63H10Page4,g63H10Page5,g63H10Page6,g63H10Page7]
private def g63D11Page0 : Array Nat := #[0x284609806108220087f,0x1000f7c74e231424806a,0xe00051648e80d00a206,0x200020003a000a000800,0x19d00]
def g63D11 := limbs80 #[g63D11Page0]
private def g63H11Page0 : Array Nat := #[0xf0306000b08043d5806,0x2151f3e020006001300,0x1c1c2b2e000b000801,0x9f12150c740006203b01,0x62690032cd1c05010305,0x5b080728149b48770208,0xeaa6500dc09c82cd0344,0x2a1d2a057e6b320c515b,0x299c4de158cae0d2bc81,0x580910a8c1000000ab67,0xb0dd62028598d4574951,0x6a16d816d858005700,0x6b4992528977c1bc0610,0x19050582a2022c0bd813,0x3a186a78ed9bb9e0a742,0xa04e0000007dd67ece24,0x540006aa9b073411581d,0x6100f9de2c036826c87,0x834300018271c10e134c,0xee4ab89c133b100374ef,0x241d00007109aa,0x4be100016f88da200005,0xa040efb58574f0b05881,0x264ab000000000f13c64,0x1a12dc937002e,0x14218000a350cb64000,0x87aaeb50090000000000,0xc92392116d290085844f,0x54000481795a0a4a918a,0x424a5df8ab0e88761,0x138f412782e98510,0x6992f605c256400015a9]
private def g63H11Page1 : Array Nat := #[0x472ac2d701ea3a760,0x180f46a80001588900a0,0xe8c1a802e4044c6d8000,0x8ea52682800004041d0,0x79e0139e406400019244,0x340a5860c098cb7c000,0x54360c801f8000203000,0xd80766a14e12481c80ba,0x6e5e3184f709a0001819,0x6a25315499ac3b53b3c0,0xa14b40be0ee2c1edaa3e,0x8dc3141b7726a209440a,0x6ad0893c92bb9c2c0,0x6013d13fe01102b13550,0x1caa04440000aae8000,0x55081098240000000000,0x85262ad0721da7c03ca,0x3342f7aa57003c700c04,0x8d409240b289db29020,0x6038001d810580281258,0x4ed595e]
def g63H11 := limbs80 #[g63H11Page0,g63H11Page1]
def g63D12 (j : Nat) := if j=0 then 0x83f else 0
private def g63H12Page0 : Array Nat := #[0x8e117888a9014050884f,0x535706898ca18a1708a8,0x830c0000070d68ae619b,0x803d1b9ec8,0x25b510002842978dd820,0x3848000080020a800773,0x6ab0000014cbc700000,0x1af2493400707000ea40,0xab71962793b24cd66,0xb42c000ca00103000137,0x1c021d5a800]
def g63H12 := limbs80 #[g63H12Page0]
def g63L : Nat → Packing
  | 4 => (12,8,5,524300,52,7,1024,g63D4)
  | 5 => (383,7,5,4784449,121,12,1030,g63D5)
  | 6 => (1784,6,5,8258533,122,15,1190,g63D6)
  | 7 => (2442,5,5,6423202,122,16,1291,g63D7)
  | 8 => (1077,4,5,3146069,105,16,1216,g63D8)
  | 9 => (432,3,5,1310793,87,15,1133,g63D9)
  | 10 => (99,2,5,327688,51,12,1071,g63D10)
  | 11 => (8,1,5,65537,0,7,1036,g63D11)
  | 12 => (1,0,5,65537,0,0,1025,g63D12)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 17 1 8 4 0 g63H5
  | 6 => lookupWord 98 3299 2 16 9 3 g63H6
  | 7 => lookupWord 480 2081 11 18 11 3 g63H7
  | 8 => lookupWord 655 4201 7 19 12 3 g63H8
  | 9 => lookupWord 328 1499 10 19 11 4 g63H9
  | 10 => lookupWord 210 967 9 17 9 4 g63H10
  | 11 => lookupWord 53 251 8 15 7 4 g63H11
  | 12 => lookupWord 12 71 5 11 3 4 g63H12
  | _ => fun _ => none
def g63 : Forest := ⟨63,12,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_0 : block g63 4 0 12=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B4 : block g63 4 0 12=true := g63P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_96 : block g63 5 96 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_192 : block g63 5 192 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_288 : block g63 5 288 95=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 383=true := (@block_merge g63 5 0 192 191 (@block_merge g63 5 0 96 96 g63P5_0 g63P5_96) (@block_merge g63 5 192 96 95 g63P5_192 g63P5_288))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 70=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_70 : block g63 6 70 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_166 : block g63 6 166 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_262 : block g63 6 262 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_358 : block g63 6 358 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_454 : block g63 6 454 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_550 : block g63 6 550 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_646 : block g63 6 646 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_742 : block g63 6 742 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_838 : block g63 6 838 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_934 : block g63 6 934 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1030 : block g63 6 1030 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1126 : block g63 6 1126 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1222 : block g63 6 1222 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1318 : block g63 6 1318 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1414 : block g63 6 1414 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1510 : block g63 6 1510 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1606 : block g63 6 1606 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1702 : block g63 6 1702 82=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 1784=true := (@block_merge g63 6 0 838 946 (@block_merge g63 6 0 358 480 (@block_merge g63 6 0 166 192 (@block_merge g63 6 0 70 96 g63P6_0 g63P6_70) (@block_merge g63 6 166 96 96 g63P6_166 g63P6_262)) (@block_merge g63 6 358 192 288 (@block_merge g63 6 358 96 96 g63P6_358 g63P6_454) (@block_merge g63 6 550 96 192 g63P6_550 (@block_merge g63 6 646 96 96 g63P6_646 g63P6_742)))) (@block_merge g63 6 838 480 466 (@block_merge g63 6 838 192 288 (@block_merge g63 6 838 96 96 g63P6_838 g63P6_934) (@block_merge g63 6 1030 96 192 g63P6_1030 (@block_merge g63 6 1126 96 96 g63P6_1126 g63P6_1222))) (@block_merge g63 6 1318 192 274 (@block_merge g63 6 1318 96 96 g63P6_1318 g63P6_1414) (@block_merge g63 6 1510 96 178 g63P6_1510 (@block_merge g63 6 1606 96 82 g63P6_1606 g63P6_1702)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 20=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_20 : block g63 7 20 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_116 : block g63 7 116 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_212 : block g63 7 212 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_308 : block g63 7 308 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_404 : block g63 7 404 71=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_475 : block g63 7 475 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_571 : block g63 7 571 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_667 : block g63 7 667 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_763 : block g63 7 763 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_859 : block g63 7 859 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_955 : block g63 7 955 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1051 : block g63 7 1051 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1147 : block g63 7 1147 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1243 : block g63 7 1243 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1339 : block g63 7 1339 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1435 : block g63 7 1435 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1531 : block g63 7 1531 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1627 : block g63 7 1627 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1723 : block g63 7 1723 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1819 : block g63 7 1819 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_1915 : block g63 7 1915 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2011 : block g63 7 2011 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2107 : block g63 7 2107 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2203 : block g63 7 2203 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2299 : block g63 7 2299 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_2395 : block g63 7 2395 47=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 2442=true := (@block_merge g63 7 0 1147 1295 (@block_merge g63 7 0 475 672 (@block_merge g63 7 0 212 263 (@block_merge g63 7 0 20 192 g63P7_0 (@block_merge g63 7 20 96 96 g63P7_20 g63P7_116)) (@block_merge g63 7 212 96 167 g63P7_212 (@block_merge g63 7 308 96 71 g63P7_308 g63P7_404))) (@block_merge g63 7 475 288 384 (@block_merge g63 7 475 96 192 g63P7_475 (@block_merge g63 7 571 96 96 g63P7_571 g63P7_667)) (@block_merge g63 7 763 192 192 (@block_merge g63 7 763 96 96 g63P7_763 g63P7_859) (@block_merge g63 7 955 96 96 g63P7_955 g63P7_1051)))) (@block_merge g63 7 1147 672 623 (@block_merge g63 7 1147 288 384 (@block_merge g63 7 1147 96 192 g63P7_1147 (@block_merge g63 7 1243 96 96 g63P7_1243 g63P7_1339)) (@block_merge g63 7 1435 192 192 (@block_merge g63 7 1435 96 96 g63P7_1435 g63P7_1531) (@block_merge g63 7 1627 96 96 g63P7_1627 g63P7_1723))) (@block_merge g63 7 1819 288 335 (@block_merge g63 7 1819 96 192 g63P7_1819 (@block_merge g63 7 1915 96 96 g63P7_1915 g63P7_2011)) (@block_merge g63 7 2107 192 143 (@block_merge g63 7 2107 96 96 g63P7_2107 g63P7_2203) (@block_merge g63 7 2299 96 47 g63P7_2299 g63P7_2395)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_7 : block g63 8 7 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_103 : block g63 8 103 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_199 : block g63 8 199 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_295 : block g63 8 295 61=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_356 : block g63 8 356 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_452 : block g63 8 452 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_548 : block g63 8 548 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_644 : block g63 8 644 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_740 : block g63 8 740 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_836 : block g63 8 836 64=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_900 : block g63 8 900 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_996 : block g63 8 996 81=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 1077=true := (@block_merge g63 8 0 452 625 (@block_merge g63 8 0 199 253 (@block_merge g63 8 0 7 192 g63P8_0 (@block_merge g63 8 7 96 96 g63P8_7 g63P8_103)) (@block_merge g63 8 199 96 157 g63P8_199 (@block_merge g63 8 295 61 96 g63P8_295 g63P8_356))) (@block_merge g63 8 452 288 337 (@block_merge g63 8 452 96 192 g63P8_452 (@block_merge g63 8 548 96 96 g63P8_548 g63P8_644)) (@block_merge g63 8 740 160 177 (@block_merge g63 8 740 96 64 g63P8_740 g63P8_836) (@block_merge g63 8 900 96 81 g63P8_900 g63P8_996))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_3 : block g63 9 3 81=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_84 : block g63 9 84 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_180 : block g63 9 180 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_276 : block g63 9 276 53=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_329 : block g63 9 329 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_425 : block g63 9 425 7=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 432=true := (@block_merge g63 9 0 180 252 (@block_merge g63 9 0 3 177 g63P9_0 (@block_merge g63 9 3 81 96 g63P9_3 g63P9_84)) (@block_merge g63 9 180 149 103 (@block_merge g63 9 180 96 53 g63P9_180 g63P9_276) (@block_merge g63 9 329 96 7 g63P9_329 g63P9_425)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_2 : block g63 10 2 31=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_33 : block g63 10 33 66=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 99=true := (@block_merge g63 10 0 2 97 g63P10_0 (@block_merge g63 10 2 31 66 g63P10_2 g63P10_33))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P11_0 : block g63 11 0 8=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B11 : block g63 11 0 8=true := g63P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P12_0 : block g63 12 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B12 : block g63 12 0 1=true := g63P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact g63B4
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
  · exact g63B10
  · exact g63B11
  · exact g63B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K2095) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fullLower : Impossible true graph 12 instanceInputs.toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=12) (i:=0) (before_sound K2095 V2095) g63G g63T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_49179

open PEqualNP.Outside.L_meta_49179 in
theorem PEqualNP.Outside.L_meta_49179.budgetWindow : ∀ s : ℕ, s ≤ 13 ∨ 15 ≤ s → PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676736 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676736 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro s hs ⟨⟨gates,o⟩,fit,sz,correct⟩
  by_cases big : 15 ≤ s
  · exact ⟨smallCircuit, fun q hq => by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using witnessMonotone q hq, (by change 15 ≤ s; exact big), witnessCorrect⟩
  have ns : s ≤ 13 := hs.resolve_right big
  have bound : gates.length ≤ s := sz
  have legal : ∀ g ∈ gates, (g.op=PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op=PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op=PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g.inputs.length≤2 := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  obtain ⟨gs,out,mono,small,ok⟩ := replaceShort fullLower gates o (fun _ => bound.trans ns) legal correct
  refine ⟨⟨gs,out⟩,?_,small.trans sz,ok⟩
  intro g hg
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using mono g hg
