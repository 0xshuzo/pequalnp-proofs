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
def K7 := extendKnown [] 4 [(7,[]),(11,[50]),(13,[33,49]),(14,[16,32,48]),(38,[16,32,80,48,67]),(41,[49,82,66])]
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
def K15 := extendKnown K7 7 [(15,[]),(23,[67]),(27,[50,66]),(29,[33,49,65]),(30,[16,32,48,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V15 : Known true K15 := extend_ok (m:=15) V7 low15 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((bitLimbs [0xae1f3f374ff9bfbf5c,0x3e7e6e9ff37f7eb87cfc]),(bitLimbs [0x282b1c08d042632850,0x563811a084c650a0ac70])),((bitLimbs [0xf7fbc7fdffff6bffef,0xf78ffbfffed7ffdfef1f]),(bitLimbs [0x8110c302090010d102,0x218604120021a204430c])),((bitLimbs [0x5bf5f8dbbbcff7ccb7,0xebf1b7779fef996fd7e3]),(bitLimbs [0x12a928e442a20e0425,0x5251c885441c084aa4a3])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xaad4bd9e4a3ef74355,0xa97b3c947dee86ab52f6]),(bitLimbs [0x1354b5a1a5e8513226,0xa96b434bd0a2644d52d6])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g39C : List ColumnInfo := [(0,32,7,0,4)]
def g39A : List (List Nat) := [[],[32]]
def g39D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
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
def g45D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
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
def g4111D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [32808,0x23ea6a1221e12148110])
def g4111D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x609085870,0x2fd0910bd42443e48110])
def g4111H4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x389
def g4111D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd1027d10
def g4111H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x104003700000000000,0x80c1801c00009401e,0x2000000000000000138c])
def g4111D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3904f
def g4111H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xf200000000000001,0xb0940024000c15a80000])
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
def g4135D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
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
def g47D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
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
def g2079D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x43b2a190813f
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
def g2095D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x36c2a91e6123060297,0xb92c22a2614b1c961151,0x3087cec2a24298534745,0x89510c29b3a0c4a88610,0xf5d46448430c68c8a8a4,0x21867151d81210c31d2a,0x2c0108619c5456008430])
def g2095D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xa041100,0x80000820460410a0010a,0x4000322601860689808,0x104182000281800c54,0x588044142020c0e15010,0x8228203040400c28406,0x70850a120e010000502,0x20040c1020a00288042,0x96e5593e428ba2888a15,0x83dfb79dda751ce6cd91,0x62d7e5c56b5954a4a114,0x3c8e52d48c1a8641783c,0xa0140027f61540329f5,0x96218c33e6215130cf58,0x8544c33e6115130cf584,0x544c33c54c8530ddd472,0x14c27e6588530cf15221,0x4c27c6548530cf151214,0xc3776254430dd989510c,0x3756254430dd189510c3,0x3e54c8430dd547210c27,0xd6588430cf952210c375,0x51884309fd95210c2bc6,0x448430cf951210c37551,0x48430bed81210c27d650,0x8430cf950210c2f96008,0x4309f59731c827e650c9,0x109f59432442f9600c91,0xbd58720442ac6448720])
def g2095H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x2900283c8000000,28,0x35920cc02640001d586])
def g2095D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [116244,0x32450811020422451028,0x5185081805081810109,0x1440c18061440c180518,0x51030818102061440c20,0x604081c6142045245043,0x24511104518510308118,0x51110441c50c2841c002,0x7185122081c002450c2,0x700061c6143081c0020,0x61438820700082461430,0xa10700091440d2070187,0x1850c2841c002491c614,0x40c20704002c91c20501,0x4a1e68c24062060e2405,0x1850e2c05183881c0518,0x40e2c051838b01081c30,0x501481c40d0145103c04,0x10307012b554ca7545a7,0x94d495521a2841a7ecf7,0x9dd3906e4cf1802d6540,0x9a917204390600ae1322,0x1c3a8630a21081801e01,0xe001ff21cc3fe43187f8,0x8630ff90a61fe214c3fa,0x42987fc8430ff10861fd,0x210c3f842187fcc720ff,0x29221fc52443f864887f,0xc8110bea8c657d500caf,0xaa3185fd4530bea88617,0xd51c83da43905f54420b,0xea8c213c544ca78a8984,0xf95030b7290616d520c2,0xeca2185d544309f2a441,0x3e54042dca4085b54810])
def g2095H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x104132001210000,0x234007200440002488,0xce4282fc400068fd5d8a,0x112a9900400506001275,0xdd9600000189b8351c0,0x5e84b0f0018178e00030,0x62b4d49ea3020a4abc0,0x12200000000e8c000007,0x7421e7c110e05a11000])
def g2095D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xe520c4180,0x849c831060021273148,0x31060028e6290620c004,0x9483106001ce6290620c,0x498a4188300109398a,0x41883001493988310600,0x2527314831060028e629,0x620c004a4e6290620c0,0x524e6290620c0051cc5,0x20c418009a726e8da037,0x69a75e541438d628c6b0,0xcc00fe32fd32fc32ff30,0xfe30fd30fc30ff20fe20,0xfd20fc20fe10fd10fc10])
def g2095H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x3af00000181,0x8003179168040019ceb9,0xf500000000195800000b,0x33a5800000c3e6780a80,0x5b60028271143546c00,0x964405000298aae500,0x707f1dc75a95038240,0x370c0fd43422a6b0de2,0x117cc280a526000002da,0x940220000001062,0x4122910068a2480c1045])
def g2095D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g2095H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x4ac00006,0x6800009500002ac00000,0x60dcd61895a05787,0x3a27648010437a900110,0x2998c4dccfa2943e54])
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
def g63D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0xb14244070c,0x142030404005e5daf2e0,0x79747cb91e5b9f2da38c,0xbbb948e315ee4f9662dc,0x60c8c3034c0b243490b2,0x13884d212c688a265b84,0xdd910041a429196e0b76,0x4401068ca365b82dd910,0x41a2289962137644010,0x690a465882dd910041a3,0x28d9620b7644010acfa8,0x25d8398910040a768f86,0x98d424401029da4e1a64,0x4c910042b3ea09760c42,0x440102c8a7651860c910,0x42b4ea0976103244010])
def g63D5 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [0x7764c810,0x65094a17764c810a5784,0xa13764c81065784a1376,0x4c810e1292a13764c810,0xea584213764c810e5294,0x21e654c8106509421e65,0x4c810a93961d5644c810,0x65094e18754c810a9386,0xe10754c81025794a1c65,0x4c81065094a1c654c810,0x2a295e137644010a8996,0xe13764401028996e1376,0x44010a9784e0b7644010,0xa9196e0b7644010a8d96,0xe0b764401069196e0b76,0x4401029196e0b7644010,0x28d96e0b7644010a8996,0x21376440106899621376,0x44010289962137644010,0xa978420b764401065a83,0x20b7644010a919620b76,0x44010a8d9620b7644010,0x6919620b764401068d96,0x20b76440102919620b76,0x4401028d9620b7644010,0x6588320b7644010e4e93,0x61b424401064c9361b42,0x44010a8a8360a6444010,0x2898360a644401025d83,0x60a6444010ea09760a64,0x44010a5184a0e6244010,0xea0976126244010a8e84,0x60e624401029d8460e62,0x4401028d8460e6244010,0x25d8460e624401025184,0x60e6244010ea09760e62,0x4401069893dda4244010,0xe4e9361a424401064c93,0x61a424401029564a0a32,0x44010e529461a3244010,0x6509461a3244010e4e93,0xe19424401025e93e1942,0x4401025d93e194244010,0x64c93e19424401069b93,0xdd9424401068e98dd942,0x4401028993dd94244010,0xe8c98dd9424401028c98,0xdd94244010a9093dd942,0x44010a8f8698d4244010,0x68f8698d4244010a9293,0x989424401068c8798942,0x4401028c879894244010,0xe999321d424401029593,0x21d424401064c9321d42,0x440106a48714d4244010,0x2a48714d424401028c87,0x14d4244010a9794e1932,0x44010e5294e193244010,0xa9694e19324401025e94,0xe19324401025d94e1932,0x4401065094e193244010,0xa9794dd9324401069b94,0xdd9324401069298dd932,0x44010e9098dd93244010,0x29098dd93244010a9386,0x99132440106938699132,0x440106a4879913244010,0x2a48599132440102a485,0x59132440102959421d32,0x440106509421d3244010,0xe9376215324401029376,0x2153244010ea77621132,0x440102a4871513244010,0x6a69898c424401064c93,0x618424401028d8660c42,0x44010ea09760c4244010,0x68d96214424401028d96,0x214424401026294dd832,0x4401026094dd83244010,0x69198a183244010ea776,0xa1032440106a69899032,0x4401029d989903244010,0x66186990324401061984,0x990324401029d9461832,0x44010a88946183244010,0x68894618324401065094,0x61832440102918661032,0x44010ea0976103244010,0x2568459032440102a095,0x59032440106919621432,0x44010291962143244010,0x2a586150324401064c93,0x61a721501064c9361a74,0x148106509461a7314810,0x24d9361e7610810e4e93,0xe1e651081064c93e1e65,0x1081064c932157610810,0x64c9361c651081025194,0x61e760c810e5294e1e65,0xc81065094e1e650c810,0x65094215760c81061192,0x211760c8106509461875,0xc8106509461c650c810]) else (natLimbs [0xea58320,0xd7690a10a558320d7690,0xa106558320d7690a1066,0x935d85390a102519461,0xa728ca1065094e1e658c,0xa1065094215768ca1065,0x94a17764ca10a928561,0x3764ca106509421e654c,0xa1065094e18754ca1064,0x89261a731521064c9361,0xa72152106489261a7414,0xe106509461a7214e1064,0xc9361a7414a106509461,0xa7314a1065094e1e650c,0xa10a9085e11760ca1065,0x94215760ca106509461,0x8750ca1064491a1a74d4,0x93065094a1a71d493065,0x94a1a72d453065094a1,0x676c8530a928561276c8,0x53065094e1c65c853065,0x94a16768853025194a1,0xa718853065094e1c6588,0x53069295a14764853065,0x94a147648530e1784a1,0x7648530a5784a107648,0x53065784a107648530a9,0x2856107648530e158421,0x7648530215842107648,0x530a889421c6548530a8,0x9421c65485306509421,0xc6548530a4a912106548,0x53064491a1a741493065,0x94a1a711493065094a1,0xa721453064c93a1a72d5,0x11064c93a1a74d491065,0x94a1a73d491064c93a1,0x676d0910a8e8560e76d0,0x910ea58320e76d0910a5,0x18320e76d09106518320,0xe76d091064c93e1c65d0,0x91064c93a16769091024,0xd93a1a729091064c93e1,0xc659091065094a16768c,0x91025194a1a728c91065,0x94e1c658c91064c93a1,0x47650910a8e8560c7650,0x91060e9120c765091064,0xc9321c6550910660931d,0x8535091065094a14764c,0x910a9285610764c91065,0x94218754c9106509421,0xc654c91064c93a1a7215,0x11064c93a1a741491065,0x94a1a731491065094a1,0x6760c910a9285612760c,0x91029584212760c91029,0x5849d2700c91065094a1,0x8750c91065094e1c650c,0x910660949d8540c91064,0x49161a74d48306509461,0xa71d48306509461a72d4,0x43065094e1e65c843065,0x9421576c84306129121,0x176c84306119221176c8,0x4306509461c65c843021,0x4915d171988302558460,0x6629843065094e1e6588,0x43065094215768843061,0x29221176884306119121,0x176884306509461c6588,0x43065094a177648430a5,0x784a13764843065784a1,0x37648430e1292a137648,0x430e1291a13764843065,0x9421e654843065094e1,0x87548430a9386e107548,0x43065094a1c654843064,0x49161a74148306509461,0xa71148306509461a7214,0x4302519461e7608430e5,0x294e1e650843065094e1,0xe6508430a55942157608,0x43065094215760843064,0xd9221176084306119221,0x17608430611902117608,0x430ea5842117608430a5,0x58421176084306558421,0x176084306509461c6508,0x43064c9361a72d501064,0xc9361a74d48106509461,0xa73d481064c93e1e65d0,0x81064c9321576d081064,0xc9361c65d081064c93e1,0xe659081064c932157690,0x81064c9361c6590810e5,0x294e1e658c81065094e1,0xe658c81065094215768c,0x81061293211768c81061,0x192211768c8106509461,0xc658c81064c93a177650,0x81064c9321e655081064,0xc93a1c6550810a5594a1])) else (if j<3 then (natLimbs [0x4fb9468e,0xad52203ba4800ee9183a,0xb44400ee90eaaa543aa6,0xa50ca9a942936e508aab,0x541aa6d5061fba3f8e6e,0x4fc3ab54100ee9023ab4,0x3e80ee8f8a8984000ae8,0xc03ba0193ee40403ba0,0x8ead40a03ba0200ee80,0xe7a23d39688f286b43d,0xb9e88e478b538a0ecce2,0x80b338b9688e0dfa43b9,0xe2d4eadda43a38e8cece,0x1a339b6658f0dfa4369e,0x2d4d683b335a02ccd6dd,0xa434b8e8cd878b5351fe,0xd0d47cb4353868cd0d99,0x637af6a4dd1d9333c760,0xcce6ab230b325cc812ba,0x313325cc662b42fb129c,0xc066b32cb225cbc12b92,0xe84ae8b6c4a72d3225cb,0x866b73306ee8ca66b72b,0x86ee8acbf982c2f660b0,0xfcb221b0e588433ba20a,0x72d48211ba28b2a9ca41,0x2ba2806ee89e64b72796,0xed89a59b625966d894be,0x98272f2609cce9826312,0x609296b7241dee48e94b,0x723be29c8e5bb620166d,0x87ec9a91f26ed88aa0b5,0x22a9ad08900872306ee8,0x4c64b7131b2d4465ab71,0x119acc48c89712842dc4,0xe62b72a05ee8a6d1962a,0xb0e585a2fba163025c7a,0x11ba1d3025c76c6a71e0,0x4ae87217ba1c182dc705,0xbb61a972d46a59b61a17,0xad46859b619afa606cbc,0x981b30a606ec0981b97a,0xe4568db615a36d8545eb,0x514972d46092b7191cee,0x46290b718bd29c626db6,0x17b46d85c59b614162dc,0x3e6cb50fafee432ffb20,0xcbf2c83237ba0b242dc2,0xd06a30c41a8c2e17ba0b,0x182dc2c59b610966d840,0x6cb50896adc206eb5081,0x7ad43c62b40a4625c2ac,0x4970a842dc3abdb60e31,0xad038c5b40e162dc36f4,0xa70d17adc2521860996a,0xdc1fc8ce1a70b3847c19,0xe07702f561a68d1c68d3,0x459a1cd0d684f271934c,0x96647321d89cc3c61d30,0xd985cc1e609f03b81bc0,0xbe03ecd1658b2a58e2c6,0x962cb0e5856a99534a96,0x54729694aca4e51e28e9,0x46ca2e50f285d42da15d,0x9e83b41ba0bd03e5592,0x74936486e42f20f887c3,0xd21d907c81ec0ee06f02,0xf6449161a72d52306489,0x261a71d52306449161a7,0x4d4a306509461a71d4a3,0x6489261a74d46306509,0x461a72d4630a5592e1e6,0x5d063064892e1e65d063,0xa8885e0976d0630a578,0x2a0976d063065782a097,0x6d06306489221576d063,0xea58220976d06302619,0x25d852d063065094e1e6,0x5c86306509421576c863,0x2519461f21982302519,0x461e2198230e5294e1e6,0x58863065094e1e658863,0x6509421576886306449,0x161a72152306489261a7,0x1152306449161a7414a3,0x6509461a7114a306489,0x261a74146306509461a7,0x2146306489261a73d521,0x64c9361a72d52106489,0x261a74d4e106509461a7,0x2d4e1064c9361a74d4a1,0x6509461a73d4a106489,0x2e1e65d0e10a8885e097,0x6d0e106489221576d0e1,0x64c93e1e65d0a1064c9,0x321576d0a1065094e1e6,0x5cca106509421576cca1,0x24d9361f429821024d9,0x361e42982102519461e3,0x29821025194e1d329821,0xe4e93e1e6590a1064c9,0x3e1e6590a10a55932157,0x690a1064c932157690a1]) else (if j<4 then (natLimbs [0x67b63b5f,0xb5bb57b53b4fb4bb47b4,0x3b3fb3bb37b33b2fb2bb,0x27b23b1fb1bb17b13b0f,0xb0bb07b03affafbaf7af,0x3aefaebae7ae3adfadba,0xd7ad3acfacbac7ac3abf,0xabbab7ab3aafaabaa7aa,0x3a9fa9ba97a93a8fa8ba,0x87a83a7fa7ba77a73a6f,0xa6ba67a63a5fa5ba57a5,0x3a4fa4ba47a43a3fa3ba,0x37a33a2fa2ba27a23a1f,0xa1ba17a13a0fa0ba07a0,0x39ff9fb9f79f39ef9eb9,0xe79e39df9db9d79d39cf,0x9cb9c79c39bf9bb9b79b,0x39af9ab9a79a399f99b9,0x9799398f98b98798397f,0x97b97797396f96b96796,0x395f95b95795394f94b9,0x4794393f93b93793392f,0x92b92792391f91b91791,0x390f90b9079018fd8f98,0xf58f18ed8e98e58e18dd,0x8d98d58d18cd8c98c58c,0x18bd8b98b58b18ad8a98,0xa58a189d89989589188d,0x88988588187b87787386,0xf86b86786385f85b8578,0x5384f84b84784383f83b,0x83783382f82982482081,0xc81881481080c0080040,0x3eea8044b5a002eea,0x7e0fba9582eea540fba9,0xf00eea7a0fba9480eea5,0xbba9e00eea760bba93,0x80eea4c0bba9aaca5670,0x2bba9bac6a66e2bba9b2,0xc6a66cb2b59a2c6d6684,0x2b29d02eea72b2a59c82,0xaea6603ba9880eea6403,0xba960ead65c03ba9680a,0xea6002ba9783ee9f603b,0xa7d03ee9cc03ba7280ee,0x9f203ba7200ee9f0a895,0x7b87ee9ec03ba7b00ee9,0xea1fba7980ee9e602ba7,0xa2a291e403ba78aaa95e,0x2a9a977aa6a5dc39b978,0x2a255da22ba762aea5d8,0xaba9758eee9d023ba744,0x2651d4eaa37543651d2e,0xea274bca85d21fba7444,0x21dce03ba742d699720f,0xba6080ee98038b56003e,0xe95203ba542de9d7003b,0xa5f80ee94e03ba5e93ee,0x57653b95e00ee97c03ba,0x5d00ee96c4fb95a94ee5,0x6803ba5b80ee96603ba5,0x92aa9564a9a958aa6a56,0x4db957946e55c1fba56,0xe6e55603ba5680ee954,0x2ba530ead14603ba512,0xaa9544abb54f2a2d53ca,0xba94eaaea5384fb95045,0x6114257b94f8ead54a03,0xba5200ee9360bba9281e,0xea480bba8281eea083cb,0x58202eea4603ba9102ee,0xa0603ba8102eea3ab295,0x8f02eea3e07ba9080eea,0x4007ba8080eea0007ba8,0xd81eea383eb38901eea2,0x2aea588abed620acb588,0x92ea1eafa987892ea1c,0xafa9870fad62807ba898,0x1eea1a03ba8c80eea340,0x3ba8500eea1602ba8600,0xeea12a8958407eea0c03,0xba8380ee9faaa957f00e,0xe9f803ba7f81aea3006b,0xa8b80aea2c02ba8a81ee,0x9c607ba6581ee9c403ba,0x7081ee99403ba6481ee9,0xc0ac956faeed1bcb8b46,0xf2eea5babba96e01ee9b,0x607ba6d01ee9b006ba6c,0x81ee9a8ac9569a22d5a4,0x7ba6881ee9a003ba6b8,0xee9aa02ba6b2a295ac0,0x3ba67aa2559c1fba6680,0xee99803ba642a2558ea9,0x976300ee98838b56200e,0xe98603ba6135a598a07b,0xa4d01ee81c07ba4c80ee,0x93007ba0680ee81807ba,0x4b01ee92e07ba4a81ee9,0x2607ba4a01ee92407ba4,0x581ee91407ba4481ae81,0x607ba040fad41407ba04,0x81ee80e03ba4792ee51c]) else (natLimbs [0x2c8400000,0,0,12,0x84000000000000000000,0,0xc0901000000000000800,0x172572c34c3417283,0x2dffdfbdf7df3defdebd,0xe7de3ddfddbdd7dd3dcf,0xdcbdc7dc3dbfdbbdb7db,0x3dafdabda7da3d9fd9bd,0x97d93d8fd8bd87d83d7f,0xd7bd77d73d6fd6bd67d6,0x3d5fd5bd57d53d4fd4bd,0x47d43d3fd3bd37d33d2f,0xd2bd27d23d1fd1bd17d1,0x3d0fd0bd07d03cffcfbc,0xf7cf3cefcebce7ce3cdf,0xcdbcd7cd3ccfccbcc7cc,0x3cbfcbbcb7cb3cafcabc,0xa7ca3c9fc9bc97c93c8f,0xc8bc87c83c7fc7bc77c7,0x3c6fc6bc67c63c5fc5bc,0x57c53c4fc4bc47c43c3f,0xc3bc37c33c2fc2bc27c2,0x3c1fc1bc17c13c0fc0bc,0x7c03bffbfbbf7bf3bef,0xbebbe7be3bdfbdbbd7bd,0x3bcfbcbbc7bc3bbfbbbb,0xb7bb3bafbabba7ba3b9f,0xb9bb97b93b8fb8bb87b8,0x3b7fb7bb77b73b6fb6bb]))))
def g63H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x20aa006ba1cb1,0xc7af100003515b07c802])
def g63D6 (j : Nat) : Nat := if 18 ≤ j then 0 else (if j<9 then (if j<4 then (if j<2 then (if j<1 then (natLimbs [929368336,0x4293dd9424401064f76,0x5091004098dd94244010,0x24f765091004087d4d42,0x44010e1a635091004087,0x98d4244010a4e6250910,0x4193989424401021e62,0x509100408758d4244010,0xe5887509100439321d42,0x44010a54875091004293,0x21d424401064c8750910,0x409521d424401024c87,0x509100437620d4244010,0x21c535091004394e1932,0x44010a53864c91004194,0xe193244010253864c910,0x4394dd93244010a6376,0x4c91004294dd93244010,0x653764c91004098dd932,0x44010253764c91004087,0xd513244010e1a644c910,0x4087991324401021664,0x4c910040985913244010,0x255644c9100408759132,0x44010215644c91004396,0x21d3244010e50874c910,0x429521d3244010a5087,0x4c9100419421d3244010,0x254874c9100409421d32,0x44010e58854c91004394,0x2153244010dd8854c910,0x40942153244010dd884,0x4c910041962113244010,0x21c544c91004398dd842,0x44010e4f761091004298,0xdd84244010a4f7610910,0x4193dd8424401026376,0x1091004093dd84244010,0xdda831091004186a0c42,0x44010a62631091004198,0x98c424401060e6310910,0x4293618424401064d86,0x10910040936184244010,0xdd983109100418660c42,0x4401025d831091004283,0x58c42440106196310910,0x41962144244010e6376,0xc91004394dd83244010,0xa63760c91004294dd832,0x44010653760c91004098,0xdd83244010253760c910,0x4186d50324401066286,0xc91004376a103244010,0x61a840c9100429899032,0x44010a12640c91004198,0x990324401061a640c910,0x41849903244010e5186,0xc910042956183244010,0xa51860c9100419461832,0x44010255860c91004094,0x6183244010dd9840c910,0x4286610324401061984,0xc910040976103244010,0xe61640c9100428459032,0x44010619640c91004095,0x5903244010658850c910,0x4376210324401061854,0xc9100429361a7215010,0x64d869c8540409361a72,0x15010a4d869d05204193,0x61a741481024d869d052,0x429461a731481065186,0x9cc520409461a7314810,0xe4d879d8420419361e76,0x10810e4f879944204293,0xe1e651081024f8799442,0x439061e631081021783,0x5d84204383a0d7610810,0xa15835d8420409560d76,0x10810a4c855d84204093,0x215761081060c835d842,0x408520d761081024d76,0x58c420429361c6510810,0x64d87194420409361c65,0x108102557614c4204394,0x61e760c810651879d832,0x4394e1e650c810a5387,0x9943204094e1e650c810,0xe41879903204085e1176,0xc810e12845d83204285,0x611760c810255845d832,0x4294215760c81025085,0x5d83204292211760c810,0x648845d8320418421176,0xc810214845d83204094,0x5d9740c8102167459032,0x40945d9640c810e5885,0x5903204294618750c810,0x651861d4320409461875,0xc810e51871943204294,0x61c650c8106518719432,0x409461c650c81025576,0x1503204197194540c810]) else (natLimbs [0x71963204,0x19461c658c8102518719,0x632040955d8548c810a4,0xf821d564042932087559,0x10a0e829916204183a0,0xa6458810a128298d6204,0x184a0a6358810e4c8559,0x16204093215645881025,0x5641cd6204085e0f7650,0x810a4e85dd94204093a1,0x77650810e0e83dd94204,0x285a0f7650810a1583dd,0x9420418320f7650810e4,0xc87995420429321e6550,0x81024c879954204193dd,0xa6350810a1e639894204,0x28398e625081060e6398,0x9420428758e6250810a0,0xd639894204293dd96350,0x810e588758d4204293a1,0xc655081064e871954204,0x93a1c6550810a5784dd,0x93204085e13764c810e5,0x285dd93204294a17764c,0x81065285dd93204094a1,0x7764c810e1284dd93204,0x292a13764c810a1684dd,0x93204285613764c81065,0x884dd93204184213764c,0x81025776d51320409799,0x7544c810e50879953204,0x29421e654c8102508799,0x53204194dda644c810e5,0x87599132040981d6644c,0x810a5376591320439621,0xd644c810254875913204,0x396215644c810e587559,0x132040981d5644c810a5,0x3861d53204094e18754c,0x810e1b841d53204394a1,0xc654c810a52871953204,0x194a1c654c8102568719,0x53204094a1c654c810a6,0x3761513204295dd8544c,0x810a5c651513204295e1,0x3764401065b84dd91004,0x384e0b7644010e0f82dd,0x91004284e0b764401065,0xb82dd91004184e0b7644,0x1021382dd91004384a1,0x37644010e1282dd91004,0x383a0b7644010e0a82dd,0x91004293a0b7644010a1,0x282dd91004283a0b7644,0x1061282dd91004084a0,0xb7644010e1182dd91004,0x38360b7644010a1182dd,0x9100428360b764401061,0x182dd9100418360b7644,0x1021182dd9100429221,0x37644010a1084dd91004,0x196213764401064884dd,0x910041842137644010e1,0x82dd9100438320b7644,0x10a5082dd9100429320,0xb7644010a4882dd91004,0x28420b7644010a0c82dd,0x9100428220b764401065,0x882dd9100419420b7644,0x1064c82dd9100418420,0xb764401060c82dd91004,0x18220b764401021082dd,0x9100408320b7644010e4,0xf76d091004293ddb4244,0x1064f76d091004093dd,0xb4244010dda83d091004,0x39361b4244010a4d86d0,0x9100419361b424401024,0xd86d09100428360a6444,0x1060d82991100409760,0xa644401024d829911004,0x184a0e624401025d8498,0x9100428460e624401061,0x183989100409760e6244,0x10e4f769091004293dd,0xa424401064f769091004,0x93dda4244010dda8390,0x91004163a0a4244010e4,0xd86909100429361a4244,0x1064d86909100409361,0xa4244010619639091004,0x394dda3244010a53768c,0x91004194dda324401025,0x3768c91004376a123244,0x10992828c91004164a0,0xa3244010e51868c91004,0x29461a3244010651868c,0x9100409461a324401025,0x5648c910043922156444,0x10248855911004393e1,0x94244010a4f865091004,0x193e19424401024f8650,0x91004393dd94244010a6])) else (if j<3 then (natLimbs [0x91620c28,0x26066458830662641c56,0x20c284a0662584306128,0x1989610c085e13764843,0xe5285dd9210c294a177,0x64843065285dd9210c09,0x4a177648430e1284dd92,0x10c292a137648430a468,0x4dd9210c285a13764843,0xa1584dd9210c1842137,0x64843025776d51210c09,0x79975448430e50879952,0x10c29421e65484302508,0x7995210c194dda644843,0xe5875991210c0981d66,0x448430a4a84985210c28,0x79926148430a12649852,0x10c18499261484301d66,0x4985210c287592614843,0xa1164985210c0755926,0x148430e5875985210c39,0x41d66148430250759852,0x10c294dd96448430e588,0x7591210c3961d5644843,0xa53861d5210c094e187,0x548430e1b841d5210c39,0x4a1c6548430a52871952,0x10c194a1c65484302528,0x7195210c298dd8544843,0xe45869d0520c29161a7,0x414830645869d0520c09,0x161a7414830a51869c45,0x20c19461a71148302518,0x69c4520c29461a721443,0x651869c8510c09461a7,0x214430e5e65d50210c29,0x55db5408430e51879d82,0x10c19461e7608430e538,0x7994210c294e1e650843,0x25387994210c39061e6,0x408430217845d8210c38,0x4a117608430a15845d82,0x10c0956117608430e508,0x55d8210c294215760843,0x650855d8210c0942157,0x608430a48845d8210c29,0x2117608430648845d82,0x10c19021176084306108,0x45d8210c085211760843,0x25176590210c29461c6,0x50843065187194210c09,0x461c6508430261761502,0x10c0955d85408430a4d8,0x69cb540419361a72d501,0x24d869cb540429361a7,0x4d481064d869d3520409,0x361a74d4810a51869cf5,0x20419461a73d48102518,0x69cf5204393e1e65d081,0xa4f879974204093e1e6,0x5d0810217835db420438,0x3a0d76d0810a15835db4,0x20429321576d081024c8,0x55db420418320d76d081,0x214835db4204396e1d6,0x3d08105d88258f420439,0x361c65d0810a4d871974,0x20409361c65d0810a4a7,0x35ca64040925cd729901,0x9d2649ce62041749927,0x398810a11749ce620427,0x45927398810255649ce6,0x204283a0a649881060e8,0x2992620428360a649881,0x60d829926204284a0a6,0x3988106128298e620428,0x460a63988106118298e6,0x2042939d173988109d26,0x45ce6204174991739881,0x24d745ce62040845d17,0x3988109d1645ce620419,0x62117398810e4c855926,0x2040932156498810e4f8,0x79964204293e1e659081,0x24f879964204085e0d7,0x690810e0e835da420428,0x560d7690810a4c855da4,0x204093215769081060c8,0x35da420408520d769081,0xe5b8758e42041762116,0x390810a4d87196420409,0x361c6590810255649ca3,0x204394e1e658c810a538,0x79963204094e1e658c81,0x217845da3204384a117,0x68c810a15845da320409,0x5611768c810a50855da3,0x204094215768c810a4c8,0x45da3204292211768c81,0x648845da32041842117,0x68c810214845da320439,0x6e1d648c810e58855923,0x20417620d648c810a518]) else (natLimbs [0x4244085e,0xe7690910a4e859da424,0x4093a167690910e0e839,0xda4244285a0e7690910a,0x15839da424418320e769,0x910e4e869ca4244193a,0x1a7290910e4f87196424,0x4293e1c659091024f871,0x964244085e12768c910a,0x52859da3244094a16768,0xc910e12849da3244285a,0x12768c910a15849da324,0x4184212768c910e52869,0xca3244194a1a728c910e,0x53871963244294e1c658,0xc910253871963244085e,0xc7650910a4e851d9424,0x4093a147650910e0e831,0xd94244285a0c7650910a,0x15831d9424409560c765,0x910a44831d942441832,0xc7650910e4c87195424,0x429521c6550910a4c871,0x95424409321c6550910e,0x4c7614d42440951d8535,0x91024c7614d42440971,0x945350910217841d9324,0x4294a14764c910252851,0xd93244384a10764c910a,0x16841d93244285610764,0xc910255841d932441842,0x10764c910e50861d5324,0x4294218754c910250861,0xd53244290210754c9102,0x18841d5324439421c654,0xc910a548719532442942,0x1c654c91025087195324,0x40951d8544c91025c651,0x513244393a1a7215110a,0x4e869c85444093a1a721,0x5110a4e869d05244193a,0x1a741491024e869d0524,0x4294a1a7314910252869,0xcc5244085e12760c910a,0x52859d83244094a16760,0xc910e12849d83244285a,0x12760c910a15849d8324,0x4095612760c910610849,0xd832441949da740c910a,0x46849c032442869d2700,0xc910a12749c032441849,0xd2700c910a12719c0324,0x41849c6700c910245849,0xc032442865d2700c910a,0x11749c032442949d9740,0xc910e5c865d03244294a,0x18750c910652861d4324,0x4094a18750c910e53871,0x943244295e1c650c910a,0x53871943244094e1c650,0xc910e527615032440959,0xd8540c91025276150324,0x4397194540c910a45869,0xd3520c19161a74d48302,0x45869d3520c29461a71d,0x4830651869c7520c0946,0x1a71d4830a51869cb510,0xc19461a72d4430251869,0xcb510c394e1e65c8430a,0x5387997210c094e1e65c,0x8430217845db210c384a,0x1176c8430a15845db210,0xc29421576c8430250855,0xdb210c29221176c8430a,0x44845db210c19221176c,0x8430610845db210c0852,0x1176c8430e5b87593210,0xc17620564c8430e51871,0x97210c29461c65c84302,0x5187197210c274992719,0x88305d2649c6620c2845,0xd27198830a46745c6620,0xc27499171988305d2645,0xc6620c0915d171988302,0x11745c6620c284a06629,0x84306128198a610c2749,0xca62984305d27298a610,0xc2846066298430611819,0x8a610c2745ca62984305,0xd17298a610c2929d1729,0x8430249745ca610c2749,0xc962984305d27258a610,0xc394e1e6588430a53879,0x96210c094e1e65884302,0x17845da210c384a11768,0x8430a15845da210c2942,0x157688430250855da210,0xc2922117688430a44845,0xda210c19121176884306,0x10845da210c085211768,0x8430e5b87592210c1762,0x96488430a5187196210,0xc09461c6588430a0a819]))) else (if j<6 then (if j<5 then (natLimbs [0x8429521e,0x654ca10a508799532840,0x9421e654ca10e53861d5,0x3284294e18754ca10253,0x861d53284386210754ca,0x10a40841d53284190210,0x754ca102577615132840,0x97994544ca10a49869cc,0x548419261a7315210249,0x869cc548429361a72152,0x1064d869c8548409361a,0x7215210e49869d053842,0x9261a7414e10249869d0,0x538429461a7214e10251,0x869c853843989974314a,0x10a5586d0c528429361a,0x7414a1024d869d052842,0x9461a7314a10251869cc,0x52843945da740ca10e53,0x879943284295e1e650ca,0x10a53879943284094e1e,0x650ca10a57845d832840,0x85e11760ca10e12845d8,0x3284285611760ca10a50,0x855d83284094215760ca,0x10610845d83284085211,0x760ca10e5f865d032841,0x76205740ca10e51861d4,0x3284294618750ca10251,0x861d43284397994540ca,0x10a55761503284391a1a,0x74d4930a46869d3524c0,0x91a1a74d4930e52869c7,0x524c294a1a71d4930252,0x869c7524c294a1a72d45,0x30252869cb514c085e12,0x76c8530a52859db214c0,0x94a1676c8530e12849db,0x214c285a1276c8530a15,0x849db214c09561276c85,0x30610849db214c394e1c,0x65c8530a5787197214c2,0x94e1c65c853025387197,0x214c38721065c8530a48,0x84197214c19221065c85,0x3025676153214c397194,0x54c8530217849da214c2,0x94a167688530252859da,0x214c384a127688530a16,0x849da214c28561276885,0x30610849da214c394a1a,0x7188530652869c6214c3,0x941967188530e5387196,0x214c294e1c6588530253,0x87196214c0951db54485,0x3025c65d51214c285e10,0x7648530217841d9214c3,0x94a147648530a56851d9,0x214c294a147648530652,0x851d9214c094a1476485,0x30e12841d9214c285a10,0x7648530216841d9214c3,0x856107648530a15841d9,0x214c0956107648530215,0x841d9214c09421476485,0x30a50841d9214c285210,0x7648530a10841d9214c1,0x842107648530214841d9,0x214c297e10654853021f,0x84195214c39421c65485,0x30a5487195214c29421c,0x654853025087195214c2,0x922106548530a4484195,0x214c0872106548530a60,0x76151214c0951d854485,0x3025c65151214c294a04,0x7219530612811c8654c2,0x846047219530611811c8,0x654c294a087119530a11,0x821c4654c18460871195,0x30a50721c4654c2911c8,0x7119530644721c4654c1,0x841c87119530608721c4,0x654c391a1a7414930a46,0x869d0524c191a1a74149,0x30246869d0524c394a1a,0x7114930a52869c4524c0,0x94a1a7114930a52869c8,0x514c194a1a7214530252,0x869c8514c393a1a72d51,0x10a4e869cb5444093a1a,0x72d5110a4e869d352440,0x93a1a74d4910a52869cf,0x5244194a1a73d4910252,0x869cf5244085e0e76d09,0x10a4e859db4244093a16,0x76d0910e0e839db42442,0x85a0e76d0910a15839db,0x424409560e76d091060c,0x839db4244393e1c65d09,0x10a57871974244293e1c,0x65d091024f8719742440,0x959d853d0910e5c6514f]) else (natLimbs [692460146,0xd4630251869cb518c292,0x5db52d063025576d4b41,0x8c392e1e65d0630a5787,0x997418c292e1e65d0630,0x64b87997418c092e1e65,0xd0630a57825db418c085,0xe0976d0630e0a825db41,0x8c28560976d0630a4885,0x5db418c09221576d0630,0x608825db418c08520976,0xd0630e5e6514b418c298,0x5d852d0630a557614b41,0x8c2925d852d063064976,0x14b418c394e1e65c8630,0xa5387997218c094e1e65,0xc8630217845db218c384,0xa1176c8630a15845db21,0x8c29421576c863025085,0x5db218c18421176c8630,0x214845db218c39461f21,0x9823065187c86608c394,0x61e21982306518788660,0x8c394e1e6588630a5387,0x996218c094e1e6588630,0x217845da218c384a1176,0x88630a15845da218c095,0x6117688630a50855da21,0x8c094215768863061084,0x5da218c0852117688630,0x25576152218c29161a72,0x15230645869c8548c091,0x61a7215230a49869c454,0x8c19261a711523024986,0x9c4548c29161a7414a30,0x645869d0528c09161a74,0x14a30a51869c4528c194,0x61a7114a30251869c452,0x8c39261a7414630a4986,0x9d0518c09261a7414630,0xa51869c8518c09461a72,0x14630a49869cf5484192,0x61a73d5210249869cf54,0x8429361a72d521064d86,0x9cb548409361a72d5210,0xa49869d3538409261a74,0xd4e10e51869cb5384294,0x61a72d4e10251869cb53,0x8429361a74d4a1024d86,0x9d3528439461a73d4a10,0xa51869cf528409461a73,0xd4a10e4b879974384295,0xe1e65d0e10a4b8799743,0x84092e1e65d0e10a5782,0x5db4384085e0976d0e10,0xe0a825db438428560976,0xd0e10a48855db4384092,0x21576d0e10608825db43,0x8408520976d0e10e4f87,0x9974284293e1e65d0a10,0x24f879974284085e0d76,0xd0a10e0e835db4284285,0x60d76d0a10a4c855db42,0x8409321576d0a1060c83,0x5db428408520d76d0a10,0xe53879973284294e1e65,0xcca10253879973284085,0xe1176cca10e12845db32,0x8428561176cca10a5085,0x5db328409421576cca10,0x610845db328408521176,0xcca10e4d87d0a6084193,0x61f4298210e4d8790a60,0x8419361e4298210e5187,0x8ca608419461e3298210,0xe53874ca6084194e1d32,0x98210e50854ca6084197,0x2113298210e5e65d4e42,0x842955db5390a1024d76,0xd4e4284393e1e6590a10,0xa4f879964284093e1e65,0x90a10217835da4284383,0xa0d7690a10a15835da42,0x8409560d7690a10e4c85,0x5da42842932157690a10,0x64c855da428409321576,0x90a1060c835da4284085,0x20d7690a10e4d7614e42,0x840985d85390a1025576,0x14e42840935d85390a10,0xe51869ca328419461a72,0x8ca10e53879963284294,0xe1e658ca102538799632,0x84085e11768ca10e1284,0x5da3284285611768ca10,0xa50855da328409421576,0x8ca10610845da3284085,0x211768ca1021784dd932,0x84294a17764ca1025285,0xdd93284384a13764ca10,0xa1684dd9328428561376,0x4ca1025584dd93284184,0x213764ca10e508799532])) else (if j<7 then (natLimbs [0xb9169da6,0x22e7b2845c7e90898f52,0x1131da4226394844c7e9,0x868f5210d1da421a394,0x84322aa08a8f4c1151c9,0x8229a34c4536a948a455,0x41111e98222393044222,0xa0878f4c10f1c9821d15,0x5042c7a60858e4c10ad1,0xa62154d483af4aa473e8,0x548e7d3a41cfa54839f4,0x69073e8520e6a5a61d27,0x72c3a74dd874f1530e4a,0x5a61cbc34c3974dd8729,0xc528e11fa91c63b5238f,0x5690718fd49051ea920a,0x3b5241472a482e7d3105,0xcca720fcd4841f969083,0x9dd490338a9207c74c40,0xce294808f548fd1ca91f,0xa71503fce2a47d8fd490,0x91da92123f5237c7aa46,0xf8ed48df1ca91bfa14a3,0x7cce905198d20a29ea41,0x23c52a22a7a90454f528,0x929ea511e652a23cc254,0x474f5208fe79411d394a,0x2327a9444994a8893095,0x113cd28227965044f751,0x89eda21127f2823a229,0xc46525288d3d94111a14,0xe233a29446e6d30b289a,0x915d15522a226a05868d,0x30b0daa516113502b47a,0x60568e4c0ac8ba815513,0x5029c7a60538e4c0a6d1,0xa614e67481dcca903b98,0xd207730a40ee3f522847,0x6a450ead20a1e7a413fc,0x94827cc6584f8fd4081e,0x4a4106392e20cce58415,0x45208252a910ca15221c,0x7ea43a8ed48742da9139,0x4d4a274729c4c2853898,0x88a7133cf4825f92904b,0x98cc097e586135b94e25,0x796184a99d307f32a90f,0x7c9481ecce603d9dd407,0x938a80f3330c1e796183,0xece4a87d33a914a63522,0x94cea439995487331a90,0xe661521cf8294393152f,0x960fa9f1c0f53dc01ea7,0xa903d4de607a9b8c0f53,0x643c652c17a43d80f887,0xafc014af481ea61703d4,0xbe207a97700f52cf83ea,0x77b05d4ee20ba9d34b94,0xba681ea76703d4e7a07a,0x9cd00f5385802975c05d,0x4d2a0ba9a20175337172,0x966e03d4cf807a99780f,0x5321962964305d4b0c0b,0xa957c17529a02ea42303,0xd4a9807a94680f520732,0x698f8aecb1ce4ba93919,0xb4c7adc658dc27d49ac9,0x5a62a54548549de98934,0x5292686a4244eb4c371,0xd698690c538c877a61e1,0x14a3c256987214528e1,0x14871fc51523e9d29c46,0x4a5288c75a6164eb4c2a,0x20a945443520a90c9710,0xa192e208629c4c94c307,0x934950fbc37b33ae3ad3,0xab3a739e39d39b39738f,0x38d78cf8bb8b78af89f8,0x7b87786f85f83f733673,0x6675e35d35b35735674f,0x34eb4e74e34db4cf4bb4,0xb74b347b47746f45f43f,0x3e33d33b33733332f327,0x727326f23f1f31771730,0xf70f30ef0df0bf07f077,0x6f03efa2e72de2dd2db,0x2d72d3acf2ce2cb2c7ac,0x76c6ec5ec3ebe2bd2bb2,0xb72b32af2a76a72a6ea3,0xe9f29b29728fa8f68f28,0xee8de8be87e86e85e83e,0x6f25f25e25b24fa4f64e,0xe4de4be47e3f23722de2,0xbe27e1f21de1be0ee0de,0xbe07e9161a72d523064,0x5869cb548c09161a72d5,0x230a49869c7548c19261,0xa71d5230249869c7548c,0x29161a74d4a30645869d,0x3528c09161a74d4a30a5,0x1869c7528c19461a71d4,0xa30251869c7528c29261,0xa74d4630249869d3518c]) else (if j<8 then (natLimbs [0x8a9438d1,0x3526f476a4dee6cb1bc8,0xaa437915466f146a4deb,0xecb1bc53a9362fb2c6c7,0x3698d5e6cb1aa8aa4357,0xad286af5650d545519ab,0xdea2357bb446ab4698d5,0xbecb1abd684357ab086a,0xc7a10e08e421c17d9638,0x2fb2c6cb4698e2becb1c,0x58e9338913526ec76a4d,0xde6cb1ba8aa43763d286,0xea2a8cdd28d49bb7d963,0x74a7526bdf658d7e6cb1,0xa91e94353bd446a77688,0xd4becb1a91e8437e3908,0x6fc7a0cdf8e419bfde84,0x373b9086e77a0cdcee41,0x9b8e7a935bbd086b7721,0xd6ef419addc8335a3f5,0x6415698c78e4b994b2a,0x232a392e64ac288c9535,0x1955e1a62a7e54854a9a,0x8ca99c499531fa831723,0x4462a229cc69f4a18d1f,0xa830a392e622ba8cc444,0x539871c9730e792861ab,0x28cc3455399c9da63368,0x72666a7e98cc58511994,0x19332d135069b4698d37,0x3511a689a834a3f30694,0x7660d245d41a289a8342,0x3f306847660d068d31a1,0x1fa933e3b5267f6e8ccf,0x45539769da62ea87265d,0x27e98b9545217341932e,0x1135060b4698c16f5218,0x289a83023f306047660c,0x45d417e89a82fa3f305,0xf47660be68d317d1fa92,0xf63b525efa28cb717d49,0x7931962f115464ba2a8c,0x95e94a9248aa3249134c,0x4b47e5896455292c89a6,0x2523f2c4a22a94944551,0x929db93251174c49c7e5,0x893445292689a62463f2,0xc48a2a9491eb521228aa,0x3247b52648f664c918e4,0xb9509da62a1154e53c72,0x5ca7a1c994e88a729a39,0x2e534725ca54ed314b41,0x932963f4651c7a8ca38e,0xd19471ca328e3f465047,0xa8ca08ed19411ca32811,0x5505247a60a48e4c148d,0x1a629115505147a60a28,0xe4c14488a82863d3050c,0x7260a172511428aa827e,0x3d304fc72609f68d313e,0xdea427e3f5248476a490,0xecd19211fa92723d524e,0x476a49c8e54939cfa627,0x3994e4efaa8c9df4d193,0xb1ea926239524c47ea49,0xe8ed493dd8a327a3f524,0x7c7aa48f8ed491f1ca92,0x3fa14a47f6e8c8fec519,0x1fdfa3267bd464cf768c,0x99ee51933469826fb90e,0x4dbba909b7253935dc87,0x26a8726312229c615252,0x8c341931839b4c37226a,0x46c45548d289a81b5a34,0xc36a26a06b8f4c0d71c9,0x81ad175035226a0688f4,0xc0d11c981a1a34c344ce,0x8c5a99518b531a316a61,0x462d47ea4678ed48cf31,0x9619a3f502ec725c5e99,0xcb0bcaca3178a5522f94,0x2a45f16d48cb1ca7190a,0x14e322229c6470538c7e,0x8a316fd30c2e22a9caf4,0xed315d3f942b93f4c56a,0x9294ad565195b3d942b1,0x13505b34698b66d5296c,0xe2a32d913505ac7e60b5,0x8ecc16ae2a32d517505a,0x226a0b38fcc1671d982c,0xda34c59c7ea4b28ed496,0x53ba82ae632c588bea4b,0x98cb160a4a52c115483,0xe22a907ae94a8ee8aa41,0xdd134c3dc7e587b45528,0xf689a61e63f2c3ca2a94,0x7945520f3d7941e5174c,0x3c47e587844528f089a6,0x1da3f2c3b22a94764552,0xedd6941dbab283b4725,0xc8e4ed311ca6a5239154,0xe46c725c8d535291b3f9,0x4235114e464725c8c8e4]) else (natLimbs [0x600dd46c,0x27128d8383c9ac305935,0x81fd2ab21ba8d6436d4a,0xc66ea3589fd2aaf1bea5,0x5f1dd4abf059658c2f52,0xaf9be995f3352acf0793,0x598cd4ab2c164d6583c9,0xab666a556a0b26ad1ba8,0xd5dda51ab907934e60b2,0x69c1ba8d3a7f4aa6c6da,0x94ddf92a9a9ba8d3537d,0x4a683ba94d0db4c9b85e,0xa53482cb26866a54ce0f,0x269919a953182c9a6307,0x934a0c94a93c164d2637,0xd42606ea34a4dd50950f,0x6a52fb54ba5dc6874bad,0x52e968faa52cb44ba57c,0x6874ae0d2617992942e8,0x24985d07930960b26123,0xfa542937518526da90a1,0xff50131ba8c277f4a844,0x6fa908c775211c165c28,0x13d484666a50b5fd2a16,0x41e4c2c335285705930a,0xe0f2610192941f82c983,0xc7da60aa0f0e10bf6a01,0xda75183b4da3075fd300,0xebf6601d81ca2a301945,0x41fd2aaa9aa915534d4a,0xa8ffa8548d548a9bfa55,0x4b35d4a9837a95336b08,0xa7ee6114eb549a9db984,0x536032caa04ea54c35d3,0x29866a5561fd2aabc0e5,0x1573352aad019455a072,0x8a3992954680ca28a6aa,0x4528cb4ea4ed291487ed,0x42894aa45129348a23fa,0x61447ecc288fd86565fd,0x2a91c0e51227f4aa4301,0x94481f950929aa91247f,0x4aa3a69a947f452a8fe8,0x6551fa94aa3dbb84479f,0x92a8e1aa911c35d4a343,0x7a9468d34c8f8c2951b0,0x9d4a35019646a972885d,0x26510ad15221266a545d,0xfd2a8b40e51163352a2b,0x194454cd488299a9508,0x7e4aa1066a541e072883,0x99295067e4aa0d019441,0xd7508a19699127fcc22,0x66aa4441ff2c879aaa11,0x13353a1cfc97439ff4c8,0x63f6990c7e4c21ab6a44,0x35fb308cbf6a118a5522,0x3066a540dfb508152a91,0x2a4d2204ff98409f930,0x813fea1017e542030294,0x70c94a0dc02501b81ca,0x250194045fd2a0b1aa9,0x1634d482affa804cd54,0x80a3fa540d35d481c37a,0x903b7308085aa4c10dcc,0x201f6a9303e032c0a84e,0xa40e80cb82a23a903a07,0x28041929407335280d01,0x94018cd4a0d3fa541981,0xca03266a506203280c19,0xa940581ca00864a500e0,0x3280140e180c3ed302f0,0x387028cb4e04bfe5c09d,0xbb016fda8006954800d,0x2690017f4c002fd98006,0x9548005269000bfd11ff,0x7ea23fefb447fdf288ff,0xc25420187a2403094480,0x376a4f8bfd11cd7ea239,0xafb44735f288e66fd49c,0x97d963a2fb2c72dfe90f,0xbbf521f77da43eef9487,0xddfe8cfbbf519f77da33,0xeef9467db4698febecb1,0xfcdaa53fb15287f39a88,0xfebecb1f97d963e9a34c,0x7cdf658f973511f37d96,0x3f5cd447eb4698f76d52,0x9efd6943cfab2879a2a8,0xcf3ef511e7dda23cf152,0x878a26a4f08ed49e1cda,0x63c115467834698f0eb4,0x21e1d5843c23d087a472,0x10f468d31ed1e943cbbd,0x447977688f272d49ea52,0xa93bda34c77b6a94ef73,0x511db88943adc9447594,0xaa4e968d31d2d1a63b9c,0xd447639288eabfd21b77,0xea436efb486ddf290dbb,0xfd19b77ea336efb466dd,0xf28cdbbecb1c37d96369,0xa34c71df658e36d529c7]))))) else (if j<13 then (if j<11 then (if j<10 then (natLimbs [882459662,0x530d80ca618fca8c45fd,0x2b881aa931034d4e1e6a,0xa4c39fd2b851aea70b1b,0xd4e170197c3c4753859a,0xe9f0b3352e0f0394c1a0,0x3298299a93143352e2b0,0x394c4ccd4b8940653125,0xb52e2c6aa4c277949843,0xfe63037f54608fda8c12,0x95498252693048349ecb,0x493d90e145b241a4f63,0x34526c50493d8a0529b0,0x9929760804a6c06ca3d8,0xcd4bafc0a535f804a6b,0xc65a7d75ff2faebf2975,0xc3352d490793a8e0b275,0x119a965283c9ca305939,0x420f2750c164ea081ca5,0x3e64a5a7a03294ec1e4e,0x4f3252c9d05939360729,0x26406524b83c9d370593,0xa68dd474e3fa569836d4,0xd32ffa8a59f92b4b9ba8,0xe9737d4d2bb694a576b2,0x94a8eea6953351d2666a,0x5a520f274919a969182c,0x9d22fd98a41fd5147bf6,0xa28fa751d1f4da3a3e0f,0x2746c164e8c3751d1cfe,0x95a28db5345bf2568937,0x51d126fa9a2077534419,0xa968583c9d0866a5a0e0,0xb2741c1a4e878249d0d0,0x7939d60b273a1ba8e767,0xf4ace46da99ce0d2b39b,0xfea2707e4ace26ea39c4,0xdf53371b2966e1dd4cdc,0xb8a59bac52937f260e6f,0x3351cd866a59b60f2735,0x99a966a82c9cd4fd989a,0x20d3134d32566982cc4c,0xf4c9599dfd51333f6a26,0x6a751ccd4da399a07294,0xc0652803552504fe959,0xf8d3533fbf2567d35524,0xfa6ba99f06f533e19a96,0x7981ca4f066a59de0329,0x3bc0a527b3252cf50094,0x9ea07293240652633552,0x4cafe95984d353313fea,0x25f7e4acc06aa4980d75,0x32f0dea65e33544bb4b9,0x4970cd512dd26525b5f5,0x14b6c6a096f45492ce86,0x9259d8434b58691968cd,0x492b99a965881ca4ac66,0xa595603292abf662547f,0x544a6fda894e954929d2,0x6925381ca4930194920d,0x549253fa564634d4c8f0,0x29591dff51223f256453,0x55248a6ba990cd14b218,0xdea6435a52c8669a791c,0x475321c065e434652c87,0x3948d8c94b1ac065234,0x335246466a58ce072918,0x99a963080ca4606ba890,0x9694b211aa9237355447,0xfd988ba053117d22562,0xf80cc45b48958b5fd511,0x63f6a22ca55245949a48,0xb0a34f209469e3b22d4c,0x8166968ff850d1fd9a5a,0x3e6a52c7c46a98eac92d,0x1cf0a1a3928d4c7bce86,0x8f4a7531e362963c1ed3,0x2fe3da65f8634ca18c69,0x94283c9b2e64a565a0b2,0x6cac1e4c38325286f059,0x30d8e34ebc1ce9d7738d,0x3aec73a75d4cb4eb4996,0x9d6847522d0ffa85e4d3,0x4cbdc06617d80cc2f903,0x985e8394ab50e6997034,0xd32d839a65b60530b7c0,0xa616e804c2d671a75d0e,0x74eb99c69d7239d3ae27,0x2a7504e14ea019a9d3d3,0x353a78fc974f11d489e2,0x4a893c7fd427672a74fc,0xe14e9f19a95947e4ab29,0x793650c94ac9bf25592,0x82c9b250394644c94ac8,0x406518f335286b07930d,0x4c94a1a4164c3381ca06,0x464a50c603281841e4d8,0x882c9b0efe9562cdd46c,0x59b6a58a3751b12fe956,0x14df52c30eea58682cb3,0x1417a9618df4cc319a95,0x8e83c9b1a66a56320b26,0xc619a958283c9b030593]) else (natLimbs [0xa40e51f6,0x80ca3eafe957e4d548fc,0x9a6a5f835523eefe957c,0xd752f88dea5f1dcc23e,0x9bd847ceed24f9ef611f,0x280cb3f013a97c4d74cf,0x899a95fc81ca3f666a57,0xea0328fd40e51ed80ca3,0xd86aa47bf7148f73fa55,0xe581ca3c8fe9578e0328,0xf11aa91e67f4abbc69a9,0x787452af0e8655e1a94a,0xbc1bb84782ad2aefefe1,0x1df7e4abba6aa4774d75,0x2ee0dea5dc34d33c213a,0x9772032cee52e51c5a4c,0xa389a2a470ccd4aecc0e,0x51d83352baf019475df9,0x2ae119a95c181ca38264,0xa5701f92ae040651bf35,0xd43ac65a6751ff30ea9a,0xa91c73554390fc987196,0xd48e33f661db7ed43b54,0xaa4768cd4adf55e61cb6,0x152396c1a672aaf2ce53,0x699c9c03aba641a974a,0xaf52e7d52a5cfb14bba3,0xbe87747e8eae8d8a5dd0,0xfa3aba042a973aa952e6,0x5825dcddf43b9bf47573,0x60528d899295b0804a36,0xfe9569e0728d33fa55a,0x580ca348fe956acd548d,0x59a6a5aa7fd43506aa46,0xa5fd2acf1aea59fd14ab,0x3fa19567c6f52cfd4a55,0xa3dcc23476a9368ea52a,0xd0ee611a1b4c9b435a95,0x68b8308d15ba4da2b6c9,0xb457a9268afd22d156a5,0x5a0e0c23416e93682f32,0x4d05f645a080cbb5423a,0x967ccd4ad7bfa55ae81c,0xa35c66a56b60328d6c0e,0x519c3252b3666a566a03,0x28cd1f699ac81c3b3aff,0x986c9fb50d9d2a91b333,0x52b32fda86629548cc52,0x691987f4c330fd986621,0x725ca992979484c97270,0x793e48c94bc8c164f908,0x5c964e64a5c9a132592c,0x1e4f243252e4666a5c8a,0xb279142e4b8f84c971c,0x66a5e360729c6406538b,0x3352e430b92c8213258f,0xc0e531e80ca63b0b92df,0x61325be3f2a3817f4af0,0x72a2e00e353bf9ca8b7,0xe7f4aef473a9dec7f53b,0xd99a8b843352f0b0b92e,0xccd4bc14264b8283c9f,0x150593e24cd4bc419a97,0x8781ca70f0194e1a0f27,0x8d4164f193352e310394,0xc6203298bbfe5f1b7f53,0xe38fda7c724d458e4968,0xb1c83c9ee70593dc9fd2,0xbbb1ba8f7636d4eea6ea,0x3dd1fd2bb81bea7711dd,0x4ee266a5de60f27bc19a,0x977782c9eeefe95d460f,0x27a83fa574f82c9e9cfe,0x95d54dd47aa9b6a75483,0x4aea8ffa8d48dd47a9bf,0xa574c37d4e9a6ca5d374,0xd2ba6e96574d1dd4e9ab,0x8a5d34cd4bac3fa57578,0x3c9eae66a5d5a0b27ab3,0xfe635aa74aeb2fda8d6e,0x9d47ad99a974a7ed4693,0x4ea3d269b47a4bfa6349,0x7ecc6930698d2e992ba5,0xc166348a64ae910394da,0x60329b43fa576c35526d,0x869a9dacd549b53fa576,0x635d4ece37a9d9ccd4bb,0x7c0e536e3352edb0194d,0xb607299fc06533e7f4ae,0x846aa4d08d353a09aa93,0x407f4ae786ba9cf46f53,0x9e99a974581ca68866a5,0xd0e0329a199a9747814a,0x68f0094d18f143a340e5,0x33a80ca6726aa4cedfd2,0xb9b9a6a7387fd466afc9,0x5cd8d5499b1aea7341bd,0x4e6866a8cbe97299719a,0xa32da4ca65ba2a4cb343,0x49966ce1b2bd9c365466,0xa4cc8cd4b99c0e533133,0x52e610194cc1fb3194bf,0xaa3287ed46514aa4ca29])) else (if j<12 then (natLimbs [0x8bca7f4a,0xf8c73a9f1e152be38fea,0x7c733517a266a5f49fd2,0xbe942e4bd07f4af9e66a,0x5f3a1325e73f6a3d3a95,0x17a6fd98f4ea12bea19a,0x97c47fcc7870b98f0aa5,0x2be142263c1a94af82fe,0xa8f15fb51e2d4a8bc5a8,0xd178b0394eea0329dcbf,0xa57bd355277a69a9ef0d,0x549ddbfa57b735d4f703,0x7a9ee0cd4be040e53bf3,0x352f7d0194efa0729d5c,0x653aa7f4af5e6aa4ebc,0xd353d73fea3ac355275a,0xfe95ea0d753d48dea7a9,0x3352f64fe95ec60729d8,0x99a97b080ca760fda8e9,0xe9549d3d2693a77f4c74,0xefd98e9e0529db40253b,0x53c50f6b0294ed20129d,0x99c28bb31953d752294a,0xe535435c48252b74c50d,0x6e32a7ad925455aa428a,0xb418d456633a9ac29529,0x582fea6afd54255fa984,0xabead295930ea2b1aaca,0x56266a5c08cd4b80c4e4,0x70188c8e0066a5bfccd4,0xb7f40e52fe80ca5fa66a,0x5aba27235699296ac88c,0x8d5666a5aaa072954c06,0x52a83352df90394bf203,0x297dc0e52a73252d4d01,0x94a9607297cc0652f835,0x525f4fe95bd8d3537bbf,0xea2f47e4adea6aa4bd4d,0x753798dea6f333545e54,0xb94bc0cd5177d2652efd,0x1525dda1a4bbb570f76e,0xae1eec33525e266a5bca,0x7297819a96ef80ca5de,0xfd98badfd51753f6a2ea,0xa5525d549a4baa072974,0x40652e735525d2fe95b9,0x4d353733f256e435525c,0x86ba9b8c6f537199aa2d,0xfa5ca5bc66a8b7693296,0xe99a96df81ca5bc66a5b,0x7603296ec0a52e2804a5,0xc265a8b81ff31703fe92,0xd77ed25aefe95b620729,0x6b3fa56d580ca5a94994,0xb317d456631a82cc3352,0xdb5a2a4b64d5496cbfa5,0x6d232d4da2fda9b44d35,0x369e8a56d3d0cada7a38,0x5b4f410b69bfea2ce195,0x4da066a5b3df92b679aa,0x92cf7f54d9a32a9b34cd,0x4b6568a92c7d0d258efc,0x85b2f410b649aea6c81b,0xd4d91a385b23410b6468,0xe52c23352583a294b074,0x32960eaa8ac1d9505826,0x6a8b1297296119aa2c1a,0x4ca582baa3b057d4560b,0xa86c16350582fca8b1b,0x454962e8a92bed0d257d,0xa887b03590f5fe5a4abf,0x335258666a5b12072961,0x19a96c180ca582ff98b7,0x1fb316e3f6a2dba5525b,0x666a5af5ff315e3f662b,0xc7f54576fda8aedf9515,0xdd2a92bba4d257669a68,0x3a033108406620f20d34,0x1a69a6824834d0546216,0xa814c419a0858320531,0x5e82160b854bbd70897,0x7aa492af53f295e93252,0xbd313918acc94b154464,0x62981ca45064a589ccd4,0xb1340652263352b7b139,0x16f0c94addc4645ba81c,0xa37264a56e20328db8f6,0x9a001ed33fe71a8818e7,0x51029c6a20239d440279,0xa7820f74f039e69e0496,0x4ac087ba780e592b019c,0xaa1fe38543fa7aa77a0f,0x14ef3c0e52253252c486,0x6a588e032911c0e51b63,0x252b6b01946d207290e4,0x6521b7f4ac3e6aa487c,0xd3530f1aa921d7f4ac2c,0x6ba985c6f530bee6121a,0xdcc2431bd84866ed250c,0xc065a1e09d4c2e6ba685,0xccd4b1140e52213352c4,0x10194880cd4b09c0e521,0x280ca4226aa485779490]) else (natLimbs [481546599,0x22cd45938b1b962f2c30,0x582caff15f22bd45788a,0xe615c42b7056a8ad1159,0xa2b1855f8abb15682ac0,0x5560aa8153a2a6454a8a,0x9115172a1e541ca7e14f,0x429bc533ca6014b12944,0x5250a46147e28ec51b8a,0x33145e28ac5138a23143,0x9286250a4a0e14142818,0x4ff49fa93ed27ca4f5c9,0xe493b5274e4e7c9c9138,0x426f84dac9b1935b268e,0x4cfc991130725fe4bc89,0x6d92d3258e4afc95892a,0x925384a3893b126e24cc,0x4948922123c245e489c9,0xe1214241248048fc91f,0x123d2476c8e811c8237a,0x46d48d5119f232e46308,0xc0917922e245988af115,0x2290450089891292242,0x446488890fb21d243688,0x6610c4217842d0852109,0xc211c421883f107620a4,0x40e48151022202840308,0x20fe81fb43f487e20fb,0xc1f683e947ce8f8f1f0e,0x3dfc7b98f6b1eb63d4c7,0xa58f3e1e623ca47908f1,0x41e183bfc77b8eef1dce,0x3b647650ebb1d663a947,0x4e8e8e1d0039c47348e6,0x11ca4390c71d8e331c48,0x38707070e021be837b06,0xef0dd61b9c37186df0db,0x61b5c36986cf0d961b12,0x36046bc8d711ac835706,0xaa0d461a7c34d86950d1,0xb19f6337c6688cc91976,0x32cc6530c98192031fc6,0x3b8c6f18ce317c6270c3,0x3185630786078c0717fe,0x2fc45f48bd717922eec5,0xcf8b7e16e02da05aa0b4,0x6167c2cc45948b211632,0x2c1c57f8af115d22b845,0x6c8acc157c2ab054e0a8,0xc150229d85370a6314b0,0x29405228a3d146428885,0xa0a0c13f827b04f209d,0xc13a827304df09b6135c,0x26784c1897b12d425584,0xa70946127c24d848f091,0x6121223ec47988eb11b8,0x235046288b7115e229c4,0x49088310f621cc435886,0x3108820a840e88150fee,0x1fbc3f087d90fa21f243,0xdd87b30f341e483c5078,0x20ef41dac3ae87550e94,0x1cd039607200e301c403,0x8186f60dd01b6436506c,0x20d741ac835206960d10,0x1a00339066a0cb819503,0x2606440c6c185430085f,0x90be217a42eb05c10b72,0x16982cc85890af815d02,0xb6055c0a9814e0298052,0xa26141c27f84f109b8,0x131825884a5092c12382,0x43046d08ca114021d842,0xd083a1054206840507fa,0xfd41eb83ca07840ee81,0xd903aa07440e681c9037,0x6d00d801ac03500690,0xd0019c033006500c801,0x8c031006100c0017c02f,0x5d00b8016c02b80560,0xaa0150029805200a201,0x40027804e009a0130025,0x3048c08d811582200420,0x7ec0f001cb036206900,0xcc018c02fe05a40a9813,0x8023803f807000cc0170,0x2b004e808e00fe01680,0x1d002d003200022723f2,0x19297e388c8fc50b92f8,0x4c94bf04264bdf89c8f4,0xc64a5e962323d242e4ba,0x33252f450992e862723e,0xf19297dd88c8fb90394f,0x6cc94bed40653d989c8f,0x4064a5e7e2323cf40e53,0x9d3252f390194e6ccd4b,0xec42e4bd884c97af0394,0xf5a0329ea99a979a3352,0xf330b92e661325cc40e5,0x39780ca72d0b92f26132,0x5e43f2a3cd7f4af9872a,0x2f30e353e59ca97cbd54,0xaf97a995f2d7d4be59ca]))) else (if j<15 then (if j<14 then (natLimbs [0x6e56c2ad,0x495a32b3e566cacb9593,0x2b1e562cac35582aafc5,0x5e8abb15722adb55a6ab,0x295612aba5560aaa1550,0x2a985520aa1d53faa775,0x4daa99552eaa55548ca8,0xf9517aa27543ea85d507,0xaa0753eca7954eea9d45,0x398a70d4dda9a35332a6,0x454c4a98152f2a5c54b4,0xa96052b0a5414a029365,0x25ca49948f29165218a3,0xf547aa8e651bca359466,0x28c45178a2cd455a8a25,0x134a22943a285c50a8a1,0x1541ea8335056a07d403,0xa7ff4fee9fbd3efa7c84,0xf6e9ebd3d3a79f4f049d,0xe93b1a75b4e969d0d399,0xa7244e389c4138427004,0xdf09bc137426e04db09b,0x4136426c04d709ac1354,0x26a04d309a4134426804,0xcf099c133426604ca699,0x1931f26364c5c989930f,0x26164c1498092fd25f24,0xbd4974d2e5a5c34b7696,0xcd2d3a59e4b1c96192be,0xa5754ada95952aea5554,0xa98951129da5334a5694,0x8d28da5134a1693fd27b,0xa4ef49ce937926b24ce4,0x98c92f925b24ad494a92,0x7124a248c490891f123a,0x246c48c89171229a44b4,0x88690ed219242a484490,0x69209240a47fc8fd91f6,0xa3e547ba8f551e6a3c54,0x77a8ed51d6a3a547388e,0x511c4238046f08dc11b1,0xa35b469c8d1519ea3344,0x6588c9118c231046028b,0xc917522d945a28b25160,0xa2b945508a8114c22904,0x5108a0113c226c44c889,0x7112a224c448688ed119,0xa22b44468869109220a4,0x40287e50f8a1e943c287,0x650e8a1c9437a86d50d4,0xa19a432486290c0a1794,0x2e285a50b0a15842a085,0x210a02138426084a1090,0x21184220841d07fa0f74,0x1dc839906f20d6419c83,0x1905f20b6415c829904f,0x209441108201031a05b4,0x9a811501ea035405880,0x55006a0053ffa7fd4ff5,0x9fe33fb67f4cfe31fbe3,0xf6c7ea4fd09f993f227e,0x20fbe1f743ed67d8cfab,0x9f463e747cc4f949f203,0xe087bf0f769edd3d9c7b,0x18f5f1eb63d4e7a5cf43,0x9e773cce797cf289e493,0xc8278e4f189e273c3e78,0x4cf049e013be677acef1,0x9ddb3ba6772cee09db93,0xb6276a4ed09d983b2076,0x20ec01d783ae075a0eb0,0x1d583aa07520ea01d383,0xa6074a0e8f9d173a1e74,0x18e7f1cf439d87390e6e,0x1cd439987310e569c9e3,0x92c7238e421c7c38e471,0x98e2e1c5438987110e18,0x9c2938327044e009bf93,0x7e26fa4de91bca377a6e,0xd4dd41ba037306e04db6,0x1b6436b86d24da09b2e3,0x6326c44d819af635dc6b,0x98d699ac4356e6aa0d4d,0x9a9335166a0cd3d9a733,0x4d6698cd2d9a53349669,0xcd1d9a333456688cd0d,0x9a133416680ccfd99f33,0x3d6678cced99d3339667,0xccdd99b33356668cccd,0x99933316660ccb6195d3,0x2aa6534c9b1922323464,0x3cc7c18e331b66334c62,0x98bd316a62a8c51189a3,0x1246228c41187530d461,0x88c2d185230946108c1d,0x182330286030c0217fc2,0xfe85fb0bf097c52f6c5e,0x98bcf17962f1c5e18bbf,0x17732ed65d8cbad97532,0xe905d00b9c17302e425c,0x58b8717032df65bccb75,0x96e32db65b40b6416c02,0xd705ac0b54169c2d1e5a]) else (natLimbs [0xe79fc83f,0x887f00fde1fb63f647eb,0x8fd41fa43f2a7e16fbb5,0xf72bed67d9cfb19f5f3e,0xb67d5cfa75f4abe817cf,0x2f9a9f2cbe517c92f8fd,0xf1bbe2e7c4cf875f07be,0x77bfef7cdef1bdd77b9,0xaf715ed0bd8c7b08f5f1,0xeba3d6c7ac8f555ea23d,0x337a56f475e8abd0d7a0,0xaf3f5e7abce179b2f345,0xe64bcc17972f2bde53bc,0x9f792ef23de43bc7f78e,0xef1bde33bc5f789ef11d,0xe1fbc377850f081e0c3c,0x107800efd1df23bdc779,0xaef15ddcbbb17752ee85,0xdccbb917712ee05dbcbb,0x7176d0ed81dac3b50768,0xeecfdd9bbb2f764eec7d,0xd8bbb0f760eebfdd7b3a,0xee75caeb75d6abacd758,0xaeaf5d5abaad754aea71,0xd4a3a8c7508e9edd39ba,0x6b74c6e96dd29ba4b748,0x6e8edd19ba2a7444e865,0xd08ba097402e7e5cf539,0xd5739ae715cdeb9b5735,0x8e655cc3397e72ece5b9,0xcb3395e72aae535ca2b9,0x3d725ae495c8ab90d720,0xae3f5c7a38ec71c6e36d,0xc69b8ca7184e2e5c51b8,0x9b7118e211c3ab86670b,0xce139c2338307050e081,0xc0c38076feedfbdbefb7,0xd76f8cded5bd2b79d6f2,0xade35bbf37766edcdd99,0xbacb74a6e84dccdb95b7,0x236e36dc31b8236f66dd,0xcdb95b6eb6d56d9adb15,0xb5e36b46d58da91b4e36,0x946d18da11b3e36746cc,0xad975b2ab64d6c8ad8f5,0xb1ab62d6c4ad875b0ab6,0xd6c0ad7f5af9b5e76bb,0xed759ae735c66b7cd6d9,0xad735a66b3cd641ac435,0x806af0d5c1ab435606aa,0xcd529aa1353a6a64d4a9,0xa8f35166a1cd419a7f34,0xf669d4d389a6d34d2699,0x4d309a5d34b26954d289,0xa4d34926914d209a3d34,0x7268d2d185a2cb451689,0xd101a1c34306846d06d,0xa09340a6804cfe99f933,0xea67c4cf699e933ca678,0x4cee99d933a2672ace35,0x9c0337866e0cda19afb3,0x57669ecd1d99f3336665,0xccc8998d33116612cbe5,0x978b2e365b6cb4996532,0xc26574cac995532a1653,0x2ca45944b28164f2c9b5,0x930b255649ac91191e32,0x2c6438c851906320463f,0x8c7d18f631e06396c70d,0x8dbb1aa6336c64d8c5b1,0x8262f4c5c98b5316162b,0x2c5458a43140626ec4bd,0x893b11f622cc43988330,0xfe61eac3b5872b0db61a,0x6c32986130ba6164c2a9,0x851309a6124c229840b0,0x7960e2c1a1830305860a,0xc10181c30296042c065,0x808b0095ff2bfc57f42f,0xe05faebf3d7e1afb95f6,0x2bea57d0af995f22be05,0x7bc2f705ed0bd817abaf,0x4f5e8ebcfd79baf2f5e4,0xebc7d78baf0f5e0cbbf9,0x77aaeed5dcabb7576aae,0xc95d7ebadd757aea75d3,0xeba5d747ae875cfeb9dd,0x737ae675cbeb95d727ae,0x475c7eb8dd714ae185c2,0xb8217002df85be0b7a1,0x6f02dd85ba0b7216e02d,0xb85b60b6a16d02d985b2,0xb6216c02d775adeb59d,0x6adad535a96b50d69dad,0x335a56b48968d2d115a1,0x2b3e96772ce659bcb359,0x6672cc6597cb2d5656ac,0xa45938b2516462c8058f,0xb1bd633ac5f58aeb13d,0x623ac3f585eb09d60fac,0x175816b00d5f6abe557b,0xaaf455e4abc15772aec1,0x5d42b9f572eae095bd2b])) else (if j<16 then (natLimbs [0x7611b610,0x8fa62a6040268200000,0x13f210066c2000000702,0xed877e42c3a1c1c1a434,0x840290d2100a42014870,0xe8436100bba1bba10000,0xd840002f7041ce0,0xc1804dd0a5c608000000,0x6d4d10022c34c08000,0x5da100f3429b080003bc,0x60bcd08000000063e054,0x84e320e0e2c20009eb9b,0x2006b02000001ac0804f,0x63910000000019c0eb02,0x14840e8a200b210000d,0xa0ed073615702ae04000,0x2b61ad86b6100ad840,0x2b6100000086043be346,0xcb2e30400000098d8a98,0x7040098d8a2c25743161,0x33a1b9c1b4b82001,0xb42da0d90804302afb82,0x77ea085ed05643568400,0x358870600ef18247dc1,0x46c3764400000000014c,0x288c2458400000000000,0x2a00dcf65000000000,0,0x3a3b84000,10,0xb0d5864e8580b0193a1d,0x66c16dea6a317f41020f,0xd07d61321321da08bfd0,0x42ff4102dcd83f70cd83,0xeb7b5913f80d6428f62,0x4db623215702ae055c0e,0x20c2ee216d96ee213683,0x69b050dd683010b8db11,0x27a8948aa0e22c826a0d,0x38a2746d2593b4660d19,0xf912a3644089e15c1482,0x30521308083827041c23,0x4808cd2d47e48d822394,0x58a04a8858ef1c91bc76,0x9e32d11960306a90c5bd,0xc3581e0d61ac847201ab,0x883160b48c04863009d8,0x3119b28e9a0c5a6b1c81,0x8c9d813688110dc97a17,0x1cc979636c690045199,0x40c228203ab2a6850281,0x932744ccad91b196d8d1,0x1a851813a8c419432600,0xda8f517412d47927282,0x14a100d198100298f91,0x9e5d02e04053015c89a4,0x348ea3c09a807c630c8b,0x82f03e02ca1a3c08601c,0x61b318031cab9743063,0x1d05900a0040ca580b18,0xe300a00240a480c90091,0xff23fa47ec8fc91f523e,0x647c48f791ed23d647a4,0x8f391e523c647848ef91,0xdd23b647648eb91d523a,0x647448e791cd23964724,0x8e391c5238647048df91,0xbd237646e48daf1b3e36,0x3c6bf8d6f1abe351469a,0x8d231a26340c6798cdb1,0x992329c64b8c7f18da31,0x746268c3d183a2ff45f6,0x8bc117562e445c08b671,0x69a2cf45968b1d161a2b,0xf45748ad915922ae4553,0x8a97150e29d45328a531,0x48628cc5118a0f13fe27,0xbc4ef89cf137a26b44ce,0x898b12f625ac4ac89491,0x272249448a890111d223,0x6446488b911522264444,0x886910b2212441488090,0xfd21f643d487990f121d,0xe43ac87490e4e1c5c37b,0x86e70dae1b1c35b86a70,0xd2e1a1c33b86670cae19,0x1c31b86270c2e181c2fb,0x85e70bae171c2db85a70,0xb2e161c2bb85670aaa15,0x1429a85230a26140c279,0x84d5098a129c24b84870,0x8ee119c22b8447086a10,0x94209840307d60f5c1e3,0x83b7074e0e5c1c383770,0x6ca0d541a1833306460c,0x4c17a82e5058e0adc152,0x8295050609cc13182530,0x48608841088201037206,0xa40cc818902da05740a6,0x813d025a047407a80d90,0x19202e40548099011201,0xb4028802effe5ff5bfe3,0x7fb6ff29fe13fb47f58f]) else (if j<17 then (natLimbs [545268996,0x6834c8a5040000000000,0x20001000000008000,0x40001010000000000800,0x2020000018e04031c08,0x1ef04e78200,0x100008015e751202000,68719852052,0x400000001019702012e,0x4000101000000800040,0x21707ec2a20b53a20026,0x44008080190a5e151000,0x29d0fd53a225e0800,0xd7968c018f2d100,0x25d08025d0c9a1009410,0,0,0xcb0e5840000000000,0x2c84000000032d6d100,0x5908050e840002,4295000064,0x4a0800000004,8590000128,8388608,0x400000000025040002,1,0x941000000cb0806584,0x20001000094100a343a,0xe04004782000000001bc,0x10000000000009410000,0x80000000004000,0x200000000000001282,0x1283a68400000200000,0x1000000000000000,0x800000400000000,4325642244,0x3a86d18016c200000001,0xcb3b4400000000808000,0x658400032c20000000,0x132100008019080f04c8,0x4020001f30cea300a343,0xf3838e04000002dc0fae,0x9dd09dd0fdd0805b020,0x80806a0a02016,0xc0800000000020200000,0x1000000000000000,524288,0x40101000000000000d3,0x85458684000101004075,0x5010000006cec401db8,0x201d382000000d0d58c0,0x2ac20156100006c4ac6a,0xe482000086504001d589,0x7988601cc0ad0400003a,0xb14c425a0cc425a08000,0,0,0,0x6f7c4398840001,0xbdf10f9ca0801808f9c4,0x35e621807302000000c0,0x40000000002ac2c04000,0x7ce21cc4200,0x603a6d894731,0xbce8400000000018080,0x3010000009884c,0x4018080000000003010,0xb219a0804d0,0x40003e99168e2e551001,0x5c1a2ab0d586c8400006,0xf2a200b2196040002581,0x4d84013610000009b428,0x8000002908000521009b,0x42881c0c381070306853,0x61004d84000000000000,0x682000034100000702,0x11b086c36d505ac,0x804d04361001ba10000,0x5b5410023f07a0fdc8ec,0x18075846e0d100590806,0xb0201b414d8531a58c00,0x1960a981009a080521,0xa42000000015b0d210,0xa42014869080521a420,0x148402b61000007020,0x19c531e74c42e0,0x6981000000dba1008604,0x23f0d6299794e30,0x62e04021810000de2734,0x4ad8402b610000870201,0x2c080001908015d08000,0xd046820000341001a08,0x43028e041c08026,0xc2002e05361170200012,0xe065c0800075a1008d86,0xc86581004d8400000000,0x6820000003,0x410000c6040002c86ad0,0xf39088c259b255186c20,0x1ac0804d04361001ba10,0xdd0bdc8ec180,0x4d059c080006b0201bda,0x126c2db0bbfda41bbce4]) else (natLimbs [0x6ba10000000000,0,0,0xcb08000000,0x65840002000000642,0x195e080190804000002,0x9706970403ec8a2a4270,0x200cb0e5840000000001,0x1000000008000004000,0x20000008080000000004,0x200000100004040,0x101d410000000000009d,0xc10000a1c1a1c19dc100,0xd3d2a200000099c1008d,0xe0804ce0800000000000,0,0,0x4000002000001ce04039,0xc0800000000000004000,0x201a8280800000000000,0x40002000001ce04039,0xc0800040002000000011,0x3c10000000db8da40000,0xb6040000000000b2d8,0x8b610000000000b604b6,0x188b101579d465b08000,0x2f50800b6100b604b610,0xd41000032100ce0,0x4fd932a0dfb200d76b46,0x1ce040000000001a782,0x10d70401b6859782000,0x808000400036c080001,0x909dd0ea0a02000053ed,0xf088e2820000000000bb,0x42abc151e08016c20000,0x19e0c4000000000,0x8080000000000000000,0x35d08000006b81000,0xeba1b21dba100d702,0x1642000000000000000,0x1000000008000000,67109376,65536,0x8000000000000000,0x4000200000001b68,0x5537040000000001ad9d,0x84ee0400000000000200,0xd74200c742000000,0x1000080000040003867,0x51004da100c703b68403,0xee84012f6a200000049e,0xb1d08031d08022f0507,0x832b820000016e040000,0x22c36e0402dc0800000,0x1b81002d840002000000,0x10000000000000000,0x370200000000000000,0x80990800,0x400000000000002d810,0x407504000,0x2504000000000250,0x40000000000000000000,536870912,0x1000000cb08000400000,36,0x7072c201961000000008,0x4000250400020,0x11382005b08000400000,0x20000000001283,0x28264200010043a143a1,0x94157441,0x4a08d0699100000040,0x20000010000800,0x400000002000080,0x80004000000000000000,0x20000010000008dc10,0xc702000000011b82000,0x10000806a0a020000000,0xb7420100000000800,1024,0x200000001a828080000,0,0x6c33842000,0,2048,0x4a08000000000000040,0x201a68650400000000,0x200010000009410,0x80000000000044e08,0x4a0800137440001,0x282000000010000802ba]))))))
def g63H6 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (natLimbs [11,0x1720000213e000000000,0,0xd02c0000000000000,0x10da3160000000000,0,0xf0f0000000000,0xb04d00000000aad00,0xd0fa0000000060490,9,0x1350000e037000000000,0,0,0x705e00000,0,0,0,0x301d413a10190,0,0x1230000000000000,0,0,0xc1560000000000000,0,0,2,0x98304f0000000000000,0,0,0,0,1,0x10f00000000000000000,0x100ff04c00000,0,0,0x60ba913f00000,0x60870000000700005,0x6700000000000000000,0x308a000000000,0,0,15,0xb900000000000000000,10,0x7e20593114a16d00000,0,0,0x7031000000000,0,0x649e0000000000000,0xf0eb000000000,0,8863612928,0,0,725712,0x3104000000000,0,0,0xe035000091580,0x107f0000000000000,3,0x11d00000000000000000,0,0,0,0x411000002,0x51000000000000c0c60,14,0x5a00000000000000000,0,0x80aa000000000,7,0x4e00000000000060ee0,0x1100000000000,8953790464,0x6047000000001,0x840000c05ce0ea00000,0x90780000000000000,0,0,0,266992,0,0,0xd14100000,0,0,0,0,0,656448,0,0,0,0,11,0x9300000000715f00000,406869056,0x42040101800114003041,0x10000020000000810020]) else (if j<2 then (natLimbs [0x60630000000000000,0x6129814a0,0,0,0x505710130,0,14,0x890000f120000000000,0xd1220000000000000,0,984614,0xa400000000000000000,0,0,10,0xc800000000000000000,0,0,0x60c20000000000000,0,0,0xe1180000000000000,0x50ca000000000,6,0xf700000000000000830,0x70520000000000000,12,0xa200000000000000000,0,0,0,0,0,0x50d8000000000,0,0,0,0,7,0x3290610000000000000,0,0,0,0,0x20b40000e03c0,0,131584,0x11060000000000000,0,0,0,590752,0,0,0,4,0x12500000000000000000,853760,0,200411,0x500000000000000000,0,983783,0x10d0000d0ae000000000,0,0,0xe53e000000000,0,593814,0xdd00004130000000000,0xe0e80000000000000,0,0x7132000020f500002,0xfd00000000000000000,0,0,0,0,660672,0,590144,0,0,0,0x60064414000000000,0xa01cb13b306b00000,0x3419000000000,0,0,0,0xa544000000000,0x7068e13900000,0,0xe0d60000000000000,0,0,0,0xf07a00000,0,0,0,0]) else (natLimbs [0x610a0000d05800000,0,0,0xc060000000000,0,0,1,0x1220d30000000000000,0,0,0,0,0,918032,0xe0c770b20,0x10e4a0bd00000000d,0x3900000000000000000,14,0xa900000000000000000,0,0,0,0,0,0,656688,0,0x712b00000,0,0,0,0xe011000000000,0x806a000021500,0,0,0,0x806d00000,0,0,0x1610000000000000,0x617945170,0xa096000000000,1984,0,0xa038000000000,0xd04a000000000,0,0,0,0,0,0,0,0,594656,0,8,0xb1000060a0000000000,12,0xdc00000000000000000,0xf0fb000000000,0xb0cc00000,0,527114,0x17800000000000000000,0,0x205f60d400007,0x15200000000000000000,0,1,0x11c0000b095000000000,856592,0xcf0000000000005,0x4500000000000000000,0,0x90df0000000000000,7,0x128000000000000c0ff2,0xd0000000080d000000,0,0,4565499904,0,0,9,0xe70000f069000000000,197424,0,0,4448,0,0,0x510890b800000,198588,0x26611a0000000000000,0,0,0,655497,0xe00000000000000000,0x60b60000000000000,0x515100000]))) else (if j<5 then (if j<4 then (natLimbs [788757,0x14d00000000b0a300000,0,0x88f024000000000,0,0xc0550000000000000,0,0x3143000000000,0xb0ac0000e1540,0xa43e0000000000000,0,0,6,0x9900000000000000000,0,0x915e000000000,0x50f8000000000,0,0x708fe17400000000b,0xd20000e071500300000,0x21340000000000002,0x410000000000000000f,0xfc00000000000000000,0x3142d00400007,0x4300000000000000000,13,0x15300000000000000000,0x1046000000000,0,0,0,0x1690000000000004,0x170000000000000000c,0x6c0000c048000000000,0,0,0,0xab000000000,0,852832,0x30c00000000000000,0,0x411200000,0x2082000000007163b,0x16f00000000000000000,0,0xa17de17a0000b11b0,1770,0x900000000000000000,0xb0a6000000000,0,4416602112,0,0,0,136592,0x31130000000000000,200432,0x701060e3000000000,0xe0220000000000000,0xb0af4090000000000,0,0,0,0,0,0x517e0000116600000,0x20ad0000000000000,0,0,0,459136,0,9,0xbb9145d167000000000,0x409b0000000000000,0xc148000000000,0,0x30234094301b0,13,0xa100000000000000000,278912,0,0,2,0xe500000000000000000,11,0,0xf30000000000000,6,0xf100000000000000000,0,0,0,0xf0d90000000000000,460364,0x10300000000000000000,0,0x209f0000000000000,0,0x10ec000000000,0,0]) else (natLimbs [0xb08000000,0xf115817300000,0,0,0,0,0,0,0x3025000000000,0x81240000000000000,0xa10c0000000000000,0,0x3117000000000000c,0x14000000000709a20e10,0x214b201a601500003,0xb300000000000000000,0,0,0xb1310000a0c900000,0xf0de00000,726880,12,0x4000000000000000000,0,0xa0b70000000000000,0,0,0,0xe90000306500000,0xd0f40000000000000,0x40160000000000000,0x175413c0000000000000,0,592048,0x9e0000000000000,0xb07d80d5000000000,721912,0x542000000000000a11e0,0,0,0,0,0x4101000000000,0,0,0,0xf11f00429,0x15c00000000000000000,0x80c30000000000000,0,0,0,0x909d0000000000000,0,0x40f20000000000000,0,0xc16b000000000,0xd14f000000bf0,0xe0290000000000000,0,0,0,0xa0e60000000000000,0xe51500000,0xd08d00c400000,0,0,0,0,0,12,0x2800000000000000008,0x8100000000000000000,659632,660704,0,0x5111000000000,0x91470000f,0xfe00000000000000000,0,0x717000000000a,0x13800000000000000000,0,0,0,0,0x403b000020d100000,13,0x3d00000000000000000,0,0xe0e0000000000,0,0x6056000000000,0,983072,0,0,0xcd0000a,0xc500000000000000000])) else (if j<6 then (natLimbs [0xf0be0000000000000,0x71650000000000008,0x9700000000316c00000,0,0xa15a0000000000000,0,0,724144,0,0,5,0x2d00000000609200000,0x417b000000000,0,0,0,0,0x30bc00000,0x515500000,0,0x602b000000000,0,8,0x2f00000000000000000,0,0,0x414900000,0,0,0,0,2,0x16a000000000000213d0,0,0,0,0,0,0,0x715da066000000000,0,0,0,0,0,0,0,0,0xe0a500005,0xc100000000000000000,0,0x30a700000,0xe15700000,0,6,0x16400000000000000000,0,65728,0,0,0,0,0,0x716e00000,0x903e00000,0,0x40ce0000000000000,0,0,0,0x7177000000000,0,0x16200000000d,0xa00000000000000000,0,0,983664,0,0x7146000000000,0xd1090000000000000,0,0xb1370000305000000,266848,1888,0x50e20000000000000,0x505d00000,0,0,0xd0b5000000000,0,0,852736,0xd17120db0,0x808e00000,0,0,0xa0d7000000000,0,0xa085000000000,0,0,0]) else (natLimbs [7,0x1e00000000000000000,0,0,10,0x6f0000f077000000008,0xb00000000e13694920,0x1075b00181440,0xa810730000000000000,0,0,0,0x20f60000000000000,0x512c000000000,263974,0x12a00000000000000000,12,0x4b000000000000d10e0,0,0,0x7119000000000,0,0x217c000000000,0,0x405400000,0,0,0,0,0x409c0000112700000,0x801f000000000,0,0xf1680000000000000,0xf1075079000000000,0xb0340000000000000,0,0,0,0xf05b00000,0,0,0,0xc13300000000e08c0,0x10860000000000004,0x2a00000000000000000]))))
def g63D7 (j : Nat) : Nat := if 24 ≤ j then 0 else (if j<12 then (if j<6 then (if j<3 then (if j<1 then (natLimbs [0xd7690810,0x215769081020d7690810,0xe1d63908105d96390810,0x211639081098d6290810,0x58d629081061c6590810,0x5d853908105db548c810,0x992728c810592728c810,0x192728c810e1e658c810,0x5da648c810e11768c810,0xa15768c810a11768c810,0x611768c810215768c810,0x211768c810e1d648c810,0x5d9648c810215648c810,0x20d648c81061c658c810,0x61c648c8105d8548c810,0xe187559010e087559010,0x2087559010a0e6458810,0xa0a645881060e6458810,0xa126358810a0a6358810,0x61263588101d26358810,0x215645881020d6458810,0x20963588101d16358810,0x99073588105907358810,0xe0f7650810a177650810,0xa0f765081060f7650810,0x217765081020f7650810,0xddb535081021e6550810,0xdda6350810a0e6250810,0x98e625081058e6250810,0xdd9635081021d6350810,0xa1c6550810dd85350810,0xe13764c810a17764c810,0xa13764c810613764c810,0x217764c810213764c810,0xddb544c810997544c810,0x21e654c810dda644c810,0x1d6644c810dd9644c810,0x21d644c810215644c810,0x1d5644c810e18754c810,0xe10754c810218754c810,0x210754c810618744c810,0xa1c654c810a1c644c810,0x1d4644c810dd8544c810,0x194544c810e137644010,0xe0b7644010a137644010,0xa0b76440106137644010,0x60b76440102137644010,0x20b7644010ddb4244010,0xa0f424401098f4244010,0x61b424401058f4244010,0x14f4244010a0a6444010,0x60a6444010a126244010,0xa0e62440106126244010,0x60e6244010dda4244010,0xd4e4244010a0e4244010,0xa0a424401098e4244010,0x61a424401058e4244010,0x58a4244010dda3244010,0xa123244010a0a3244010,0x992324401061a3244010,0x59232440102156444010,0xe194244010dd94244010,0xd4d424401098d4244010,0x989424401058d4244010,0x21d424401020d4244010,0x14d4244010e193244010,0xdd93244010d513244010,0x99132440105913244010,0x21d32440102153244010,0x21132440101513244010,0xdd84244010a0c4244010,0x98c42440106184244010,0x60c424401058c4244010,0x2144244010dd83244010,0xd503244010a183244010,0xa1032440109903244010,0x61832440106103244010,0x59032440102143244010,0x21032440101503244010,0x61a721501061a7414810,0x61a73148105db5310810,0x61e7610810e1e6510810,0xa1e63108109ce6310810,0x61e63108105da6310810,0xe0d7610810a157610810,0xa0d761081060d7610810,0x215761081020d7610810,0xe1d63108109cd6310810,0x5d9631081061c6510810,0x5d853108105db540c810,0x61e760c81061a740c810,0x5da740c810e1e650c810,0xe1e640c810a1e640c810,0x9d2640c81061e640c810,0x5da640c8105d2640c810,0xe11760c810a15760c810,0xa11760c810611760c810,0x215760c810211760c810,0xe19740c8105d9740c810,0xe1d640c8109d1640c810,0x5d9640c810215640c810,0x618750c81061c650c810,0x5d8540c810194540c810]) else (if j<2 then (natLimbs [0x44c9101d,0x8544c910194544c910a1,0xa7215110a1a7414910a1,0xa73149109db540c910e1,0x2760c910a16760c910a1,0x2760c910612760c91021,0x6760c910212760c9109d,0xa740c910a12700c9109d,0x2700c9109c6700c91061,0x2700c9105d2700c9109d,0x9740c910219740c910a1,0x8750c910e1c650c9109d,0x8540c910194540c91061,0xa74d483061a71d483061,0xa72d44305db54c8430e1,0xe65c84305da64c8430e1,0x176c8430a1576c8430a1,0x176c843061176c843021,0x576c843021176c8430e1,0xd64c84305d964c843020,0x564c843061c65c84305d,0x854c8430a067498830a1,0x2719883099271988305d,0x2719883060a649883020,0x574988309d1719883099,0x171988305d1719883021,0x571988302117198830a1,0x27298430a126298430a0,0x662984309d262984309c,0xa6298430612629843060,0x662984305d262984305c,0xa62984309d172984305d,0x1729843021172984309d,0x162984309c962984305d,0x1629843021162984305d,0xb5488430992718843059,0x27188430e1e65884305d,0xa6488430992618843059,0x26188430e117688430a1,0x57688430a11768843061,0x17688430215768843021,0x17688430e1d64884305d,0x96488430209648843099,0x16188430591618843061,0xc65884305d85488430a0,0xa6458830a06645883060,0x66458830990715883059,0x7158830a126258430a0,0x6625843061262584301d,0x26258430211625843020,0x562584301d162584301c,0x96258430e137648430a1,0x77648430a13764843061,0x37648430217764843021,0x37648430ddb544843099,0x7544843021e6548430dd,0xa64484301d66448430a1,0x26148430992614843061,0x2614843059261484301d,0x66148430dd9644843021,0xd64484301d56448430e1,0x87548430e10754843021,0x875484302107548430a1,0xc6548430dd8544843061,0xa741483061a711483061,0xa7214430a10521443099,0x754084305db540843061,0xe7608430e1e6508430a1,0xe64084309d2640843061,0xe64084305da6408430e1,0x17608430a157608430a1,0x17608430611760843021,0x576084302117608430e1,0xd64084309d164084305d,0x9640843061c65084305d,0x8540843061a72d501061,0xa74d481061a73d48105d,0xb53d0810e1e65d08105d,0xa63d0810e0d76d0810a1,0x576d0810a0d76d081060,0xd76d081021576d081020,0xd76d0810e1d63d08105d,0x963d081020963d081061,0xc65d08105d853d0810a0,0xe72990109cd72990105c,0xd729901020d7299010a0,0xe7498810a12739881099,0x273988105d2739881059,0x27398810a0e6498810a0,0xa649881060e649881060,0xa64988105d26498810a0,0xa63988109d2639881060,0xa63988105d2639881020,0xd74988109d1739881099,0x173988105d1739881059,0x1739881021173988109d,0x16498810215649881020,0xd64988105db539081098,0xe729081058e729081018,0xe7290810e1e65908105d,0xa639081098e629081058,0xe6290810e0d7690810a1,0x57690810a0d769081060]) else (natLimbs [0xa10e1e6,0x5d0a10e0d76d0a10a157,0x6d0a10a0d76d0a1060d7,0x6d0a1021576d0a1020d7,0x6d0a105d853d0a105db5,0x4cca10e1e65cca10e117,0x6cca10a1576cca10a117,0x6cca1061176cca102157,0x6cca1021176cca105d85,0x4cca10a0f429821061f4,0x298210a0e4298210a0a4,0x29821061e4298210a123,0x298210a0a329821061e3,0x298210e1d32982102153,0x29821021132982109975,0x390a105db5390a10e1e6,0x590a10e0d7690a10a157,0x690a10a0d7690a1060d7,0x690a102157690a1020d7,0x690a105d85390a105db5,0x48ca10992728ca1061a7,0x28ca10e1e658ca10e117,0x68ca10a15768ca10a117,0x68ca10611768ca102157,0x68ca10211768ca105d85,0x48ca10e13764ca10a177,0x64ca10a13764ca106137,0x64ca10217764ca102137,0x64ca10ddb544ca1021e6,0x54ca101d6644ca10e187,0x54ca10e10754ca102107,0x54ca10dd8544ca109945,0x44ca1061a731521061a7,0x21521061a7414e1061a7,0x214e109974314a1061b4,0x314a1061a7414a1061a7,0x314a105db540ca109827,0x40ca105da740ca109d27,0xca105d2700ca10e1e6,0x50ca10e11760ca10a157,0x60ca10a11760ca106117,0x60ca10215760ca102117,0x60ca10e19740ca109817,0x40ca105d9740ca102057,0x40ca109d1700ca105d17,0xca10618750ca109945,0x40ca105d8540ca10a1a7,0x4d4930a1a71d4930a1a7,0x2d45309db54c8530e127,0x6c8530a1676c8530a127,0x6c853061276c85302167,0x6c853021276c85301967,0x4c8530e1c65c8530e106,0x5c853021065c85309d85,0x4c853019454c85309db5,0x488530e127688530a167,0x688530a1276885306127,0x68853021676885302127,0x6885301967488530a1a7,0x18853019671885301927,0x188530e1c6588530e106,0x58853021065885309d85,0x4885301db54485301975,0x448530e107648530a147,0x648530a1076485306107,0x64853021476485302107,0x648530e10654853021c6,0x54853021065485301d46,0x4485301d854485301945,0x448530a107219530a047,0x21953061072195306047,0x219530a0871195306087,0x1195301c87119530a1a7,0x414930a1a7114930a1a7,0x214530a105214530a1a7,0x2d5110a1a74d4910a1a7,0x3d49109db53d0910e0e7,0x6d0910a1676d0910a0e7,0x6d091060e76d09102167,0x6d091020e76d0910e1c6,0x5d09109d853d09101945,0x3d09109db5390910e0e7,0x690910a167690910a0e7,0x69091060e76909102167,0x69091020e7690910a1a7,0x29091018e7290910e1c6,0x5909109d853909109db5,0x48c910e12768c910a167,0x68c910a12768c9106127,0x68c910216768c9102127,0x68c910a1a728c9101927,0x28c910e1c658c9109d85,0x48c9101db5350910e0c7,0x650910a147650910a0c7,0x65091060c76509102147,0x65091020c765091021c6,0x5509101d853509101945,0x3509101db544c910e107,0x64c910a14764c910a107,0x64c910610764c9102147,0x64c910210764c910e107,0x54c910218754c9102107,0x54c91021c654c9101d46]))) else (if j<4 then (natLimbs [0x8b65c00,0x31490ec62941d2af083a,0x18a487430490e53d961c,0xc5283855a1070aac20e,0x62921c0c5283a98a4c7,0x5314a0e6e2841cdc1083,0x998a4c7371418e662921,0xcebf0439982507130498,0xe33d961bcc52837b8a10,0x6f70420de62931bdc506,0x37b820c6f31490df5e82,0x1bebb04379825c6787c9,0xa90c92150c12e321825,0xc6371cc0dce1981b84b2,0xc36b8dd86d12cc0d8279,0x81aa2d0635282486a874,0x28d2e398189c33031096,0x586071bb0c025981784f,0x302e3f6185c4c4a0b90e,0x851844b2c2fb8dd85fba,0xb18b6e396135c52a26b8,0x2544d71c989ae293135c,0x32626b824c4d704b8a6e,0x298149c13029096584c7,0x1bb0982698141c10e283,0xfe1850124c09ce087139,0xc10e28b821c4b8642897,0x1a9813dc73020b8a6041,0x70cc082e0981044b2c20,0x38dd840304b87a25980f,0xc4f301e3f6183c8b4187,0x8e398169c3302d096585,0x971bb0b2259815c4f302,0xaa3254554e498aa25961,0x61c6ec2c38e5845714a8,0x8ae095115c72822b8a50,0x4570ca08ae094115c12e,0x2538a6049704c0930f96,0x1121f2822432504412cb,0x86e37610c4d3023b821,0xc477fc308f0c8511c493,0x233821c46464a88d0c8,0x5119c10e244321448704,0x38850c85109fd2a1abf2,0x54357fca06afe940d5fb,0x281abf2503571cc074e2,0x980e9c3301d382603a12,0xcb06ee3760ddfd0c1bbf,0x61837304b868fe860d1f,0xb0c1a096583171bb0622,0x5980d9fb0c1b09e60337,0xec30668c950ce250819b,0xf618397ec30610e850c0,0x52af38aa511e154a0fc,0x951f007303c8d65876,0x254a8ec35961c06b2c3a,0x8d6586f074c0a40c9814,0x9b10e27866583b074c09,0x20c9812596ec22066603,0x80ccb06419960c7fc7f4,0xfd9ef3dc7b3f5be77cdf,0x7cef1dbbb675eebbd3f9,0xf73de79cef9bf2fe3fc7,0x78df0fdf9be37a6ecdb9,0xb3f5f6bdd79aef5beafd,0x3f9fb3ee7ccf79e33be6,0xfcbf97327e3fc7b8ef1b,0xe2fc3f7f2fcdf8be97b2,0xf5ddebb96f6dddb9b6f6,0xbed5d9fb3b66ebed7caf,0x75deb7d5fabd572a7d3f,0xa7d4f69e53ba3f43e7e4,0xdf97f2f24fc7f8f917e1,0xfc1f61a72d523061a71d,0x523061a74d4a3061a71d,0x4a3061a74d463061a72d,0x46305db52d0630e1e65d,0x630e0976d0630a1576d,0x630a0976d063060976d,0x63021576d063020976d,0x63099452d06305d852d,0x6305db54c8630e1e65c,0x8630e1176c8630a1576c,0x8630a1176c863061176c,0x863021576c863021176c,0x86305d854c8630a13219,0x823061f2198230a12219,0x8230a06219823061e219,0x82305db5488630e1e658,0x8630e117688630a15768,0x8630a117688630611768,0x86302157688630211768,0x86305d8548863061a721,0x523061a711523061a741,0x4a3061a7114a3061a741,0x463061a721463061a73d,0x521061a72d521061a74d,0x4e1061a72d4e1061b43d,0x4a1061a74d4a1061a73d,0x4a10e1e65d0e10e0976d,0xe10a1576d0e10a0976d,0xe1060976d0e1021576d,0xe1020976d0e105db53d]) else (if j<5 then (natLimbs [271996364,0x6779860cefd08198ba5,0x699174ad2ebb82a5d730,0x54a2ba569a164ad362f9,0x7a4d670946ac6128a574,0xad20b3849fc592b3f2c6,0x127c574ad042c959ec0b,0x2f440165e8602cbd0a2e,0x9475a4d04eb49609d695,0x48bad29917582d2ce92c,0xe1203164ac04b1848005,0xb2efe8b65dfc57c3bf8a,0xe957f95f30ffc8e51ff1,0x7cbbf4b3847d96308f98,0xb65ded16cbbd8ae957b9,0x5f30f92be61f002cc3de,0x2e9579d590af40ba55e6,0x5642bccb384798592af2,0xab215e55642bc6b18478,0xd5f28f0aba51e156ca3c,0x2ac947845d2ef12b21de,0x2174bbc0ac87780d524f,0x1ba45e0574abc2af987,0x7c592ef48b25ddd02cc2,0xda06974fc0b309e81e61,0x3c1849278059758c0b30,0xb09b2555e02cbaaa0698,0x5600d2e9d8166138034b,0xa6e06984d571089a2f1d,0x1360acb22eb3845e1630,0x8baaba557c5ebb2e4b38,0x452d6308a42ba55515cb,0xb28a059854c732ea78ee,0x5d4e404929c399751077,0x2ea1a024943174aa62b3,0x844c56308970b6591f57,0xc323e2d964755d2a95ab,0x2551c57cc2522c974b25,0x728924a2512495cb2483,0xa9749e50ea938e25d259,0x43aa4ab384430592a858,0xba550958c2212ae9544c,0x5f2e8b0b25504174acd8,0xbb829a9730533aba566d,0xbcc444b7839896b072f,0xaba56655bc1c882c9590,0xc5d2b20ad60e41574ac8,0xe2f97924592b202ce125,0x958c24acae9597167091,0xcac61236574ac7805988,0xf96709190b2563158c24,0x5e2d968a85b2d14abe1a,0x29574ac5aaf988b0592f,0x138ba561859c242cb184,0x84d5d2b0c816621d5ebb,0x41e2f9782c7b2d0d8fe5,0xa1a3048c343d968387f2,0xd06982460d02cbca8059,0x79480b2f288165e4f02c,0xbc9caf9792c0b2f252de,0xdcb164ab94b5837215d,0x2ae38be5dc55bc1b82b5,0x836f95d2add81661bc5b,0xc1b562c956a96b06d40e,0xa45a8574ab4e2c976956,0x708db2c611b3574ab600,0x5986c56708d08b255a05,0x8c233c2e966745d2ccda,0xb2199b2748336ae95669,0x5f30ccc8e5199164bb2e,0xb384640592ac7ac6118d,0x574ab062f976047d2cc5,0xf259879f433122e922b,0xc5b2c570b658ad234a15,0xa05973a55f2e6c8165cd,0x802cc1d807983a8592a7,0x501660e3034b958ac972,0x940d2e522c1d0a402cc1,0x420798280592a500c248,0xa0034b95205982980d30,0x512e1d0a3564aa04ac95,0xb96f067dad60cf8574a,0x9feb9763d56f0666ad60,0xcca574a9a6b17631c0b3,0x6b01660d418cb9a2339,0x7340e928680c65cc619c,0xb98a74943156f064ead6,0xc9a574a930329725461,0x2e4a2de0c23164a844b5,0x830815d2a150b2541b59,0xc21742c952e563085bab,0xa54be56bb168b5762cd7,0x524588b254b002cc1820,0x5982fc5d2a5f8ba548f1,0x74a91ab3842356308450,0xb6587f57c30fe2d961f5,0x590c3eaba5487564a8f6,0xac951f0112a3e2be6085,0x57bb1040898205592a3d,0x2be6079164b9102e951e,0x5d2e3bace100d164a81,0x8b1840295d2a0b2bdd80,0x456bb008c485018592a0]) else (natLimbs [558502244,0x29523d850a47b02148f2,0x14a91b2e952365b2a46b,0xa148d604291b3384236,0x752446902548c6142918,0xc085230852a4530a148a,0x6042914429422a650845,0x4c6108a20cb11e529523,0xca52a46b4e108d20cb11,0x4d18422a5f28404ba508,0x96ca1012c94200a5284,0x146587f67c30ff2e961,0xf4a32c3ecb6587d61ca1,0xec29421d832843b0250,0x8761ca0f6c2941ed8328,0x3db02507b664a8f93294,0x21a63284333e6085664c,0x10b2f96215872c41b325,0x483604c1093294211992,0xe413be5882664c1032f9,0x6205873044b066089964,0xa912c3981e185303c306,0x6078604c0f12e951e187,0x280cb065019214a01cc3,0x9402d852805b06500b60,0x4a0172e8502c85280590,0xa540f614281ec08503c8,0x52a06b0a140d604281b3,0x384034812a0630a140c6,0x428184295029850a053,0x2140a9942015318402a,0x7524054e6480a69c201a,0x5095031a308053ce100d,0x384a818f18402982ec05,0x30e5003614a006c19400,0xd812801b0e5016614a02,0xcc19405981280b30e500,0x2614a004c19400981280,0x13ee481899ca02f30940,0x5d830c0bb0e5c09984a0,0x10c386020a9280407658,0x1508cc0285295051872c,0x93ae401299ca0233094,0x45830e08cc5d81398bb,0x20c39601d832c03b0a6,0x5984a00ac387014f12,0x802b3e5c04664b808ef9,0x6011daec024c5d806844,0x280cc39806983300d30e,0x6001614c002c19800581,0x3000cb25401b1490e961,0x921d2c524385864870b1,0xc20eb62841d6c3083ad8,0x21075b1c18eb62941cec,0x32839d8e1073b1420e76,0x1841cec10839d8a4c73b,0xc98e763831cec50639d,0x8e1071b1420e361841c6,0xc10838d8e0c71b1418e3,0x61831c6c52837d86506f,0xb1c20df62841bec30837,0xd82106fb1498df61931b,0xec70637d8a0c6fb0c18d,0xf60831bd55263447a0c6,0x854498cf1e8319e3b063,0x3aaa4c6654498c8aa941,0x963d0832c761065544a0,0xc71e8418e3b0831c7e4c,0x6b8f498d71d931ae3926,0x35d8e4c6eb1498dd6193,0x1bac12637476606c8fc9,0x8bb1e931763b262ec724,0xc5db1c98c5629318ac32,0x6315824c628ecc0bd1e6,0x317e3ac62fc7e4c538f4,0x98a71d9314e392629d8e,0x4c52b1498a5619314ac1,0x262947a6050c34989f85,0x9313e3f261f47a4c3e8e,0xc987d1c930f951261f58,0xe6041b0cc0836393106c,0x52620d864c41b049882a,0x9961023b0c2058dd8405,0x5cb07b1d860f6c6ec1ea,0xae603f8f4c07ea9980fe,0x3b301fe0a0c3fc0c187e,0xab980f2f30c1e60a0c3c,0x8fca0ad1e9415a3b282b,0x4725056b1ca0b5629416,0xac3282d582505a8ecc0a,0xf1e641623ac82c47e504,0xa8f4a0951d9412a39282,0x558e5049b14a09361941,0x26c12824c7a60478fca0,0x6b1e940d63b281ac7250,0x35bdca06b7a940d6f328,0x1ade25035544a06b6398,0xeac3301d58e503ab14a,0x7561940eac1281d2a65,0x8378ec306f63760dd572,0xc1a4761834b1bb068ab9,0x80da3d301b2a660368ec,0xc06d79860dafd081b5f6])))) else (if j<9 then (if j<7 then (natLimbs [0x9553a972,0xadf50655be60cab77c99,0x4aec9329583305090a5c,0xa94349152409729c8330,0x534ea5ca87d42150f984,0x2a187268130a4d0260c9,0xa04c093409872880b0a5,0x10160ca202c094405872,0x61730a4c2e60c985cc09,0x30b9872816b0a502d60c,0xa05ac0940b485267e30e,0x4cf961499f2c1933e581,0x267ccba14f921499f242,0x953f5850a7eb0214fd21,0x4a9f6c2853ed810a7d90,0xa4cfb9bc19f640953e98,0x50a7d30214fa214a9f0c,0x2853e1810a7c4da0cf89,0xac19f041963edaf067d9,0xe58fa2e491f4d5833e1,0x87267fb0a4cff60c99fe,0xc0933fd87267a30a4cf4,0x60c99e8c0933d26f267f,0x4d24cfe61cb1eec2983d,0xa69267b30e610060cc20,0xc3983cd853079b0660f,0x3604c1e6429333987266,0x5b0a4ccb60c9996c0933,0x2e5d0a6590a4ccb214a9,0x9ec28533d810a6790a54,0xcd614299ac0853348526,0x66cde0ccd204a998c285,0x331810a6610a54ca6142,0x994c08532a6d06654d60,0xcca20cb19ad783334872,0xc6615250cc6ac1994c39,0x334d852669b064cd3604,0x99a6c393311852662306,0x4cc46049989379334a69,0x266930e58c9614c19134,0x9332187306bb0660d761,0xcc186c29830d833061b0,0x260c360c31ac13983558,0x30c6ace65cd19ccb98cc,0x39327985264f3064c9e6,0x4993c429327a5d0a4d9,0xa4c9b214a93ec28527d,0x810a4f90a549d614293a,0xc0852766f064e902549c,0x6142938c085270852a4d,0x30a149a6042934429326,0xa6d064d4d60c9a20cb13,0xed783274832c4d3560c9,0xa61c9930c29326183264,0xc3024c9861c9922c2932,0x45832648b024c919b499,0x2f359325d872c4930260,0x939b49926c3982658330,0x4cb0e6090614c120c198,0x24181304837a1c964b4a,0x12d3a97256750e4adca0,0xc95b8c192b3a87252e50,0x64a30e4c2b60c9856429,0x3091872610b0a4c2160c,0x9842c0930865d0a1090a,0x4c21214a84ac28509581,0xa1290a54236142846c0,0x8508e6f0611902542261,0x42844c085088852a1030,0xa1420604284136830826,0xb06103de0c23384a844f,0x58308182ec1030e4c2a6,0x149854c1930a98126153,0xe4c1c6149838c193071,0x81260e046602973c884e,0xeb9009e6f26134d24c26,0x60c384d35760a1872c0f,0xb06581f614c03b349307,0x5870e0e9f24c1d9abb03,0xcc3980b183301630e601,0xb614c036c19806d81300,0xdcb2541b214a176c3942,0xe185285c30650b8604a1,0x712e852e085285c10a54,0xbc6142978c0852f0852a,0x5d30a14ba60429744294,0x2ea67085d10254b96142,0x972c0852e4852a5bb0a1,0x4b7604296f32842de630,0x85bcda4cb79d4916f399,0x22dc832c5d34e10ba21c,0xb17250952e4b1265cb46,0x10b761ca17cc2942f983,0x285f30250be61ca164c2,0x942c983285930250b299,0xca17b30942f5872c5b30,0xa60b5984a16acf972d1d,0xf2c5a30e60c260cc184c,0x3982c185305830660b06,0x4c1612c952c1830c608,0x4e60c060c31805095301,0x87284730a508e60ca11c,0xc0942388528474ba148b]) else (if j<8 then (natLimbs [693579141,0xae5b0215cb2149b9737,0x8372c812ae530a15ca60,0x42b944295721850ae430,0x215c8994a39131947208,0x526e44da0dc89ac1b90c,0x39371d8526e3b064dc76,0x49b8ec3987398330e73,0xe61c6614c38cc198719,0x8130e34b255c661c9b84,0xc2937098326e13024dc2,0x2149b852e856fc8526df,0x90a55c36142b86c08570,0xc852ae0b0a15c16042b8,0x242937066f06e090255c,0x6142b80c085700852ad,0xf30a15be6042b7c42936,0xfa6d06df4d60dbe61c9b,0x76c2936ed8326ddb024d,0xbb61cc388c1987118730,0xdd30a61ba60cc374c098,0x6e98726deb064dbd61c9,0xb58c2936b18326d63024,0xdac2149b592e856a4852,0x6d490a55ad6142b5ac08,0x56b4852ad5b0a15ab604,0x2b5642936ae6f06d5902,0x55aa6142b54c0856a885,0x2ad430a15a86042b5042,0x936a26d06d44d60da8a1,0x48b50c39369d8526d3b0,0x64da76049b4ec3986b98,0x330d74d24dae61cc34cc,0x2986998330d330261a69,0x64ab4d379369a6926d33,0xe51b7614a36ec1946dd,0x8128db90a51b79742b68,0x42946d0852adc30a15b8,0x6042b7042956d9850adb,0x30215b6214a36d33846d,0x8812adab0a15b56042b6,0xa42956cd850ad9b0215b,0x3214a36732846ce6308d,0x9b0e51b0614a360c1946,0xc18128d830e61b960cc3,0x72c3986bd8530d7b0661,0xaf604c35ec3946c98328,0xd930e51a2614a344c194,0x6898128d110a51a29742,0xb3e429467c852ad1b0a1,0x5a36042b464295685850,0xad0b0215a1214a343338,0x4684812ad030a15a0604,0x2b404295679850acf302,0x159e214a33d328467a63,0x8cf4be519c974a3392d,0x946725928ce4ba599ba9,0x48336c3946698528cd30,0x6519a604a334c3986918,0x330d230e6198614c330c,0x1986618130cc4b255986,0x1ca322c2946458328c8b,0x25191214a3232e85638,0x8528c710a55926142b24,0xc085648852ac830a1590,0x6042b213384640812ac7,0xb0a158f6042b1e429563,0x5850ac6b02158d214a31,0xb32846366308c69065d9,0x279c2320709563c832ec,0x6bc6118d61ca308c2946,0x118328c2302518461ca3,0x6c29460d8328c1b0251,0x83994a3193194631872e,0xc2b026186994a30cc398,0x64d8330c9cc2519361cc,0x304c2986098330c13026,0x182964ab05339460a612,0x8c141a198b5548b16909,0x56215122c451a598aa34,0x33155a8462ab308c551a,0x1987ad4230f6284626c3,0x8c487658f20ecb1de5e,0x923c4b9247814a4cae96,0xcb15b4a942b4a52656b3,0x20cad61c9a06c29340d8,0x32681b024d0361c985ec,0x2930bd832617b024c2f0,0xecb1dc1d96380f730728,0x765ce920cb9d2439739d,0xf506743e60ce843cb9cc,0xfa83399f306733be5cd9,0x77c99b2ec93365e5306d,0x765cd860cc1d81d963b,0x5a5087587660ec993a1d,0x931743b03f30751c254e,0xa993a1d41d9636cb5266,0xfb4210dd2c499ba1e983,0x7a64e86f4c5d0de0e4c1,0xb8709537264e86e10660,0xe30ecc1c61f98385f508,0x723e610e443cb9c4fa84,0x389f3087110a5cac204b]) else (natLimbs [0xb9852937,0x306526e604a4dcc3979c,0x1832f3830e4e206149c4,0xc19388181271030e521,0xf614a43ec19487d81290,0xfb0e5e21614bc42c1978,0x85812f10bba56212149c,0xc6c3939818527303064e,0x606049cc12e859808527,0x3010a56646142cc8c085,0x990852b3130a16626042,0xcc4429398a6f07311025,0x6616142cc2c085984852,0xb2fb0a165f6042cbe429,0x397e6d072fcd60e5f61c,0x9ccac293995832732b02,0x4e6561cc4ccc19899987,0x312f30a625e60cc4bcc0,0x98978852722b0e4e4261,0x49c84c1939098127214b,0xa16422149c8442959198,0x50b233021646214ac88c,0x285911810b2210a4e449,0xbc1c88409590d850b21b,0x21643214ac832e95906,0x5b2b20b0a16416042c82,0x42939066d0720cd60e41,0x61c9c8ec29391d832723,0xb024e4761cc490c19892,0x25d2b244d24e4861cc48,0xc298901833120302624,0x964ac81379390269272,0x10a525a61ca4aec2949,0x5d83292bb0252579742c,0xae429495c852b2db0a16,0x5b6042cb64295965850b,0x2cb021659214a4b33384,0x964812b2c30a16586042,0xcb04295959850b2b3021,0x656214a4ad328495a630,0x92b30e525c614a4b8c19,0x497181292e30e625d60c,0xc4bac39895585312ab06,0x6255604c4aa42948e987,0x291bb0a523760ca46ec0,0x948de5d0b1b90a523721,0x4ac76c2858ed810b1d90,0xa56396142c72c0858e48,0x5291ccce1239204ac70c,0x2858e1810b1c10a56366,0x142c6cc0858d885291b4,0xca123698c246cc3948f1,0x85291e306523c604a478,0xc3988fd83311fb0e6235,0x614c46ac1988d581311a,0xb0e523d60ca47ac3948c,0xd852919b065233604a46,0x642948ce5d0b1810a523,0x214ac68c2858d1810b1,0xa10a56326142c64c0858,0xc88529194ce1232204ac,0x62c2858c5810b1890a56,0x2f6142c5ec0858bc8529,0x17cca122f98c245f2f94,0x8ae5d2915cb6522b964a,0x4572d968a6a52114d464,0x22961ca45ac2948b5832,0x916b02522d61cc45cc19,0x88b987311430a622860c,0xc450c0988a2592b1410a,0x521761ca428c29485183,0x290a30252149742c2842,0x94850852b0c30a161860,0x42c304295859850b0b30,0x21616214a42d33848588,0x12b0ab0a16156042c2a4,0x29584d850b09b0216139,0x942427318484ce52b0c1,0x65e1679c242c4397855,0x11230abc6121361ca418,0xc294831832906302520c,0x61ca432c29486583290c,0xb02521999ca439309487,0x832f0eb0e5e12614c42,0x130948403d31089065e1,0x161cc43cc19887987310,0x530a620a60cc414c0988,0x2a5d2b055165a1ba2cb4,0x1cc39394d832729b0e4e,0x5060c9ca0c3949358329,0x26b0e524c60ca498ef94,0x92dd92925b0e4dd16149,0xba2c1937458126e8b0e4,0xd966149b2cc193659812,0x6cb30e4dd06149ba0c19,0x37418126e830e51cf614,0xa39ec19473d8128e7b0e,0x4d956149b2ac19365581,0x26cab0e5194614a328c1,0x946518128ca30e4dcc61,0x49b98c1937318126e610,0xa4dcc9742b9242937248,0x52ae6b0a15cd6042b9a4]))) else (if j<10 then (natLimbs [0xabc10a5,0x17899c22f040955dd850,0xabbb021577214aaeac28,0x55d5810abacca117598c,0x22eb3a925d67324bad0a,0x457520cb2f0d3845e087,0x2cbb992457768c22eac3,0x945f18528be306517c60,0x4a2f8c3945c58528b8b0,0x65171604a2e333945ee6,0x128bdb0e5974614c2e73,0x945cd8730beb06617d6,0x1cc2e0c2985c18330b83,0x26170214a298c394525,0x8528a4b065149604a293,0x2e855248528a490a554d,0x6142a9ac085534852aa5,0xb0a154b6042a96429452,0xe6708a5902554a6142a9,0x4c085528852aa430a154,0x86042a9132845226308a,0x44ea4948a148a9141915,0x20832ca5b4e114b21cb2,0x945c92529a308a430e51,0x51614a2a2c1945458128,0xa8b0e5142614a284c194,0x5098128a14ce5150984a,0x2a0c39651d8530a34c25,0x14661cc2a8c198551873,0xa0b0a614160cc282c09,0x8505830ca984e615260c,0x32a5419753e832ea230e,0x5132614a264c1944c981,0x289910a51329742a5e42,0x944bc852a99b0a153360,0x42a6642954c65d2a98cb,0x655316142a62c0854c66,0x70898cea4931a148a624,0x954c1850a9830215302,0x14aa5cc2854b9810a971,0xa512e994225d31844b8,0x832c9994a553169c2262,0x41964b9a308974be5120,0x974a2412d94482592890,0x14a512028cb23ecf8647,0xe5d2c8e946591d96cb23,0xac3944ad852895b06512,0xb604a256c39447185288,0xe306511c604a23932944,0xaa63289533e6129664c2,0x532f964a5872c9130261,0x23994a246cc984865f2c,0x90b0e612d60cc25b2c95,0x4b587308db0a611b60cc,0x236c09846e9f309253e5,0x124a64a248e6874a298e,0xa9429a4928a63aa4d429,0x749e850e93dba1127b6c,0x224f4287496dd0892b0e,0x511460ca228429443587,0x288530a510a60ca214c0,0x9442a5d0a8510a510a21,0x4aa1cc285439810a8710,0xa550c6142a18c0854326,0x70886102550b6142a16c,0x8542c852a84cba55099,0x6caa12c285425810a84c,0xca110998c22133a92426,0x732484d1a4109a2c8212,0xf384430e12a859ca5509,0x78c2212c176424452a84,0xb0e5113614a226c19444,0xd812889b0e5105614a20,0xac194415812882846611,0x26bc9a20eb9044267288,0x7cc2510f60c3a1f31764,0x45872c843065908614c2,0xd3094419870e831e251,0x698bb20ec3984558330,0x8acba551561cc208c298,0x4118330823026104964a,0xa08c3929d185253a3064,0xa7460494e8c3939cd852,0x739b064e736049ce6c39,0x28998525133064a26604,0x944cc393895852712b06,0x4e256049c4ac3929c985,0x25393064a7260494e4c3,0x949c5852938b06527160,0x4a4e2c39289185251230,0x64a246049448c39488d8,0x52911b065223604a4464,0x2929ad87253430a4a686,0xc94d0c0929a25d0b341,0xa4a68214acd8c2859b1,0x810b3610a566a6142cd4,0xc0859a88525354ee0a6a,0x204acd2c2859a5810b34,0x90a56676142ccec08599,0xc852533cea0a679cc14c,0xec3929b5852536b064a6,0xd60494dac3939bd85273,0x7b064e6f6049cdec3949]) else (if j<11 then (natLimbs [807495618,0x14a4f932849f263093e3,0xe5282614a504c194a09,0x81294130e628360cc506,0xc3989ed85313db06627b,0x604c4f72c959ed872943,0xb06528761ca508c194a1,0xe522ee1c245da394a3b,0x6ee8476ddb08ed9c251d,0x977423b2ed84764e528e,0xc3ba11d8384a3aeee847,0x5ddb08ebcb661d6974a3,0xad2d9475a5d08eb4b611,0xd661c8c12c2918258323,0x4b02460961ca410c294,0x821832904302520861c8,0xbaac2917558322eab024,0x5d561ca3a8c294751832,0x8ea30251d461ca40ec29,0x481d832903b02520761c,0xa3a6c29474d8328e9b02,0x51d361ca408c29481183,0x29023025204214a4092e,0x8580485290090a560561,0x42c0ac085814852b01b0,0xa16036042c06429480e6,0x7090190256026142c04c,0x85808852b0030a16006,0x42c0042948026509004,0xc6120097ca3fd2e947fa,0x5b28ff4b251fe96cbbf9,0x66927f2cb24fe30e51fe,0x614a3fcc1947f98128ff,0x30e620660cc40cc3987e,0xd8530fdb0661fb604c3f,0x72c957ed8728fbb0a51f,0x760ca3eec0947dc8528f,0xbcba15f4214a3e842957,0xe1850afc30215f8214ab,0xecc2857d9810afb10a51,0xf699c23ec40957d5850a,0xfab0215f5214abe6c285,0x7cd810af990a51f39942,0x3e731847ce5f28f74ba5,0x1ee96ca3dd2c947ba5b2,0xef65aa45ecb4c8bd8c39,0x47b98528f730651ee604,0xa3dcc3987e58330fcb0e,0x61eb614c3d6c1987ad81,0x30f5b0e51f160ca3e32f,0x947c25928f830e51e761,0x4a3cec19479d8128f390,0xa51e797ca3c92e947925,0xb28f24b251e49742bc84,0x294790852af44be15e86,0x142bd0c0857a2590af41,0xa55e6974abcd2d9579a,0x5f0af330a15e66042bcd,0x2c857988528f34ce11e6,0x204abcb2f85795850af2,0xb0215e59642bca429578,0xe5f0af1b0a15e36042bc,0x72c8578c8528f1cca11e,0x398c23c72f947865d28f,0xcb651e1964a3c32e977,0x82cd24f05aa45e061ca3,0xc2c2947858328f0b0251,0xe161cc3d4c1987aa592a,0xf530e61de614c3bcc198,0x7798130ef4b255de0ecb,0x2de1d965a90f2eb5b066,0x16d0ecb2dcd2845b03b3,0xb6cc9d16d98ba2dacf9,0x7599df2cb30765965664,0x2ad266915a5990ab3b42,0x11673248ace1e985a1d9,0xab44c9d16898ba2d13a,0x97500852e9fbea093f20,0x4ba7c70954f9f5049f30,0x6613d61c8b00c2916018,0x322c0302458061ca2fec,0x2945fd8328bfb02517f6,0x1c8a34c29146983228d3,0x2451a61ca232c294465,0x83288cb0251190ecb2c8,0x1d96564bd24ad972495a,0xecbac6419758c872eaf,0x90661610ecc2c21f9857,0x674e8b04e5d16043cc2b,0x93a7457272e8ae40a116,0x280c22c48b9757a0508a,0xf406115e0ecbaaa1e985,0x610d24ac07261567d4c2,0xaf3a7455e72e8ab90a5d,0x3b4548a7640974e48330,0x9c50a5d3a81422750184,0x4e98728bf30a517e60ca,0x2fcc0945f987288c30a5,0x11860ca230c094460852,0x8bcb0e5176614a2ecc19,0x45d98128bb4ba1576214,0xa2ec42955e9850abd302,0x157a214aaf0c2855e181]) else (natLimbs [0x790276b2,0x73f271a26e926c926992,0x66a262e25fd25d3259b2,0x575255a253124fd24dd2,0x4b32480245e244324172,0x3fb23bf23a5237a23572,0x338231322ee22cb22bc2,0x2ad22882265224e22372,0x21a21fd21d121a721862,0x165214f212e210d20f12,0xc820a7208a206820422,0x361ff31fe71fbd1f841,0xf6f1f421f2d1f121ee21,0xec51eaa1e7f1e531e291,0xdf41dcc1da51d7e1d631,0xd391d1c1cde1cb91c9e1,0xc821c4d1c211bf31bc51,0xb941b631b3e1b1c1af51,0xacf1ac31a821a761a671,0xa3319f619b9199619691,0x937190418eb18b718901,0x85e181517e917c617921,0x75e172a16f616cb16a61,0x6721647161415fb15d51,0x59e1581154d1528150f1,0x4e514c014a7147d14641,0x447142713fd13d313b31,0x393136c1345131d12f81,0x2dd12c2129f127a12551,0x22e120711dd11b7118e1,0x174114d112710ff10d51,0xaf108e106e104e102d1,0x80fe80fc00f9b0f810,0xf5e0f3b0f190ef80edf0,0xebe0e980e7d0e5c0e3b0,0xe1a0df40ddb0da60d830,0xd4e0d2b0cfd0cd30ca80,0xc840c640c360c090be10,0xbb90b8f0b6a0b480b2d0,0xb000ada0ab30a8e0a700,0xa520a310a0d09f009c80,0x9a4098b09670943091e0,0x8f908cc08ac088c08720,0x8580832080007e407ca0,0x79d0767074d0727070d0,0x6e706c706a2067d065d0,0x63d060c05d705b3057e0,0x55a0537050d04f104cd0,0x4a304830459043a04190,0x3f703c803a60377034a0,0x32c030402dc02b202940,0x26c0245021501f001c70,0x195016c0144011c01050,0xee00c900b0009a00840,0x5e003c0025000061c8d,0x42c291a85832350b0246,0xa161c9540c292a818325,0x503024aa061c8cf4c291,0x9e983233d302467a61c9,0x4f2c2929e583253cb024,0xa7961c8d3ec291a7d832,0x34fb02469f61ca53cc29,0x4a7983294f302529e61c,0x8cf0c2919e183233c302,0x467861ca4eec2949dd83,0x293bb02527761c953ac2,0x92a7583254eb024a9d61,0xca538c294a7183294e30,0x2529c61c94ecc2929d98,0x3253b3024a7661ca4eac,0x2949d583293ab0252752,0x149530c392a5585254ab,0x64a95604952b2e85a54,0x85254a90a56996142d32,0xc085a64852b4bcba5697,0x96cad2ec285a5d810b4b,0x90a4a979dc152e4095a5,0x9850b4b3021696214ad2,0x8c285a51810b4a10a4a9,0x49d415293982a5187254,0xd30a4a9a60c9534c092a,0x6987314db06629b964ad,0x373a92a6d87314930a62,0x9260cc524c098a4a5d2b,0x494ea4a929cc95244294,0xa39872945b0a528b60ca,0x516c094a2e5d0b4590a5,0x28b214ad1ec285a3d810,0xb4790a568d6142d1ac08,0x5a34852946cce128d204,0xad18c285a31810b4610a,0x568a6142d14c085a2885,0x29454ca128a98c2514c3,0x94a41852948306529060,0x4a520c398a45833148b0,0xe6289614c512c198a258,0x1314490a528061ca4fac,0x2949f583293eb02527d9,0x742cfa42949f4852b40b,0xa16816042d0242959fd,0x850b3fb02167f214a4ff,0x33849fc812b3f30a167e,0x6042cfc42959f1850b3e]))))) else (if j<18 then (if j<15 then (if j<13 then (natLimbs [0xfa25f8e5,0xf825f6f5f635f575f375,0xf105ef35eda5ed05ea85,0xe9c5e6b5e405e345e255,0xe175df15de55dc55daf5,0xd955d7b5d645d4a5d355,0xd215cfe5cea5cc75caa5,0xc9a5c835c725c505c2c5,0xc225c0a5bf65bec5bd65,0xba85b785b625b425b2d5,0xb065aee5ade5ac05aaf5,0xa905a7c5a725a525a2d5,0xa0f59f159e759d559c55,0x9b259915988597659605,0x95659275913590958fa5,0x8eb58be58b2589e58925,0x8845878586c585e584f5,0x8455839580b57e257d65,0x7ba57945788577e576a5,0x74f5747572c5724571c5,0x70c570456d656cc56c25,0x6aa567d56515647563d5,0x633561b561155d955a85,0x589557f5560554155335,0x51354f954e954cb54b35,0x49c548d5469545f544f5,0x42b541553f353e453d55,0x3cb53c153ae539b537b5,0x35c5336532052fc52dc5,0x2d252c852bf52ad529a5,0x274525e5245522d52145,0x1fc51e951e151d951c05,0x1a6518f5176516b514f5,0x1385130511950fa50f25,0xd350c850af509e50965,0x86506c5052503b50225,0x850004ff84fdc4fc54,0xfa64f8f4f874f7f4f604,0xf3e4f274f044ee24ec04,0xea94e874e714e4c4e2c4,0xe074de04dbe4da34d8f4,0xd754d614d504d3b4d2a4,0xd0b4cf84cdc4cc84cb14,0xc954c854c704c564c414,0xc2b4c134be94bcc4bb54,0xb934b764b654b4b4b3a4,0xb254b0c4aff4af04ada4,0xac64a9f4a834a694a594,0xa494a254a0f49fa49e44,0x9c449a84992497549524,0x93c49344920490848e74,0x8d348c148a8488348654,0x84a4838481f47fd47eb4,0x7d547c547af47a047854,0x7594739471446f346d74,0x6bf46a0468a467046574,0x638462645fe45dc45be4,0x5af458b456d455045404,0x530450944e144cc44b64,0x49544794463444644234,0x40d43fe43e643c943ad4,0x399437f43664347431e4,0x30042d142a2429442864,0x270424f422e422242164,0x1f641ea41bb41af418d4,0x1574128410540d640b04,0x8c4062404b402740023,0xfe63fbd3faa3f7f3f503,0xf2b3f153eea3ebf3e973,0xe7e3e683e3d3e093df33,0xdc73d913d6d3d4b3d253,0xcfc3cd53cc93c9f3c6f3,0xc4d3c363c143bf23bd03,0xb943b6f3b4d3b283afd3,0xae03ac33a9f3a793a4e3,0xa2239fa39d039a739883,0x96e3943392338d838ae3,0x87e38533831381037ee3,0x7ca37a03780376d375a3,0x74a37293719370936ed3,0x6cf36a0367c3658363a3,0x61635f235d335a735803,0x55e3534350c34d834b63,0x49a346c3440340833d03,0x3a933863356332d32f73,0x2eb32a93267324f32333,0x21231ef31c131b331a53,0x18531553149313d31293,0x11d30f330c930bd30a33,0x7f305a304e304230343,0x28301c30012fd22fb92,0xf942f822f592f282efa2,0xedd2eb32e812e4e2e3a2,0xe262e112de12dc12d9a2,0xd7c2d5e2d462d292d0c2,0xcef2ccc2ca42c7a2c542,0xc292bf32bce2bb12b822,0xb6c2b582b312b142b012,0xaec2aca2abe2a942a6f2,0xa492a3a2a1829f729e02,0x9bf2998298c2969294d2,0x92228fa28c528aa288d2,0x8682839280e27e527b72]) else (if j<14 then (natLimbs [0x888887d8,0x865882f880b87f587e18,0x7cb87a28798878e87848,0x77087648750874487368,0x72a871e8710870386f18,0x6e786db86b48699868d8,0x680867286608654863c8,0x6328628861e85ff85f58,0x5eb85e285d585b3859b8,0x5918569853b853185278,0x51d850984fd84e984dd8,0x4cf84c384b784a9849a8,0x488847e8472844184178,0x40b83fe83f083de83d28,0x3c883b38398837583498,0x32e8313830982f182d98,0x2a7829d8293828a82788,0x24e8226821081e881de8,0x1d481ad8199818d81798,0x16d815a814e814281348,0x125811b810f80ee80d38,0xc780b680a88096808a8,0x66804f803780147ffc7,0xfe57fdb7fb47f907f867,0xf7c7f647f4c7f427f257,0xf017ef27edc7ed27ec87,0xeb57ea27e997e677e3d7,0xe307e207e107dfa7de47,0xdcd7d9c7d777d607d4b7,0xd267d017ce57cd07cc27,0xca37c797c517c437c257,0xc0f7bf07bd37bbd7bac7,0xb9f7b927b677b5a7b4d7,0xb407b217b147afa7ae07,0xaca7aba7aa37a877a6e7,0xa557a3f7a327a197a017,0x9ea79c679b879a179927,0x978796a794e793f79327,0x916790078f078cb78b97,0x89a787c7860785178447,0x8287810780377e777c37,0x79c7780776f7758773c7,0x721770576e976da76c67,0x6b776a17683766c764a7,0x630760e75f175e275c17,0x5ae75907572754175237,0x519750f74e974c974ab7,0x48d74657447743d74337,0x41173f173dd73d073c37,0x3b673937387737373677,0x357734a733d732d731e7,0x30e730172f572d472be7,0x2b172a27292728672797,0x263725b72447235722d7,0x20b71fe71f171e471cc7,0x1bf719d717e7171715b7,0x14c7139712c712071147,0x10970fa70ef70d070bc7,0xaf70a27095706f70637,0x4f70437033702670197,0x96ffa6fe36fd66fca6,0xfb06f9b6f8e6f7f6f6f6,0xf636f566f3b6f336f256,0xf156f0d6ee66ed96ecc6,0xebf6eb26ea56e986e766,0xe696e516e416e346e276,0xe1b6e0f6e046df56dea6,0xdcb6db46da06d726d636,0xd546d2c6d1f6d126ceb6,0xcd76ccb6cb76cab6c9b6,0xc8e6c816c716c626c556,0xc496c236c086bfb6bec6,0xbdc6bcd6bc16ba16b8a6,0xb736b596b446b376b2a6,0xb1d6b106b036ae26ab26,0xaa56a926a6b6a5c6a4c6,0xa356a296a1d6a1269f36,0x9cc69bd69ae69a1698c6,0x97d695f6947693369236,0x91668e868d468c768b86,0x8a968816875686168556,0x8456838682b681b68076,0x7fa67ee67bb678d67806,0x77167616755674867406,0x727671f671266e866db6,0x6ce66c166b466a766816,0x657663f662165fd65f06,0x5e065be65a6659765886,0x57b656e6552653f65196,0x50d650164f664e264d06,0x4aa64946480647664676,0x458642f6423640f64036,0x3f563e963dd63cf63c06,0x3a26398638c6372635c6,0x350633c631f631363096,0x2e762cd62ac6297628f6,0x27a626b625a6252622c6,0x2226218620e620461fa6,0x1d461ab61a1618b617b6,0x163615961436126611c6,0x112610960f760e460c36,0xb3609d6089605560326,0x95ffa5feb5fc25fae5]) else (natLimbs [0xe03add3a,0xda8ad9cad86ad54ad29a,0xcf9acedace3acbdac90a,0xc72ac41ac39ac23ac0da,0xc05abd4abbcab8eab76a,0xb62ab58ab4eab44ab22a,0xaf6aadeaac4aaa5aa9ba,0xa79aa55aa3faa30aa21a,0xa17a9f4a9dca9c5a9a2a,0x981a977a967a95ea94ca,0x91ea8f7a8e7a8d6a8c5a,0x8a1a890a883a876a851a,0x844a833a822a809a7f8a,0x7eba7dea7c4a7aaa799a,0x788a764a753a739a72fa,0x70aa700a6e7a6d6a6c5a,0x6b4a6aaa6a0a696a68ca,0x678a667a656a645a634a,0x628a614a605a5eda5daa,0x5caa5b7a5a7a593a582a,0x573a560a54fa53fa528a,0x515a501a4f3a4e2a4d1a,0x4b9a4a1a490a483a476a,0x451a444a42aa410a3eba,0x3e1a3d4a3c7a3baa3ada,0x3a0a393a389a36fa365a,0x35ba33ea32ea321a30aa,0x2f5a2e1a2d4a2c7a2baa,0x2ada2a1a28da281a271a,0x264a257a247a238a224a,0x217a20ba1fea1eea1e1a,0x1d2a1c2a1aea1a2a195a,0x188a17ba16ea161a155a,0x149a13ea12fa124a115a,0x101a0f4a0e5a0d6a0c9a,0xbda0a9a09da087a07aa,0x6da05da049a030a023a,0x16a0099ff39fe69fca9,0xfb39f979f879f739f679,0xf5a9f4d9f359f1e9f119,0xeff9ee99ed19eb79eac9,0xe949e789e699e539e3f9,0xe299e159e0b9e019df79,0xded9de19dcd9dc19db39,0xda79d9b9d8d9d809d6c9,0xd629d569d4a9d3c9d309,0xd239d159d019cf59ceb9,0xce19cd79ccd9cc39cb99,0xcaf9ca69c999c909c839,0xc6f9c659c5b9c519c479,0xc3b9c279c1b9c0d9c019,0xbf59be79bda9bc69bbc9,0xbb09ba49b969b8a9b7d9,0xb6f9b5b9b4f9b459b3b9,0xb319b279b1d9b139b099,0xb009af39aea9add9ad19,0xab99a929a889a7e9a749,0xa609a549a409a349a269,0xa1a9a0e9a0099f199dd9,0x9d399c7999d997a996e9,0x9619953993f9933991c9,0x90798ec98ca98aa98959,0x880986a9860984898309,0x814980a980097f797e59,0x7cf97b4979e978a97809,0x776976c9745973997259,0x719970696fa96ee96e09,0x6d396bf96b596a9967d9,0x65e96529643963596299,0x61f960b95f395eb95d49,0x5c495bc95a4959a95909,0x5699543952b951395099,0x4ff94e894cb94ba94a29,0x498948194529448943e9,0x42b941e941593e893d89,0x3c793b693a9938f93829,0x37093669352934693179,0x2f292d392b992ac928d9,0x28092669259923a921f9,0x212920591e591d891ce9,0x1c491a091969189917c9,0x159913e9134912a910a9,0xef90cc90bf90b290a59,0x8290769062905690469,0x39902c901c90088fea8,0xfdd8fd18fb08f958f888,0xf718f4e8f328f1d8f0b8,0xeff8ee48ed78ebf8ea78,0xe868e7a8e6e8e638e4f8,0xe248e078df18dca8dbd8,0xdb08da38d8f8d838d6f8,0xd638d538d468d398d298,0xd1a8d088cfb8cef8cc88,0xcac8c9f8c908c808c6e8,0xc628c4a8c3d8c308c238,0xc058bf98bed8be28bd38,0xbb18b998b8c8b698b3d8,0xb308b238b168ae58ad98,0xac58ab98aa38a968a898,0xa798a658a388a2b8a1e8,0x9f889d889cb89a189778,0x9658959894c892e89218,0x90988f188c088b4889e8]))) else (if j<16 then (natLimbs [0x9bed9b4d,0x9a5d996d98cd980d96cd,0x960d952d946d93ad92cd,0x91dd90dd903d8f7d8ebd,0x8d8d8ccd8bfd8b1d8a1d,0x895d88bd881d877d86dd,0x863d859d84fd846d834d,0x81ed811d7fbd7f1d7d3d,0x7c9d7acd78ed75cd73ed,0x70ad6ecd6b5d689d663d,0x636d611d5ecd5c8d59fd,0x57cd568d54fd538d51ad,0x501d4d8d4a8d495d47bd,0x451d430d426d40dd3fad,0x3d0d3b5d39bd391d370d,0x34dd343d329d30ad300d,0x2f6d2ecd2cad2a9d284d,0x27ad270d266d252d246d,0x232d226d218d20cd200d,0x1f2d1e3d1d1d1c7d1bbd,0x19ad17fd173d166d158d,0x146d13ad122d10ed0f5d,0xd0d0b2d099d085d070d,0x66d04ed036d017d00dd,0x3cffacfe8cfd2cfb6c,0xfa0cf7bcf71cf67cf5dc,0xf49cf3dcf29cf1dcf0fc,0xf03cef7cee9cedccecac,0xec0ceb4ce89ce6bce5fc,0xe52ce44ce32ce26ce0ac,0xdf6cde2cdcecdadcd9ec,0xd88cd71cd67cd5dcd53c,0xd31cd27cd1dcd14cd07c,0xcfecce2ccd8ccb3cc8ec,0xc6acc3ccc32cc28cc1ec,0xc0acbfccbebcbd3cbaac,0xb9ecb8acb7ecb6ccb5ec,0xb52cb40cb34cb1fcb0ac,0xaf8caeacadbcad0cabdc,0xab3caa7ca77ca4eca2cc,0x9fcc9f0c9dec9d1c9c3c,0x9b8c9a1c98ec984c970c,0x956c931c903c8eec8d0c,0x8b6c8acc894c87cc84ac,0x838c826c816c803c7f1c,0x7dbc7b1c79bc77ec761c,0x74bc73cc70cc6fec6dbc,0x6ccc6bfc6a0c67ac64ec,0x62cc614c5e9c5cac5acc,0x590c571c55cc53fc530c,0x514c500c4e4c4c4c4b0c,0x491c47ec46bc43fc41cc,0x412c408c3dac3b1c398c,0x385c364c351c347c33dc,0x31ac2f7c2cec2a9c295c,0x277c25cc244c228c20cc,0x1f0c1cfc1b3c19ec187c,0x16bc145c129c117c101c,0xe5c0c5c0a7c082c069c,0x44c034c013bffebfddb,0xfc4bfa3bf88bf78bf57b,0xf42bf38bf2ebf01bee0b,0xed6beccbea7be8bbe77b,0xe6dbe63be59be34be28b,0xe14be08bdfabdeebde2b,0xdd4bdc7bdabbda1bd95b,0xd71bd5abd4ebd32bd0cb,0xd00bcf6bcdebcc0bca0b,0xc8abc82bc6cbc5cbc54b,0xc2fbc25bc1bbc11bbf9b,0xbefbbcabba4bb9abb80b,0xb70bb59bb44bb29bb1fb,0xb16bb09bb00bae0babeb,0xab4baaabaa0ba7aba6eb,0xa5aba4eba40ba34ba28b,0xa1aba0db9edb9e3b9d7b,0x9b8b9a3b997b983b966b,0x956b93ab91db901b8dcb,0x8c7b8bfb8a9b89ab892b,0x86fb865b85bb851b847b,0x83db833b80cb802b7edb,0x7deb7cab7b2b796b78cb,0x783b776b75ab73ab724b,0x70eb6e1b6d2b6c3b69cb,0x692b688b662b64eb642b,0x62eb622b614b608b5fcb,0x5deb5b7b592b572b556b,0x52eb507b4fbb4d7b4bab,0x4aeb4a1b493b472b45eb,0x43bb425b408b3f1b3dbb,0x3c4b3b0b395b381b363b,0x340b32ab30cb2f3b2d0b,0x2b1b2a7b28fb27bb271b,0x25bb231b205b1efb1d5b,0x1aeb196b186b167b157b,0x147b127b10fb0f2b0e8b,0xc8b0b8b0afb08fb086b,0x79b060b044b02bb01bb,0xaff1afcfafb9afa9a,0xf8baf73af5daf4faf45a,0xf13aee0aed6aec7aeb8a,0xe8dae81ae6dae61ae4ea,0xe42ae36ae28ae19ae0fa]) else (if j<17 then (natLimbs [0x75fe117f,0xa00d68c22ff6acb5fe11,0x7fa00d68c22ff6acbdfc,0xa9e26cb3f1c8c3e170d6,0xd9fef7ba17be7f665973,0xfb33995bbfca085167ef,0xe3f13673384bfd006b30,0x4bfd006b32bc9191b90c,0xe372f0b85cf4b0559678,0x6aa2c30bbd382a192de1,0x415665ee3334e8ee461f,0xb852b34bd90acd2f64b,0x791b5c253d5b5342d5b5,0xd9921feada9a169eada9,0xa16536b069ff401aca9f,0xf401aca0d3d73c85069e,0xb9e42b3834f5cf218bd8,0xae596dcbc2e127007445,0x581d135e2b0588517fe2,0xe000621a702551556074,0x486177a705431bfd7170,0x310eab03a20b5f8035,0xaab03a20bdf60350b3f,0x803c8a3f5801e471fac0,0xf23cfe00f22cfe00f22,0x97c39300059a2bfc22ff,0x401ad1845f2dacb5fe11,0x7fa00d68c22f96d651f9,0xb4e8dc71b9785c34726,0xcb26dd894e522dbbe459,0x54abf8b4e8b6ff2c8ae4,0x2c7c4d965e3b58bc2472,0xd072cb2f2d8023721e39,0x721a6597964411b90f0c,0x2ef4e0a862f53ec997eb,0x8849d1d7eb8849d1ddfe,0xf815c85176d52121d1bb,0x2d214da3463a42aba36f,0x63a4361d2e4b6140ef8,0x78150a5743e188435301,0xdf0f02a140efe7932140,0xefe79321478da18f1b43,0xe4f3cb6b2ac49d13a116,0x3e8458ecf53905a407e2,0x37211093a201f38a7291,0x534220a4810280853180,0x449464aaa4ef9b484b88,0x6ca25090c4d1c2134080,0x4f0bf6202ccb123204b1,0x8a614a98ca878bd876ab,0xa5aa888c09c7aa0015b6,0x72546084cf849100cd26,0xa041de3b1c328255012e,0xa789da78b224e0a29342,0x2d51582805011c8e212a,0xbc25312b327c1e07a97,0x2aca7476a78664d91989,0x443125090a25e9081d90,0x4204967492e32902d2b4,0xc9b1910f806219c45713,0xa2f1206718870b2494a4,0x6fe805088a8131e2a125,0x32309a8980475894929d,0x42106471b669242c4495,0xa4d8e28c95a552824035,0xe428b659a986b0ae441b,0x2831aa49a12249c2788c,0x223154760641f0ba3000,0x135056ac04290952a3a6,0x655a42a5a34430463a88,0xa821b46709a2294ca992,0xc1a1bc1c91a008e463ab,0x664342c40aa79523038,0x670560190284a3223a0,0xa398c02052a3a406a518,0x46d8341b94071946968c,0x68b80e300f8159163597,0x2303c08390e039404780,0x90140ae29de28ae266e,0x246e235e224e200e1e0e,0x1cde1bae1a1e18ee17de,0x16ce153e142e12fe11ce,0xf8e0d4e0cae0c0e09be,0x77e064e051e038e025e,0x1be011dff7dfeddfdcd,0xfc3df9fdf8edf84df7ad,0xf55df4bdf32df19df08d,0xef7deeddee3ded9decfd,0xebbdeaade97de7ede6dd,0xe61de4dde3ade22de0fd,0xdffdde1ddc9ddb6dd95d,0xd81dd70dd61dd4edd36d,0xd23dd0cdcf9dce2dcd4d,0xcc3dcb2dc9adc82dc71d,0xc59dc47dc31dc13dbf2d,0xbe2dbd5dbb9dba3db8dd,0xb76db62db58db4edb44d,0xb3adb2edb1adb0edb00d,0xaf4dae8dadadacddabad,0xab0daa4da98da8ada7ed,0xa71da63da50da44da3ad,0xa30da26da1cda12da08d,0x9fed9f5d9e8d9dfd9d2d]) else (natLimbs [0x4cb14e1c,0xa6ed362856f4e9191bd3,0xa4642303a2cfed23267f,0x69190acce147b85ebc11,0x8386185059a6f7b8084a,0x5286185059a6f0ad0005,0x280debc1a78f90e97a4f,0x5a4cb887518bfd04e88,0xe8647ba09586089c567c,0x44281dfba0ebf314b860,0x89953a784d41cff09d53,0x99b9ddd11d0b467f4e24,0x2c38147b3e22121cde95,0x981e98ec28a0f098c31,0x11de16c873ba83533657,0xc53223d1ae50a862e915,0xce966a5d9aa76b9a445a,0x1c783870e1c1e3d8aa86,0x1702a709c9b43e314d98,0xa286e2cddc855283e6dd,0xe1950c0c3b7eaa15af75,0x2e1496969a26c50c254f,0x2fda412a7840ca55357e,0x9d2320197a5d6c753053,0xd17a61e6727e29b25126,0xe88f43f195252c3c3c2,0xca1810c2f9eb9aa339b1,0xaf4c2cf42cafa2452ff,0x4cc2d33101eb77c06543,0x8fd7d122877f92a36cca,0x46ef29a3361e75c9e246,0x6711b06ef92465a90d27,0x62a8b4c80c1e8f019511,0x5e7d31e7f87cc68662e1,0xf170cb92e0d5964f44ad,0x5496784b54a400bb6cf0,0x9350a6a121e259f2914f,0x8648521dcea23b9d45a7,0xc76a3130b6d1bbe6d944,0x1436bffcb3890a6f4719,0x8437a38cc24d73446f36,0xd484379b6a427b9ba41e,0xb37cb23a169c735d09a7,0xc76a3943811e1250e0c6,0xe85d41f62d7e006bb06d,0xd15a83076f6790d2dbf6,0x6787da522205d505106e,0x15f6a67175413bc6d83d,0x5228038b287e2aa9d1eb,0xa4783d7cc3e6450cef9b,0x651050dafff2d2042db8,0x9bedf69021e3847c1a99,0xa3877d14b303c92d0a85,0xc75550607b5a8a5528d4,0xbba8ed275737b00f5d89,0xb62ae5d24b92d831bab,0xca35737e20c6c343a3cf,0x1063a432bd78763db0da,0xfa690f294353d1174a4d,0xa1cefb96d5a0d4d874b9,0x2d85f1b9b82131f0cb11,0x42f35f5ca50b642094ff,0x8837d9f6a6ab2187020f,0x3874103e50fafa45010a,0x8e528916ee0f980d743c,0x463e1662846794c97794,0x361fcdcf180a93b7f6e7,0x8c0592823f4c7b7c4dcf,0x180a94dda984a9980efb,0x71804687c7f99d358980,0x2345b700f481333bbe,0xdd6a84dbe26e78c054ad,0xbe26e78c054adbe26e78,0xc054adbe26e78c054a05,0xbfc5d150ac78550aa4db,0xe26e78c054a05bfc5c1d,0xbb7f6e78c0592b2986c,0x7db67095336df106678c,0x54ba3c9051edf1373c6,0x2a52de1542a90bd34c7,0xdb35309533ade1503a90,0xbc3cc7db35309533e530,0xd8e6f24147e77c830857,0xf5d1ae5295fd746b94ae,0x772d509ddfdfcc98dfe8,0x359b1bfd006b367fd8e,0xacb372dcbc2e176643a2,0xcf21d458fd451cccbd7c,0xc874616be9ae42917fa0,0xd6622ff401accce1c44,0x6e43328c3e170bdf3d2c,0x8d669e9b514117cc4b42,0xa4b4d51acc8822f9b90a,0x1cb5126cb3b26e5e170a,0x26793c84f61f0b84f61f,0xb84c7b08bc21ad87a9a,0x17d87a9a125fd87a9a14,0xd6c3d4d0b0cdac1b7fa0,0xd656ff401aca1fb1acb,0x2db87c2e12743688cf04,0x168407c6125a167436a2,0xb3c105a119e082d08cf0,0x4168416bc5672173db2c])))) else (if j<21 then (if j<19 then (natLimbs [0x9fb15584,0xf64a3069c6c58928c1a7,0x1b101d0b1f104074265b,0x8ad09ae20a413a28d38d,0x893e8b1d181451ada16b,0xda0a5c1883d7b4139d54,0x49926c6bf9390a7a3969,0xd6592a31b1a174eb2ca5,0xa7596403a15b83106074,0x2d7b410b4e20f6822e06,0xae8a24e362efa7c1cccd,0x56149478c44c19dd09dd,0xc25c00b4289df052fa8,0x213be0a5f2a3a105fc3a,0xc6eda2eb174518b278d,0x184b3ee88013bd89efa2,0x8a5c8893091a6c4a7a17,0x3d3a0cd2fa9130a5a4a9,0xb253b1583cad8a463c88,0x5d3889b2d7a464fd412d,0xa113f504ee06b889b22f,0xe4e429f2447cc4b3297a,0x8c2d99923f332cb1f332,0xc838dc88cf805a1071b4,0x367c620cdc3106d8654d,0x932b624ff9c016668fc0,0x24d979a9d364cb43adb0,0x40d0bd1e49b247e24d90,0xee84ee848bf807333611,0x7f006b35bda0a0ef8217,0xc585424bd9541d0a745d,0x52f8a347a343b0877dd1,0x65a124eb6353f1c51cf5,0x27a2769b137a26c78c89,0x834965d6c83c6b882f47,0x6f024d919e8d569a0c30,0x2477d56a3860d8436121,0xbe089ae9e109457e7e84,0xb21b21d1004f84b21f7e,0xa5701950d6436fd4bcc2,0x174fc3b55664d12fe2c0,0xa3221b70bd58a34bf939,0x100086aa67bc3692af1e,0x482932db27be0a5f18d8,0x5b71cb1b4805d47fba4b,0x7f2a836e5edcb53377a6,0x28ffbb5a74cd9f5e0cd6,0x1d9d0f180eb48027c177,0xe2e308f6683e23392d4a,0xf3226c50a1b8ac2bb2a,0x8a3feeb8ad332bdbe1c5,0x506c3f1f945ab208bee9,0xd9702a80ee4a538de57,0xaa5217b6ad8ca5ed08b6,0x3317c6045b19c1fd6e09,0x42d9097b6a0814cf97b2,0x41805d4c5edab632b53a,0x634af341d952bcd07654,0xaf341d941eed08ad0ca8,0x627bad2a74cdd5e0cdb2,0xf76b066d988f3804b352,0xbdcce68d9abe70667029,0x6148cc88d50c2da59999,0x2086a2b9998a2866fd23,0xa02660efdbe49198bf5a,0x7448cd1758511abcfa63,0x2ffcf7404cc1f2204ca1,0x957b37e2c17d67d9b30f,0x680e84a5a7ff86b84486,0x141f298890ccdf78a32e,0x6b1c9195b4fe2465f70a,0xd7b85cb2f696aa940ba8,0xfe8f3d3167a621ba1d02,0x6ecc21d911d9101c7e51,0xface8987aff523800a19,0x4d2e012914d2e012926e,0x475a31be0804a41be080,0x4a480e1b6c90f9a87629,0xceffa542a17de0aaa84,0xe86fa482a961d4cf8761,0x55c52fc03c521e1c1b2d,0x84bbabca3953f39e4b61,0x8dcb93ad82185a81e79a,0x84b6205a81b724d4e620,0x1e7f096c2ed14ce6a4f3,0x6a9781a6a6b45d9fa542,0xd93205df034d4f64389b,0x73d1aee66545626c1cf,0x46ba173b14b7954526c6,0xd474866e084c7c2cc508,0xcfa7067a0c306c21b0fb,0x1136c263f849962d436a,0xea08b9c16a0c4bfb0df,0xccd41785f03c36a08a8d,0xb07cff84c909e7e0348a,0x4b21b21e606c86c87567,0x6c1e5f1a7e288a664fd3,0x1872bc1a99aba622f488,0xfc5332bca43031d21e5e,0x35ba5f78663d1b51c7bf,0x8b46ecdeca6f00c51438,0x3e6b9cccca87a6a82a6a,0x828a0d143fe575401435]) else (if j<20 then (natLimbs [0xb5308971,0x2893d18a9f850b16886e,0xb43d6843d75cc9199604,0xb026782c8890a3a88728,0x23a88660527423033813,0x981db815811815357000,0x90b25da68ce056e05cc0,0xe6a16a0e3b2224205d4a,0x21ba344aeba41f1da896,0x4b025812c096049fab2,0x465cff5856b246758107,0x562f7cca8890b5686710,0x97ea21990990b017640d,0x308686cee9216dc0d5a1,0x9a0811e0b1c0c6857387,0x1907858e1057382b02cf,0xd75e40119c7510d604ac,0xd581b73cb992334a08e,0xa2198149d08c0ce04e60,0x71f8c4b02302d7d3b650,0x90faf25db5d6431c0a,0xdc0b981ca0ac08021603,0x8400b02cfd75e4919960,0x4b025812c09604af4782,0x242db369e0890cd86ac7,0x9a61ab215e06cd522c0a,0x710906ff1a84896163a7,0x34e05604b0287e3a83c,0x750597fa18cd2190990b,0x116582cd1895f145a98,0x557ea0b7010c027806f0,0xe5fe528010b283b8086,0xc05ec0a01a812c072508,0x368726400980a7e80440,0xef18d40a9ca0b3e480c9,0x282010be464109197831,0x86d4cc1960bb440155da,0x2bb42fbc1001bf880029,0x200802008021bf8800,0x2929f7708010a0148d74,0x56383c781440158c7455,0x1563a34050100f4ac41c,0x1895f60650937438f041,0x4783153fc285a3e143d8,0x5a3af840f5d4b80333c0,0x3780727832000a5dc043,0x941dc0436020f8c4806a,0x5de2d40ca0ffb890217,0x3e480c89f4c630081f16,0xac821580934fd07e400c,0xe4d35230b21940a4a12c,0x62ff8c8142ca0e3ca00,0x4213e9058eba41e3ae90,0x637468b5ccc83e3b5173,0x5c13ba3e6b84e6b8243f,0x78e348271f1a3cba1482,0xf447bc1cb80d86924d50,0xbba9002cf0063c608200,0xb7c043a7f701d0021b3f,0xd790ec019f7c043cba08,0xfa3e7cc17be684008594,0xdbc203a16a175a8e63c3,0x9384f30cbc1880295960,0x1c343edc335235620746,0xe4843d1a03d9314dd087,0x6267a41942007a56277,0xda08024febafa400cfb8,0x86013c0378064e4f294,0x86941dc043602f6050,0xd409603928401301457,0xb74e400cf15e9c3bc665,0x217a328317c22202165,0x4022f062dc9f088018c,0x61e0c00000e84039eecc,0xc008600802cf0063364,0xbb46004327f5d6580330,0x4010059e00c601353fa,0xc2b858034d5deb988002,0x98af88851804ee9a0211,0x42e9b425303df1e00c8c,0xfcb41c1a12de50946da5,0xac6740e8a9c095e074b5,0x20053085c46ee2d49110,0xb1c193121494e069c080,0x40173682e6d04e7d8c74,0x6d7b18e8d0e74d63a4c1,0x4e895e6ccce11ef600e8,0xd0140403d2b107062f6e,0xec0ca15df6824f4d31f6,0xbd31a7a698fb5e98e6b2,0x1800027a698f9e0e834d,0x34c7d4c363a43d4d34c8,0x9a698c0130f31f7a61e6,0x400ef4c3cc94853d34c7,0x3542007ba1a783a0f9e0,0xe834d34c7d4c3639f359,0x100003a9a699130f31f7,0xa61e644c3cc60001de98,0x79923a6c1e65a3ee4927,0x214f51c5fef0e84e64e2,0xee113cd31c74c93ccab9,0xea1e7ff44a9945e0c3a1,0x3bf00a34cc4ede8caa17]) else (natLimbs [0xc4485581,0x2c096043a8872823a886,0x60527423033813981db8,0x10f98960460528be0012,0x1721a4e8ce056e05cc0c,0x3e62d410f24635812c09,0x6059fc9232190990b01b,0x7036d99b2420467b1ac0,0x933979232e17c7f79233,0x2c09604b02c5df9c7022,0x43ca08ea219816bd1043,0x3181b981c7e3162efca,0xa0ba1960430382ffc011,0x9506b7b210e040a7f368,0x242839ff30090a1f316a,0xac0a4b1c4a358137923,0x1b79231e8c25f5c21298,0xc851fa8247ea0980979a,0x31c3b6ec85b50911606a,0x95b0aafd41432410fa88,0x7afb66c00850080200b7,0x10e5077010d80bd8140,0x3502580d6829d31004c0,0x5293e2002172b3f51a81,0x2d056034e98ac85bc018,0xc0200802cf9600c880a0,0x2015a0e15eac10951cac,0x601073a79003323868e9,0x8010c01004016e021ca0,0xee021b017b02806a04b0,0x1c9424e98802602a7e82,0x7c4004329c8b38194aa0,0x4b41580d3a62b2100b8e,0x34588a9e0c4e6438d26a,0xecd87b1c3624cb838499,0x70601678031e780318a9,0x2f07f8010c80a0201e95,0x8b0cf6ea8086272790b2,0x8577da0a5ed9b0021402,0xa1db360042ee021ca0,0xee021b01572624034035,0x80e4a10048064f880084,0x6785906a054c23580f32,0x6294157e6c0084dbe144,0x9b838507b642a9226c30,0xa565610056fca3002143,0x9e3c01940200b3c018f3,0xc018c02cb98cd1b6dc78,0x32e9a147820802405b6,0xb136d6200c3078e2f401,0xf4dde3d00432d066e84,0xf08b7c043cbf6898f851,0x6d1b81da42a9b6cd63e1,0x48841e8a2fb44a35e376,0xa451af1bb5265a14d19b,0xb60a181efac6cc81dd53,0xf21338063a7a13326c22,0x7fd251c85f051b49730e,0x5cb3707217c10f509604,0xb026feb8fc48ccb02581,0x2c0bbff12322c0a1d3b8,0x3874ee0c2c9a2cdc1e98,0x98507f09463396c219cb,0x61559345b4115cb61680,0x7d13527a222931e6a4ad,0x87ae251138127d560f18,0x12d74264d285341c7c08,0x8353768a3c8b4fc9f554,0x8b9a131fe38a313faa28,0xcbdc09934a14d071f212,0xce6270a683cc1c70635,0xaff448c35afe0c11d5f7,0x2a0faac58393095f72a0,0xf5eed419bfc441cdc025,0x193812f0622703e73511,0x1b3cd4777368a50f8a28,0x42f26d8e50f92084266d,0x5c1938107e2424206b62,0x23c2128c8f084a397924,0xd58224391e1094601005,0x3e6ff602303ec004211e,0x1094647842519bf17822,0x4291e109460100419658,0x3283ec00420ea21ac09,0x604b02ee1e648cb2823a,0x88660527423033813981,0xdb81b32258118133e001,0x211093a23815b8173039,0x415811be9040017528b1,0xc0807bfa88908b025812,0xc09bc918d605efea2242,0x6f57d44558135f945568,0x7ba312c08c84c8580db8,0x16024c81a6107510d604,0xb025816be4c8890b2823,0xa8866052742303381398,0x1db81539144b023025f8,0x11126f944702b702e607,0x282b0202bdd060171166,0xe08001fdc084a45812c0,0x9604b025812c0a13eb24,0x655814acd6135d0ac096,0x4642642c06dc0b01168]))) else (if j<22 then (natLimbs [283177124,0xeb2194087a84361095c,0x1ec02981e16a2464303c,0x2d8444043ca080477c60,0xa0523b8fd88c82184c8c,0xa38beaac258053004c0,0x745301d10067d7ed6e00,0x19f5407091f455140086,0xcf0063c60820080200ab,0x8cb0065743bb840086ce,0x1463478120d0ff8b5180,0x5564e40525d43b8b5260,0xbe874e069c08050fe100,0x210b3b58fb36b1dd8a31,0x9a41781d142203374201,0xe958adf8464c208666af,0x60650b3743234291a109,0xf91885248d09604b0213,0xc8842522c0a46852342c,0xfc0b1c8d09604b022fc9,0x18cbf246391a148d084f,0xc8c429246851f8031804,0x279d000a400b3f02c723,0x4291a148d08020080200,0x948d0e4685234291a148,0xd0a50548d0ce9169e651,0x48e43de42d1c875b83e8,0x30523423a452390e1783,0xbc8447328b4721fa0c10,0x6c3234291a107c0b187c,0xb1c8d09604b0213c884,0x2522c0a3f00638fc018c,0x4f3a00148017587ac2b0,0x25812c096040147e00c6,0x100557510a3adc11a0f,0x4b7a2fb3510ea21ac096,0x4b025814a08ea219814,0x9d08c0ce04e6076e061b,0xa0960460430393a13815,0xb81730386e82d415812c,0x9604b02581190990b01,0xb702c06dc08ea21ac095,0x81ab035814a08ea21981,0x452744303181b981c7e3,0x107c318d604303181dbd,0x904702d7cc4830b8945b,0xfc6888e6070dd05a82b0,0x25813792319dc4a25814,0x70c48fd413dcdd143db5,0x6c04bcd18d7ee7112dc,0xabf5050c9043ea21ee0,0x2180401004014a0ee021,0xb017b02806a04b01ad06,0x9aa0802602403f605409,0x682b01d3541590804010,0x40100480a02015a0805,0x683b8086010040100528,0x3b8086c05ec0a01a812c,0x6b41a6a8200980900fd,0x815025a0ac074d505642,0x1004010040120280805,0x682015a0a01f78031ebc,0x19400850080200b7010e,0x5077010d80bd81403502,0x580e4a153541004c056f,0x77c40042adedc0ca4502,0x5a0ac074d505642bf010,0xf8e3456c71e0f43bc71a,0x47624cb84cbed1431e08,0x8f1a200b3c018f3c018e,0xa5c01910140403d2b12f,0x3086ce0ca0ddf682dc04,0x3008020091f94a0042ca,0xee021b0107c62403502,0x580d683cc504013016df,0xb2100052edfd3ea35029,0x284b01ca08054d50453c,0x184011b830ba704033c0,0x18c0200bda7460042bdf,0x3a001499e00c79e00c60,0x100572570b2f2814713c,0x103c0a20080e0511b0cd,0xfec2286405010e0c4b41,0xcbd8ce0f4a1a6e8417,0x820bc15817b88906b02b,0xc48c023e0244038b66af,0xa0014dd722edca4dbf7b,0x9465f9231ac0b3979232,0x2c08bf2463581672f246,0x45fea888b02581207f92,0x322c0802008398fc0194,0x25812c09325f9232afe,0x54440080281bc0084dfd,0x80891dfbc9195604b025,0x8125bf124659411d4433,0x293a11819c09cc0e3f1,0x8a23c3e645811810be00,0x1210d6f6419c0b0d6d16,0x3f980484674e483f7241,0x7cc5a82ef1120d604de,0x48c6de48c7ef2c448432,0x13216022cb040e4db6a1,0x219dea5706afd410bb60]) else (if j<23 then (natLimbs [0x7382c707,0x39c21381d2e6898dcd10,0x4010058f8e004220280,0x80568201113f28300b3c,0xf1e00cbb7a94c9a40bc1,0x949a4b7e11d300218020,0x802dc0432d867284dd3,0x8c76fc23a4585941dc04,0x3602eed8bd81403df909,0x40b7c087be043eed8960,0x39285484bd31004c05af,0xb686773b0c0e4f880085,0x8367032935f6d1ce69a1,0x940bbb625a0ac0748438,0x53197a6200b9ce09106b,0x830be901ad203dd37962,0x70ccdd821bac268d5f73,0x8300b3c018e3bc18facd,0x540f000a6ec98bb2629b,0xa10e0c5d2b12f3087cbb,0xc85e9433bed0594cd5a3,0xca66ad1d593444e053cb,0x4fbd5499f18197f6e450,0x9a50a6835ad40f0dccb6,0x3e6a4d793eab428637d2,0xc76114f528b6e37a1975,0x2fdfe38a38d13930cad8,0xc9932f99751cfa50ecee,0x29464e059f8360cbc18a,0xc49a8f0fd28e8c32d8a,0x974b361973622e6c4cfc,0x90952d0c649d2b290020,0x9507c8ec0086d7568e0,0x42d65cd8cb9b1070546,0xd94b9b1004013be6c008,0x4074f801085f7a429266,0x2fbd2d932969b119ff49,0x47ad9560dbf098dbd201,0x901b95e0dde88a0dde0a,0x1088e1d5060d782fb93,0x448e1d507479103ad233,0xec541862c5e64d133ec5,0x41c4e40c61dae89586f7,0x6b502a485dc41bddad60,0x2908e851bb0550968b82,0x703714243a520c1c11c,0x109545568e970554f915,0x9ad582008024747c680,0x4374ba401940200b3f4,0x7e00cabf98089b808601,0x40143ca50021650770,0x10d80bd81403502580d6,0x82963f488013011bfc40,0x421dfea2502b7a7283b,0x7e62202165040222f063,0x4b93e117dc8c8210da38,0x200868e0bce8401ccee0,0x1480100401678031804,0xe677000a466ee1002140,0x297b360f4e850e0512f0,0x10fde1141a02015a0804,0xdec0ca122dfd00650080,0x20081c1940085941dc04,0x3602f60500d4096035a0,0x8bfd0142004c05dfc801,0x90dfb04a054e5059f240,0x64dba197c00834e99832,0x73f20418bc98902175e9,0x4004fa4163810037e38,0x1080100401004010050,0xfba10021402e7cc155a1,0x2f0620f0063153e28340,0x402b4187460836748328,0x4c7820b8c0a2a60245a3,0x14313812703a93e50021,0x4020085c1940085dc043,0x941dc043602f60500d40,0x871f284537f8c4810b9f,0x9f24065674c8c8497c00,0x8327c1c32085d64fc481,0xac046ff10010877c0ca,0x35025a0ac06195b0a65c,0xfa6207f2801090d1c161,0xcc468eee8d11b470407d,0xa8b9ae091f35c1f35c13,0x5f8e346c41dc4692891a,0x2c9f1230e148f854634c,0x4690ae977518059e00c7,0x8c104016f80879ffc1d8,0x334bcf03a00436f8086,0xd9b41fbc384008525bb,0xc21ba14b0bad47a74330,0x841e1e00c84b6b85f108,0x7a3407dc0e8a126e8402,0x8e906508015a0d29af0b,0xee2da8e976d85a7436f4,0x760d1c0eb978bb08568d,0x179d0f1e3cd47e107843,0x765136c20123e8abe100,0x10eaf1f303e0021c0278,0x6f00f97794a00434a0e,0xe021b0107c6240350258,0xe4a1004c040f0b69100]) else (natLimbs [0xb9b1173621bd,0x4aca47784998491a148,0xd086fc8c4291de564210,0xb9b117362acb9b197362,0x91a148d0b3f02c723422,0xe6c45cd886f412b2900e,0x752b290020086f3a0014,0x8c7a6001485cd88b9b15,0x65cd8cb9b10040147e00,0xc60148d0b3f02c637e46,0x21492342008021bce800,0x520059f8163cfc0b1c8d,0xa46840100401004a468,0x72342952863b90c291a1,0x4a0a91a1c8e43d3cca29,0x1c87bc855784651d5e85,0x168e43a7dc2642361b14,0x8d08e9148e4313cfa291,0xc8647328b4721b65c630,0xd86468523420f81630f8,0x16391a151ec5117ac5d4,0xdd11dec31462fe0d084a,0xdc11a0c5c0851b3f104b,0x91a189d0a2dc04300802,0x802941dc043602f605,0xd4096035a0e7a62009,0x80900fd815025a0ac079,0xe98ac840200802008024,0x50100ad0402b41dc043,0x9e01bc0300a5077010,0xd80bd81403502580e4a1,0x1d91004c048061f18940,0x9682b019d91590804010,0x40100480a0201e95897,0x98435a0bbed040151e00,0x146016dc0028c4f60aa3,0xfa14601ef2a9bef4a4a3,0x11b043fb3ca87993b6b0,0xfdc5a21fd9e54381e1e4,0x5855291e8eb55480fbb6,0x228a86efc424d336f331,0x4d51d80bec2a9300e1f9,0xab0a272e482908bd8ba4,0x5ec7bb9b09413d7a3acb,0x9b181e2a92b2955fe486,0xd26618b9b147e00c78f5,0x68e0042b26f0021002ac,0xb9b1973624c870546d9c,0x573da247e00c601326f0,0x2101d3e00420051f803,0x1e78f00640080200b3d8,0xf006507e8004262d9b00,0x2140200802dc043941dc,0x43602f60500d4096039,0x2849d31004c044f88008,0x46785906a04b41580d3a,0x62b216f0063e73825739,0xc185d6b8e692329db640,0x739c1d89c11bce0802cf,0x63cf0063cf9600c880,0xa0201e95897984307272,0x8377da0ac8e98010a010,0x4016e021ca0ee021b01,0x7b02806a04b01ad053a6,0x200980a4f26100052c9e,0xcfd46a04b41580d3a62b,0x21b7c0083e7382e7382e]))))))
def g63H7 (j : Nat) : Nat := if 6 ≤ j then 0 else (if j<3 then (if j<1 then (natLimbs [343049027,0x4af700dda186b46afe0,0x41ac0bf1ae4705993097,0x8c15ee1411925d015480,0xa12f68077000d7d1a,0xd3062c4686614020360b,0x54784c490b3cc59f000,0x1c62c71340000000000,0x4510a18d20087b060f44,0x8394de701ba20d240000,0x30f8b002a817d1408bc1,0x83454bb09580000f196,0x4113360709c2b1b44361,0x1d0403ff123c60bd8000,0x91a23064e10b8a43bc3,0xeff821b81ac78261d44,0xac857220fb0015a00002,0xc2ccb0a3000eae184000,0x405dc0000000018376,0xb0c4e86ddf02800000f1,0x110051df477400000000,0x2019370e9ec65d354958,0x6870000041549aa8b064,0x501085c538f17bc75cac,0x9cd413d30eae4476313,0x57443b605cc000000000,0xc53490bb64274318ec00,0x919d4060ea10450027,0xc0153833ab118a80dc21,0x348c40f00000000050a4,0x3447c00001803f914334,0x207a023b0119a08dd42b,0x350b4004a22038285c28,0x13c4037a20dd3c19031b,0xd40000018294186c17de,0x46b5f0aa4056a70b2043,0x86d127782b010d4d0081,0x220b01383a0681fc074,0xdc0500080105201e5380,0x1b000004360440cc00,0x278000160009c0ca004,0x2c5d80200010c118010,0x60300a9fe1a40301a02,0x2d090201e0040e830,0x8e30360bc201ed14a3d8,0x1a8f901c0e09201a0140,0x2802f0505980901200,0xc004210090ac0e0f5861,0x11c0001e0000000dc280,0x1f0000840003a3a012c0,0xc80000421c0900e0961b,0x8050090682d000802052,0x4241a02800623c100390,0x40200880e13a0340000,0x4c0080f0cf01643800,0x2503e04c0281002c0e0,0xb8500ccbb0050000040,0x6c109910740100187605,0x80502480407a00001001,0x40000303d0800100a8,0x240040901600e0486,0xd80900a0fc1c80808803,0x710a07c0b800821000,0x3ec150020d61244882d0,0x80d80b8050001ac7980,0x703009c0380100e0a418,0x50a40240800a000018,0x1f83b0040540f0030620,0x70018000000440280400,0x20004102c00202000000,0x40040c800042064038,0x1701a004218760003740,0x383c0100640397702448,0x87805402647016806074,0xd81085e10a0800607b0,0x8018040180000381,0xa00e0400080000021008,0x8d400a01c0100100e0a0,0x1802d0001240e81d0100,0x10060040120101902b00,0x60140010100e40000b,0x2c4a4018010000ac4e0,0x1004010038000120381,0xa86b0120388500200001,0x880000000803802000,0x6872074098060030,0x5a01c2680708e0200680,0xd1ca0000f80203a0001e,0x8010281ec0500014c000,0x305302e0a40000a0040,0x48008000020540203800,0xa0740601100607801858,0x7e054030000045d0000,0x201e090160050180f00,0x483a00a1500081f06600,0x1380401600c0200a020,0x5400848004000210040,0x14000010000480384,0x90060f40280501200407,0x8330342a0268da010014,0xf0001000300a0020,0x682f81e0640040480700,0x140201f00004c04800]) else (if j<2 then (natLimbs [0x4490148b,0x7c1b0017e2c0e3e02029,0x15c114b6c6e500f96805,0x8310e8012e0000046264,0x86886e4d08a7466d000,0xc357f0ea1d1fdb1ae6,0x860b00000c1e03105140,0x73a105bc693f0e24c31a,0x31a304601b13e6434a10,0x798000061114017f0000,0x3819460c38c0fa41a0c0,0x61255d52c60cc2416,0xeb189fc165402880000f,0x14746c061198832861a,0x13419dd0ba2006da12bd,0x467ef0bf155602488d80,0x7160e08c4d3c12cb816d,0xf0ff7c0f40000182e78a,0xe5a0176517ad4692c47a,0x4057d5ae2ec344905418,0x539d162fc097d1517c44,0xcd1854041d702874523e,0x57c2f2000000650d02,0x8f82d73128586511091a,0xc478a08bc865b0000345,0xa55da0a4443b47ca4532,0x3c0b6817ea845b21,0x68013b4061d0611308b,0x1c197601a8c17ee0b4c0,0x628e08e186e9f1874000,0x6055744de001a20004d,0x15f80000e0271041c717,0x98c56e30458c64890b65,0x8479701d7c12861b0606,0xd0f4430000051ac00000,0xa18bdc03260a09453a30,0x6fa05fbb0219c2fe8185,0xf46b6f004b525bd02b8d,0x1ec40b5bb67cb1b2146a,0x920191827b80787c27c0,0x16308036d05ab83ba34a,0xf10307a0234039210f3c,0x9034b920244423c6,0xb8c086486dcb48d98300,0xb0baf051af122c4352c0,0xc78c069000038529300f,0x4038cc08c6c00640b470,0x162010cd84bc41afb06b,0x4106ff03af91174c5564,0xc5701ff910e2c2f1a0e,0xc6c698b09bc0567f00ee,0x45b820c5a0249348ed91,0xe0910acc35a31063c649,0x8100d85e7502b0000010,0x458641c0080015b9175,0xc821e21b3c840740a4fc,0x6389070346a390317110,0x3c1279c6c34494b4606d,0x5a082b8e18880000302,0xd4014f51613c0da9483d,0x152e10ca842a6b10d542,0x6e30d030309a1090406b,0xf0f07423ea0b4b419c61,0x592c69a20325c1d770b0,0xac16b4039681f9801854,0xe7b0b3441bc215b5410,0x1e4797439f20e68c0780,0x1239c54e412b4046520d,0xf38265d15800000a0c30,0xc14400d6342f5d03ed46,0x6a017cf84ce516f48408,0xa1a9dc6baa018e059b00,0xb78045390e104502b495,0xc8057000038550817400,0x506a1c19fa40f0834,0x5000030215508ac05fd6,0x1392424fc0d3b4524000,0x3c4bf202b704ed00003,0x1e802d180eba04e891,0xb631295431f70fc7c2ca,0x90b000525a135a415d64,0x8b0035c303cf44747000,0xb05740000202ae604fb4,0xf8a0ab201275084bc48,0xaa1573865ff128f06143,0x11e455860e2bc68090f,0x62c681618fc4263f0e2c,0x831b40dcd43dc017c280,0x2d60e000000201eb44f5,0x812db42b5815fec5c054,0x7e34666817770472a146,0xc869f0000341b2000ac0,0x30117425c00003417,0x5115c3405a3121cc2164,0xc62c11160829c4bb710,0xd2c590000038639b013d,0x886058643a20020800,0x284d700003853e,0xa1b1881b771484809460,0x8d486319055c00000000,0x40cd1c6a051b684,0x9531a4084a8710fa810,0xa514ef028d000008436d]) else (natLimbs [0x803b3858,0x32041e449ca07208065e,0x10fd8211a06db8052805,0x9dc6957005e817990cff,0x41f1c123140c2a0a64c1,0x5119b1854dc05f40000,0xa0d1bc3a900003d27d60,0x7e181ad1107dc36f40d0,0x7d36b70259c4f34127e1,0x362e4918c2044067b054,0x347380000000004019a,0xf6d4677c05c391cf709,0xb18390f071f42fb41547,0x439d50462459c901c303,0xc090aae4699412e100e6,0x102a80f0f0e3c000015,0x4a842b421712800e10a7,0x64409d09b745e270a194,0x53520a7e4159e17b7c1d,0x4110bd0251a138500bd6,0x4db0c42900e3ac2bcc12,0x24000050f9a400f90fd0,0x8362d031c44e0f478805,0xe9c0b6a82b7d118102e9,0xf47e803a5d0032818e90,0x92c42ef118b8c377418c,0x9c059c0e1ec643006ae4,0x148e04cb852074889806,0x7012fb461e2020d0338a,0xf08c5e3d01bc834d908,0x948624b1733414b61b7f,0xc2e62136e05b92035d84,0x71b0480c493018af4464,0x87ec32b70e720321a4,0x93c000051981412a7170,0x704d1b16cd83d1213af8,0x171748a4804bc0fa7832,0xd0891c279244b4810eb,0x1375c637e0bd2029c818,0x60836e90afa43322125d,0xc152e12df8134c0a0680,0xd871a7153891022a960a,0x5069351dad1bc6402f04,0x4c181af30f23c2777152,0x94311e079c0000e0fc0c,0x8fa44c7c3b451675422,0x204030463b000343e00,0x9fe85979054f41acf08,0xa2c5131075bc32c71554,0x91d4f0a2381455039285,0xbc7055b822da48c18511,0x30f69d25c900e0801d51,0x95d8066110c0017a90a3,0xc854710e4c0674f11f7c,0x2dc25824d208803dd42c,0x5c0f0d01e8216e884fca,0xb240594211e945e8802,0xa6c6697102f46a1c49fe,0x454e070c418f5d72443,0xbb01264029b013964448,0x30a78c17b310dec2ff71,0x8ab424c606c6811ca15e,0x585e061206c559206d4c,0x4ba60c04c4260072602a,0x4f1648c5f200cf7920d6,0x797c05020c2ec200945,0xa202bd917e60099607da,0x437190dfdc66ef068544,0xa4507cac21cd03f342d8,0x90a3a81c5b0695523a51,0xa37d21b00c4a4056d168,0x2c0b8000000000000000,0xa03d684c651157936,0x310765848514786c1b8c,0xc1341d2811c38591f03,0x3c64d31576c5d891bb3,0x85b01da0e0459207f645,0xc871489c3242008d8379,0x703c905ab70dad03dd30,0x9af8494403e7c3239123,0x5404690524012d34f259,0x15d811af863a80539c39,0x1e16248110d033381f38,0x4fe82f8b0d2dc043517,0xd5048480807025321138,0x2bf503890298612d6c0,0x93d07f8c4ef11bd24432,0xa0bf7c2a250e0ec1f7a0,0xa0e860340fa8c1db0000,0x34652a097d0356f0c368,0x25a0f398452d001c055,0x40132906e8613cb84397,0xfcf0287e1699c16c016,0xd00000819d88276f0128,0xc07eb02900000f157fc3,0xa91434043c60c7585a1,0x300598195d11f94250b0,0xf8703b9b0ff3c449119e,0x74406e116053cc7184c0,0xc0f9fc05d1009a065,0x8811a1121c10aa20587a,0x19c0805e61bbd033670e,0x86019a4059bc6e2c0f28]))) else (if j<4 then (natLimbs [741733653,0x3200ef31bc284c350659,0x454234868414c3491143,0x5ee07be406071bdbc0cb,0xe09ebc67c4171b444d30,0x93a80db60e9982973169,0xd84ff804080205a13aa0,0x1c6f0c89825bb0e0602e,0xc4046e4185b4963c5981,0x960c0895121a851f110,0x6cc62900cb5c09e3164e,0x84b0a7580433b41b4a52,0x26d172c0000000034595,0xa1ace42ce3138b0280c0,0x36058511364000030ca,0x643eef14db43271137ec,0x3594129d51e3d130bebc,0x8c077c0000f1055c2aa4,0xd7e94596e1795046a804,0xe82700000040d6a0b90,0xc23400dc3152600001c6,0xa80014d02a3400f18621,0x6091380d56177942ad00,0x96786642001,0x4c08460f3240e860d3d0,0x4ab81a6ec5e1f079385b,0xea0f4c44c5f0621c239b,0x2bd809b0000080aba06,0x440000e12ab435400002,0x463d01362033ce110744,0x8f012c7814200001412f,0x46c9111bf86ed61,0x9cbd089f0d740562d105,0xe05aa000008553a0c0f8,0x6e6102f3827eb096ad22,0xed0aef4098f046942e0e,0x993c3f700003c0cd21b,0x8cc1fb509a9813901159,0xc42cb026b81c46093442,0x57a54a78515000000000,0x61282434c31a9b05d3c1,0x92dc503000000000b075,0x784ccc191bc5ca10f664,0x563604560685c092945c,0x7a1af2c62341006c6943,0x1001458f60f55c6d9601,0xfe863e10f4186a5316d6,0x800a703f546081168ec6,0x7dd00c446d1d0def86cc,0x8144a8033c16b84689f0,0x2ea06f7e1b3b02542103,0x8c2ea40a1351e4914a08,0x24820453103d80902826,0x630b5382a101801c28ad,0x1745c2f700e91c3b0a15,0x5fc4fd7153f0530206cd,0xc10d6189700cf70d0b81,0xa65120bc531207b50008,0xe0d9944f0200dcc325e1,0x979c3fe0078c4262c0fa,0x185d9717fa42c690431c,0x1a7b1867458a7181f868,0xbf080b867fb13e103edb,0x2e5444000e20852f21b,0x2f06446066184f730137,0x8427f477d437e5139f03,0xe3348bd44cbe068840ca,0x6037a8044e03ba830600,0x28226817ff445c0000,0x846e00000458da090a8,0x422117ba43330000100f,0x1a0e8fabfac0d55c527b,0x1b542b8de042546d861b,0x13c36c201f6460d64957,0x64fa02ee43ad24f37c5,0x179172543bd254c882ee,0xb18f2820fa48e68506d0,0xf909369d1bad403af136,0x9812c5074d82b61117d0,0x5440088c03b6317c4000,0x90e3783085099cc2df0,0x168946b2714528575407,0xd21227a0665c68270f5e,0x296613b984471034782,0x2a94dabc3d4913200000,0x60535409fa030c82ba30,0xbe741da84875c018f015,0x54003007a54203d17340,0x31b360126103a441d,0x83170f81a3e12cc0000b,0x11280000e042004b4c02,0xc4023c20106c3b5802ca,0x841210492036141298c2,0x3241a39c23f80f1085b6,0x708420169c04c48048b0,0x56151d9c1759c2308447,0x7c52cb04f2c021d54ae8,0x3cb310640505a0d44014,0x7212a70565907bac076e,0x199500c850f7c823a000,0x34518719880000609c5,0x691d0a178213e15da11,0x2cf15eec5b2800e64398]) else (if j<5 then (natLimbs [0x80000285,0x7ca0eb006d3213b0c45e,0x607780000905d1846700,0xd8d85bb0058f00b3717a,0x8000000002c5df000030,0x3b230da104e84125ac5d,0x400001c02c31b86c667a,0x66c017c000008491511,0x5f8209413d00000b108f,0x83de31bc9c0292188251,0xf7000020227e00d380a7,0x60be8809d004a7436d81,0x5df053f80a4785e4016b,0x40000617b201cf018140,0x3c42e10cfa809,0x1b0e5c43c6b048502368,0x1a2a444f00003811fb0d,0x1e41cac1adcc23bd1b6f,0x405fc090c00000000000,0x201ce9077204e9,0xe13e9c1253034001ae20,0x480c4d0248c508b0a2,0x70112410080000618cfc,0x55ab0851c4757002500e,0xd805e0c546815b04319d,0x183d437dd12bb031450d,0x94406c0000084515043d,0xc1384147b865a8118684,0x5ae16be44c700003805c,0x709a60074f02f9466b90,0x6ef0507d0c9902c39085,0xd054800000049200002c,0x566d01380000e0384000,0x2173e8339000031228e,0x1220000000000c498719,0x9058e8058004cd51971,0xc1d1115ce85dc50fe906,0x1bf1ba8c64a305040072,0xa002f75dbc19ccc6a201,0x74906bf217da027280bc,0x8348958acc580219308,0x630514af04310000142f,0x3603d940b721ab1c15f6,0x160801fab07ad821d216,0xdd510e2130000006142f,0x2800c5d83ff41bcfc2,0xc4a14f0013580b2e818a,0xc126d832e9130481ea00,0x24275d156e40d9e167,0x8c113c0090562a306a70,0x54300e16c40ce101344c,0x9c1b08000000001c428d,0x1b2885a8f07f20085302,0xaa4013214a8425290c72,0x4413b0c1701f02143b45,0x9a310344425e1957407b,0xe088683c7302988654f0,0xae7008cd0b048569d051,0xac47fd54be858820e810,0x30251a5f4260b0b8482a,0x603068367d0fcb462d2,0xede4189149f3405b70b,0x1f051960e6706bd70041,0x3bee0e51d2538083112,0x3f64e22467b1033a04f6,0x711cd85fcf0f4805d590,0xea8442d50243c4771060,0x1456bc06a80586201270,0x3b30468a83f9d0cbf858,0x1713fa8192854c49088b,0x1a75c5bf31aa902a5d01,0xe443ae900f841cc3010a,0xc65384584415c50f5bc5,0x786549041cb00fed4696,0x203b8d007d440500,0x8142b810b61b5,0xc0410d0da50208d14cd0,0x137114dc000091498000,0x6e5c1bd80b8e45a42,0xd6e450100612857a704,0x7601330000380d300818,0x861f708f6404cd13ec00,0x126804dc009f74331,0xd466580c6003f9c395e1,0xa7ac1c170cdc460cf083,0x6022e60590c2dd000000,0x30633464750e7bc57,0x1f07d54222d0a6a8295d,0x1b53c364806364480219,0xe9c612f0088c46c80fe0,0x430f60f3604b9818d702,0x8b719860335c15074292,0xeae5d418181b79044b20,0x60886ab54684c3c53181,0x1850fb180a81dd6198ec,0x6c7446d4864020fd8d25,0xa3090405a9418588130b,0x19e384cf30073c53d000,0xb804e31107bc1d0404ac,0x80a9ec66fb050e80,0xb0b03534268c05bf41b4,0x919c4000021873846901,0x76d05ce70d4203c9b12b]) else (natLimbs [98720,0x50da8c04040e6f06e000,0xc6ad00294000020c4,0x14278f0500042ae048dc,0x43d6037e414a9145b425,0x59479d80300000243efe,0x14240446d02a00117e48,0x1fc12270411421801717,0xc6d6d152746c5c0b6e44,0x7be0052c1e2e0188c2e5,0x94800c5da015840396f1,0x9a0c2d52114101ec21b9,0xf0233d18d9811eb0dcac,0x46d701f284d4005c8000,0x70915c247f157882948,0x97542afd16b2406ec0d,0xe283eb61a3e83f521aec,0x70aca04e6e082d02,0xefae280000a006c0375,0x64950000031a9106ae70,0x6b46ee7182641cd515b,0xd4442804da8656e49404,0x5b1814b8000000003856]))))
def g63D8 (j : Nat) : Nat := if 13 ≤ j then 0 else (if j<6 then (if j<3 then (if j<1 then (natLimbs [392743440,0x15232843764ca10d5132,0x842654ca109913284075,0x4ca101d132840714ca10,0x1513284273152109c854,0x8427414e109c85384343,0x14a109d0528427314a10,0xd5032842740ca109c032,0x842650ca109903284176,0xca105d032841700ca10,0x1d432840540ca109d352,0x4c271d49309cb514c354,0xc85309db214c274c8530,0x197214c064c853018721,0x4c054c8530d52214c276,0x885309d2214c27188530,0x196214c0648853018a21,0x4c05488530d51214c076,0x48530195214c06448530,0x151214c37219530dc465,0x4c072195301c4654c274,0x149309c4524c27214530,0x148514c272d51109d352,0x44273d4910d4f4244276,0xd09109cf4244065d0910,0x18f4244062d091014f42,0x44353909109da4244273,0x909109ca424406590910,0x18e424405390910d5232,0x442768c9109d23244272,0x8c91019632440648c910,0x18e32440548c910d4d42,0x44076509101954244063,0x5091014d42443544c910,0x1d932440754c9101d132,0x440654c9101913244054,0x4c9109c8544427414910,0x9cc52443540c9109d832,0x442740c9109c03244174,0xc9101d432440650c910,0x19032440540c9109d352,0xc271d48309cb510c354,0xc84309d3210c265c8430,0x993210c176c843059321,0xc065c8430153210c274,0x988309c6620c26498830,0x5d2620c171988309ca61,0xc262984305ca610c162,0x98430d52210c27488430,0x9c6210c2658843099221,0xc261884305da210c164,0x88430586210c06588430,0x152210c2645883059162,0xc07158830989610c162,0x58430dd9210c35448430,0x995210c2644843098521,0xc164484301d5210c074,0x48430195210c05448430,0x9d0520c271148309c851,0xc05214430d50210c276,0x8430994210c26408430,0x5d8210c1640843019421,0xc054084309cb5404274,0xd48109cf5204353d0810,0x9cf4204265d081098f42,0x4176d081058f4204065,0xd081014f420427299010,0x5ca6404274988109ce62,0x42649881098e6204174,0x988105ce620416498810,0xd4e4204273908109ca42,0x42659081098e4204262,0x908105da420416390810,0x58a42040659081018e42,0x405390810d523204274,0x8c8109ca32042658c810,0x99232041768c81059232,0x40658c8101923204054,0x8c8101d5640426458810,0x98d62041645881058d62,0x407358810dd94204353,0x50810995420426350810,0x9894204163508101cd42,0x40655081018d4204053,0x50810dd932043544c810,0x99532042644c81059132,0x40754c8101d13204065,0x4c81019132040544c810,0xdd9100435444010d4910,0x4342440109911004262,0x44010909100423244010,0x59110041624401050910,0x4132440101511004052,0x44010109100403244010,0x9c85404274148109cc52,0x4353108109d84204265,0x1081098c420417610810,0x58c42040651081014c42,0x43540c8109d83204274,0xc81099432042640c810,0x5d832041740c81059032,0x40750c8101d03204065,0xc81019032040540c810]) else (if j<2 then (natLimbs [0xb0d0004,0x859383c3ca529d6520b0,0xd2a0587940242c5c1e1e,0x3294eb1905878c0242c8,0x41e1e4694eb230586920,0x2c3c881216200f0f1205,0x868a02c3c44161a260d0,0xb0e4b86850243c3121d6,0x180b0d09068785a43ac2,0xd699210090afa05867b8,0x3c3bf129d5f80b0cfe05,0x877d82c3c78161e3a0b0,0xf1c07878d8842c6c1a19,0xac0d0cb1486558834335,0x41a19a80d0cb04865580,0x3432bd21955e0d0ad207,0x8768253ab401a19a20b0,0xecf5673670342b2c1e1d,0x9094eac8068665263232,0x8161d8e0d0cc906855e0,0x243aed21d5760d0eba06,0x856203c3b0529d5820d0,0xcc3058760293a2fc1a19,0x840d0ab748865b0243ad,0x121d5680d0cb5068759a,0x43aacc1a155a0d0ca907,0x8754243aaa01a19580b0,0xea7767155a5c31041618,0xd60b0c1710852c273a16,0x5a0880210a3e4c741f0,0xa410f85a087e29043d05,0x863502c31a416182c0b0,0xc1504853203c399929d4,0xcc0b0e6205863382c399,0x41214a20f0e540587272,0x53a9381618ac0b0e5305,0x872683428ec121c720d0,0xe3448751a02c30d41a1c,0x700d0e33058709824284,0x1e1c2494ea120587070,0x2c384412148c0f0e4805,0x872202c3128161c8e0b0,0xe4312852183428c52e18,0x58910c2c048717a43a8b,0xc1a1c5490ea2a0586158,0x3438b921d45c0d0e2912,0x8514a43a8a4161c16090,0xa0705860203c382529d4,0x120b0e0205860502c300,0xc161c100b0e01128500b,0xbc209dda104eeb082774,0x8413bbc109dda084eeb0,0x4277482139d4108ce208,0x3e7504263a820d9d4208,0x8ea0c4471081e38830f4,0x8b1878ea104a7506253a,0x840d1d4186a814c34730,0xc247776121d42890ea0c,0x48730c217776109d4288,0x4ea0c42750421ae6210d,0x6b1084ee183aeeec1d38,0x850e9c41876b9883a770,0xc1939860cbbbb064ea14,0x32710a193a830c9cc308,0x1ddd840750a203a84101,0xd41080ee1838eeec1c38,0x850e1c42070ee1831250,0xc1839860c48c3061ddd8,0x30750a1838850c1d4206,0xe21030010ee144753e9,0x24287c221c3a110e1c24,0x850e0cc3063feff7fcfe,0xff8fdfeff73bfefbbdef,0x3bbebf9fdff7edf77cde,0xf77dbf5fd773fcf73bcd,0xf2fc7f1dbfefdbf2fbbd,0xeefb7edcafebdaf2bba7,0xe7f9f23f87e72d52309c,0x7548c274d4a309c7528c,0x274d46309cb518c352d0,0x630997418c262d06305d,0xb418c052d0630d53218c,0x274c8630997218c264c8,0x6305db218c054c8630c8,0x6608c22198230d52218c,0x26588630992218c17688,0x630152218c272152309c,0x4548c27414a309c4528c,0x274146309c8518c05414,0x630148518c273d52109c,0xb5484274d4e109cb5384,0x343d4a109d35284273d4,0xa109974384176d0e10d4,0xf4284273d0a109974284,0x263d0a105db4284053d0,0xa10d533284274cca1099,0x73284264cca105db3284,0x54cca10d0e628434298,0x21090a6084232982104c,0xa608435390a109964284,0x26390a105da428405390,0xa10d5232842748ca109c,0xa32842658ca109923284]) else (natLimbs [0x6585e64,0x2eaeb217579d0b71d045,0xb8d822d91419023a0880,0x41063e5e641e2eb20f08,0xa107eb8e83f8e821fae3,0xa0f57a14c8b90a645f83,0x322f41991760cc8b9066,0x40d863386c399575d8ca,0x1f0e635d7631b73998cd,0x208c6baec685d7630b33,0xa9857a14a2b90a515f83,0x28af41945760ca2b9065,0x10d862b06c394d75d8a6,0x1f0e505d762816421417,0x5d8aeccea575d762606c,0x3155798caab8c6558e63,0x2946b194a398c9f1ac64,0xf5e851dae428ed7e0c76,0xbd063b5d831dae418ec3,0x6186a1d0e385f761c064,0x38d97dd86cbeec3a5f76,0x19323a8c9ca1c6f1cc63,0x78d631baf42841721420,0xbf06105e83082ec18417,0x20c20430e110d8708afb,0xb04575d8221f0e0f5f76,0x7aebb03db9cc1ebaec1,0x45d7606af4291972148c,0xbf08465e84232ec21197,0x2108c1b0c4a0d8723aeb,0xb11c3e1c8abaec452885,0x22984191575d8970cca4,0xb5d76214232908361892,0xbcc8495c6424af428c57,0x21462bf08315e8418aec,0x20c5721062cf0c2c6784,0x1632420b03618561d0e2,0xe5f7617323a8b8321c5a,0xbeec2d288516b23a8b57,0xdd860c8ea308665182fb,0xb0a191d45108ca285e85,0x3ae4281d7e100ebd080,0x75d8403ae4201c361814,0x430c0a5e76052ebb0288,0xe180cbcec065d760306c,0x300c861c1112e8080d87,0x42fbb02175d8101f0e0,0x55f7602aebb014a2140a,0xd4e805218700aebb0321,0x99418baec00667500423,0x2802da08476b0423b684,0x115ac208ada0c456b062,0x2b663125ab1892dd4c49,0x68a624b66310dab1886d,0xd4c4368a621b6630edab,0x1876dd4c3b68a61db586,0xcdb41866d60c336cc61,0x9b5630cdba9866d14c33,0x6cc820b564105baa082d,0x150416cc81cb5640e5ba,0xa072d150396b0c18b684,0xc5ac2062d990316ac81,0x8b7540c5a2a060161aa8,0xb0d5305869e02c34ec1,0x61aa40b0d5105869d02c,0x34e4161aa00b0d4f0586,0x9c02c34dc1216960f0f4,0xd0587a60242d141e1e8e,0xb0d480587a30242cf81,0xe1e8094eb4005879f82c,0x3d0c161e842508de1281,0x6f09423704a05b82504d,0xd12826da43936c1a19ea,0x90caf506867a2432bd01,0xa19b490cada06866ca43,0x2b641a19e690caf30686,0x6c2432b601a15e2970ee,0xf078777a53abbc1a19e0,0x90caf00587772d3a3b41,0xa15d4970ee7078773a53,0xab9c1a19d290cae90587,0x732b3a3941a19d090cae,0x84b85710342b892215c4,0x910ee1048770a43ab841,0xa1dc090eae01682430a4,0x121416194a0b0ca44a65,0x5202c31dc1618ecace49,0x21e8141aa39208720504,0xb0ca305863a8242a781,0xe1d4094eaa005874e02c,0x3284161d3e090a8b0787,0x4702c3a201619200b0e8,0xd068540a5c31ed2218f6,0x90e7f48753f83439e52,0x1d4f20b0c7a06873f243,0xa9f981d4fa0b0e720485,0x3783c39c529d4e20b0e6,0xd05873802c34d0161a66,0xb0d06058682a532c141,0x61a6494cb32058698a53,0x2cc4161a080b0d030485,0x9603c3cb4161e3e0b0d2,0xf05869702c3405299602]))) else (if j<4 then (natLimbs [0x495d76a2,0x333ad117a167cb90b3e5,0xf849f2f424f976127cb9,0x93e5d76a0aebb4f48a1,0x2864509422281a143423,0x721611b90d02dc85816e,0x434136e1609b65508d75,0xe8578ae42bc57e11e2bd,0x8f15d8478ae423c61e1,0x1df0908ef5e76794232b,0xc979d9d8cceaec846576,0x2f42ba97215d4bf08ea5,0xe84752ec23a97211d50f,0x8e7848473af3b3ae119,0x5d6bcece48465722e323,0xa17a15c4b90ae25f8471,0x2f423897611c4b908e28,0x78470c24238571d9c708,0xcae35c766fc232b7e3a0,0x9311b04985e644c9442a,0x5a3a090c4502865e6442,0x2eb22108a1128bce8948,0xe724a46b92525a05292b,0x2942084492f3a24a39c,0x9244508835c7441cb40a,0xc821104b8e8822a843a,0x2f42a7972153cbf089e5,0xe844f2ec227972113c1b,0xca10d874faebb27c3e1,0xd3abaec9d6a744e9e40a,0x7575d9450ccaa25d764d,0xb33aa6d7a1516b90a8b5,0xf8445af4222d761116b9,0x88b0d864806c3a3575d,0x91a1f0e8a5d76451a412,0x2975d9230cca915d7643,0x86c323d79911f2cc88c9,0x564464b32226559112bd,0xa815c8540afc22057a1,0x102bb08815c8440b3c31,0xed9e10f6c9087b0d863d,0x7439f97dd8fcc8ea7e0,0xc873e2fbb1f191d4f8be,0xec806475404332a017dd,0x8f0c8ea787a873ecb321,0xf65590fabd0a6f5c8537,0xafc21bd7a10debb086f5,0xc843790c39c0361ce0be,0xec705d763807c39b97dd,0x8dcbaec6e6a74372ebb1,0xce1994e6baec6c5e8596,0x2e42cb17e0a58bd052c5,0xd82962e414b0861a6043,0xd028665812f42c9d721,0x64ebf07275e8393aec1c,0x9d720e4ebaed2b866595,0xaebb49999d64cbd0b175,0xc858bafc1c5d7a0e2ebb,0x7175c838baebb46a199,0x634baed165e8590ae42c,0x857e1242bd09215d8490,0xae4248575da4abaed208,0x665902f42c41721620bf,0x9105e84882ec2441721,0x220baed155d7687c332c,0x3d799226bd0b0e5c8587,0x2fc24397a121cbb090e5,0xc848733c2429921214be,0xed0d647586afbb41d91d,0x60f0ccb075e857d2e42b,0xe97e11f4bd08fa5d847d,0x2e423e97981fc430cfe5,0xd767f11c33e575d9f279,0x2f921877dc4ba3ed75d,0x9febaecf666757b4332b,0xd9f9d1fafae8fd7e747c,0x3eba3e08a0e3c45071d2,0x2828e91424708a0a3841,0x91b5e85692e42b497e0,0xda4bd06d25d83692e41b,0x4979d9a6bceccd667566,0xc232b357a1596b90acb5,0xf8365af41b2d760d96b9,0x6cb5e7666333ab3179d,0x98d08cac65c6364af42a,0xf1721578bf06bc5e835e,0x2ec1af1720d78b8ecbd5,0xc765cc232ae57a1588b9,0xac45f84622f42311761,0x188b908c45e7662af3b2,0xfa11957cb8c8c25e855b,0xae42add7e116ebd08b75,0xd845bae422dd9e116cc9,0x8b65c765c323aae171d,0x964c8eab28465592f42a,0xb572155abf08ad5e8456,0xaec22b572115a450cac5,0xe765610432a979d95443,0xea75e76572f3b29999d,0x54d08caa69a8655bf3a2,0xadf5d156cf0441648220,0xc53a17225d0b845065c8,0xe822e46c117229d0b041]) else (if j<5 then (natLimbs [396957321,0x150913c9123111110fc9,0xe390cd10b390a110851,0x6b90559041102a10138,0xffc8fe78fcf0fbb0fa50,0xf900f7b8f680f520f3c8,0xf280f128efd0ee78ed18,0xebc0ea90e940e7e0e680,0xe520e3c8e278e148df00,0xddb8dc78db38da08d8e8,0xd7b0d648d510d3f0d2a0,0xd168d050cef8cdd0cc50,0xcb30ca08c8a0c720c610,0xc470c350c1f0c0a0be20,0xbbc8ba40b8a0b700b5c8,0xb4a0b348b238b128afe0,0xaeb0ad20ab98a9f0a850,0xa6c8a540a3f0a298a138,0x9fb89e309ca89b489a08,0x98a89728963094c09350,0x921090f88fa08e208d20,0x8bf88a5888b887808610,0x8490831881b080787f30,0x7dd87cb87bb07a5078b8,0x772875d0744073107150,0x70106eb06cf86bf06ae8,0x69386840669865106340,0x61c060205eb85d985c38,0x5b305a2858a056b854f0,0x532851a04fc04df84c38,0x4b10490047e846c04590,0x4460425840483f083df0,0x3cd83ba83a7838e037b0,0x366834e0338832583120,0x2f982e302ce82c102b30,0x2a10293027c826902598,0x2480234021b820581f40,0x1dc01c981b6019d81878,0x171815f8151813b01278,0x116010800f380e380cb0,0xb480a3008a8078006a0,0x5400408033002500118,0x4ec32690a05348102,0x979d874c4ec32650a113,0x304e89981744ccf32265,0x2112d04e89681744b4f,0x3225a7a050d3b02869d8,0x64aa14225609d12a8108,0x93827449c0ba24e761d2,0x93d08949d844a4f3a252,0x75d1293ce8929d74494f,0x4220e76110707089e828,0x44f40c227a02113d030e,0x9f838445c14222e06111,0x701088b818746c13223e,0x5911f070881828440c0,0xc2206021103050e7eba8,0x43edcc21f67e10df3d08,0x6f9d8437ce421bd0210d,0xe870e7082873820c39c2,0x61ce13aec70a6743821,0xc39ba75d8dd4ce86e9f8,0x47d4f423ea7611f53908,0xfa9d867f4f303fa7981f,0x33f08ad9e8456cec22b6,0x72115b3d0cacbe8455de,0xc22ae7618c0850660827,0x330204197e09ccbf02e6,0x5f9d862f2141979020cb,0x53b0e5c9e832e4ec1972,0x7618ba85085d82742ec0,0xba1767990bb3ac85d408,0x42cc13a16605d0b33cc8,0x599d642ccec396e79d0b,0x73ae85b9e83204ec1902,0x7a107f3b083f83833241,0x41992060cc9010664818,0x732c1c19460a0ca30306,0x51808328c0c394e098ca,0xb02c65583831dc1418ee,0x60c7701063b82871c59,0x418dec60c6f3f06109e8,0x3084ec1842720c208106,0x10438708c143845061c2,0x3030e119d7608d539845,0xe1c1f3aec0faa7307c1,0xc211a0a108d030846808,0x42340c391e09909302c8,0x49838418c1420c606106,0x301083182871741c201e,0xa100f030807808403cf,0xc201e7a100f3b08079c8,0x403a04201e7a1814830c,0xa9d860540bb0290e180,0xd02ec064387044143821,0x61c11030e089d760453,0x3a02295d010870e059d7,0x602d33a014aa0a6c5509,0x355e85a5ae42d2d7e0a9,0x6bd054b5d82a5ae4152d,0x75da9cbaed4a8665a52f,0x42d1572168abf09455e8,0x4a2aec251572128abaed]) else (natLimbs [0xabff2b,0xfdabfc5bfa4bf83bf64b,0xf523f433f32bf1ebf0ab,0xefa3edbbebf3ea03e833,0xe713e61be50be3e3e2b3,0xe19bdfb3de23dc4bdae3,0xd9b3d85bd6e3d56bd413,0xd253d08bced3cddbccf3,0xcc0bcb0bca0bc923c75b,0xc593c3fbc26bc17bc083,0xbf8bbe9bbd83bc8bbb53,0xb983b7e3b6a3b503b393,0xb1f3b09baf53adf3ac8b,0xab23a9cba80ba673a523,0xa36ba21ba0539ecb9cfb,0x9ae398cb971b95639473,0x9363926391438f938e03,0x8c438abb890b87db86eb,0x85db84b383ab8293815b,0x7fa37dd37bdb7a13791b,0x780b76eb75db74c373a3,0x71eb702b6e6b6ce36bbb,0x6ac369cb68bb67ab6693,0x644362c3612b5fab5eb3,0x5dbb5cbb5bc35abb59bb,0x581b566b551353e352fb,0x5213512350334f334e43,0x4d234a93493347f34673,0x450343ab427b410b3f83,0x3e3b3ce33b5b3863372b,0x342332eb31b32fcb2dcb,0x2be32a5328eb27bb2663,0x23db21031ff31ebb1d7b,0x1c6b1b5b1a6318c3174b,0x15db147b11bb0f730e13,0xd230bf30a4b090b078b,0x433021aff4afdfafcc2,0xfb7afa32f8eaf7a2f63a,0xf4d2f37af1faf0c2ef42,0xed82eb5ae92ae722e5c2,0xe4a2e372e23ae102dfd2,0xde62dcc2db7ad9f2d8da,0xd732d4ead322d0facf92,0xcd9acc72cba2cab2c9da,0xc8eac7d2c68ac52ac402,0xc2dac17ac032bf22bde2,0xbcbabbaab9bab7cab5ea,0xb4a2b3b2b28ab11aafaa,0xae22ac9aaae2a95aa792,0xa46aa342a1caa03a9f02,0x9da29c1299829742963a,0x951293e292d291c29082,0x8f128daa8c828b0289da,0x87fa8652842a82c280ba,0x7f5a7dfa7c027a42792a,0x77ea7682749a7372721a,0x71026faa6dba6c926b82,0x6a6268f267c266b264ca,0x631a613a5fca5e3a5c82,0x5ac2592a579a560a545a,0x52aa50aa4e6a4cc24972,0x482a46ba44ea436241c2,0x40723eaa3cca39aa3862,0x372a357233f2329a306a,0x2eb22d922b42299a2772,0x258a240a221a20e21f02,0x1df21c1a1aea19aa189a,0x1702154a1422131211ba,0x103a0f2a0e3a0cea0b6a,0xa5a092a07e206920532,0x39a01e200a9ff89fe29,0xfca1fb89fa89f921f799,0xf699f571f429f2c9f169,0xefc1ee01ec79eb01e961,0xe7d1e641e4d9e329e1a9,0xe021ded1dd31dbd1da31,0xd899d721d5e9d499d359,0xd211d0a9cf39cde1cca1,0xcb41c9c9c881c731c4f1,0xc291c141bef1bd19bba9,0xba49b8f9b799b611b479,0xb319b191b051aef1ada1,0xac19aaf9a9a1a869a6e9,0xa5b1a439a321a1d9a089,0x9f399de19c919b5199c9,0x98a9972994e1931991b9,0x90a18fb98e818d598bc1,0x8aa18931880186e98539,0x8399825180817ec17d71,0x7c197ad979a177f97639,0x74a9732971b170716f31,0x6dd16c516ac969716831,0x66d1655963b9622160b1,0x5f215de95c495af95999,0x57e156b9558953f15259,0x50c94f694e014c894b29,0x499148214699451943b9,0x426141013f693de93c51,0x3ab1394137e936a13531,0x33a9324930d92f692dd1,0x2c792b2129a928312691,0x253923b1221120911f51,0x1e091cd91b891a491901])))) else (if j<9 then (if j<7 then (natLimbs [0xd9e44fc1,0x7d18b0bd5911f012602b,0xd0eab9d56160cf82fa3,0x24375b204287c17d2196,0x6d5613587b44c9750f5f,0x26d82b67833e0be8d0f,0x28182155872f6e715b28,0x43b6325785fdb1033b3c,0xd821885dbe59476eed70,0x6eeab9d56144a5fb5a31,0xdcf20362c4a3aa6071f,0x5252b3c45960c4944a67,0x1368ba66211c4c110a00,0xb55a687a709416044010,0x2b314ad0843207c6450b,0x9d58771231d183212c89,0xd8506c20dd683a1b7506,0xf50588e6130702d1633a,0x2980625362cc8999085c,0x5044f221051283c119c,0x401683259422421c952,0x2c31050a80f17a206803,0x43e12944b71b1e123240,0xe185b504341c4e459489,0x4607a492808060429e0,0xd2755681886324d1f446,0x9b229120645169220685,0x2d8f4a5012d100b25951,0x1f8922230a4d524722a0,0xcb816358054c21430413,0x657050a83e0e14a1460a,0x72c8e8da3e0ded35ec05,0xea65e98de8ade70de4dd,0xe34de1ede055de25dbf5,0xda15d915d7edd745d58d,0xd3bdd1fdd035ce4dcd4d,0xcc25caedc9c5c885c77d,0xc66dc565c465c365c2ad,0xc1f5c105c045bf45be8d,0xbdd5bcc5bc35bb05b97d,0xb895b71db5e5b4fdb43d,0xb305b1d5b085af8dae0d,0xac2da9a5a8fda845a745,0xa62da4bda3c5a27da115,0xa00d9ee59e159d459c75,0x9bdd9abd991d980d96cd,0x957d946d931d91b58fe5,0x8f158dad8bd58a3d8865,0x866d85e5847582f58205,0x812d800d7f6d7e557c7d,0x7a8d79cd78ed774d757d,0x738d725d714d70556ec5,0x6ced6c0d6b2d6a2d692d,0x684d677d66ad65fd6535,0x644d637d62ad61f56135,0x602d5ead5d9d5c955b8d,0x5a7d59b558a55775560d,0x5505535d51f5500d4f7d,0x4ead4db54ca54b254a1d,0x491547bd46b545d5451d,0x444d4365429d41753fdd,0x3ed53d5d3c553b653ad5,0x39dd38ed3785365d354d,0x347d331d31ed30dd300d,0x2f052df52ccd2b6529f5,0x29652855277d266d257d,0x2485237d224d20f51fe5,0x1e351c7d1b0d19cd1855,0x16bd153513dd11c50fad,0xda50c850b6d0a5d0935,0x80d06fd053d037501b5,0x64ff14fdd4fc6cfaf4,0xf9b4f7ecf634f48cf30c,0xf15cef1cecc4ea1ce7bc,0xe584e354e16ce06cdf54,0xde2cdd14dbecdac4d98c,0xd7f4d654d4c4d30cd154,0xcfa4ce84cd44cbeccaac,0xc93cc7e4c6acc4d4c344,0xc1f4c05cbee4bd9cbc9c,0xbb9cba1cb8bcb73cb5dc,0xb4c4b38cb22cb0ecaf6c,0xae0cab54a924a7aca574,0xa47ca2f4a14c9ffc9e94,0x9d249a94987495a49324,0x8ff48e648c6c8ae487b4,0x856482a47fe47de47c84,0x7b2479ac783476bc7534,0x73c47254710c6f846e3c,0x6cb46b0c69146764657c,0x63a4624460e45f6c5dfc,0x5c8c5ae4597c581456dc,0x555c542c527450444ed4,0x4cb44b4c494c4844473c,0x463c453c43f44294411c,0x3fac3e4c3cd43bac3a44,0x386c374436343504339c,0x326c315c2fcc2e042c24,0x2a9c28d426d4255c245c,0x2314218c20041e641cc4,0x1ad418a416b4139c127c,0x11040f6c0e1c0c940afc,0x8ac06fc04c40354021c]) else (if j<8 then (natLimbs [0xfcb88282,0xfb0fe1030671e7d11104,0x8aefc5863e40d11fe12a,0xcca9f6f862066afd3dbe,0x18819d3d7e13480ce3f1,0xaf8ca00128e720f98513,0xffc73dab00094db62388,0x7c81a0b0f9a16899f3fd,0xc2000cc5f0e36d0ab397,0xfb041f659cbf831447a6,0x74ff0131e99815538aae,0xd70f95f40032cf23d670,0x4e90afaab9274348ff8,0x42791c7e5696b23c8ff8,0x4255242b9be4942861f9,0x5ad59242b9be494286df,0x55e809c90abe78c1a522,0x385e2d3b59c9f5705634,0x363e301990a0fabc60a4,0x28ff3d0115242f8fc300,0xd245657dad2933f7ffd2,0xea266949fe273a175fb0,0x202852ff01decc7e9045,0x3368ff3d01391eb8e101,0xb19e385ee3b59b1f880c,0xc853cfc0d6281e7b40e4,0x902f841da42868ffc5d4,0x4cd4ddb0290a8fe0ec0a,0x42a7c3c45a663cfc0ea4,0xe5f61ff1759879f460a8,0xf5e18585bdacf1ff89ac,0xca9f6f06c6557266c066,0x430fc6be0459249ef05f,0x64e9f852dc10c4d38841,0xdad0a5872e5d44cec9fe,0xd0093347ff26887d2813,0x6013707e766eee61822,0xce06e0f2b8b1570348f9,0x1ebbc97425025f1ca491,0x144474c1832668fd2a66,0x334be388a22868edb371,0x963b745c65ac29ba2e33,0x9746e8b8cc3e67faca30,0x24ef8fccee281247ccff,0x59428095be3f33b0b009,0x531d57ac2104a511e78a,0xac82517a2211c2ceabe6,0xc765213ffaee1019a3f,0xc27c98819e6be7ac0400,0x95398fc2aa004a5f1c1c,0x23a488feb63026677e10,0x2800862ff4879a2067cd,0x7564cb35f3d610824ce6,0x3e2ab2093585031d8ce5,0x8a6bd1965ebc02404317,0xfa7b931033b5283e3287,0xa891659a63aaf5808012,0xd4479f0aa8012e388847,0xb32af9838474925ff1a,0xf4000ce3c63e0a0012b0,0xf3d39000943c8397c922,0x3f861400cd9edde68819,0xfa5aeac999baaae4ca3c,0x63e8820925a701fc3781,0xa0bc9e80fe2368c3cf34,0x220935fd9b62470b40f2,0xc70a8f9af662e1a3e8d,0x395fc0680cd9ed9e4c40,0xcf9ff9db3c9881a3a5a0,0xf8cadd55726508fd93b0,0x7d91a24d39aa30fd1afe,0xa0012e3f9809c900d33,0xffd1cf4e40025b60bf22,0x470b427e14486ab13496,0x1d3c28019cbf09781973,0xf93e80019dbaaae4cadd,0x557265cf5f4b6a443427,0x963afa5b5221a8b1a69d,0x2da910d49f9ebe96d488,0x69cf5f4b6a4434672c75,0xf4b6a44351634d3a5b52,0x21ab3e7afa5b5221a741,0x38eae8e5c75c3320260d,0x2b6682785f46d04e3aba,0x3e810e2be8f210f82fa3,0x969f8664eb03621b17cf,0xfc769ba436b4c07fe12d,0x285da6e2be8da77c17d1,0xb408715f479087c17d1c,0x91402d7faac3e8278eae,0x8e6fe264ba852ffd0138,0xeab393ab4a1da868321e,0x17d1d1f1325d42f7fd01,0x88bad9c9c588102b0cd9,0x76cc2b6686faac981faa,0xc9a09f0be8c585eac82f,0x900c815862757902b0b9,0xdf55960d38afa34190e,0x3aba4730f68992ea1ebe,0x809c7559e0d38afa327e,0x5e518eab38c87c17d1d1,0xf1325d42f7ff05160ad9,0xe1f530855619baf5360a]) else (natLimbs [0xab467d7d,0x32249d56982a79aba38a,0x9e6ae8dc83aa476a1b3e,0xbe95a7559e4cf35746cc,0xa75597dece11da868ffd,0x3329d56719d4d5d19b0f,0xc92b656cbe6495b34190,0xea6ae932287486ae939c,0x3fc892755a33ebe99124,0xeab4a14388f14742978f,0x14647cc50828862fcf93,0x701c339646038662c2c3,0x86537c4c14144307fe59,0x180e19d21b0e194d96d0,0x510ad97ce038660850f8,0xf149c10c978f1498faf,0x816161c3417d7c0b2301,0xc34c794238b741a32580,0x8e2d83447943b4d6e834,0xe4b01da6b60d31e502f2,0xca0344e37af3a81223ca,0x5e49a00699c6f5c7580,0x490f001c2458340de23d,0x310903f8865fd2f09286,0xdd7d310923f5f920f5a0,0x923fdb59b8f41271fed0,0x62043067f9c4029189e,0x5e00127b870c6899abe1,0x6c640cd3385f9410491c,0xe271c44127df90f62043,0x67ee3b1033063e0a23d3,0x3f6dd7c6c7a678521ad3,0x4c340dd693330c34318f,0xcada1f01e29ddc2410c7,0x84d28b056dc6c25f0ccc,0x34e3431c5f2b73e0be9c,0xaf86e604a7d56263ca0d,0xe8d6670791524a6869c6,0xf9eb591c1e444189a1a3,0xca0de9d44d09fad2b4ae,0x89a271be7eac9203fd23,0xf44ce3788e16a8edff,0x18257ccc86dd785aa407,0xfa30601f99c33fe358a0,0x3b5a1b59338c4f0c7248,0x4807ec36b268ee1ebd44,0xcd1ff5a57a899f5c2d8a,0x42d3fa36c5216670be85,0x648ad28b11f19c7389c7,0x82a466528b0decf1d193,0xdaccc5fe8c586d667cfd,0x876c65b7915c841287cf,0xa6033f9b8ad31336bbf8,0x88801b1a20abfa0cb19,0x9c33fe3a93a8f539143b,0x5a23e330c4e3c151d3a4,0x3f623e346b8426642f3,0xeae109990cdfd2a66333,0x7b745c6542f287296501,0xa63e6362e4901a65d304,0xa4d0c85e50e524d00354,0x7cc6c589300352749c5d,0x86cfc5c8083cd9c3848b,0xb0d9b8309379b337e360,0xb2601a4be51d62b2601,0xa97fc078a8004adebd39,0x78004a497da66564d1ab,0x51cbe491df857400cc5d,0xbae4640cf33be5f28209,0x423df4c71104a95ba8c7,0xa911f1b4e80cc5e23f6,0xc40cebfe03e504124308,0xcfe50d01a0308a4efe1b,0x346f5e98e220929d25f6,0x99de346ad4638547e534,0xa325cc488c43c0120218,0xbb75ed8819e1e29ba74c,0x204447c4fd9194bca169,0xa6699df2f150009623df,0x4e5e0012cabfed332b26,0x895ba8e5f2492f56db80,0x33878aeb10306895f1e,0x4b8480f01d462060d32,0x3d77025c24c3f5311860,0x21c3c578200c1a39fb11,0x8602187c6304c42473f6,0x230c04307d0dcc803069,0x1f635e0988490f5d6440,0x240d23fc31cfd1a092ef,0xc752650434cff424e048,0x1f999b50244cff424a80,0x93cfd88c2800871f998b,0x58049df55e868412557c,0xf1839049ef2f042de40d,0x4faac4d1a1b1f1a0c20,0x430ff3d0c200495f1f86,0xc00925c3ed6c6000d18,0xf06d0102187e35f0a820,0x929f873d00840d2db65c,0x43e40ce587cd2acccd9f,0xf8620663cfcb100a479e,0xd5800498ff085a2664ff,0x6d0903327c308d80673c]))) else (if j<11 then (if j<10 then (natLimbs [0x8ef573c0,0x819a34d79e3d99207ffe,0x2305142cf1a812c14efc,0xca47967fcf32a8635e07,0x23cc4d11fade325650dc,0x64cdafe5410e44688ed6,0x1f06665fd370343a499,0xfebc7e31cb04979e20c1,0x2aebae08733c6212c,0x13d78fc62b045ab38cd1,0x801541d7654c3926c36f,0xd3214d86de6190aaee78,0x30c855773c18642ab0db,0xcc321557fa84e1019f83,0xc5ae540d11c2ba1bb1a3,0x4739df54a12561761dca,0x468e7339e9424fbfb58a,0xb84a0446734b72e20430,0x1b1b47fe7bf5ccc0d069,0x4d2867fc48d532f035af,0x1ca822124c6dfa5814c6,0xde61605479e0c2c0a8f3,0xc18581546de6160549ff,0x49850033a803f47cf202,0x54fe2e8e791f7788f1ac,0x8093b176df91c3fb78ac,0xb800d138af9eff470704,0x4e4e8fc1bd3bf51034a7,0x1dbf0790210319b43cbe,0x93dc0ce9f66b6d2f8a17,0x5a806eb95d0a15df3205,0x91fa8a177f9102c8fe45,0x8dbf4c850bc72a0c4485,0xe3940544498dbcc3214c,0x6de6190a578e50151126,0x3afd7680cd5a717e32a7,0xc941f633d7505fb19b62,0xe1f946c97b7e0a0781b1,0xafbedf82908406c6befe,0x50914f7a206ac00fdf70,0x338591fc8b5585607661,0xd777808012875dde0200,0x4a3fbbde6060159fddef,0x30300acfd773c440a018,0x1fddef30300af3f7e11a,0xf4000d2bffe37ea04038,0x45a1d70a00554a75c1cb,0x30fe1474b6649d1ce67a,0x79012b6796dbf245e5a9,0xf5e69568e733d3c80941,0xfcc476e5c4081514337c,0xf1ff7eb9d806c87275e2,0x6600a493fa120524dfc2,0x8153faf89814feb6260,0x5b6ff7e2605a7ff0a140,0xcfc5f658c0068581d5e,0xb23eafdf0bcc024ad744,0x5791e38c36f1d68001a8,0x3f976e2b800d02be98ff,0xbc1c884e4e6f0bea8bab,0x3eeb77f9f89101593425,0xc5d2d8d9fbfa70bb819d,0x3ed14d3e9842eb51be2c,0x295e8c744127f684285f,0xea9a04485fea93002250,0xdfe49aa4100813c9bf84,0x852bfd4b80112603f8e,0xc32c07f0d66067164ee8,0x3a2c6302263aff32ccb5,0xb17e632ac08fc2a32bf3,0xb61890d5b07e853316a,0x3198cd1d0dbc611a0006,0xbcffecd8bf191a13cc7e,0xa06881b1afb9b17b8e06,0x82c83f545b49a17bfcfc,0x2a182a5072ecd8bdc703,0x573094b4b122881fb3fe,0x11001287ecff844004a1,0xfabfc0410012c7eaff01,0x4004b3fedbffe240080,0x303fed3c92f024008035,0xee1f0b28500348f1feaf,0xaac2803c6bab0c0280ae,0x8ca5d28a86eaf404d201,0xa1bdbe32aa46006a8fad,0xe94204b42fbfc0ba0b42,0x507fc25dc0cd5ff4de4f,0xa000696ffb7a3eaa0006,0xa5fff123ea024bd9535e,0xa00550fe11c5d330768,0xf7952a8fab6c2a8c00d4,0x1fea8a20acd0b5ca5499,0x929bf8e30dbc75a0006b,0x8fab6c18b800d4dd5756,0x4cc2319c7ff812c82302,0x796585f545b49a472bdf,0xfe844831409c95804778,0x53e06b097174b53268d,0x3c1989d21a22d3abc324,0x95b34f06614e80e08a68,0x9d41e28d3c1d814f0704,0x536429e0f14781475357,0x4891d4d5d1b387f9124e]) else (natLimbs [70463,0xffb7e50010d75a463480,0x15732112e9997ec891e7,0x924ae3df2361c04a99f5,0x44579217ececd45a494b,0x8f7c8d8701284633aaf5,0xf007241a4f6b699ca3db,0x49a47c71f2be06248392,0x777f6150028d1dfc8805,0x199b6f9102c468dfbf65,0x794c49dfbf65794c496d,0xbe54b119fbff0d31b188,0x1d26befed84c6c620749,0xb2bee72efad944e6bdd1,0xc1a2246ec6888d7bcd61,0x27bdcf0d6129bdcf0d61,0x29bde6b093d7e7bcc040,0x31b1af23e3b2d36364d5,0x1f9f98800233635c81ce,0xc2524ca11279e4a52503,0xd8c3118fbcd19273cf0d,0x14949e791452547df146,0x4a2bf3df3424158cd791,0xf1d94b95b437ff834024,0x6c66a1fdfe09022477e1,0x8008cc3fff580111c7f7,0xfcb002248feff9600449,0x1fffac0088fa7dff84ab,0x4d296b7ffe842d3054b2,0xe9e2e948264d3792944a,0xfca624d7f51127bed01,0x129bed01129bfa8893e9,0xc7f3c6849392d6ffcfc2,0x120ac965d3c5d2908da1,0xa35fd3085d683f0e049a,0xf21c093df6a0128bfa80,0x49c9f950094df6a01280,0xfe1acc0cc9ff61fc4633,0x34cf1fcf1ad34a4f539,0x7b80b32ffe7e16982a4a,0x7e4e5ee02ce5d32e9482,0x64d13fc6090012779e12,0x800937f3f4a900576fff,0xf10802ab7fff8840155f,0xcf9d4802a864e0df9c56,0x66aeffcd101a00d1c5fc,0x46c033f7fc6488160069,0xab7e234419d1cbf45125,0x1116f37d80000876ff,0xb71f204001a4633f7fe1,0x2a1170268e57fff42109,0xaa04d4cc23bc02985a4b,0xa78ba5209934eba3a109,0x5f4f34328b82284217e1,0x93432eb83a998c4d3108,0xe04e6712cc3b3c111663,0x12cc423813b8dca61c17,0x614e6e19988813b89a61,0x77604e46ddd81391f757,0x5c917bc85d27bdd80b,0xa537bdd2174a6bf3f350,0x20e34c7e7e6a0041d8d,0x4d2867fc4af9781ab3d3,0xb06bd67a4d23d8135187,0xb0209473ef2107283ef2,0x15c9cfbc42b941f79083,0x9457e7f46400d669ecba,0x67f7ee0696fff06c440,0x96696749a1aa22c3f85f,0xe17a147b027230f604e4,0x63ef21749cfbc85d273e,0xf80ba501e1f62e812900,0x5336c7ffa3220e33b7f,0xfa3220ec68674e3547c2,0x873f024c4e7e048c9efc,0x200ca2fc283141e61418,0xa6fc200ca36ffefd0097,0x9256ffefd00b564ac6e2,0xe9c96ce0c3dc2f429f85,0x9498fc2ca4d7e14293df,0x850a4e7e050a517e1429,0x387e1b30328756cbef00,0x3fc58c080dedf6e44598,0xcfd4e5f1c0cc5f6e4458,0x14d09f93a5bf033e34ba,0x73d267de780589207e7f,0x81021481fdfe02000a4e,0xf310308926fe7e814315,0xfeff0100052478ff577,0xdc2a1e31e80c9529f17c,0xa45a661e3fd5df70a87c,0xae280a592a55bca45566,0xc7c9b8290a18efe54400,0x4566b1cafffe9500b564,0xcee998407c29f0356370,0x74e7a4d3dfe9b4ca267,0xd45c951216b97e9b1233,0x57f8334237a0608b381b,0xd783ffe3619bef8314a7,0x42947ea066cb1d300d89,0x9a2939d8d59e3f503c65,0x8fd40f1963a619b227f8,0xa494379b476b2c700266])) else (if j<12 then (natLimbs [0xc9312b7e,0xf191759892d87446f119,0xdbfed2cb15010e4b5b7e,0xd6d162a021c96c4736d8,0x95b499a7455df9328945,0x9fe66227bbff4449eefe,0xe0225377f701129bbff4,0x449e76bd7b8e49392c57,0xf5ef8920ac97dfb511f0,0xaa86d238f7cd02244cf3,0xfa02090bebfc0088e38f,0x7ae004491c7be4c00894,0xbebfc0088f3b5b8fc0d6,0x694baf01c2148c14d5e4,0x68c35b72988c72a435a6,0x98705d91bad26662234f,0x63919348300e1b634f63,0x91934a2c01c3757e3487,0x183919348b0e1be34871,0x83919348b0e1bb2c90e3,0x51b3ee1c36e98e70e69,0xfdef1e29b4d146e6f434,0xa08951ea4146b3fe2464,0xf67fc80328b3fe5064f6,0x7f628329b3fe4019467c,0xb5342661faac763d4493,0x95ca1d008acd3de13b47,0xd51340afeb1fc0b564ae,0xfda8afd57a0d35f1b962,0xc3d134d799503330e39f,0x4a3238e31f8c06485f1f,0x8c06471d7c7e30192071,0x8fc60324561ce74266ef,0xfd69541ce84d395e872b,0x16634fa8a61d850d5e03,0x958b029a6be27ad36933,0xbbedb3b1a1547a519194,0x7a5191abfa4c18019a3b,0xfa0ca8199ebfa0ca0019,0xa3bfa0ca8199f3e73a13,0x287ace742668f28762cc,0x6784ed1ed2664f28762c,0xa68c4ec5a6d2675fffb,0x10a0fbd06812010a73b1,0xb7de83468042887e92c,0x7262676f3fd8038f9714,0xd6dfd6f1903b78723c,0xc4d0ef44e92e44688d13,0xa4b01a1938e60514eced,0xa046946bb40fff632033,0x44e62a0e0a53b1800337,0x7b88e0a13fcf1f00221a,0x87ba8382a0cf1f00046,0x821ee238292ffe617b42,0x3e914d4b8cca02ac3acd,0xa8b1c7a4c8f9019bbdc4,0x704ed5af421e7f248afd,0x57a58c00036a61e0e102,0xb1be3e002e821ee23828,0x4c08f43a3914d4b8c8c0,0xaa2fd672a78b6a61e458,0x40aa26a3e69f8258b835,0x6f85e0c8024af81b8c80,0x24af813d21004adf0baa,0x420095be175484012aff,0xc2f9e820575fe094d003,0x3c7ae041a00d13b237cf,0x2481fd791a3c024ceccf,0x5369207f5e46c380921f,0xd0bd7a3006819ddfd1c8,0xe48349ad6d33947b6934,0x8eefe8e71241c937bf6a,0x23e155e8354cdbe79a32,0x48adeb7d10248adea7e0,0x204a9b7ceb80812a6df3,0xae0204a1c56f53f01025,0xa7f1b6e5019ea16fa194,0xd1990ccc299d71efddd,0x212733c98cc67efff36,0xfa8b40d0b8ceaaf1ea06,0xb34a7373cf9eda4cf1c4,0x3c0e82148c14db5cbe9b,0x940674efda0df2fb0d66,0xa86a37932c643d099773,0x77e9173c1d09957c0df4,0x4090b1faf340890b1fae,0xb8011257c0de60204a5f,0x27e0204958fd75c0089,0x2a87f80685acfe5e8203,0x397e119fcbd0406902be,0x9c34285bcf98cbb227e4,0x2a3d3e6f2c312182dd7d,0xa66ec4e3319a1e29bcb,0xc4878cf7c1c0d23635d,0xbc92d2c058a044b699ca,0x3db49a07dfd1ce1660a9,0x6dffa92d3e07940d5da5,0x72f7a81a33c1d0997bc7,0x21e84cd33bd78c4004a9,0x9debc6200254cef1f482,0x25ccef1f48200259cd,0xbbf3f93010061673577d,0xaf84c0401aabfa01836d]) else (natLimbs [0x33cc555c7f1932d,0x4070d11fc934ae0f944a,0x1b0f8380f3cacc59269a,0xf01a136bab34819b6ad9,0x35bf2066859bf5f08648,0x1c23f5eca7494bfcf55b,0xdff06e4326c614eab586,0xd0c40cdb3f89bf58e810,0xc994ec84508af66a8285,0x32bc1570d14a959936a8,0xba23193396c536b80a6a,0x56620da9575715ce4aa2,0x98deabab09958a86ce58,0x2cb8451c9f3f236ee7da,0xc647a0a026bb329b9e75,0x8a3e580b5d9503287865,0x839f3f2287358332e605,0xac32e25363c4a6c72168,0x7a2e74a31f65a8332979,0x6632f2cc65fc5cb32ce8,0x874e8f844c28670c7d22,0xda267ba08abeea02d76,0x1257c05af823ccf74117,0x3a518db2d39943337598,0x770cc149fd90133d47f0,0x26451ac7f8b82492cfaf,0x7fbe1ba22e985cfc4096,0x1df5725e2943920b34a3,0x1e576ea3297d60946519,0x243fe3e920b997a32674,0x6ccbd19a56fe3c5a490d,0x9b754656f4b0643328de,0xd06a37b41b7f90c79750,0xeabc63b99b3feb38263b,0x9a2a3f4a265dfbcd5624,0x7dfbcf258922a3f4a265,0xaf6fc8ab99a1c5c51191,0xc1fcbf04b1134349369,0x707a07da67bf48823474,0x42acd1e9babbd286343d,0x280e8e21566889a6ec61,0xabc28e56134ecf31716c,0x10c464d1a07797ce7493,0x5ca9db2371b36466f71b,0x366afe62ae99724cb046,0xb8318eda19376235c18d,0x686864d5e26443f32325,0x188fc63653a4a186b1f1,0xd2321937630d7b9eb0c8,0x64e46afc1199bbf80286,0x500cbf6c8226208f1f32,0x514b7267fdc7c52e6e07,0x264ee07264dbe0fa45cc,0x234265820fe45efed98f,0xbfb66383f90cbec8c6a0,0x83f4516ab60c5aad83a4,0xec7d5e8c714f91e65ee,0x15c3849e68efec081960,0x9b8c08f04dc6047efec0,0x8194bec8c712fb1b32c5,0x3a346ccddfd4add54677,0x7d1b24277ed28c92991a,0x7bfa95baa8ce1fa0ec0c,0x121846b8d1889d64835f,0x61f88a41f7aa32e7c3b3,0x3381b443b689212b95c6,0x8ca3cb19d0f92331e3a8,0xcb24ae28a9c4d8d39516,0x4d9287a297a518fdfe15,0x1d0b9c2b870aa39a57a8,0xc208d3f8c5ae18124df7,0xd084ebe70822ce8877d7,0xd09d7ac48453f7f91a1,0x6155c3eb870a13dad246,0x5563920d775fd45d1229,0x3c1354666f0a61197bfa,0xe636f828f3287ea15ccb,0x5e445e06606ac1c54743,0xff16282d0931a315bec,0xd0909a36f1163b689465,0x2af0cd903e31a3257f47,0x5194113c634664bfd2c8,0xbc909c2d1a32aa1a49c1,0x435311451b938286a623,0xbe112a854688fa206546,0x6de3f907c9891bf78c8b])))))
def g63H8 (j : Nat) : Nat := if 11 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (natLimbs [0x85c9e12d,0x4004700000002f000000,0x305cce0f500,0xc139f245cc0d77a0,0x2a8c25680000a011c000,0x2c39258113000000000,0x414e00000303de00000,0x1871a00000000034,0xce00000602c20000000,0x3829300001402e4000,0x4831ba03c201e5c0000,0x3057ab117580d9bc2fdb,0x1d500000407e282e450,0x6e6a01c128ace01ad401,0x4f80d6c00003c42b8000,0xd0498e1d41c16c6074c,0x80fad4049a01b4f035fb,0xf21e07b1d2311049080,0x4e30209c03ff50736000,0x60a14016d00000d0e4,0xf20899842508805a0310,0x3c34060102000000,0x2c32fd8175e0cef41,0x978d11f8000000001620,0x2583b08000040d120000,0x102e850f4c00000,0x809b403d700000a05c14,0x2b26072dd080400000c3,0x57a81a1000006073a83d,0x4d868100001208180000,0,0x85d9000006098cc3c9c8,0x6be80395c09b00000689,0x3ed02da00000c41eb837,0x5a00ee00001433de03fe,0x8237788685,0x9140000000005000610,0xf0600000000000000000,0x809f8004e70d2,0x80000000006811400000,0x406d300001c,0x1f20c4bc50180c02df60,0x3900000100fa00000e04,0xac000000000000000000,0x285890000000001,0xc434e039fd0d8d3490d1,0x811300101c282540c104,0x808081000c004080010,0x40000083247408018681,0x2054083081828b0218,0x20f1a300030804483001,0x40010610482020038002,0x3030d0a6000510000000,0x1010c048090c04201,0x3c18193042c188080ce8,0x314041a2003038000080,0x1c100810e0c084002c,0x30800106801410093000,0x8200006c686222468602,0x180080204a1b1e0c00c0,0x40590204043830600282,0xa104030240b0500000a,0x404284169814302007,0x820a10082002d3800428,0x1173000187000003d082,0xc5000c0041e1a1028204,0x801072c1421202041030,0xc48001062830b080c603,0x182c00f080818b000c00,0x80869d040c48b16081,0x8b0a6890006040800608,0x1010204182040c0800e0,0x4100c482404c00722,0x38603061c704020c2800,0x4140850a103030a3c090,0x20400300541810e0800,0x1000488204040060e080,0x9120000104140801214,0x800c04000042c009040,0x83002418500080850e,0x400a0004085022c18a0,0x41890e0878d0c00081,0x14105000028984000400,0xe04003060c8,0x8202040860000281023c,0x3022c0832800180060,0x828b064010a0a0808202,0x400704100840a000000,0x18208080800210000,0x2001830810202040888,0x10008201000c00002147,0x20408102000840000,0xd000c0070004380081,0xc000021c2800e0468200,0x38300160460002000960,0x60010d02003861a04804,0x120c0010220000061818,0x1020030d240408500280,0x8e0200007021c0840010,0x300000061400107060,0x4009040c0030a04c1002,0x2c083020018306002120,0xa0048402001860400201]) else (natLimbs [5141,0xa80000606de00001151f,0x14342788357115b216cc,25167932,0x1e680000b0aeec0ede40,0xa1003246059ce8984000,0x6203f820f,0x80000c077560c9f42808,0x859bf07630065cc2a880,0xc7e00001f379000,0xa0da8033e5045,0x90964000000000300f9,0x3424b800006,0xd35a1d4f81510000021,0x11800000000000000000,4438949888,0x1c0fc9056ca0e66,0x3810a186268090be,0x192bc234f08b69055361,0x303c3756032d2127a000,0x2c39008520802b80000,0xa4861c910d,0x819d8000000000000000,0x30fb00000000,43,0xc983880000162194b43b,6946832568,0xb06ad61d78000000,873189376,0x401f6000000060705a,0x14028781e3ac347383c4,0x12158833f5c86adc,0xcf341c41838c4872141,0x2ca35217d11580000d0e,0xce0000001e02847f0000,0x1282a6c4220000020d31,0xc1f2781fa8039300000e,0x12000b5582a710ded01,0x4cc00005015e20a0e000,0x2121f800008115c0000,0x1015f00000c2262,0x40f98335d0c44000000,0x7021500001a0d0f40,0x2e00000e0dbe00000000,0x60699d11802147501d9,0x5093030d43409d3c1918,0x181917f45018,0x28e90848000000000000,0x9d1ae00003c3768000,0x40279a02d342aaa85c7,0x21096e23440000000004,0x950a1c038074f029600,0x82c880000000,0xc15c80000000cc0000,0xbb4000000000b06a2,0x2012880000000018,0x22fcc1aea03a60000000,0x208f200000000,0x70328908904095,0x800007834290e7400000,0x12237212fec07b4c,0x19a00000c0e1a0000000,38027264,0x5720ee6e9d590063,0x121c5000004,0x4c6d012f00c10000008,0x331a0d368262302ef000,0x709aac034000000046,0x10000000000000018816,0x103200000000007030ae,0x11ede0543c1a3107c400,0x3430780000000,0xc277d00cfb0af,0xc00002014a00000e0df7,0x20ee0000018796b02100,0x3817980000b0c28c2,0x60400007859d30926000,0x14379d01aa90e2ca09b,0x4408330686e0c2400000,0x40820421c40,0xa5c8743b092ae066883,0xbbc013ad097d8261c404,0x44834580bea60b7b8006,0x904bb00000c18f400006,0x592072a2014673f9f0,0x40cd0f584081401a3e04,0x84d00d9424b880508019,0x33076d61a340000082fc,0x1101761aa74078202194,0x740000010164502b000,0x1c428403fa0d1,0xac000005070000000000,0x14217c000000000e03cc,7408672,0x3f0bef097030919a0,0x554c25c00000f126d01c,0xc9003b000000000081a3,0x280e59067121363,0x448f1a263f04a67a27c0,0x2124e0000380,0xf284085120000003c17,0xf483a810bad40ec10013,0x187ee20e6e0000000007])) else (if j<3 then (natLimbs [504166595,0x4b80000c07c1c227f02f,0x5f025f00fffe91740221,0x285a900000a0be9826e3,0x81ab0000000000000000,0x90cfd4842f5110086,0xa000000000103f2c037,0x70000001308000000000,0xc0952000000000686909,0x15c0000000000000000,0x1c2ae80000000,53435,0x441b90837f282b5a12fa,0xa00f6c29940093000000,0x11d000001cfcf60,0xebc8047f8592a12a2016,0x8841e0000000000c23f,0x1081b4111141c6f,0xc44be2109306e8c07240,0x3a918661000008158400,0x708533d04c00002c22,0x8f84e6304a561a540000,1592224,0xa010f6019c000060,0x86fe0e4a0000201ced07,0x81108f4e1ec2c13b0000,0x90316000000000205e3,0xc8a780000601280,78336,0x241f700000000,0x1433f800000000,0x102269c0d350918448f6,0x40c26c05000000d0b9a0,0x4093800000000100,0xcaf826530322c0ecbe0f,0xffc2cf00683810b6c165,0x5c21380000411b3c0153,0xef588f38443f20fb00,0x202fb106ff6186800,25477120,0,0x18009a06de000018013a,0x82a83109a00003c088f8,0x387017540bf7420c000,0xa256b440a8000,0x807ef40abb425a80000,0xc216a83df800002,0x9dc0000000002809b00,0x142f980000000,0x24413000000000,0x281f270a92,0x410dc0000006f5d08da0,0x2831fd0f2a00,0x1c16600000a00aa000,0x8977000000248,0x800000851530270613d8,0x1021f00b2974d780,0x3d00823200001802c882,0xa4000000000000000000,0xd01500000341b8,0x80000500e80000000003,0x5810000000003c40080,1921,0x6cd0cc4000000000701d,0x7f08240000204af00000,0xa0a39c90e143dbe00750,0,0x78931000,0x6895c40f6,0x4000000000504bfd072c,0xe151a294b184fee0998e,0x1e2b833700000c081662,0xe381d4f08b580cba60c,0x36018f00000000000000,0x3c07f000000000041516,0x80bde038ac0416000004,0x21600000000000000000,0x1025420116e90e8000,0x6226200000000000000,0xf020a0000280e80,0xf021c00000000000,0x40bc40000000,0x601b9e045400000000,0x80dba85df,0x10cd1005c40000783bbc,0x679215f242560000000,0x1815a303f6e87d4e03,0x67023634474c88960000,0x42fff823550ed3,0x602ac0000326ead12732,0x3a0839dd00b0308f2e1,0xd584024f865a5026880f,0xc602a700000508542229,0x901b0c846280f30a0e18,0x82300000060adc000000,0x111dd602ec00,0,0x381f720d27622340000,0x70100dd200002c3039,0x92080faba0f44000010,0x475f04ee2106dc44d800,0x5036c0000240d0308d,0xb049dc0759f412e01c1]) else (if j<4 then (natLimbs [0xfe104688,0x5360b62e2274c039484,0x4794ddc0000003aa0084,0xe0000000000000000000,0x30da2e243c0000703140,0xb5021459c4696046a00,0xa0040000030619b0a,0xac000004351e86c9e0c7,0x80000000004a29200000,0x2c20e308fd044d8c,0x3b1c35598650103f822,0x500000108ef30ab180a,0xfe00cdb88cce11820000,0x43af8000000000825d8,0x58272905c6000014,0x41f8104000000000000,0x480ed0000021e3043d,0xc908b700000c043403db,2895701,0x8803d48f0a2070000000,0x80f3c000000000000,0x80c42a0f1400002089,0x49004200000000000000,0,0x6018b02bd8000090,0xd3fc0b72041880000000,0,0x1ec448200000e06cb,0x128b446a000003051ae,0x7ac0000000000066600,0x1418d00000709d509b,0x940427c00920073c0000,0x103a2087113094881e0a,0xc268e013dc070f608494,0x234481c3f071e79c7e03,0x702894000001c0228000,0xe029081a080000,0x48819e09a1c0060c12e8,0x52eca0a24001b6c22190,0x3e50000000002c03d000,0xc0dc2000014327b017,0x3411bc00000000010914,0x606ae00000000000000a,0x5a102534b409e01b8f1,0xdc61fc783cdf8179d09,0x3400000000038919604d,0x6000000000181a300000,0x208a7000000,0x5a27850f9401,0xc9a81c48000000000000,0x4859990207c10f,0xe435e0085d507c3005cb,0x496d821700001422cb8,0x2ae00000309600000000,0,0x7844dc09ba00000020b,0x80000f0ee80000000000,0x9101400003022e58,0x49140d228036c0000584,0x9990a20a1f8c00000053,0xf60dde000000000106fa,0xa07f660353827b800009,0xdd1c09a800000000010,0x3e342540113760506103,0xfc21c7c415c6059030b1,0x61430c00000000060bb8,0x1c4432003a000004,0x211c0000683b5e009400,0x304c2be9076e248be000,0x1064cb0a7320ad,0xb401400000309db4157c,0x32279f0806000038,0x182895430085012b800,0x22ac079301808000,0x12900001009fc843c,0x30349006f380d4001ae5,0x89284118721dcb031c70,0x10ca0a84408760068d89,0x2630755a0e440000186e,0x550c6b41eac000050352,0xd01d7a1dbe036ba04940,0x1623739218b040610,0x27c41bac8120a0912a08,0x6a60aa80000587640000,0x200cc581b5312bb,0x215a70421981c2000000,0x43fd882180000000,0x40ac181d,0x75048d88299f02d04161,0x6003f0000175456,0xad5803c9014ee07808,0x9818522d12e40000000,0x10566a012800000000,0xf07b9414f00000,0x300c990c38824d400000,0xa252241af62,0x44020506c06100000706,0x8fd08ba00003c2747860,0xb0ef761b8f433e80000,18250,0x8b4000000000187a500,0xe18dbc47150073309,0xa9c156c0000085db0000]) else (natLimbs [0xc3e009f0,0x203551017d00,0x6013c000000000b0b,0x780000030cf000000000,0x80a2c0000302af00000,0x40e94000000000000000,0xd0dce41,0xe514065000000000141e,0xa94089600a5000000000,0x1c28d000000000000003,0x8274a816b0119c010940,0x7853120d98e0e1003,0x8cd866031065e067c000,0x207ce6053a000000000,5,0x89244d03322160000000,0x9121400c700000000,0xc0f1be06a0c42ad854,0xb000014006e808080000,0xf065f21050000000000e,0x79cc1c0c00000000090,0x4c3a0bb8000000000200,0x234001dc052000002094,0xa00000000000000a0494,0x3c27080000c0afe0,0x1ea62d82235016380,0xf49c2a96084220e9e223,0xf80000303859000a0896,0xe812e000004073940f67,0x806b00000308f6000000,0x78433b04b361618c4,0x7f8000060652816da423,0x852239012fc0000243b5,0x800006030581cf8c1fc8,0x6d5b0401a0747004080,0x3551025d40ceb8302381,0xea000002166000000817,0xc000000000000005a47c,0xc302c09627,0xca600000c3a8e833600,0xd4224eec39c80000000,0x80d4c0000000000000,594641,0xc10580000407d7602ace,0x52400c3a08e1f090001,0x400006845f00000000,0x280ed70623503e020c3,0x836298528b04bcc1d24,0x37c00000c12df41efa4,0x3a69069cb08cba004b82,0xc3dd5db0000121ac0000,0xc02cdc18820155,0xe8445000000000103fe4,0x1fdd0da920d61d13698,0x5d7c0522000038300800,0x7d2000000000500d,0x9e0263c1b71043380000,0xd101a0000000001003b5,0x5d3a1a88000000000e0,0x77a00003424fa86ce000,28756,0x801b2c00004023e00000,0x183cfba08c711680,0x22f303c430646810bcd5,0x20fd21c906ff00001e17,0x3dc0a6085d1000000000,0x1883f0000000001,0x81b0000000000000001b,0xcf8000050a5c0000000,5933596672,0xe0bec60eac01b5,0x88071648ee0000000000,0xa040200001511c00,808845312,0xe0c2d21d19c2978000,0x90f3a00003424c3027c,0x3100dc15c20015483d0d,0x16c01444000000000a0,0x6e681e4bc0b10000060d,0x88e2060c48100000c0f1,0x3a14d3036d105d2509be,0x241a5d897b010260,0x112ee05bee0513c0,0x9c054d007c00000000,0x8118b095241278410a,0xd4440800000000000000,0xc1dcc897a000006096c0,0x284d2000000000242,0x2052240d086560190aae,0xd183ebb05b301c2ec2ac,0xc843d0000000000c0edb,0x82e6a0de281f9181508a,0x79811c0c0c1c0456488,0x2ab111cc0d9203ad005a,0x371011420b6830fd02b4,0x606ed01439c451180310,0xc2e30248200,0x911a030e8263d87e840e,0x1e0000144a280000409c,0x5e1bc000006b74710aae,0x8210000010,0x95f414bb0473c018822,0x48702909820430a70408])))) else (if j<8 then (if j<6 then (natLimbs [424869946,0x300b3902c6213098,0x3f642b6e05270000000,0x2c25c886acf0064000,0x644ea0000,1055436,0x187158113da82808,0x41400000f0e8a0000000,0x607d10000020d00000,0,0x40242c0a6c621c940e58,0xb091e00000000000,0x20113a18a801d3800,0x900a4a1b21c04d7820,0xc00000000024439b064e,11,0xefc620b000000000010,0xd6a1cf1c43e00519a07,0xf1012c78030e8852108e,0xfa185fc11d8000060efa,0xc073903e260ccaa,0x14b400003001700000a0,0x2400000086fc3021680f,0x5183c0100f7ca8fa0000,0x38150280ea708bc00003,0x814d8000000000000008,0x414800000000108179c2,0x9f8341e0704c1400000,0x284c40000140a1b4156,0x8000000001c132484b5f,0x139401f92895600c498,0x66ae04f08169b434e800,0x808144064400002850,0xb50eb32251f0473f862b,0xd12dc61ff78033705f7e,0xb5d4065a42f7e80dda0,0x45aa21170251f092c80e,0x1c609e48207802348059,0xab4d58340d00000d0294,0x58078000012,0x834829dc08c77064200,0xc4588000030a2e000,0x81eb00000000014121,0xc000028153f02fd800b8,0x815ba8472e440e000038,0x11c28859c100e0000343,0xf5985cb3008a00001417,0xaa011f0000000001c030,0x405d0906892005400000,0x804868169c000000,0x3014d4245c0000281,0xad30508a069ec3fbe819,0x9000014190b44a11073f,0x8034a0000040bbb022fa,0x2c961c1c00003045900,0x80c38000000000d07,0xf800003012ac8312503e,0x98143e80560000041246,0x81f06402d708a8510ea0,0x1839a3888ac09f400,0x301bc7098200001a10,0xd90313f84ebd0c600000,0x704ba60ecd804b0,0xc3b6f029fb0aa6000000,0x502d2000000000100,0x1100000d0f8c405e0434,0x50000000000822e182d6,0x3808490def8150400000,0x81264e89710005d8,0x682006ec1d8c0000303,0x83d0b69a89dc0000482e,0x70122b21bf702ec40877,0xe230903b4605095,0x2ec0000380c90000000,0x38083882e4408,0x43c01f9030f680ee10b6,0x5c894042553854000001,0x217a7420d00000a1121a,0x6bf806430109a0504e0,0x9400000283c1e044fa06,0xc304848000000001618c,0x4000000000109fe00003,0x43dc3879a306e1284238,0x929811700000a038f84,0x7188f450fcda15bc804,0xf00000905c2000000000,0x206dd7029ca003084658,0x8269f0f0a00000000000,0xa0a8e000000000322,0x2c0000041066429a9065,0x1b030360378000008839,0xa062e0000044289e722b,0x7020000280eea083750,0x730a25900000308d6703,0x9fc07eac10778624212c,0x1c8826c0018095320876,0x419b3e9cb00000212cfc,0x240e00ba7a4c50000061,0x949028df05bbf083a006,0xc4030680000b0ee240b1,0x40000281c410c9b425b7,0x8057883ccd094dc0bfc0,0x8044000001d1]) else (if j<7 then (natLimbs [0x100a0004340000081d38,0x500d840b9540fd14,0x2b2c02c2000000000202,0x2c000000000200003c17,0xf12f8e19c80000,0x58870000006161400006,0xa200000605944109c0,0x25800000000000000205,0x5a103800000000000000,0x3c20ae6726,0xc196cc28628641b,0x11e2c0fc000004059c00,0x707b4f06,0x4ca1eec0000588ed0000,0x1c135fc279485c4010e8,0xe1973823228481000006,0x165ec06380000d003580,0xcc000004848200000802,0x180000502bc305a22040,0x4226b4019a41d6c,0x602d5a085b207ee4,0x35b80000b09a60000003,0xd3d84e3d0ca8216f7c23,0xe8000080943c077243de,0x8000040fd52026402072,0x3310d4b403d3504b68,0x44e0000121c700000000,0x81da842700000,0xd40000086f4,0xe0f38814c00000404f00,8653056,0x384a0d00ad407,0xc9616d4844158489c045,0x20000181ec487918087d,0x806fd42fcd01f3c00bb0,0x17164211a81be301ed21,0xfe00000206db00001400,0x5000007028c00000a0ef,0xd84c2e08fa208df22399,0x8455a03f271270e119c0,0x7d300000e14a640,0x32885c30000000000000,0x205768105dc0fa00000,0xc085cc03bd84010,0x50f9f00e85424b00,0x312956212481f6800,0xf11ca4256fc17bf842,0xf00001817e9408cba05c,0,0x1407d642c60000020,0x1bf406c80000582ef20e,0xe1023240000707570000,0x160f7800007804b644e7,0x408ac00001a6e660da40,0x24071108d31a8fe00,0xc35880000202a3b4e,0xa3821e2823cb02a4e1b6,0x6f40a18085211bfa20bc,0x4394b87861039b808780,0x48863000000000000,0xd01e3e1c5d82f,0x11882480086813580000,0x40e0800002425e5,0x2541069c0c41402b00,0x22119c164881,0x4d70f75a02e000006089,0x9c0d8739fdc000040394,0x38048e87e11,0x3c8a162a030620975d0,0x758e0355045cf0674b00,0x81816bd8169800009057,0xa00003811b0000000000,0x10574000016,0x18b5c3ee102f90000000,0x2023b0000030baa000,0x200148000000001a051,0x8004b0000050d8f0165a,0x4031a88f900c90000018,0x1a005d3a0ff52209400,0xd0e8322518000,0x828800000000000000,0x827bb058e0000043657,0x24bc061000000000000,335977344,0xd220b564023000002a20,0x82d02c0000000007072f,0x141f0b510e800000,8872448,0xb4800000000000000d0a,0x4c141400001006f0000,0x1215cc00000000000000,0x6862e000000,0x4153000000000041,0x5d682841000f00001a11,0x9800004089230f97c0f7,0xc0000000009035200000,0x3084420e680,0x40247f01c200001c4,0x5200000c01cd41cb8000,0xe1ae00000,0xc10fd0080b834f6,0x7e7b0d4f824d2c09bb0]) else (natLimbs [555499520,0xa26800000000000000,0x50747e0fc502294c3590,0xe00ff4104702f626,0x83a00000000000000000,0x609fbc4724a22,0xd0000001ce0c43ce0554,0x30345624dfc21480000a,0x4500000180bf80000c0,0x967a24ac000000000b09,0xb221c8fd38100000a44c,0x9221e800000000000000,0x380ce8000060ad60,0x3c7f81577007c00,0xd4de4000,8540,0x40000407050000000002,0x4065e800af09e201ecc0,0x3877c00001013ec00,0x510cd4091ac3b,0xb1216c24140000,0x5005e39c8400005,0x22360000000000000040,0x18d00000413940000300,0xc5000000000000000000,0x506f881f31003850216,0x1203380000000000,8461568,0x1018300000000,0x18056680dd0075c0000,0x8127f85ce20f08,0xc0ac703cc98755c01ff4,0x21924345800005456481,0x68ac2af60267103ec013,0x3dc408d80f3710420086,0xfd3778837e000016016c,0x6860ba0406a061a8,0x3388000090bbba22f800,0x7005f0000000002c25,0xee847c844b4e01318126,0x985ba0000121de400000,0x1609e8c22780,0xb067aa158c0000000,26749,0xe606220000283f600000,0x40e00003c1d1800000,0x1b0400005d3589c,0x2f5c2270000000000000,0x140990000000000f115,0x40000140f46843aa4e02,0x218edc2e0f83c7906980,0x81d93121860,0xe5c0000480be70e15c14,0x8c000048224b0caa0000,1,0x4175d2266311c7c0ae48,0x3840a362711f7003d601,0x45602480000000000005,0xaf0122c0fec4208982fe,0x9a075f027620a9743848,0x32c71306a0b50000000,0x90ff2212dd000ff84,0x540000000003c3940000,0xe017e00002817900000,0x9cffc000000000782624,0x243d7502c3fa,0x26c00002b41d80000000,0x4890bc202904a7d0d4,0x2006d3833f70c81,0xe0d6400000000010b712,0x178100cf000000000060,0xa4800000000000000000,0x104e4005660000,0x380080000161d0a,0x80598000000000807fd4,0x295800003072461ebc00,0x184b4005be00000009,0x9903ad70691422278160,0x4884800001e136dc4ace,0x12a0000000000444280,0xf0ef12079d419bb04,0xce000000000383380000,0x30d4c2051d443fe03d3,0x8005800001835fb83807,0xfeb80902833d0000050,0x6a80000182f800000000,0x5b800003896620bc,0x360d9ec48e68606f0234,0x820fa02a51886b000004,0x12340000401160000022,0x10143890000000000000,0x3418b30185d129e60e6,0xce9b1002090000121798,0x3029e7023cd52100,0x96c0000160db442,0x60800004124ba89d0011,0x98000000001a1f035120,0xa0441808adc1f1cc3d15,0x825a90f636842b015d80,1408,0x36101afe109800000000,0x83f7b0666,0x1820edc435502660]))) else (if j<9 then (natLimbs [386,0x45f077800f08c3ed7887,0xd60c4a623b1810798730,0xa067380163c0e9b87a35,0x8fcf9fd8000008643c0,0xc64a1ae800007858d000,16658,0x700a0240d7006d000000,0,0x2c0b038163c09f802,0x1ec03378000000000000,0x38118fd1b8010e,0x521150000000000,0x93fb04222895c0,0x1012dc09240000000,0x185d4810200000082c,0x98000000000000014261,0xc8862000000000083089,0x84558008200000035400,0x101fc0c091800,9696694851,0x50000060983017608929,0x603a9023ae418c289576,0x3482003be89ce829a21,0x142000000000087e9000,0x83150000,0x423d7288af0633b0b81,0x179e41df00000e03c60,0x423580000d089400,0,0xc42a00000608082237,0x4830e80000000004116d,0x446280000d0a7ca25a5c,0x17b0000021298806e5c1,0xa68000050c93a07a6832,0x2405f400001a19a40000,0x5e000000000341654,0x88c8e120381533c342b0,0x62c1120ce20780000405,0x3d000012262501d10000,0xf0b4161079033208800,0,0xa0c3d01fb4891a00,0x127481898000070a,0x74a0b5bc31780000c44a,0xc00000000000000006d0,0xe241c829ba885690fa40,0x2846d0000000000e0,0xff4c45e8000020c7c40a,0xf8000000000e04fa0000,0x34026d048b0000141ed5,0x42cd300f8c121a202540,0xb022121f4380,0xac308dbe0acfc05a5c34,0x90a2651003280b940000,0x535590a280000000000,0x84396440c82083433180,0xe089920eb94478307,0xa400001a0b2d0218584e,0x720940409bc8436801c5,0xd06f4000000000000000,84343040,0x140f68000070141f41,0x5400003817c108369104,0x600001426d00000d409c,0x8140e138180000000000,0x34015800003093800,0x284b9f067500001401,0xe400000000000000e25c,0x4014c10583e035800000,0,2146304,5394554883,0x4d06767100861f640000,0x60876c008c0000102fe0,50466904,0x48e0000000002416d800,0xe413e819cc43c5d01e,0x2e064a81ddb91171084c,0xa0bdd41602800b00000b,0x8000000001170000000,0x200ec405f8f07,0x96000030336a05e40000,0x284de00000,0x2c48b00000000006,0x23400000000000001e2,0x28000001873d00001e03,0xc80000487f4d005ae163,0xd0304d018e0111741961,0xc104488c460072000024,0x293184c500001817c440,0x5e800006d0ea20994000,0x1246300000000000000,0x45122b0d480000000003,0xa6e8810c1010a282c750,0x15b20315682b40000507,0x250c50000014180a835,0xb40f8a00000538220239,0xa0434422bc0000006cff,0x44ba258c03d0a08caf1,0x18c00000000000000000,0x604570000,0xa829000006015420d68]) else (if j<10 then (natLimbs [0x50000000,0x78407000,0xc0c7400000000090a5,0x46111800000000030237,0x815e241b7683b450b6f6,0xe92448700000d0038a1,0x6a8904980000f090d80c,0x64000030913112c3416c,0x1c36c70880e071b4233e,0x8229086cd00000000004,0xae800005038e00000c4,0x60837b0000000ba8000,0x5038c00001a09b80000,0x6030000000000c2f96,0x6e2a110e00001c16200,0x402154063c00007d3,0x5f911220000000000000,0x30c9600000016e80000,0x161cc40000086d66,0x129c0000000005851300,0x21ae4c04e02389911,0xaa00002c3a4000000000,0xc13d480c6603dd00000,0x6011c0000507bc905640,0x283900000000,0x84ab00000000,0x3028c00000c0889e18d,0x89550066400000,0x42f2c094460b72000034,0x31b8000000001006ef42,0x9600000106940000140f,0x28000000000e0ae80000,0x12051400000,0xc00000040,0x81ad050f00d8c0000000,0xa126c00007859,0xf30fbec13f40000408a9,0x4045800002c009c03200,0x7cfe0f2002df8000000,0x1c0cb8000000000000,4428267520,0x503e6b06d9,0x41bcb03954837da11f10,0x1caf1181800005024900,0xa8c0000000008123f811,0xb241567830380991c028,0xc000000000e09e800003,0xa24006e90bdbc228ec,0x11a221e000000000281,0x67e874b24876a2421411,0x80839910655e153dc3ed,0xf86ee00000e1c8a44c05,0x8d7c038de2525c160b0,0x3e30442a622c2011b800,0xe0e6b41c77c27c0000,0xc08f040c2c000028504,0xe013000000441d020e3f,0xef40151243043871e60,0x37a0000000007093ab02,0x5f80fcc000000000a4e6,0xd813b342868000000001,0xe149400000823d000000,0x14090d8883f039041,0xdb000000828f40c74000,0x3e1a091d00001c255,0xb9139006c200001a118c,0x44af8000060e94000000,0x9a80550f060a8132c00,0x404b6a018400000000,0x486ec00000000000000,0x6064720893a0925c3c38,0x7dd0000000000000000,1672,0xf7000000000091c56822,0x10000000000000000000,0x223a8827cd84f39,0x106600003d13b0088f00,0x1e0b8800006036280e,0xb0000000000400247122,934042,0x2e7ff20d2c0,0x84a5f03d50000000,0x428f0000000000000,0x84950000000001e0f1,0x802d6800007103a00000,0x435e8000000000000024,0xca305c2000000000103,0x860000000000e1a20000,0x386560000000002c2a1,0xd034f00001212bc00001,0x9d10e27a0e3800003d,0x47b00000000000000000,0xa0b4a000004466c065,0x70000180f2884c370044,8408044282,0x415c1a1c000000000f0,0x86360f3c000072095b0c,0x36000006a400000070f9,0xa00000000000000c0cb3,0x221b0000078453109060,0x2e9ad682708076780,0x208000000000007b7816,0x22c30c00000000000000]) else (natLimbs [8,0x1286a17a10266e807d80,0xe58c0a41c05e40524500,0xa080bd0435a80000e000,0x80000000007822240379,0x80873414a80000b093c4,0x9a000001231f7010000,0x1c1e18000031024000,0x85fef0cd60000,271846,0x816bf861500000000014,0xda102755021e8256000,0x38884803980000243b,0xf80000010836077c0000,0x70c20222ec00000,112,0x12074104000000000000,4355784704,0xd0cce00003438300000,0x12910b442e007750,0xe22cd81408000000,0x402dc0000008e8000,0x689330000,0x2112c00005851f00000,0x40e2c00006834e000000,0x381813018300001c0,0x7b8c307507f3603a4000,0,0x687e00000061534,0x7840d00000018e40,0x387ad000000000104,0x15e02442cfd000dc8028])))))
def g63D9 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [0xceab5a32,0xad3ce8b5a322d3ceab1a,0x32ac3ce8b1a322c3ce2b,0x1a32ab68c8acf3a196cc,0x864f389938e859b32166,0xac858e38963ce870f389,0xc3ce84cf38933ce461b3,0x1186ac460e39156cc455,0xab1153ce46cf391270a4,0x48ebb1a3cea69b329a68,0xca68f3a1a6cc868ebb17,0x3cea5db329768ca5cf3a,0x176cc85cf38978cc25e2,0xb0973eec50e3a946cca5,0x1a329438e851b32148cc,0x251b3b116aec45b32916,0x8ca45b32113ce6f8f393,0xe3ce6ccf39333ce8f4f3,0x93d3ce8c8f39326ccaed,0xba1b83ce8f0f39bc3ce8,0xc4f39b170a6c4f3aba6c,0xcae8f39ba6cc6e9b32b6,0x6cc6d8f3ab96ccae4f3a,0x396cc8e4f3ab56ccad4f,0x3a356cc8d4f393538ead,0x1b32b438e8d1b32346ae,0xcc0f3ab038eac1b32b03,0xce8c1b323094e0c24b83,0x6e84ddb21376c64dda9,0x9373ce49cf39203ce898,0xf39a63ce87cf399f70a6,0x7cf3aa568ca94f39a568,0xc694f3aa468ca90f39a4,0x68c690f392468ca89a31,0xa23cea8da32a33ce88da,0x32233ce48ce3aa168ca8,0x4e3a2168c885b3b1e3ce,0xa78e3a9e68ca78f3a1e6,0x8c87a5381e3ce434e390,0x93ce440f39033ce831b3,0x20c6ac830f398c6cc630,0xe3a086cc821ab20838e6,0x21b31886ac620f3a0f3c,0xe63cf3a023ce609c2982,0x3aec38f3a8e6cca39a32,0x8e3ce639b318e3aec2cf,0x3a8b6cca2da328b3ce62,0xdb318b68c62cf390b7cc,0x42deb10b3eec1ce3a876,0xcca1da328738e61db318,0x768c61df31076cec05ab,0xb016cca05a32816cc604,0xebb0a3cea29b328a68ca,0x28f3a0a6cc829a320a3c,0xe428fbb0638ea19b3286,0x68ca18e3a066cc819a32,0x63eec01b3b003aec01a,0xbb003cea00e3a806cca0,0x1a32803ce800e3a006cc,0x801a320040a875132c01,0x2ed144bb4412ed091b92,0xa40e4a91b8aa40e2a903,0x2af40caa5032ae40caa0,0x53b2d40cab5830ad14ec,0xb1032ac58c4b043b2b40,0xcaad1329c44ca484bb1a,0x12ec5c5bb1418ea51930,0x9412ec45132b344caf44,0xbb3b44cac44bb3a12ecd,0x84bb3912ecd45bb3418e,0xad0a38b412ecc1032a04,0xca7c53b2558c49453b2,0x448c89043b2214ec8d43,0x1a310ec8463aa114ec78,0xd381e18ea251329040ca,0xc4bb0e12ec2c5bb075c,0xc41c4bb0112ec285bb06,0x18ea184bb0084c8160b2,0x586a81602a0584c4160,0xb10586a4160290586841,0x61210582841602105846,0x4160990580641413a840,0xce4109bb05ffffbfbfcf,0xdf7f7fbdddedf5f9fbfd,0xfafb7cafcfe771fd5230,0xd4a30d4630d0630c8630,0x98230886301523014a30,0x14630d5210d4e10d4a10,0xd0e10d0a10cca1098a10,0x9821090a108ca104ca10,0x1521014e1014a100ca10,0xd4930d4530c853088530,0x48530195301493014530,0xd5110d4910d091090910,0x8c910509104c91015110,0x149100c91098450d4830,0xd4430c84309883098430,0x88430588305843048430,0x148301443008430d5010,0xd4810d08109901098810,0x908108c8105901058810,0x508104c8104401019010,0x1501014810108100c810]) else (natLimbs [0xb41e9834,0x505be09a40f2819f02ae,0x3f404a8048fff5fe5bf,0x917eeefd1df8b3edf7d4,0xcf9c9f1c3e087bb0f691,0xeb83d407a2af385e593c,0x8378acf08dde7bba1769,0xaec55d5eba8a74a6e8c5,0xcf739bd72f0e521c87b8,0xd87152e1c9c20b80b6fb,0x4de31bacb7266e08db7d,0xb59b6866cc8d8e9b05b5,0xdd6b7ad5f9a99b4ec695,0xad195a1133de674ccdb1,0x997b2f6656ec9b591431,0xe96346c5a589a30f9614,0x6c205824b0195fc8bef9,0x7cc2f765e78bc45773ae,0xc25d3eb9117122e055bc,0xcb6b96c5ad635a64b409,0x6712ca558d0b0e16052b,0xa956f2ad2158a2adb554,0xea9bd51e2a0d53a6a605,0x4a9292651daa2f5441a8,0x5550349fc93d7a77b4e7,0x29c35369a67f4cba98b5,0x2fca5d84b6a96192aea5,0x294a02937d25f249948d,0xe90d520823ea47a68ee5,0x1c7235e46608bf5161a2,0x86449c88610efa1a742d,0x284d5080a0d9415881e1,0x2520223ff67f4cfd29f,0x7e3e887c58f7a1ed03d4,0xe79f4f279e303c2277c8,0xede9d843a9c7464e731c,0xcc391e7148e0e9be1374,0x86d64d979af2353a6980,0xd0c19f63372659cc9698,0xf7318c6230c2a981e300,0x45f38bcd17622e6c5c24,0xb7716bb2d1e5980b1b16,0xb2bce56dcacf95812ac,0xc54d4a8114cd294051b8,0xa21142a27da4eb89bd13,0x4925d44b3c94d127624a,0x48b490411db235c4650,0x8b29141222e43a485e10,0x8920e0414481b10131fc,0x43ec87bc8f431e263bc8,0x7640e981cbc38706fa8d,0xce1b4c35d06a00d0e19a,0xc32906318c3117e62f3c,0x5d20b7f16b22cb85840a,0xd9154829e451b8a0e13c,0xa26f84c18959125c23c4,0x460889a10b220b840187,0xda0f641e2c3b1873c0e2,0x41b6835006780ca418a8,0x30185de0b7216442b705,0x4a0a46140026604a308e,0xa111c20c83ef07900e5c,0x1b6834506340bb815e02,0x9204d008b00fd81d1034,0xe05ac0a301210206035c,0x59009200c200ec01000,0x9ea516629459ea9126,0x2a449ea90a62a429ea8b,0x662a2d9ea8b262a2c9ea,0x8ae62a2b9ce8666ba199,0xce2666b8999ce4626b91,0x89cc86a6b21a9ea86a62,0xa1a9cc85e6b2179ea85e,0x62a179cc8526b2149ea8,0x5262a149aec46732119a,0xc8467aa1198a8467a1bc,0x9e86c67a9ba98a6ea7a9,0xb698a6da7aa3998a8e67,0xaa3598a8d67aa3498a8d,0x273a309ae8c27aa3098a,0x8c27a9a598a6967a9a49,0x8a6927a9a298a68a7aa2,0x398a88e7aa2198a88673,0xa1e9ae87a7aa1e98a87a,0x7390d9ae43673a0c9ae8,0x327398c9ae6327318e9a,0xc63a7a98e98a63a7318b,0x9ac62e7a98b98a62e731,0x879ac61e7a98798a61e6,0xbb019cc6066b1819ea60,0x6629819cc82a6b20a9ea,0x82a62a0a9cc81a6b2069,0xea81a62a069aec0273a0,0x9ae802732009ac8027a,0xa0098a800f39483ce320,0xf39413ce304f3a473ce3,0x1cf3a403ce300f3a463c,0xe518f3a3f70a8fcf393f,0x70a4fdb32c56cc514f3a,0xc46ccb10f3a446cc911b,0x32c26cc909b90c36c430,0xcf3a2f3ce2bcf3a293ce,0x2a4f392e3ce4a1c29283])) else (if j<3 then (natLimbs [405834249,0x2c7b5303040b89357f4e,0x94041277cf526800931e,0x2589c2dfe34240025afc,0x60c22a24ad563040b14a,0x5f9ea2001227d7c9a002,0x401e063123a9f8d0e2c8,0x255ca192afd0228b1c09,0xc9801ff1a0b209479fd2,0x653388b0f3370984bcc5,0xa857f0fd90499c714b26,0xc012ccdfa07998aae50c,0x96ffdbb70c1a000637fe,0xde52441c000c86bf1830,0x8a092c6bf18205c4957f,0xfff91fd1419428445e00,0xee3c9513cf7d4fc08001,0x2ed9699c4a6db292f329,0x8fb9c80516fc97c028df,0xb2387524adf834be412,0x6b84d2613eb739020956,0xce99c452481992f315a1,0xfa435ea0937c3ac91f02,0xb1faaa070c1496789526,0x58caca8ced6402af29a7,0xc146fa5ec520412f7d0f,0xa810412a7fff28d84504,0x973fff9468171254fd29,0xe2c00251f797209efaf9,0x2f402a5ae16470ea4a9e,0xf287a77d7212c71fd740,0xac724c04d0bdf8f08535,0xbdfaf40a60fdf46f0a76,0x3c603b8fd49d8dc603b8,0xfd4ad8f180ee3f524b68,0x60c11d0f9a87f55bac6e,0x24959f55405630371270,0xfeab758dc49304ebacb7,0xca371272db39b92407e4,0xa0d4267ef9c9c9332135,0x8926905af2835099f2bc,0xa149668f93725112d03b,0xea3c2c6e24ac3cf4da00,0x9537dd61e72536802856,0xff63340aa0ffd46b8555,0xbfd8d70a57479ed055eb,0x42667ed8c800cf07fea3,0x340ac6facaa9e616e09b,0x5f41a409a0d05f671e10,0xa40ffaa0673829809c3f,0xa6a2881247f4d48c024c,0x7e7c22f0a63fb3af40a6,0x3fb38de1449f5d7a823d,0x4be8a50668fcf85740a9,0x57ace4a75ec52d67f720,0x33993a4c1fcb9146482b,0x796aa1987f2e48c9223f,0xa52c1330fe5c9a51d0eb,0xa6e490dff69b24cc875d,0x24d1f3a978819a3fbe2b,0xb148ff8b02460fb3646b,0x62069db1e4d4824a8ea7,0xe4d20923fb8a2808250f,0xee291000943fb8a6c824,0xd7e89220663ffbe6b800,0x15c7fe35c80551ff8c6f,0x5284faebd41223ff215,0x900ae7d0ee0981d4a43b,0x8260752421dc1b1d490f,0xac0a1a80d8e6bde87704,0xc0ea521dc1303a9210ee,0xd8ea4cff9e10ee0d8ea,0x5d7c82579993e412bccd,0x388bea2d7af904af33a7,0xc825799b7045f51829fe,0x41031cd1bb37d4824724,0x776420f211654d8dd0b1,0xb26f6d52720e670fc00d,0x13804c699185a90c00c3,0x4892432c0b144e88934b,0x11c9128a6a2e626883a7,0x944faa40c653c72d2f31,0x8933870484028610a001,0x8220a805630a27030822,0xc5455407093460444264,0x814a3290244947a24146,0xa4e006292350c4652528,0xa52ac2a3c1a8534f129c,0x8d358a6634c0e965528b,0xa4bb48aa8f2d19fa2bd4,0x47a8685090a0a1405e7f,0x8cfce9f253d467944eff,0x9d9b3a527364e449c133,0x72a6cdcd519a3f332664,0x44c5297df2ef25c1cb2b,0x95f52b3254bca7694912,0x86a4f349bb9327258a49,0x548f19165220e427c823,0x8f9f1e823b4c7458e291,0xafe335c6308be116b62b,0x9c52f89e912a62374442,0x88330f7a1ce437886a70,0xc7e171c2bc8529096210]) else (if j<4 then (natLimbs [0x4744103e,0x568539ffd6fa090093bc,0x71e5947892961f980475,0x8ac2c523cfca71a9024e,0xf5fcb4f892076e568470,0xf82816099d474be92902,0x52fff2ca3c49077979c4,0xcfb541eff7f28505abfc,0x94a2e09c250181c5f986,0x30287dca8a0366daa0f7,0xfbf946c2b5fe43c5c138,0x4a0606b7f90e9e09c252,0xc0cafcc18ca87dca890d,0x7cff8bcd08412b78d7f,0x879a5204b1f3fe2d8f10,0x260d7fb4474120131e,0x6b439feee54b0b47f22c,0x85209c25068707f22cd4,0x827094343569ad8e7fbf,0x952c2a7f9174c8270941,0xa1a9164f04e128686431,0xfc0e3a0a04a18d7f87c3,0x4140997315dc64c64261,0xfe7ae1bdfef2544fb3fe,0xa7c209009638f2e5a344,0x967e61a1da3e62d887fd,0x340a69fd1e30299ea449,0x91f71d720be85204d5fc,0xb9634492bbe5da7124dc,0xbe7570a0bf4738145e7f,0xf3f3b58c8247f2a24379,0xbac6246db58c48db8c49,0x91a44ffa5f014812edda,0xe53149a0ed1f3158e3f5,0x4f5a126ff893a27c0ae,0x6eb1891af9f293da821a,0x63767cb76c114d0321c,0x7972d1a24b1c79725389,0x2afffff4f8698a049608,0xa0607655fca0c088d13f,0xef81c424492afe508000,0x4691f3ffe07200225715,0x7f02c10234c74d310a81,0x235157fc408204695fc,0x798210893ab78e7f90b8,0x25df673ff14c6e4b923,0x606b9f8040a011a17f1d,0x63411207cfff81c88049,0x4bf8eb1080493bb5ed63,0xb38f625a1ff1a180892b,0xf8d7e3305c012c7fe940,0x411caf2747a14245c81a,0xe79784602b034d79a52e,0x850917206b3e97c52089,0x3a7fff2890b8025dffff,0xbcb5a90fb003441b54f8,0x7e04f3fd4fc0804929fd,0xa8300ac0d27dce4027cb,0x303808f3cf6b560412a7,0xd6e7208909fdab80a800,0xd33fc35ea08f67cb9813,0xcc13a611ebee62425334,0x3ea04224e9fffca242e0,0x974ff164029b53e5cc0,0xa4ea492dd0f24bbe5d3e,0x5f5207cba09e5f528b6c,0xdb2d5e682cb83069abcd,0x322febfd11088260ebfc,0xcf1c80041332fc71c610,0x8412f57ee6dc68104c5e,0xf5ee3910002625eb53e2,0x1000266db5bb9f671ea0,0x9a3a1ff1cc0209438d7e,0x3415c494bf1ea0208f17,0xa1d76e249df37f8e4800,0x4aacb8324161a17e3e20,0x11c7eebb7123c7fae1a,0xc15565c320a84d1bc75d,0xb891c7f3fd2fc20004a5,0xffe906ac5230e7800475,0xaad68a4724bd7b2415cf,0xadaf02090bffd20d7124,0x61af5046bbeb9c4d3028,0xed1b7dd2dd8302099bee,0x84dc084104d1d7ffa41a,0xb892b75d40c6b000975f,0x29314ba09a6ca792566a,0x27bfe7e1c10bb3533dff,0x3f0e685178ff81c42209,0x4abc7fc0e4002098cd54,0xf7fcfc310173ff945066,0xbc11280702a2b3d1524,0x935f3cf73f0e405effff,0xf4a30ca0b49130070cd5,0x4f7fcfc332153ff91c19,0x82f0194035dd672a9189,0xaf9e7b9f87642b7ffffc,0x8e1941690cc01ad23d98,0x2e4330064bc7fc0c2108,0x252ef8eb1a0412978ff6,0x7220004c5df95588400,0x99b5cc2c777f412a381,0x949c01ff1a180412c6bf]) else (natLimbs [0xafdc971c0c0c,0xd47fce3f7d8ea13384e0,0x610043c5f9f9bd016494,0xbc8dfd7404924c9f9bc0,0x548f237f5c0c924c9f3f,0x4c61601324e44fc5461,0x24027079a461400d0391,0xbfce320128cfd978204e,0x5c0606863bb2f184b2e0,0x301b57f77fc73250140c,0x6feeff8e64a0280c57f5,0xd570548c09058052bfbb,0xc9c7325150313fbbc4e3,0xd0941c31bbc4e3d09446,0x18cfad4224913f2d4a91,0xd7c2fc5ad01601357902,0x7fcb4049009ebffad592,0x475ffe5a952397df37de,0x1605670bcffede1602d5,0xf8ad592485f8cb52a48d,0xf97c115a02809b39597e,0x32d032013dbb3fa242e0,0x93fff7776b4de8902835,0x3fa6ea425925bff7be55,0xcf698de8f0383cbc813f,0xe5a024804f5ff7e805f0,0x92afefe7cfa745f6011,0x4321001e6d77f0710024,0xa95bff9350801265f3e7,0x59d0fe0154308401d0f7,0xff26a151257e4ec48424,0xa953f8d896012649d143,0x11e47f8d1584492fa660,0xa009a2723fc62b0092a7,0xeb13c28242ffcf60823d,0xff93ae68c8acf5fff85c,0xd508b46d47f22f000098,0xa10ffe49b200013b7aef,0xe2f482401effe4d94825,0x28fe0fa00241f3c99fe1,0xfc0284cb401b57f4cec8,0x2068cf81e1d8c040d44b,0xf3980513bf11ce0004ab,0xfffbfdf9344ac410201b,0x5fffdfefc9ab58821001,0xb6ef49e4ecc2004ed92b,0x4df1b36000503fdb9e62,0x992a010676e798a64a80,0x4195ff4ff314c9102019,0x53fcc53244200329ffc3,0xe21868145000a54ff314,0xa403100c87fc54a18922,0x3e803084cfb513f98620,0x13650f9fc825080004,0xf1f32862471ea063123c,0xa89fcc3148258e2f3f90,0x4a14826cf0b2862489e0,0x40c62481d46cf0a31400,0x4d583f678112850013df,0xd3f4930024fffeaffd83,0xa906006b78f9d1000925,0xed44fe61880004d943e7,0xf2094200013f7f0ac923,0xcf1c29523ef93b0a1412,0x850ff1a2b0412f7ae159,0x248de070a54917be4ee9,0xc60161d6f7fc3cea005c,0x7a8c13a1fac4ec28252d,0xff64361412d7ffdfc280,0x49252ffebeb4012c92eb,0xfe4f69a300b4e8fffe5c,0xd5002e6fd2b120446828,0xf869220a686fd2b14000,0x46943ff8f9a806496fd2,0xa92804685fe1e694c90d,0xfa56284004d2bfc38e82,0x4924bbf549213340fe07,0x1d059210ffe3f4a8b24d,0xf53e33b684bd7d9e161b,0x2ff0f8682c937315f8c9,0x990987f9eb86ab6f23fc,0x54e00967fd7fcbe2604f,0x2708ae86d3ffa9f08249,0x267c71e55538025a8fd3,0x8f7c698a64b0830c0d,0x67d7f2ece00936f89e32,0x92c20c30352d0032a75e,0x680968580425af356fff,0x629f42104a5fbb774a40,0x95bffd93f88001297ee5,0xfa090094bd7cc2fd0502,0x52fdc3c682812b620b6b]))))
def g63H9 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (natLimbs [0x6800003,0x8186e0366e0fd2887fd8,0x263807ee8014a5997182,0xe1b02bd20b0c00006a9d,0xc70288809c340a4480cc,0xc013b41440812ea,0x372e00940000181eb30,0x1c1c0110808980000706,0x660000080d1b81a8b056,0xd4a75e41bc6b336d2207,0x205a1410fe9b67c069c4,0xb6880921018e5065ce0,0x3f00000282fb066c1803,0x42c1f780000407c40afa,0x394ec539c150111a0576,0x1e980317465fc806aa4,0x90e3029d302e2800b141,0x5980000604b9605e3c1f,0xc50390a025ee06ad80b0,0x30153c0250c40b5c0f78,0x92315003e00f49010140,0x58c0457009980000300,0xcb00001c0569c0ab132d,0x7d6608c0cf10160e9227,0x105b6c0f680000780243,0x16a4016e09e7d000020,0x497202bf01ccf008e905,0x1f00008597dc82e5e66a,0x8c046b41bd0019070517,0x607454161111719035bc,0xb1ac010d81357001000,0xda001e5b2a68f0152a02,0x99885ce004f605acc092,0x4c03ee83e500001e0a8b,0x132800008001720a58c,0x136f29c410639803a118,0x9d68073406192080701f,0xc0325f00612012c004a,0x403c4506132cc8800007,0x83a82080260f5f01bf30,0x3127018600ef401d1d00,0x9d400982006e408c5122,0x5623060042c802e500bb,0xc056800000402b000f9d,0x734a018a81b1c81e4d0,0x16500ef140d72026e901,0x3e248a85427f82971549,0x80ae780b3cab933079c,0x4104b416c280de700bda,0xa9f94173502c830592a0,0x86201239aa99a024f204,0x7fc0cb201bf507e660ba,0x508bf482f3d029a00002,0x412bf830700000000014,0xf72808d253b6e063700,0x4b600b960561e0d9280d,0xb80000f05bc6d017806d,0xd833b00000a08305a10c,0x241001f7c0da4000000,0x24f00001a0ccb015ff80,0x1d0243601140081e922,0x610849e062ec81f800bc,0x4d42709c0f0fc2600496,0x540102c5a0804f2e803,0x103202b12c250202f,0xc0a0c404286281dc00,0xb543178150002a27000,0x8050d4b53900e12400,0x24d6010780000302401,0xe00a09c001142d01980,0x2c0801c080340b14801,0x8f00347a0795908007,0x243302c0610c1e088ca,0xa00002c3e0700d0d401,0x6558000222300032c0b,0x700501c230240201810,0x180f0b423010391140a,0x3c190081206c7f00004,0xd8000005d0240000012,0x14171483511c0413c19,0x544a02c13008000b806,0x1812238070189e00001,0x8030352201c400040b,0xc1200830188040e425,0x6067024120584108805,0x1809000010402108000,0xd819030260142000c15,0x14070000d0080100000,0xec010a80a0000303834,0x180105000000810cc30,0x14050380002c0600000,0xe0a40602c0901800,0x2402004000382205008,0x6812008030088200431,0x2c0405c010700000452,0x300502827008000045c,0x343301c000084000040,0x30000040306c010000e,0x2506c0101c0301826,0x8080700b008120e405,0x38000780402802,0x1c001580200c0502015,0x3801008000180000408]) else (natLimbs [67699322,0x807b7c057fc064680b35,0x632a004519941014b60,0x792409340000281faf22,0xe5e05d401c378341d052,0xa1451040e1077c,0xa088cc20483357000018,0xd98004d30211e062800,0x1417f78434300e9208,0xc200b58000020318c0a3,0x7c9b300000770a1403e1,0xce80000f066e000004,0x1c68000000001608ba41,0x78c8428602d800000000,0xa0801e035c0000,0x600e9965f960617cc819,0x822482302000024919a0,0x2a1724f8000000000000,0x2301e08a3802ee2a8,0x300000c0028000052a34,0x6076320fb40000000004,0x5755a0d1341747032400,45780992,0x140d4580e2800002060,0x9e018c00000000000000,0x2fb014c29224a01050,0x6e8000058310a0159a0,0xb5e018ff8099c00a9a41,0x7600e499266905e04070,0xc00007821ea0535402d8,0x1b0402dd4038fc09a34,0x1c2d32da806a8c0f5901,0x7c18419905f400000000,0x6c2852081fe0607018c,0x7058100169c0df5,0x82ae4063a00000000000,0x1600240000202,0x690001a0000000000000,0x8048c0000482af,0x723922085d813c780641,0x74e2aa140000012d502,0x675c0fe4c09ed02d1000,0x180ec7aa370000,0xe104c00000000038536,0x41062801df01ea8033e4,0x4ac4121800002267021,0xc40149e117a00000609,0x5b40e5ab35fe047b8062,0xc8fc403469065f60a53,0xc0e0b8170b50da000000,768,0x788323b079120881c12,0x89003fb05da000008054,0x7b34a0000000002c907a,0xaa4a202dac0d2259a2c0,0xc16047e0000301ecd81,0xe1502020000240cbd91f,0x975536e01f200c2612da,0xb047c0000215d6800006,0x667080b480000081cdf0,0x81a4ccde80396333d320,0x8020e8101d600000953b,0x200000000018205e014b,0x8d6c104102d4000000,0x380787040cf04eb40,0x5f3d42b301edb25a7a03,0x1f808333335b00bf8060,0x41a840047c57d3c07ee,0x4198ba99e707c740c178,0xda6021c10546a45cfc1,0xfed8388d03444081c00e,0x5329aea03a94069e4844,0xf00fa000000000000002,0x1ff00701205bed4ff18,0x3fe5033160ab0c121502,0xa00000060e9640196808,0x650113e4fe8000000000,0x50856606460076f8061c,0xea24b5841dd7ab2100,0x86020fc58071c03a6024,0xc073800001029c6015,0x4403aa00613817720149,0x60079411b2810c00000e,0x9930190d0003c020000,0x381628010e000,0x2409d00000206e42044,0xa08b7b8395023ec00003,0xc0a078078c072e202fc0,0x381318049de45ee80,0xade84176084720db501a,0x600000205eac09f188b8,0x20371406ba80057c1548,0xc0407c0a30000022,0xa81a08220c51640c5404,0x2f0000000003e14c9831,0x5704bc000000000782f6,0xd052a20544010c800001,0x752c4219c082601cf33,0x5e6e0900000000000b01,0x420000300f8e839fd067,0xa00c0a5c36c02b79059b,0xa0280019b01022903afa,0x6b98c1e3183fc005780d])) else (if j<3 then (natLimbs [32280669,0x9000d94186d0187106b6,0x1c09fb314690337c,0xb7149fbe03532003a60,0x44100847429c0028fc10,0xa94033a01fc79592203c,0x70114b817a002cc20ce0,0x81d17c297803ca44b5c8,0x153403d430193c0e0d00,0x2ad011ec03bf4497300a,0x7a80b7d023800003c19d,0x101f6a03f140d5481844,0x93cee04c00a92f01bc80,0x527ba80966c1ec383,0xeba0091a07d54216d82e,0xe0064e4aa72810d80000,0x7669280b1e4144b828a4,0x7dde101480d60000080,0x834e0318000041029000,0xe40e78219b0382006b,0x24cff40000101b6a05a1,0xa00d680f108365706f84,0x4cc0000002fd506e020,0x4d9c06941176a034c807,0x6a418d600bd7005a601a,0xa81c7003cd022ebc0e3e,0x115000006080e20d3e8,0x8f2a3426903b60000000,0x4117ff00d64083f41f,0xd8aa4690024c088400d7,0xa0018c047100f77d8a21,0x2e4604a0000018036b0,0x1113552e8032a8159602,0x27206c40000240117333,0x6057480572811cb341b,0x503346e7a14141501b80,0x4e740058000058029b0,0x5e8e08b088f338253a66,0x42ae08c20440137b083,0x640848c148cb2e3a0215,0xe05bac1cc48117d00720,0x2d00165c83e99022a60,0xf3c4019a333cc01ea807,0x4d804dd0174c07282028,0xac09c3035c101d7a0e84,0x281dd702406a6300,0x482b5000002083980,0x572babf5082940cb1d97,0x4001074024420eb58133,0xb00f22279ac494fc0389,0x105003d3c100dc18b00,0xa07c8402e8006cf03,0xd090853c04a800006820,0xb204eda03914919680e7,0xd00a200eba40f3803c5c,0x555a0c9800005042720,0x2ed20fd8000003b83504,0x664096000001007a0000,0x160ec21540681cc00001,0x20311413098392c01004,0xa6c000028031103ad00,0xafa01f61000400000c00,0xfb00c9680704531b20a3,0xb00aaf0199400d000254,0xc841e01f4b06df66dc24,0x13ea03bf00409806c9c0,0x13683e0d024ae01d9007,0x7d83c0107874cd47543a,0x280f6f00468081a01a94,0x921fb000b40477c17938,0x3c7a06eb40d624205b81,0xa560556009bf80601005,0x9c01fe40ac7817ca82d3,0x3010760c7b407b800007,0x36320452800768050c0,0x726e001b40bee82e2106,0x4020aee890ec82109042,0x720d7b955bf03a480821,0x6cc500000013cb00000c,0x7f4000030226e04d800,0x101980039c50213210,0x988058602e07031f66bc,0x8c0e05012d301caa0586,0xc006111dcb021c80d158,0x1402842ca23b300dff99,0x69d83b830294a09fdc16,0xad04043033dc0bbfc1ef,0x202049440d1d003ce,0xb33300000e0af541ee00,0x172c00dd00f0bc11d104,0x1f60434a085201f3683c,0xcf362000000c015b812c,0x1c0eaa09172817b7,0x3bd6024e800be908210,0x60c00d7dc07991182b27,0x600088a94dc181832059,0xca0e0600b480000a07e1,0xc040000103bb4021ba,0x8b580ff40422c623920,0x976006d000006207a000,0x41c1423817f50055c01a,0x70037d003a90146c0c0e,0x480be008b3076be09e4c]) else (natLimbs [0x1406f681050000090,0x69740dd0989c782cf405,0x600003817b80000f006,0x9a0ce54056800001053c,0x806a7014c80000c021f2,0x4ca019f60425b31ff6c,0xcc8800c900d3000018cd,0x1e020af8057b0329e105,0x8c0a10019c103a000001,0x408d8000000000000018,0x12278285e0687e0d2a08,0xe4807f207d400e6e80f,0x8703f2401fd8006ac077,0x836b804014001dc0ca8,0x830e400ef8e9c741c260,0x24870765809c7811de00,0xdcc004ea462ec0a3381c,0x8700a7045d34162a8038,0xb03d1004eec1c3e02caf,0x7b4010601cb2014150,0x327a488b0071683b4706,0x688d071c210801b0e06c,0x324f8c000000000e048d,0x404f3c9e54b33a705ce4,0x9ad01c8e03fa00773e0,0x1824195c0376f0717404,0xa5008b60189a0084808d,0x380678001300000e0930,0x40ee203b3505d580e32c,0xa8782370009a00001c0,0x9f7814c504c540e7b405,0x59025200001a0c2e08e3,0x2ba0c106b5206d780254,0x808f1018a2d0649a1679,0x3dc6037820db34171a00,0x9c201182cb9240e36017,0x3c0233a0564813960216,0x402cb803b100ddb83b71,0x8040000280bcc82fcd0,0x6144096f942d38130806,0x920000014d5302a7102a,0xe60837c1cec032d55372,0x80176841ec05980,0x482a4801aa60,0x33a407a603ab406e6a02,0x45003f503c1d012580d3,0x5012d302ebb009200000,0x81439031bc065300950d,0x52e381e350081008bd40,0xd23836a8055b72de7951,0x9f03403006ea0a0688e4,0x30255008380ad7942030,0x1ae905505c09d0401798,0x9ee01a22d0a00000301,0x52101b184f31c0143808,0x53024c80713409a30164,0x3012f40b6600b1d00dde,0x39a0ca809380000050,0x6ae00003409cbba7f000,0xd9c40e881db203e82534,0x2a461594d5e030f4053e,0xc0916020508158b03cde,0x4078888f28292d230800,0x2481f191c430162803,0xf5c1b3eb325d075e0000,0x14188f82dfa044a602e3,0x40fce80e1902fd80ca28,0x2171027b00029a0f5540,0xfb80000401cc4462b015,0x4481f3303ab20bffc135,0x213f6e03b2a0780c1899,0x80d6f0131c029ec021a0,0x286a068500ddc0000481,0x4e1041306d4bc191103d,0x1520760000200e97288d,0x100790cd5a81bed12d96,0xf6e04080118b808aa2,0x34e052481efc80d4203,0x4200211c0a1c1234103e,0x48037ec1c54103ca0713,0xae0c16248090007cf0,0xc47440b55825ff028b6c,0xc4940aa5833fa06dc000,0xc11e481c220600a060,0x8013bd83ff10795c09fa,0x66b8432f22fa6019a8,0x10af03568083a0d09c01,0xbd883f50066a80a95c8b,0xe00232303408d0104023,0x7021d200cb8cbf482107])))
def g63D10 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x160ef120123fdae15,0xe2402af03f810091fb50,0xfa0402ab03fc80093df7,0xd81de40055eb55d60022,0x69f280045fda76a00117,0x8dfc0c03cfdab7d03012,0x58dfe4403defbec6ef22,0x241278e414dc93c720a,0x5b7ea100d73bd4401c77,0x288039ef02f8100a17b5,0xba0402effcef580071d,0x6b000e7ac0bf20028f79,0xf6057900177734b94002,0x86f695a80051ded2f500,0x93ff9b9a54a001732fd,0x9f9851fee74ab1801532,0x3da80092fefec8b6a002,0xaf5eaa70011723d84009,0x1fd58f21002afdeaa280,0x113dd050022ffbcb4c00,0x2361c5c8293d3d904bdf,0xe796180050cfd63201e7,0xfb9deac64049cef61201,0xe7f57bc848095ff01c82,0x8bf01c8287fa8a4034e7,0x1720a1e9ec821eff3eb0,0xc2024ffde27800e689e0,0x399938c60050ff33a51,0x8c00bbdf26800e7c1a00,0x39b91cc20050f6ac7108,0x171ef511400a1cffc97,0x1069eff99e006bf8e7a8,0xa005ca599384159efb9,0xbc0071d0fc49c20b1f81,0xcdd0b6e171f42df81ccc,0xd327fb3ac0a5b85c6c0,0xd3ffe2a00102d7da6220,0x6bd2624073f7498981cd,0x260686dff8a8058ade93,0x16431fba4c5d0c616030,0x3c2d4705bc2424083f70,0x9098207fe0680040b4f4,0xc8a143fe2333035e3352,0x358cc0d0dbfe068058a,0xdf398aa16f19ab216c2a,0x6078562e0b7ca22207b,0x288cc1af08a901ec22b5,0x6e7082641ec488c572c,0x1c3d7b2182c6ad53253a,0xa8f4089386a201424888,0x468a284850e904608510,0x308801064a8c0c1eb7,0xe84e5ee30e0add5dacd8,0x9d5fd39d0bce5cb0c8ec,0x69c47c24c05bdabacb82,0xb63b38b03ad8aada82a4,0xba269f39ce99896f94a9,0x1c8f38d08a4883866835,0x8107dd7b878a76774772,0x57056e96b868f6716496,0x165f35d55ad57f55652e,0x5064d54ae48645943741,0x53f33c93a73773563363,0x102f22c92a928326524a,0x22a2041d51b619117115,0x31291080e80ca0af08e0,0x700500320170009aa682,0xa69a9682969a8e828e9a,0xe990e910e9a9482949a,0x8c828c990c910c890c93,0x118b119a91829193098b,0x99a8982899909910989,0x981099aa582a59a9d82,0x9d9a1d9a9582959a1592,0x1599959195899581959a,0xa382a39a9382939a1392,0x138a1391938993819393,0x208b209aa082a093108b,0x109a9082909a1092108a,0x10821091908990819033,0x1f330f331a429a330a33,0x2e33263316330e330623,0x2c2314230c3329232933,0x113309332d3325331d33,0x153305232b2323231333,0x28232833202320331023,0x10032c6880fffcdfbf9f,0xd423084130440500c010])
def g63H10 (j : Nat) : Nat := if 3 ≤ j then 0 else (if j<1 then (natLimbs [0x8aa073b,0x3e279a0fe561c02d100b,0x680ea60cb0000302b3da,0x1bc48090172346a4172e,0x1683241cadfc000164f4,0x32c8004941599aad446d,0x4f816315ac210a80b281,0x4fc0122a1320000481dd,0x88d98043706668382496,0x660adb867f84b4c1fe87,0x9a47aec11a642730a8f3,0x1d60051545b416160cf,0x5830580592028c00d003,0x14f5093df0792b3c98,0x157800bc538446024060,0xa743e6cb501c80001650,0x303c7786244e128007c6,0x7fa069040800177107e6,0x395bc04e6010100e5436,0x881fb2a810000305b400,0x1d0cc4570dc36300726,0x6f1d27c31c1e80c2057b,0x16c96049ada20c107129,0x2dae0c0160e4b5803208,0x1545d3accfce75932c55,0xd9fa4d202079a1028dca,0x80000421c80002801800,0x70c200412833ec0dad,0x5a4f056e8c73eae3353a,0xc21fc0001b2ef00aad00,0xfd1dbd2e60000000000e,0x5aed8f12904126a9688,0xb6cfc127c927c840,0x1752a781669d742180a0,0xd1fb3da829db0e9a61f7,0x33a827827ace3c91050,0x1c2deaf8a98c2bb10a41,0x39cf46253102a808a63e,0x57cf5a7400e1811e8163,0xe2b13028889824576c0d,0x37901b8819c188806238,0x58a0e5ea0e5a25700000,0x1004d02e5a6b2d8441e,0x26b5a8535d066c4817c0,0x1b00002a96d570200001,0x536b81e094d40422f084,0xf81d34204807cc054d81,0x44debdc11633cdd00858,0xab74cf540751298c4177,0x35a0a9205d141c6cac,0x6d6cb9010b155b617000,0x9b2312455a400009385f,0x41ac1d34a13d072502a,0x8a1c3c73882ab22a3b03,0x140577e048685e31a1e2,0x9750b33845d82af2d9d,0x406e4828342630475708,0xa9c606c81260a3f0ac60,0x1a882cf0005b7766158f,0x16fde03c05aa70219898,0x4568f0b6215b401fce0,0x9f4037b1bf89597c08eb,0xac8b9a00000812bc08c,0x300035555cae26290885,0x2f82d5f0d2c6961942d8,0x236404dd05a09ca4c03a,0x693005c50a3e0d9,0x30000494a81cf10ac900,0x30314000087a8f20f2,0x366000014d9e306b4006,0x75d83c736c036eb44821,0x96010f00000844a02b4e,0xcf162c7e29cb40962706,0xa8bf6835c8a5700e2806,0x30823400006b6240c708,0x909a2640df567c90171,0x80f24714104cdb69b4f2,0x60000d0cef8400d57c64,0xc420346847c00010a8c7,0x7c02cb9402b45c1c0e1,0xb0205000ec0624c6a070,0x104e1b149f29829361,0x40e080912c960705060,0x42550112484021c1190a,0x143d1440200010400611,0x928001018199b8121602,0x416330a07d4a852480,0xc1c050d800060f0000c1,0xa1c8602803128001c1,0xb000105407058c42e030,0x21c93600000940c000c8,0x99be0000088023004838,0xa00002000192812,0x390c8007e020386c0e1b,0x22810320200000200702,0x840021c0703806000000,0xc1200070900600000040,0x40a0c808001013000020,0xd80000210301cc4381,0x2848a4000000c3e00008,0x30c8e4000300000,0x40f83082050000c0c,0x1d0180032011d8980609]) else (if j<2 then (natLimbs [2467074,0x4ac8539985ac4338c19a,0xb0770062c01d9f34723d,0x480003230d21ac8085d0,0x4bc000045333680a813e,0x42332da722b7514f0c14,0xec1a9003992a34892aee,0x7730970000256e400004,0x17faa9448e30b710000,0x680c6d55fe74152bcc36,0x6a824f40b14875c12184,0x27a80d046224959400ba,0x6682902904041804,0xcd23fe01a70094000000,0xc260000000002,0x288100680000f5581002,0x76672000000bc80000c0,0xf70b825390800010010a,0x5300006048400002128,0x325ba00ca80d84eeeb01,0x4e0148d6ab80ba05bc80,0x2cc0001072ad244d9556,0x42ba418670c8129e0000,0xe00a80001401ad1,0x82000030324000000000,0x1065e96ea4e8700a4,0x1a9fc000040ef200b691,0xe30022e597b0d7285184,0x2dc0000f02b9840e084b,0x649d0000000015cf4e50,0xc091ba503432a000000,0x3957b8d08c3d28,0x8387815d4105b0bf5023,0x3816e0000c0227b43049,0xe0409640c8c11d9814ba,0x5a7f0c611cb4deccc13f,0x5aa4000002727c2a,0xcfa95800000ac740c12b,0xd2342a20000753880001,0x82ed8056f03ef039a0de,0xe814ad291db4a8000062,0x1b07bdb959356f5613b0,0x700780811c17b3202,0xa83ef007a0000a068f2c,0x5d82bd255df0884831d0,0x1d1214d40a3c127b8932,0x24b942bd303b4c2be017,0x27559781d9db36eb3000,0x2aae0acd013a00006,0x85e916e6218d702f3820,0x80001e49cc0c7cba70c0,0x1c000000002822cc960a,0x1ab208a6055b49e40000,0x2866748f34036d56,0xd8000140cc0000009b80,0x18103455a1042a84ce,0x400c6ab600006ab4756a,0x24194501138648d57601,0x7f353780000000000000,0x1b800039b38e1a5e6cc,0x80000588b00b80000000,0x1d1025570000602fad,0x6e0a12a30d4013c7c07d,0x2e7015522824a82996a5,0xe0096704780001617c00,0x2c342000000002,0x8221017e2d9500000834,0xc0000a00470092c0b102,0x10b2ed62b38000000004,0xb42c001baa88c2b94018,0x56d468122e1a26153405,0xe89e3709f5ceb8221480,0x8df40000504480000,0xd5c9aabc209f2033c000,0x40260000701431a57a0,0x62629a78476c056ad220,0x506be494141986088,0x80002c02600001875092,0xc501f42169f7be484d28,0xb4c00002090405f40001,0x2ec50000102be0abde19,0x69022e802941e0648240,0x1980001c178447e42cb7,0x8617d9e0a10e406db820,0xf00e0450d838b2850501,0xd70554504a0000281356,0xb5bb07b6b4cbc34ee0d5,0x8934000000001c4c5000,0x4808d589af2e7000000,0x267a000010c380002,0x42c88041d99d711a3156,0x2c46b868fb2aff9d1505,0x2c105b00000c2eb0b7d2,0x6ed853e81ea2181b04d,0x9007cc81af17fb061d05,0x4000000000e5bb2bb038,0x34421497000b157c94ca,0x6501a07a3b128dc36e10,0xcb05ad2e0201ef4124a0,0x4c001800001534535414,0x2dd1c0a92494507ceab3,0xc8354005b2001182cbda,0x48aa58c038c018da2fac]) else (natLimbs [2449651,0xd68050fcdf12144109c3,0x33e30a18b0c9503d606b,0x74093cd0b95a803438c3,0x700dec09aa8336e1d0a,0xc8a0498000055b9c6f4,0x1043d0210c1518154123,0x870360d568cae5000000,0x44f4077c101961fd101c,0xe06e500b80003004,0xacd942698c31fe013caa,0x67d729c811a4284811ad,0x27231380001e1a0e2bc,0x1ab10c21be11ce5c2300,0x3c5b21eee0a050f02570,0xfceb6fa03fc05160e64,0x809d821fa3d940a77016,0x1973715d5898660d485,0x424030ac253a7a4d2443,0x894e80d62d11000002d2,0x9d870202ab065005cd94,0xb46065c0533034a8327a,0xa1eb2497819d4e760e73,0x4091113cf14ae40d9d2a,0xc2017e408f8aa8c23780])))
def g63D11 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [105728,0x200020003a000a000800,0xe00051648e80d00a206,0x1000f7c74e231424806a,0x284609806108220087f])
def g63H11 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [82663774,0x6038001d810580281258,0x8d409240b289db29020,0x3342f7aa57003c700c04,0x85262ad0721da7c03ca,0x55081098240000000000,0x1caa04440000aae8000,0x6013d13fe01102b13550,0x6ad0893c92bb9c2c0,0x8dc3141b7726a209440a,0xa14b40be0ee2c1edaa3e,0x6a25315499ac3b53b3c0,0x6e5e3184f709a0001819,0xd80766a14e12481c80ba,0x54360c801f8000203000,0x340a5860c098cb7c000,0x79e0139e406400019244,0x8ea52682800004041d0,0xe8c1a802e4044c6d8000,0x180f46a80001588900a0,0x472ac2d701ea3a760,0x6992f605c256400015a9,0x138f412782e98510,0x424a5df8ab0e88761,0x54000481795a0a4a918a,0xc92392116d290085844f,0x87aaeb50090000000000,0x14218000a350cb64000,0x1a12dc937002e,0x264ab000000000f13c64,0xa040efb58574f0b05881,0x4be100016f88da200005,0x241d00007109aa,0xee4ab89c133b100374ef,0x834300018271c10e134c,0x6100f9de2c036826c87,0x540006aa9b073411581d,0xa04e0000007dd67ece24,0x3a186a78ed9bb9e0a742,0x19050582a2022c0bd813,0x6b4992528977c1bc0610,0x6a16d816d858005700,0xb0dd62028598d4574951,0x580910a8c1000000ab67,0x299c4de158cae0d2bc81,0x2a1d2a057e6b320c515b,0xeaa6500dc09c82cd0344,0x5b080728149b48770208,0x62690032cd1c05010305,0x9f12150c740006203b01,0x1c1c2b2e000b000801,0x2151f3e020006001300,0xf0306000b08043d5806])
def g63D12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x83f
def g63H12 (j : Nat) : Nat := if 1 ≤ j then 0 else (natLimbs [0x1c021d5a800,0xb42c000ca00103000137,0xab71962793b24cd66,0x1af2493400707000ea40,0x6ab0000014cbc700000,0x3848000080020a800773,0x25b510002842978dd820,0x803d1b9ec8,0x830c0000070d68ae619b,0x535706898ca18a1708a8,0x8e117888a9014050884f])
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
theorem PEqualNP.Outside.L_meta_49179.fastWindow : ∀ s : ℕ, s ≤ 13 ∨ 15 ≤ s → PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676736 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676736 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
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
