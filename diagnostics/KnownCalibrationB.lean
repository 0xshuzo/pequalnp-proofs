import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_48506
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
def graph : Sig := (bitLimbs [0xfee8eac8,0xfac0e880fee8eac8fac0,0xe880fee8eac8fac0e880,0xfee8eac8fac0e880fee8,0xeac8fac0e880fee8eac8,0xfac0e880fee8eac8fac0,0xe880fee8eac8fac0e880])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1 && x 2) || (x 0 && x 1 && x 3) || (x 0 && x 2 && x 3) || (x 1 && x 2 && x 3) || (x 1 && x 2 && x 4) || (x 0 && x 3 && x 4) || (x 2 && x 3 && x 4) || (x 0 && x 1 && x 5) || (x 1 && x 2 && x 5) || (x 0 && x 3 && x 5) || (x 0 && x 2 && x 4 && x 5) || (x 1 && x 3 && x 4 && x 5)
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
  if m=6159 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=4135 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) else
  if m=4123 then (x 1) ||| (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=4111 then (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2108 then (x 2 &&& x 3) ||| (x 3 &&& x 4) ||| (x 3 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2102 then (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) else
  if m=2095 then (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=2087 then (x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 2 &&& x 5) else
  if m=2079 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2078 then (x 1 &&& x 2) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2077 then (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=2071 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=2063 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=54 then (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=53 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) else
  if m=51 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=38 then (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) else
  if m=37 then (x 0 &&& x 2) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=27 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3 &&& x 4) else
  if m=26 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=23 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 4) else
  if m=22 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=21 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5)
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
  if m=6159 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=4135 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 5) else
  if m=4126 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) else
  if m=4123 then (x 1) ||| (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0) ||| (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=4111 then (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) ||| (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2108 then (x 2 &&& x 3) ||| (x 3 &&& x 4) ||| (x 3 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) ||| (x 1 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2102 then (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) else
  if m=2095 then (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=2087 then (x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 2 &&& x 5) else
  if m=2079 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2078 then (x 1 &&& x 2) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2077 then (x 0 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=2071 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=2063 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=54 then (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=53 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) else
  if m=51 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=38 then (x 1 &&& x 2) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) else
  if m=37 then (x 0 &&& x 2) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) else
  if m=27 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3 &&& x 4) else
  if m=26 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=23 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 4) else
  if m=22 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=21 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 0 &&& x 2 &&& x 4 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5)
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
  by_cases h0 : m=6159
  · simp only [graphGoal,liftGoal,if_pos h0,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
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
  by_cases h9 : m=2108
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_pos h9,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h10 : m=2107
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_pos h10,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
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
  by_cases h16 : m=2087
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_pos h16,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h17 : m=2079
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_pos h17,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h18 : m=2078
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_pos h18,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h19 : m=2077
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_pos h19,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h20 : m=2075
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_pos h20,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h21 : m=2071
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_pos h21,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h22 : m=2063
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_pos h22,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h23 : m=60
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_pos h23,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h24 : m=54
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_pos h24,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h25 : m=53
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_pos h25,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h26 : m=51
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_pos h26,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h27 : m=38
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_pos h27,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h28 : m=37
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_pos h28,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h29 : m=27
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_pos h29,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h30 : m=26
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_pos h30,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h31 : m=25
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_pos h31,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h32 : m=23
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_pos h32,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h33 : m=22
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_pos h33,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h34 : m=21
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_pos h34,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h35 : m=14
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_pos h35,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h36 : m=13
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_pos h36,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h37 : m=11
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_pos h37,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide)]
  by_cases h38 : m=7
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_pos h38,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide)]
  simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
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

def flipInputRow (i : Nat) : Move :=
  let x := inputs.getD i zero
  (~~~x,x,Fin.ofNat 512 (1 <<< i))
def signedMoves (tag : Fin 8) : List Move :=
  match tag.val with
  | 0 => []
  | 1 => [swapRows 50, swapRows 84, flipInputRow 0, flipInputRow 1, flipInputRow 2, flipInputRow 3, flipInputRow 4, flipInputRow 5]
  | 2 => [swapRows 16, swapRows 84, flipInputRow 0, flipInputRow 1, flipInputRow 2, flipInputRow 3, flipInputRow 4, flipInputRow 5]
  | 3 => [swapRows 16, swapRows 50]
  | 4 => [swapRows 32, swapRows 49, swapRows 84]
  | 5 => [swapRows 32, swapRows 49, swapRows 16, flipInputRow 0, flipInputRow 1, flipInputRow 2, flipInputRow 3, flipInputRow 4, flipInputRow 5]
  | 6 => [swapRows 48, swapRows 33, swapRows 16, flipInputRow 0, flipInputRow 1, flipInputRow 2, flipInputRow 3, flipInputRow 4, flipInputRow 5]
  | _ => [swapRows 48, swapRows 33, swapRows 84]
def signedOrbitWord (tag : Fin 8) (v : Sig) := nrm true (movedWord (signedMoves tag) v)
def triMove (p : Nat) (w : Sig) :=
  if h : p<8 then signedOrbitWord ⟨p,h⟩ w else nrm true w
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
  | n+1 => (v &&& 127, (v >>> 7) &&& ((1 <<< (width-7))-1)) ::
     triUnpack (v >>> width) width n
def forestHints (tab : Packing) (_raw i : Nat) : List (Nat × Nat) :=
  let (num,d,_,_,_,_,_,f) := tab
  let v := f (num+i)
  triUnpack (v >>> 6) (7+d) (v &&& 63)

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

def backupLink (g : Forest) (k tag : Nat) : Option (List Sig) :=
  if k=9 ∧ tag=8362838307815004975 then linkedSet g (k-1) (161,0) else none
def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList ++ (backupLink g k tag).toList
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
    rcases List.mem_append.mp hx with hx | hx
    · have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using hx
      obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
      exact linkedSet_sound g _ names (prior (by omega)) h
    · have e : backupLink g k tag = some xs := by simpa using hx
      unfold backupLink at e
      split at e
      · exact linkedSet_sound g _ names (prior (by omega)) e
      · contradiction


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
  let ls := fun tag => ((g.index k tag).bind (linkedSet g (k-1))).toList ++ (backupLink g k tag).toList
  (k,ws.length,ws,preCov g.mode ws,rules,ls)



theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag, ys=xs.map BitVec.toNat := by
  change ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList ++ (backupLink g k tag).toList, _
  unfold flOf at h
  cases e : (g.index k tag).bind (linkedSet g (k-1)) with
  | none => simp [e] at h
  | some xs => exact ⟨xs,List.mem_append_left _ (by simp [e]),(Option.some.inj (by simpa only [e,Option.map_some] using h)).symm⟩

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

def triY : Array (Bits × Bits) := #[((bitLimbs [0xf041fffff00f3fe7ff,0xe0ffcc03ffff041fffff]),(bitLimbs [0xba00dd7ed0051ea307,0x8816c420e7bba00dd7ed])),((bitLimbs [0xfffe03fff0f1c1f8c0,0xfffff003c01fffe03fff]),(bitLimbs [0xd3aa03a360714128c0,0x33cb7082920d3aa03a36])),((bitLimbs [0xfffffc0fff01fe1f00,0xff007ffc001fffffc0ff]),(bitLimbs [0x6cd3e80d8500ae1714,0xed1015380416cd3e80d8])),((bitLimbs [0x7ffff00ffe001fff,0x7fffffe007ffff00]),(bitLimbs [0x7d32c009b8001cb9,0x10602bcf58c007d32c00])),((bitLimbs [0xff8000000fffffe000,0x7ffffffff8000000]),(bitLimbs [0x8f2041060edff5e020,0x806ef3bf18f2041060])),((bitLimbs [0xfffffffff,0xffff8000000000000000]),(bitLimbs [0x182080feef9defe,0xdefc0300200000182080])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def triC : List ColumnInfo := [(0xffffffff,0,0,0,9),(0xffff0000ffff,0,0,0,9),(0xffff0000ffff0000,0,0,0,9),(0xffffffff00000000,0,0,0,9),(0xff00ff00ff00ff,0,0,0,8),(0xf0f0f0f0f0f0f0f,0,0,0,8),(0x3333333333333333,0,0,0,8),(0x5555555555555555,0,0,0,8),(0xaaaaaaaaaaaaaaaa,0,0,0,8),(0xcccccccccccccccc,0,0,0,8),(0xf0f0f0f0f0f0f0f0,0,0,0,8),(0xff00ff00ff00ff00,0,0,0,8),(0xffff,0,0,0,7),(0x33003333003300,0,0,0,7),(0x3300cc003300cc,0,0,0,7),(0xaa005500aa0055,0,0,0,7),(0xaaaa0000aaaa00,0,0,0,7),(0xff0000000000ff,0,0,0,7),(0x505050550505050,0,0,0,7),(0x5050a0a05050a0a,0,0,0,7),(0xc0c03030c0c0303,0,0,0,7),(0xc0cc0c00c0cc0c0,0,0,0,7),(0xf0f000000000f0f,0,0,0,7),(0x3030303003030303,0,0,0,7),(0x30303030c0c0c0c0,0,0,0,7),(0x3333000000003333,0,0,0,7),(0x5500550000550055,0,0,0,7),(0x55005500aa00aa00,0,0,0,7),(0x5555000000005555,0,0,0,7),(0xa0a00a0aa0a00a0a,0,0,0,7),(0xa0a0a0a050505050,0,0,0,7),(0xaaaa00000000aaaa,0,0,0,7),(0xcc0000cccc0000cc,0,0,0,7),(0xcc00cc0033003300,0,0,0,7),(0xcccc00000000cccc,0,0,0,7),(0xf0f000000000f0f0,0,0,0,7),(0xff0000000000ff00,0,0,0,7),(0xffff000000000000,0,0,0,7),(0xaa55aa55,0,0,0,6),(0xc3c3c3c3,0,0,0,6),(0xaa550000aa55,0,0,0,6),(0xc3c30000c3c3,0,0,0,6),(0xf000f000f000f0,0,0,0,6),(0xf000f000f000f00,0,0,0,6),(0x2222222222222222,0,0,0,6),(0x4444444444444444,0,0,0,6),(0x9999000000009999,0,0,0,6),(0xa5a50000a5a50000,0,0,0,6),(0xa5a5a5a500000000,0,0,0,6),(0xaaaa000000005555,0,0,0,6),(0xcc330000cc330000,0,0,0,6),(0xcc33cc3300000000,0,0,0,6),(0xf0f0000000000f0f,0,0,0,6),(0xff000000000000ff,0,0,0,6),(0xf0ff0f0,0,0,0,5),(0x33333333,0,0,0,5),(0x3333cccc,0,0,0,5),(0x55555555,0,0,0,5),(0x5a5a5a5a,0,0,0,5),(0x99999999,0,0,0,5),(0xaaaaaaaa,0,0,0,5),(0xcccccccc,0,0,0,5),(0xf0f00f0f,0,0,0,5),(0xf0f0f0f0,0,0,0,5),(0xff0000ff,0,0,0,5),(0xff00ff00,0,0,0,5),(0xff000000ff,0,0,0,5),(0xff0000ff00,0,0,0,5),(0xf0f00000f0f,0,0,0,5),(0xf0f0000f0f0,0,0,0,5),(0x5a5a00005a5a,0,0,0,5),(0xaaaa0000aaaa,0,0,0,5),(0xcccc0000cccc,0,0,0,5),(0xf0f00000f0f0,0,0,0,5),(0xff000000ff00,0,0,0,5),(0x33003300cc00cc,0,0,0,5),(0x66006600660066,0,0,0,5),(0xaa00aa00aa00aa,0,0,0,5),(0xaa00aaaa00aa00,0,0,0,5),(0xcc00cc00cc00cc,0,0,0,5),(0xf000f0f000f000,0,0,0,5),(0xff000000ff0000,0,0,0,5),(0xff00ff00000000,0,0,0,5),(0x330033003300330,0,0,0,5),(0x505505005055050,0,0,0,5),(0x550055005500550,0,0,0,5),(0x606060606060606,0,0,0,5),(0xa0a0a0a0a0a0a0a,0,0,0,5),(0xc0c0c0c03030303,0,0,0,5),(0xc0c0c0c0c0c0c0c,0,0,0,5),(0xc0c0c0cc0c0c0c0,0,0,0,5),(0xf000f00f000f000,0,0,0,5),(0xf0f00000f0f0000,0,0,0,5),(0xf0f0f0f00000000,0,0,0,5),(0x2222888822228888,0,0,0,5),(0x3030030330300303,0,0,0,5),(0x3030303030303030,0,0,0,5),(0x3300330033003300,0,0,0,5),(0x3333000033330000,0,0,0,5),(0x3333333300000000,0,0,0,5),(0x5050505050505050,0,0,0,5),(0x5500550055005500,0,0,0,5),(0x5500aa005500aa00,0,0,0,5),(0x5555000055550000,0,0,0,5),(0x5555555500000000,0,0,0,5),(0x6060606060606060,0,0,0,5),(0x6600660066006600,0,0,0,5),(0xaaaa0000aaaa0000,0,0,0,5),(0xcccc0000cccc0000,0,0,0,5),(0xf0f0f0f000000000,0,0,0,5),(0xff00ff0000000000,0,0,0,5)]
def triD5 : Array (Array Nat) := #[#[(natLimbs [0x4,0xefba6489221d5358440]),0x0]]
def triD6 : Array (Array Nat) := #[#[0x82fea584211760c810,0x837ea58320d7610810,0xa0f6a0755903244010,0xa0f6a3759903244010,0x82fea584211760c420,0x82fea584210764c520,0xd0f65d75991640c810,0xe0fe1d75991640c810,0xd0f65e75991640c810,0xe0fe1e75991640c810,0x83fea585211760c810,0xe2768d7620d6410810,0xa376a783a0d7610810,0xa2fe99985da4310810,0xc1fe99981d43244010,0xc3e25d8650c5244010,0xc3ee637650c5244010,0xc3ea637610d5244010,0xc3e66376d4e4244010,0xc3e6637694f4244010,0xd2e659951d0704c810,0xd2e295961d0704c810,0xd2e695961d0704c810,0xb2e69874550704c810,0xa2f6989521d644c810,0xc2f6599521d644c810,0xc2fe599521d644c810,0xa2fe999521d644c810,0xa2f69a9521d644c810,0xe0f69487995644c810,0xc2f6a487995644c810,0xc2fe6394dda544c810],#[0xd2e659951d3704c810,0xd2e295961d3704c810,0xd2e695961d3704c810,0xd2ee95961d3704c810,0xb2e69874553704c810,0xc2fa6295213764c810,0xe0fa5785213764c810,0x83fe999814c7250010,0xc37659831cc5250810,0xea364c832096458810,0xd2b659921cc7259010,0xb2be99921cc7259010,0x93baa787591628c810,0xa2faa787591628c810,0xb2baa787591628c810,0xc2f29498591738c810,0xc2fe6264592728c810,0xc2f69c9859132d4010,0x92fea584211760c420,0x83fea585211760c420,0xb0fa9784a11760c420,0xc1fe62955da540c420,0x93769c935916314420,0xc37e1c935916314420,0xa3728d8460d7614420,0xc3b6489221d5358440,0xc3be4a9221d5358440,0x83fa989854d7110120,0xb0f29584210764c520,0x92fea584210764c520,0x83fea585210764c520,0xc1f660951da544c520],#[0x93729d931946350520,0xa3768c8520c7650520,0x93de9d93d9761d0520,0xc2f6a58790c4298210,0x0,0x0,0x0,0x0,0x0,0x0,0x12101,0xa101,0x12101,0xa101,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1c001,0x0,0x0,0x2c181,0x2041,0x1e001,0x0,0x41],#[0x41,0x0,0x0,0x0,0x1c001,0x0,0x0,0x0,0x2c181,0x1e0c1,0x0,0x0,0x141c1,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x12101,0x0,0x0,0x2e041,0x81,0x81,0x0,0x0,0x0,0x0,0x0,0x0],#[0x81,0x0,0x81,0x81,0x32241,0xd4080002,0x0,0x0]]
def triH6 : Array (Array Nat) := #[#[0xa0]]
private def triD7Page0 : Array Nat := #[0x14b9961d0704c810,0x14b996dd0704c810,0x14b9961d3704c810,0x14b996dd3704c810,0x10bc98591738c810,0x10be98991738c810,0x1c3d765d5640c810,0x18bf87991640c810,0x1c3d769d5640c810,0x18bd84211760c810,0x18bf84a11760c810,0x10fd985da540c810,0x10ff985da540c810,0x1c3d769d6640c810,0x10fe985d95210810,0x10fc985d95310810,0x10fe985d95310810,0x18df8798d5310810,0x18f976e015310810,0x169c935916310810,0x18bf875916310810,0x1c9d649cd6310810,0x18bd7620d6410810,0x18dd8320d7610810,0x147d9520d7610810,0x14fb9060d7610810,0x18df83a0d7610810,0x18bd865da4310810,0x18bd985da4310810,0x18bd865927310810,0x187d861d43244010,0x117d981d43244010]
private def triD7Page1 : Array Nat := #[0x1c3c755903244010,0x18be875903244010,0x18be879903244010,0x1c3f759903244010,0x1cad64dc83244010,0x18ed86dc83244010,0x1cae64dc83244010,0x187d86dd43244010,0x117d98dd43244010,0x10ff98dd83244010,0x1c3c755923244010,0x18be875923244010,0x18be879923244010,0x1c3f759923244010,0x1cbb7610e4244010,0x1c9d64dcc5348010,0x18bc879915348010,0x18be87593524c010,0x14f9961d0704c810,0x1cb9961d0704c810,0x18bc871d5644c810,0x18bc9521d644c810,0x18bd9021d644c810,0x18bd9621d644c810,0x18be9521d644c810,0x18bf9621d644c810,0x18bc87991644c810,0x18bc87995644c810,0x10ff98dda544c810,0x18be87596644c810,0x18be87dd6644c810,0x14f9961d3704c810]
private def triD7Page2 : Array Nat := #[0x1cb9961d3704c810,0x18bf84213764c810,0x18bf85213764c810,0x18dd86dcc3250010,0x18dc8798d3250010,0x18bd869907350810,0x14f59614f7150810,0x12be989913254010,0x1aac832096458810,0x16ae9220d6458810,0x14be9720d6458810,0x16ae92a0e6458810,0x18bf985937358810,0x18bf87591628c810,0x1caf87591628c810,0x1caf97591628c810,0x18bf87991628c810,0x1caf87991628c810,0x18bf87991648c810,0x18bd86592728c810,0x18bd86992728c810,0x1c9e649cd6390810,0x18bd869927390810,0x18bc985917398810,0x18bd8659273d0810,0x12bc9859132d4010,0x18bd84211760c420,0x18bf84a11760c420,0x147d95e11760c420,0x147e95e11760c420,0x10fd985da540c420,0x10ff985da540c420]
private def triD7Page3 : Array Nat := #[0x10ff98dda544c420,0x14f89654e7010520,0x14f79750f6114520,0x18bd84210764c520,0x147c95610764c520,0x147f95610764c520,0x18bf84a10764c520,0x10fd981da544c520,0x10ff981da544c520,0x14ee9220c7650520,0x147e9520c7650520,0x18fa76a02548c520,0x18bd8790c4298210,0x10fd9720d4298210,0x1cbd76590540c810,0x18fd875d8540c810,0x18fd985d8540c810,0x18fd879d8540c810,0x14fd979d8540c810,0x18fe985d9540c810,0x18ff875d9540c810,0x1cbd76991540c810,0x14fd979d9540c810,0x18ff879d9540c810,0x1cbd76215640c810,0x1c7d765d5640c810,0x197f875d5640c810,0x1e3f965d5640c810,0x1cbd955d9640c810,0x1cbe945d9640c810,0x1cbe955d9640c810,0x18ff875d9640c810]
private def triD7Page4 : Array Nat := #[0x1cbf875d9640c810,0x1e3d75991640c810,0x16bd97991640c810,0x1e3e75991640c810,0x1abf87991640c810,0x1cbc87995640c810,0x16bd97995640c810,0x18ff87995640c810,0x1cbf87995640c810,0x1d3d759d1640c810,0x1cbd769d1640c810,0x1c7d769d5640c810,0x1cbd769d5640c810,0x16bd969d5640c810,0x1e3d969d5640c810,0x197f879d5640c810,0x1d3f879d5640c810,0x1cbf96e1d640c810,0x14ff965d5700c810,0x1c7f965d5700c810,0x18ff865d9740c810,0x18fd85211760c810,0x18fe85611760c810,0x18ff85a11760c810,0x18fd985da540c810,0x16bf97596640c810,0x1cbd765d2640c810,0x1d3e755d2640c810,0x18fd875da640c810,0x1cbd875da640c810,0x1cbd945da640c810,0x1cbd955da640c810]
private def triD7Page5 : Array Nat := #[0x1cbe955da640c810,0x1cbd76616640c810,0x1c7d769d6640c810,0x197d879d6640c810,0x1e3d969d6640c810,0x18fd865da740c810,0x18fd9461e760c810,0x18fe9461e760c810,0x18fd7620d5210810,0x12fd9620d5210810,0x19dc835cd5210810,0x11fc985cd5210810,0x18ff865cd5210810,0x14ff965cd5210810,0x18fe985d95210810,0x18fe985d95310810,0x18ff875956310810,0x18fe985d96310810,0x1cdd659cd6310810,0x1cbd935d96410810,0x1cbe935d96410810,0x14ff9660d7610810,0x14fc936157610810,0x14fe93e157610810,0x19bd985da4310810,0x18fd985da5310810,0x18fd865967310810,0x1af9861503244010,0x1cfb761503244010,0x1af9865503244010,0x1cfb765503244010,0x1af98650c5244010]
private def triD7Page6 : Array Nat := #[0x1cfb7650c5244010,0x13fb9850c5244010,0x13fa9810d5244010,0x1cfb7610d5244010,0x1cfb761523244010,0x13f998d4e4244010,0x1cfb76d4e4244010,0x1cec54dca6244010,0x1cfb761533244010,0x13f99894f4244010,0x1cfb7694f4244010,0x18fd861cc4248010,0x18ff9621d5348010,0x1cdd541cd6348010,0x18fc875516348010,0x18fe97618424c010,0x18fc87151624c010,0x1cec541c9624c010,0x18fe871d8544c810,0x14fe971d8544c810,0x15bc97590544c810,0x1cbd76590544c810,0x1cbf76590544c810,0x18fd865d8544c810,0x1cbf76dd0544c810,0x18fd86dd8544c810,0x18fe87dd8544c810,0x1cbf94dd8544c810,0x18ff98dd8544c810,0x15fa97150704c810,0x1df0541c4704c810,0x1df1541c4704c810]
private def triD7Page7 : Array Nat := #[0x1db9951d0704c810,0x1db874550704c810,0x15f897550704c810,0x19bc87215644c810,0x1cbd76215644c810,0x1cbf76215644c810,0x19bc9521d644c810,0x1abc9521d644c810,0x19bd9521d644c810,0x18fd9621d644c810,0x1cbd9621d644c810,0x19be9521d644c810,0x1cbf9621d644c810,0x18fc87995644c810,0x1cbc87995644c810,0x1cbf94dda544c810,0x18ff98dda544c810,0x1cbf76616644c810,0x15fa97153704c810,0x1dbb74153704c810,0x1db9951d3704c810,0x1db874553704c810,0x15f897553704c810,0x1df054dc7704c810,0x1df154dc7704c810,0x1dba95dd3704c810,0x1cbd95213764c810,0x1cbe95213764c810,0x18ff85213764c810,0x18fe976183250010,0x14fd9614c7250010,0x11fd9814c7250010]
private def triD7Page8 : Array Nat := #[0x18ff9621d3250010,0x18fe8758f5250010,0x12ff9858f5250010,0x18fd86dcf5250010,0x19dd831cc5250810,0x14fd961cc5250810,0x12ff9660c5250810,0x18fe926187350810,0x18fe956187350810,0x18fd869947350810,0x18fc879956350810,0x18fe976183254010,0x18fd861cc4254010,0x18fe976184254010,0x12fe98d0d6254010,0x14fd96d0f7254010,0x14fd961507358810,0x14ff965507358810,0x12ff985907358810,0x1abf985907358810,0x12fe981d16358810,0x1aec542096358810,0x1aed542096358810,0x1ead932096458810,0x1eae932096458810,0x1eae952096458810,0x1cbd641537358810,0x14fd961537358810,0x14ff965537358810,0x1cbc955937358810,0x1cbd861cc7259010,0x1dad921cc7259010]
private def triD7Page9 : Array Nat := #[0x1cbe651cc7259010,0x1dae921cc7259010,0x1abd8660c7259010,0x16bf9660c7259010,0x16bd989947259010,0x1abd86a0c7259010,0x1abe65a0c7259010,0x16bd96a147259010,0x1abe65a0f7259010,0x1af9861503284010,0x1af9865503284010,0x1af9946183284010,0x1af9956183284010,0x1afa946183284010,0x1afa956183284010,0x1cbd76590548c810,0x18fd865d8548c810,0x18fd86dd8548c810,0x18ff865d9548c810,0x1cbd76991548c810,0x18ff86dd9548c810,0x1ead64151628c810,0x16ed96151628c810,0x1eae64551628c810,0x16ef96551628c810,0x1eac95591628c810,0x18ff87591628c810,0x1cef87591628c810,0x1ead95991628c810,0x1cbd76215648c810,0x18ff87995648c810,0x1cbf87995648c810]
private def triD7Page10 : Array Nat := #[0x16ed96152628c810,0x16ef96552628c810,0x1cbd76616648c810,0x18fd86592728c810,0x1cbe64592728c810,0x1cbe65592728c810,0x11ff98592728c810,0x19bf98592728c810,0x18fd86596728c810,0x1cbd65992728c810,0x18fd86992728c810,0x18fd86996728c810,0x18ff879956390810,0x1cde659cd6390810,0x18fd869967390810,0x19de835cf5290810,0x14ff965cf5290810,0x11ff985cf5290810,0x12fd96a0f5290810,0x12fd9814e4298010,0x12ff9854f4298010,0x1ead9220d6498810,0x1cbd9720d6498810,0x1cbd641517398810,0x14fd961517398810,0x14ff965517398810,0x1cbc955917398810,0x1aec5460a6398810,0x1aed5460a6398810,0x14fd961527398810,0x14ff965527398810,0x1abd6520d7299010]
private def triD7Page11 : Array Nat := #[0x1abd65a0e7299010,0x18fd8715263c8010,0x18fd8755263c8010,0x1cdc545ce63c8010,0x1cdd545ce63c8010,0x18fd9761842cc010,0x1cec545ca62cc010,0x1ced545ca62cc010,0x18fd9761832d0010,0x12fc9854d62d0010,0x14ff9654d72d0010,0x18fd869ce52d0010,0x11fd989ce52d0010,0x18ff8759563d0810,0x12ff9660e52d0810,0x19dd839ce52d0810,0x14fd969ce52d0810,0x18fd8659673d0810,0x18fd9761832d4010,0x12fc9858d42d4010,0x18ff865cd42d4010,0x14fd9690e72d4010,0x1cbd76590540c420,0x18fd875d8540c420,0x1cbd945d8540c420,0x18fd985d8540c420,0x18ff985d8540c420,0x18fd879d8540c420,0x14fd979d8540c420,0x18fc985d9540c420,0x18fe985d9540c420,0x18ff875d9540c420]
private def triD7Page12 : Array Nat := #[0x14fd979d9540c420,0x18ff879d9540c420,0x1cbc945d9640c420,0x18ff875d9640c420,0x1cbd769d1640c420,0x1cbd84211760c420,0x18fd85211760c420,0x18ff85211760c420,0x18fe85611760c420,0x1cbf84a11760c420,0x18ff85a11760c420,0x18fd985da540c420,0x1c7e955da540c420,0x18ff985da540c420,0x18fd875da640c420,0x18fc9461e760c420,0x18fd9461e760c420,0x18fe9461e760c420,0x18ff875956310420,0x1cdd659cd6310420,0x18fd865967310420,0x18fe985d94314420,0x16dc935916314420,0x18ff875916314420,0x1cdd649cd6314420,0x18ff96e1d6314420,0x18fd7620d6414420,0x11fd9720d6414420,0x18fd8460d7614420,0x14fc936117614420,0x18fd865da4314420,0x11fd985da4314420]
private def triD7Page13 : Array Nat := #[0x18fd985da4314420,0x11ff9661e4314420,0x18fd865927314420,0x1cf5541c56148020,0x18fc87151614c020,0x1cf4541c5614c020,0x18fc9421d614c020,0x18fd9421d614c020,0x18ff9421d614c020,0x14fe9714d6150020,0x12fe9814d6150020,0x18fc956187350420,0x18fe956187350420,0x18fc9521d6350420,0x18fd9221d6350420,0x11fd98d0c7154020,0x12fd96a0c5458420,0x11fe97a0c5458420,0x14fd961507358420,0x14ff965507358420,0x16f6911516358420,0x1af4542056358420,0x1af5542056358420,0x16f6911526358420,0x16de939916394420,0x18fd76a0e6494420,0x11fd97a0e6494420,0x18fd8754c4198020,0x14ff9754c4198020,0x12ff9854c4198020,0x18fd871523198020,0x18fd875523198020]
private def triD7Page14 : Array Nat := #[0x18fd87d0e5198020,0x14fd97d0e5198020,0x12fd98d0e5198020,0x12fd96a0c5498420,0x18ff8715161cc020,0x1cf4549c561cc020,0x1cf5549c561cc020,0x12fc9854d61d0020,0x14fd9690e71d4020,0x11fd9890e71d4020,0x18fc9321d5258440,0x18ff9321d5258440,0x18fc9221d5358440,0x18fd9221d5358440,0x18fe9221d5358440,0x18ff9221d5358440,0x18fd87150610c120,0x1cf4545c4610c120,0x18fc9461c610c120,0x18fe9461c610c120,0x18ff9461c610c120,0x18ff972195310120,0x14fc9654d7110120,0x11fc9854d7110120,0x18ff972195310520,0x14fd9790c6114120,0x12fd9890c6114120,0x18fd9461c6314520,0x18fd942197314520,0x12fc9660c5418520,0x11ff9760c5418520,0x1af4546046318520]
private def triD7Page15 : Array Nat := #[0x1af5546046318520,0x14fe961517318520,0x1cbf641517318520,0x14fc965517318520,0x18fd981d8544c520,0x18fe871d8544c520,0x1cbf941d8544c520,0x18ff981d8544c520,0x18fe869d8544c520,0x14fe969d8544c520,0x1cbc76d90544c520,0x18fe871d8644c520,0x1cbc76dd0644c520,0x1cbd84210764c520,0x18fd85210764c520,0x18ff85210764c520,0x18fe85610764c520,0x1cbf84a10764c520,0x18ff85a10764c520,0x18fc871d9544c520,0x18fc981d9544c520,0x18fe981d9544c520,0x18fc869d9544c520,0x14fe969d9544c520,0x1c7c951da544c520,0x18fd981da544c520,0x18ff981da544c520,0x18fc94a1a764c520,0x18fe94a1a764c520,0x18ff94a1a764c520,0x18fe871db644c520,0x1cbe941db644c520]
private def triD7Page16 : Array Nat := #[0x16dd931946350520,0x18fc7660c6550520,0x11fc9760c6550520,0x18fc8520c7650520,0x14fd932147650520,0x1cdc7618f5350520,0x19de8718f5350520,0x18fe861db5350520,0x11ff981db5350520,0x18ff981db5350520,0x11fe96a1f5350520,0x1cdc76d8f5350520,0x19de87d8f5350520,0x18fd87150618c120,0x1cf4545c4618c120,0x1cf5545c4618c120,0x11fe9814d7190120,0x1cdf6314d7190120,0x12fd98d0c6194120,0x1cdf655cc63d0520,0x18fd87d9463d0520,0x16dd93d9463d0520,0x18fc86d9573d0520,0x16f593d9761d0520,0x18fe7660f65d0520,0x11ff9760f65d0520,0x1cdf645cc63d4520,0x18fd87d9063d4520,0x18fc86d9173d4520,0x12fc9660c54d8520,0x18fc9361c6214540,0x18fe9361c6214540]
private def triD7Page17 : Array Nat := #[0x19dc835cd5210a10,0x11fc985cd5210a10,0x18ff865cd5210a10,0x15ec9254d7210e10,0x14ff9654d7210e10,0x11fd9814c7250210,0x19dd831cc5250a10,0x11fd981cc5250a10,0x15ed9214c7250e10,0x19de835cf5290a10,0x11ff985cf5290a10,0x15ee92d4d7290e10,0x18fd9361c4298210,0x18fd9561c4298210,0x13fb9850c52c4210,0x13fa9810d52c4210,0x13f998d4e42c4210,0x13f99894f42c4210,0x11fd989ce52d0210,0x19dd839ce52d0a10,0x11fd989ce52d0a10,0x15ed9294e72d0e10,0x19fb8654d7010620,0x11ff9760e5210620,0x14fe9714d6150220,0x12fe9814d6150220,0x11fc9760c5250620,0x18fc87d4d6250620,0x14fe97d4d6250620,0x12fe98d4d6250620,0x11fe97a066550e20,0x11fd98d0c7154220]
private def triD7Page18 : Array Nat := #[0x16f6919954358620,0x1af454a066358620,0x1af554a066358620,0x1cdc54dce6358620,0x1cdd54dce6358620,0x16dd939966390620,0x11ff9760e6590620,0x18fd8798c4294620,0x14fd9798c4294620,0x18fd8790c5198220,0x14fd9790c5198220,0x12fd9890c5198220,0x1cbe645527198e20,0x1cf4549c561c8220,0x18fd8715263c8620,0x1cdc545ce63c8620,0x18ff8715161cc220,0x1cf4549c561cc220,0x12fc9854d61d0220,0x11fd9890e71d4220,0x14fd9798e42d4620,(natLimbs [0x228,0xd471c194b622d41e2287]),0x1c194b622c12541c5,(natLimbs [0x228e28,0x6260e0622e075c1a2288]),0x2286262041c1a22c1246,0x128d27a03cc96c1c1806,0x126c124c32c1c18122c6,0x141d604e00a15418a106,(natLimbs [0x1214a15210a1,0x120d20241c60a41a604a]),0x141ce0d604a15418a106,0x2214e0a210e044,0x1214e05210e084]
private def triD7Page19 : Array Nat := #[0x2c0280240200080006,0x1c0140080000180106,0x141ce0d608a15418a106,0x2c0100240212962306,0x1c0100192962305,(natLimbs [0x2,0x8008000024020012a047]),0x1c01920e4104,0x2e421a062944345,0x122e41c6112ac4,(natLimbs [0x122,0x801d20d20121001aa087]),0x141e2122ac3,0x1418a2800a6104,0x1502ac2,0x22af054e10e0f20445c6,0xe3c02cc248772045,0x2ac1,0x222d228c1d20a204c186,0x285522961120a2045,(natLimbs [0x122801,0x921520d202a08c1d2108]),(natLimbs [0x228627940,0x9405615612a0181d8189]),(natLimbs [0x342fc0,0xa07883161561381f8188]),0x281ec0a81a451a0243c6,(natLimbs [0x102,0x121520d202c0a8181307]),(natLimbs [0x102,0x121520d202c068181307]),0x281ec0681a44da0e4386,0x181dc0a22981943c5,0x222d81d40541181a2286,0x222940581d8194385,(natLimbs [0x140,0x940626e262a0d81d8187]),(natLimbs [0x342f42,0x9415413c048940f38188]),(natLimbs [0x2c02a82400c00800,0x400282161561281e818c]),(natLimbs [0x127902,0x281ac0a43da0281e4508])]
private def triD7Page20 : Array Nat := #[(natLimbs [0x122a81,0x920d202c0a43d8258208]),(natLimbs [0x122a81,0x920d202c052164398208]),(natLimbs [0x126,0x281ec06439a0e81a44c7]),0x10b88ba62e62a60a6046,0x222e22941981dc0b6006,0x102401982281e43160c6,0x1024019202c09a2e0486,(natLimbs [0x14b547,0xc01c1a22e228e0541c8]),(natLimbs [0x14b628,0xdc19c0222e228e0541c8]),(natLimbs [0xa2ec2,0x6c2241e418a28496e008]),0x1c25c2141d418495e006,(natLimbs [0xa2ca29c2541,0xd419e0c409e00005c20a]),(natLimbs [0x1464230a2de0,0xa29e0e60941c409418a]),(natLimbs [0xa2ca2,0x9c25c2141d418495e008]),(natLimbs [0x1,0x464030a2ca2941da15a1,0x1e0de00110109419604d]),(natLimbs [0xa2c,0xa2801ea15216a11212e0,0xd20ee0120241860a604e]),(natLimbs [0x2a16a1,0x2465a2da2ae0e41ee008]),(natLimbs [0x1,0x40100080240236016047]),(natLimbs [0x2a1,0x6a11a2da2a41c18ae0c7]),0x2c26c2241e418432e0c6,0x1c18c0222e28e074e046,0x1c19c0222e28e074e046,(natLimbs [0x222d2,0x2e22922ac25c26c21c22,0x41d41e41aa15a16a11a1,0x2e0de0de01418e04e095]),(natLimbs [0x1c25c21a15a1,0x1e0322f22b41f419e0ca]),(natLimbs [0x222,0x941540c00a82041181c7]),0x241520e81e4108b05,(natLimbs [0x2a1521520,0xd203228c1cc1aa052109]),0x2b02000b0244345,(natLimbs [0x122f82,0x681b21012604e81fa0c8]),0xbca2b018aa84,0x3018a14aa83,(natLimbs [0xa2,0x801ca0ca00a1401a6087])]
private def triD7Page21 : Array Nat := #[0xa14aa82,(natLimbs [0x1,0xc01920ce092002052a87]),0x1d20d20122a4192146,0x1da0e4192a84,0x1da0ce0a4192a85,0x1c01920d2001252146,0x12401da0c0192a85,(natLimbs [0xa2d22801c01,0x921120d200a1460a604a]),(natLimbs [0x121,0x520c205200c1cc192107]),(natLimbs [0x121,0x520c209200c1cc192107]),0x22122ac2,(natLimbs [0x122801,0xd21520d202a040192108]),(natLimbs [0x10122,0xd20d20281e866050e088]),(natLimbs [0x2a1521520,0xd203228c1cc1aa092109]),(natLimbs [0x122d22,0xb82681b21603e81f8208]),0x452e00e08e0423c5,0xe04030e083,0x2e04468e0c45023c25c6,0x470030450e0026423c6,0x1c0180080004582446,0x1c01960560c4582446,(natLimbs [0x1,0x80100080280236016047]),0x1b016230e0f01c5,0x2b024020e08a305,0xe04030e083,(natLimbs [0xc5b22,0xf428030a44254e004408]),0x2e0426ce0c2544404606,0xe0ae00e043,0x2c02960402402160c6,(natLimbs [0x1,0xc01801401000b6016047]),0xc1f420c142384,0xc4b420238a332085]
private def triD7Page22 : Array Nat := #[0xc00624641c4,0x2e6298186066085,(natLimbs [0x1400,0xc00262a60981c6120548]),0x952002,0x1960d6003,0x1,0x160c4040956004,0x940002,0x81,0x196016083,0x302082,0x300082,0x16000316083,0xa000942,0x14096042,0x16096042103,0xe014182,0x2434a0ca003,0x2056082,0xa0c4342,0x26056082,0x204a102,0xa11a026092126045,0x2052102,0xa11a0e6092126045,0x208a102,0x1d20405ca004,0x2418e002,0x642,0xa000642,0x2418a126043,0x2044082]
private def triD7Page23 : Array Nat := #[0x14096042,0xa00e0c2,0xa10e0ce003,0xe0d4182,0x16096042103,0xa116042,0x2a10a102,0x41cc0c20e6004,0x141cc0c2,0x20a6056043,0x22101,0x8e04e0c0004,0x0,0x41,0x2418e0c2,0x20a6042,0x2418a126083,0x26096042,0xa116042,0x2096042,0x2434a0ca003,0xa0c4342,0x30a0c2,0x14056082,0x16096042103,0xe0d4182,0x26096096043,0x22380080043,0x82382,0x1260d8088844,0x8842382,0x88441380a80681c5]
private def triD7Page24 : Array Nat := #[0x38088844383,0x282081ea0402c4385,0x20548044382844,0x12281,0x2044342,0xc2302,0x2418011208a042ac5,0xa0c0342,0xa112081508744,0xa2c1516103,(natLimbs [0x43,0x822cc2041ca0b2054187]),0xe0c03c1b83,0x2ca0820415003c5,0x28541,0x4681,0xc2002,0x28248182,0x26026942,0x28248182,0x263260c2,0x28201,0x260a6002,0x0,0x0,0x260e60a6026044,0x26966002,0x0,0x260e60a6066004,0x4502282,0x26966002,0x0,0x260e6042]
private def triD7Page25 : Array Nat := #[0x1140842d6044,0x20c1,0xa0d4302,0x300082,0x281d2084042044,0x8760480003,0x874214a0c3,0x28168116084040956006,0x940042,0x12284942076004,0x81c8182040952005,0x966042,0x81c8196082040956006,0x966042,0x2a2096082056005,(natLimbs [0x1,0xa8168124096084056007]),0x940076003,0x956096043,0x102ce090603,0x20281,0x2029c302,0x2028c302,0x1028c302,0x102ce050783,0xa0d206e004944,0x101d019204094a005,0x1204094a003,0x1418231e003,0x4941,0x1419e0c2,0x1a6096043,0xa281]
private def triD7Page26 : Array Nat := #[0xa90031419e00a8c5,0x2a28a282,0x40a605204066e005,0x408066e024644,0x14d6042,0x16096042,0xa0c0312083,0x102ce090603,0x1241,0xc301,0xc301,0xe050782,0x0,0x1c301,0x125c002,0x94031e0c3,0x1e0de002,0xe0800400ce004,0x81,0x4780142,0x47901700b8040185,0x181c1,0x9ac2c2,0x4000988903,0x2a2c4442,0x141c81280b8044,0x1400001303,0x1100082,0x141802,0x12942,0x20c2,0x5823c0003]
private def triD7Page27 : Array Nat := #[0xc1,0x220940820406c0105,0x281d2084042044,0x4800c2,0x28c084583,0xe080950343,0x62ce0403105c0105,0x282140a0e084,0x1228e081503,0x1282382,0x20186942,0x201860da303,0x474a2901ca146085,0xe2caa82,0xe0c1,0x962002,0x95048e08a144,0x1034030610e0402c5,0x952002,0x6286ac6a83,0x32046a82,0x1801,0x6a86ac2,(natLimbs [0x47,0x462c62881c83e2098187]),0x1818610008a044,0x6001,0x6ac6a82,0x6000682,0xe0ca042,0x6000682,0x0,0x0]
private def triD7Page28 : Array Nat := #[0x0,0x0,0x0,0x0,0x952002,0x156096003,0x956096003,0x156056083,0x302082,0x316056083,0xa941,0xe090482,0x0,0xe050342,0xa941,0x4c2142040084,0x2141,0x1a0c1,0x94a002,0x642,0xa000642,0xe090482,0xe050342,0x312082,0x82042,0x221320f2002041885,0x12104482,0xc082082102044,0x12102042,0xc2002,0x120c0342,0x42082]
private def triD7Page29 : Array Nat := #[0x20c2,0x682,0x681,0x20c2,0x380486c43c3,0x80843c26c3,0x380486c43c3,0x86c23c2,0xb001c2,0xb001c2,0xa110502,0x10501,0x10822000943,0xe0820505c0944,0x3027020208e050340306,0x1012000943,0x6941,0x0,0xe080950343,0xe040310483,0x186803460c6104,0x60c0342,0x206843c0080044,0x300082,0x43c22c2,0x0,0x281e6042,0xa941,0x0,0x41,0x2ad08ce0c0044,0x45802b0240344]
private def triD7Page30 : Array Nat := #[0x46c0102,0xa941780a80446c1486,0xc2302,0x1700042,0x20290148138081285,0xfc21000c1284,0xc2002,0x1,0x6882c00281c23c5,0x2ea0d4044444,0x20a204c040780145,0x12000966043,0x156002,0x940076003,0x1,0x956056003,0x4040956003,0x40940003,0x81,0x81,0x156082,0x300082,0x316082,0x96042,0x40a6056043,0x4082042,0x80042,0x2e041,0xe0800400ce004,0x8e04e0de004,0x80042,0xe080042]
private def triD7Page31 : Array Nat := #[0x41,0xf6042,0x160c1,0x26096042,0x423c2,0x423c2,0x223c0080043,0xc2302,0x4842102,0xc2002,0x81,0x122ca24210a0aa045,0x42c0082303,0x4902116043,0xe41,(natLimbs [0x90a2e22,0x421a20e60a6042000109]),0x144102303,0x241c008e0620002c5,(natLimbs [0x2,0xca24218010a0c200e047]),0x120c00aa003,0x1002002,0x120c0082003,0x1281,0x46c0082042104,0x14301,0x940042,0x4802182,0x88742,0x88742,0x28740080043,0x2640c4002344,0x10802340083]
private def triD7Page32 : Array Nat := #[0x12942,0x1a040012943,0x23800c4843,0x10a09a054144,0x184482c08c040145,0x242186103,0x8840186103,0x850140102042000946,0x3062d0500104,0x108021862c3,0x20146942,0x2015a302,0xac1,0x1282102,0x45260a6052084,0x940144101284,0x15e60800087000c5,0x15d0702,0x15c01c2,0x942,0x80302,0xf48700043,0xe6080f50704,0xf408401c3,0x182246103,0x8760680003,0xa941,0x0,0x10802340043,0x4800182,0x4801882,0x2d6002641684]
private def triD7Page33 : Array Nat := #[0x101682,(natLimbs [0x2,0x981c01580560023413c7]),0x2882401460dc098046,0x2801460d6004,0x280142,0x942,0xa014942,0x304041800800481c5,0x50402,0x50402,0x28200042,0x258204343,0x4350278203,0x41,0x182542,0x2550342,0x1a0c008a303,0x1a0c0092303,0x83c01822422c4,0x202242,0x2020605a946004,0x2021a086303,(natLimbs [0x3,0x902061020420002c0947]),0x8410390222000945,0x310402,(natLimbs [0x9,0x422c4296056002244207]),0x216002,0x940076003,0x1,0x2040956003,0x40940003,0x12000966043]
private def triD7Page34 : Array Nat := #[0x12126096043,0x2084042243,0x80042,0x2225226421420e080046,0x222642000ce00e0ae046,0x2226420008e04e0c0006,0x80042,0x2e041,0x216082,0x81,0x81,0x316082,0x300082,0xf6042,0x160c1,0x41,0x24400080040b00b45,0x44402,0x44402,0x42040a6056044,0x96042,0x22f224e003,0x3a60e60120c4,0x42c2942103,(natLimbs [0x242a42,0xe0e20920aa040000108]),0x2c010e022944,0x44120f2052004,0x42c0202,0x220c0096003,0xe02002,0x22956002,0x1481]
private def triD7Page35 : Array Nat := #[0x120f2052004404,0x224102,0x84a0400003,0xa001,0xa301,0xc100f41b83,0x1b8c862003,0x28103400c3,0x44422ca003,0xc2302,0x22ea00148a044,0xc2002,0xe0f208a08a06a005,0x4660e2082066012006,0x203403042c2101485,0x43822ca043,0x82302,0x82042,0x242182,0xa18010a004ac4,0x104ac2,0x0,0xb102801e0144,0xb004aa0402c4,0xc2301906044c4,0x102701b20402844c5,0xb001d0170204785,0x0,0x206104c2,0x30b0cb02,0x0,0x86c43801c3]
private def triD7Page36 : Array Nat := #[0x0,0x18200116086041528186,0x281800c6303,0x0,0x0,0x0,0x0,0xb001c2,0x0,0xb001c2,0x0,0x15c41ea0a2044,0x1288382103,0x242342,0x10802340083,0x180b80415c2104,0x2a040001484404,0x42c0e01483,0x1490400083,0x1c2842,0x15c01c2,0x0,0x0,0x0,0x0,0x0,0x1952102,0x2342102,0x1080e8002844,0x2844382,0x1280082,0xc1290500004]
private def triD7Page37 : Array Nat := #[0x1281000143,0x10502080303,0x0,0x942,0x0,0x942,0x0,0x10802340043,0xc0ac0415c01c4,0x26c4380083]
def triD7 : Array (Array Nat) := #[triD7Page0,triD7Page1,triD7Page2,triD7Page3,triD7Page4,triD7Page5,triD7Page6,triD7Page7,triD7Page8,triD7Page9,triD7Page10,triD7Page11,triD7Page12,triD7Page13,triD7Page14,triD7Page15,triD7Page16,triD7Page17,triD7Page18,triD7Page19,triD7Page20,triD7Page21,triD7Page22,triD7Page23,triD7Page24,triD7Page25,triD7Page26,triD7Page27,triD7Page28,triD7Page29,triD7Page30,triD7Page31,triD7Page32,triD7Page33,triD7Page34,triD7Page35,triD7Page36,triD7Page37]
def triH7 : Array (Array Nat) := #[#[0x8245603000008000,0x0,0xec8000,0x0,0x0,0x14130000000000041c00,0x0,0x0,0x0,0xd7c0e000000,0x6af42100000000000000,0x242d2c5c000b,0x0,0x0,0x90b000090080000000,0x0,0x502d00f000000,0x0,0x38120003b2400000000,0x80004080000000000000,0x32000000000000004a5,0x37000284000000000002,0xf044000d0e800000020,0xda5000,0x0,0xf08800000000000,0x10fd401000300a00,0x0,0x7018000210c,0xf0d0842000000000000,0x14260000000206000,0x36080000000],#[0xc3d00000000,0x202f0000000000000000,0x381fe0c0000c0e,0x383e0000,0x0,0xd8f80000000000000000,0x6c00000000000000000,0x74000a07b6970000000f,0x400096a8000000000000,0x38360000000aa8,0x0,0x0,0x0,0x1429,0x1c000000000000000000,0x340830,0x0,0x2c05c040,0x10ac0,0x0,0xc00000000000000000,0x1,0x80000000000000000000,0xbc540007a8c00090b,0x0,0x384100000,0x1417008c000009c00,0x3400000004280000000,0x88cc0005,0x40000000000000000000,0x7c8,0x0],#[0x7a880,0x9024000000000,0x0,0x2a00,0x0,0x0,0x10c40004032815981c,0xec000000000000000,0x0,0x30680000000000,0xa00182500000000,0xe4330000000000000000,0x83930a80000001c194c8,0xfa7c00000000000002,0x4000000000000008c580,0x41,0x0,0x7140,0x1a95000340490f000000,0xa90000000,0x16709000098180000000,0x4c8b0,0x11a9982800]]
private def triD8Page0 : Array Nat := #[0x30f9d5640c810,0x30f1d56444010,0x30fdd66444010,0x22f21d644c810,0x22fa1e644c810,0x32f5d9640c810,0x32f5da640c810,0x23f61e760c810,0x23f61c6310810,0x32f5d96410810,0x23fe197310810,0x32f5da4310810,0x2af61a4310810,0x3375ce6310810,0x23f61e6310810,0x32f5917314810,0x23fe197314810,0x3375ce6314810,0x23f61e6314810,0x23fe197215010,0x23f61a7215010,0x3371517318810,0x3375517318810,0x3371527318810,0x3375527318810,0x2be6183244010,0x33edd83244010,0x2be6185244010,0x33edd85244010,0x33edd85444010,0x33edd95244010,0x33b1c96244010]
private def triD8Page1 : Array Nat := #[0x23f21d6244010,0x33edda3244010,0x33edda4244010,0x31f1d66244010,0x23fa1e6244010,0x33bdca6244010,0x31fdd66244010,0x33eddb3244010,0x33eddb4244010,0x33e20b7644010,0x33e2137644010,0x33ee0b7644010,0x33ee137644010,0x3371cd6348010,0x23f21d6348010,0x32f5937348010,0x32f9937348010,0x33b1c9624c010,0x23f21d624c010,0x32f593724c010,0x32f993724c010,0x37c1c4704c810,0x36e1d0704c810,0x36edd0704c810,0x23fa1c764c810,0x26f21d644c810,0x2af21d644c810,0x32f5d9644c810,0x32fdd9644c810,0x32f5da644c810,0x26fa1e644c810,0x2afa1e644c810]
private def triD8Page2 : Array Nat := #[0x32fdda644c810,0x36e1d3704c810,0x37cdc7704c810,0x36edd3704c810,0x32f213764c810,0x33b1c96250010,0x23f21d6250010,0x3371cd6350010,0x23f21d6350010,0x23fa1e6350010,0x337dce6350010,0x23f6187350810,0x23f21d6350810,0x32fdda6450810,0x23fa1f6350810,0x23fa1e6254010,0x33bdca6254010,0x32f9937254010,0x23f6187354810,0x23f21d6354810,0x29f61b5354810,0x31fddb5354810,0x32f9937354810,0x23f6187255010,0x23f61b7255010,0x2bba085458810,0x2bb2096358810,0x2bb2096458810,0x3ab2096458810,0x3abe096458810,0x3ab60a6458810,0x2bba0a6458810]
private def triD8Page3 : Array Nat := #[0x3aba0a6458810,0x32f5937358810,0x32f9937358810,0x2af60a6459010,0x32f9937259010,0x2be6183284010,0x3ab591628c810,0x3ab991628c810,0x32f5d9648c810,0x32f591738c810,0x32f991738c810,0x32f5da648c810,0x23f61c6390810,0x23fe197390810,0x3375ce6390810,0x23f61e6390810,0x32f5da6490810,0x33b5cd6294810,0x32f9917394810,0x23fe197394810,0x3375ce6394810,0x23f61e6394810,0x2bb6085498810,0x2bbe096498810,0x3abe096498810,0x32f5917398810,0x32f9917398810,0x2bb60a6398810,0x2bb60a6498810,0x3ab60a6498810,0x32f59173c8010,0x32f99173c8010]
private def triD8Page4 : Array Nat := #[0x3375ce63c8010,0x23f61e63c8010,0x32f59172cc010,0x32f99172cc010,0x33b5ca62cc010,0x33b9c962d0010,0x23fe1d62d0010,0x3379cd63d0010,0x23fe1d63d0010,0x33b5ca62d0010,0x23f61e62d0010,0x23fe1d63d0810,0x32f5d964d0810,0x23f61a73d0810,0x23f61f63d0810,0x32f59173d4010,0x3375ce63d4010,0x23f61e63d4010,0x3379cd63d4810,0x23fe1d63d4810,0x32f59173d4810,0x23f61a73d4810,0x23f61e760c420,0x3379cd6310420,0x23fe1d6310420,0x23f61a7310420,0x3379cd6314420,0x23fe1d6314420,0x23f61a7314420,0x23f61a7115020,0x2be6184148020,0x33edd84148020]
private def triD8Page5 : Array Nat := #[0x33edd85448020,0x33d1c56148020,0x33eddb5148020,0x33e6077648020,0x33ea077648020,0x33d1c5614c020,0x23f21d614c020,0x33d1c56150020,0x23f21d6150020,0x3371cd6350020,0x23f6187350420,0x23f21d6350420,0x33d1c56154020,0x23f6187354420,0x23f21d6354420,0x23f6187155020,0x2bda045458420,0x2bd2056358420,0x2bd2056458420,0x2bd2056558420,0x2bda066558420,0x2be6184188020,0x3379cd6390420,0x23fe1d6390420,0x23f61a7390420,0x23f61c4198020,0x23fe1d4398020,0x23fe1d5398020,0x23f61e3198020,0x23f61e4198020,0x23f61e5198020,0x23f61f4398020]
private def triD8Page6 : Array Nat := #[0x33d9c561cc020,0x23fe1d61cc020,0x33d9c561d0020,0x23fe1d61d0020,0x3379cd63d0020,0x23fe1d63d0420,0x23f61a73d0420,0x33d9c561d4020,0x33d1c56154040,0x23f21d6154040,0x23f21d6354440,0x23fa1e6254440,0x33bdca6254440,0x23fa1e6354440,0x23f6187154840,0x23f6187354840,0x23f21d6354840,0x23f6187154c40,0x2bd2055258440,0x23f21d5258440,0x23f21d5358440,0x23fa1e5258440,0x2bda065358440,0x23fa1e5358440,0x23fe197294440,0x23fe197394440,0x23f61e6294440,0x23f61e6394440,0x23fe197394840,0x23f61e6394840,0x23f61a7194840,0x23fe197294c40]
private def triD8Page7 : Array Nat := #[0x23f61a7194c40,0x2bb60a5398840,0x23f61e5398840,0x33d5c4610c120,0x23f61c610c120,0x33d5c46110120,0x23f61c6110120,0x33d5c46114120,0x3375cc6314120,0x23f61c6314520,0x23f2197314520,0x23f2197115120,0x2bd6046318520,0x2bd6046418520,0x2bde055418520,0x2bd6076418520,0x2bd6076518520,0x23fa1a764c520,0x23fa1c6354520,0x337dcc6354520,0x23fa1b7354520,0x23fa1b7155120,0x33d5c4618c120,0x23f61c618c120,0x33d5c46190120,0x23f61c6190120,0x3375cc6390520,0x23f61c6390520,0x23f2197390520,0x33d5c46194120,0x3375cc6394120,0x3375cc6394520]
private def triD8Page8 : Array Nat := #[0x23f61c6394520,0x23f2197394520,0x3375cc63d0520,0x23f61c63d0520,0x23f21973d0520,0x3375cc63d4520,0x23f61c63d4520,0x23f21973d4520,0x33d5c46114140,0x33b5c86214140,0x23f61c6214140,0x23f61c6214540,0x3375cc6314540,0x23f61c6314540,0x23f61f6314540,0x3379cf6314540,0x23f61f5318540,0x33b5c862d4540,0x23f61c62d4540,0x3375cc63d4540,0x23f61c63d4540,0x23f21972d4540,0x23f21973d4540,0x23fa1a73d4940,0x23f61f63d4940,0x3379cf63d4940,0x23f21971d4d40,0x23f61e6310a10,0x23f61c4318a10,0x23f61c5318a10,0x23f21d6350a10,0x2bb2094358a10]
private def triD8Page9 : Array Nat := #[0x23f21d4358a10,0x2bb2095358a10,0x23f21d5358a10,0x23fa1f4358a10,0x23fa1f5358a10,0x23f61c6390a10,0x23f61e6390a10,0x23f61c4298210,0x23fe1d4298210,0x23f61e4298210,0x23f61f4298210,0x23fe1d63d0a10,0x23f61f63d0a10,0x27ee197010620,0x3375ce6310a20,0x23f61e6310a20,0x23f61a7110e20,0x23fe197314620,0x3375ce6314620,0x23f61e6314620,0x3375ce6314a20,0x23f61a7114e20,0x23fe197315220,0x23f61a7115220,0x33d1c56150220,0x23f21d6150220,0x337dce6350220,0x23f21d6250620,0x23f6187150e20,0x33d1c56154220,0x23fa1e6354620,0x23f61b7354620]
private def triD8Page10 : Array Nat := #[0x23f6187154e20,0x23f6187155220,0x23f61b7355220,0x2bda044358620,0x23fa1c4358620,0x2bda045258620,0x2bda045358620,0x23fa1c5358620,0x23f21d4358620,0x2bd2055358620,0x23f21d5358620,0x2bd2056458620,0x2bda064258620,0x23fa1e5358620,0x2bda066358620,0x337dce6358620,0x2bda066458620,0x2bda066558620,0x23fa1f5358620,0x23fe197390620,0x23f61e6390620,0x3375ce6390a20,0x23f61e6390a20,0x23fe197394620,0x23f61e6394620,0x3375ce6394a20,0x23f61a7194e20,0x23f61c4198220,0x23f61c5198220,0x23f61e5198220,0x2b7e0d6498e20,0x2b760e6498e20]
private def triD8Page11 : Array Nat := #[0x2b760e6598e20,0x27e61c41c8220,0x33d9c561c8220,0x3375ce63c8620,0x23f61e63c8620,0x33d9c561cc220,0x23fe1d61cc220,0x33d9c561d0220,0x23fe1d61d0220,0x23fe1d62d0620,0x23fe1973d0620,0x23f61e63d0620,0x33d9c561d4220,0x3375ce63d4220,0x23fe1d62d4620,0x23fe1973d4620,0x23f61e63d4620,0x23f61a71d4e20,0x23fa1f5258640,0x23fa1f5358640,0x2bba0b5358a40,0x23fa1f5358a40,0x33d9c561d4240,0x23fe1d61d4240,0x33b9c962d4640,0x23fe1d62d4640,0x33b5ca62d4640,0x23f61e62d4640,0x23f61e63d4640,0x23f61a71d4a40,0x23f61a71d4e40,0x23f61a72d4e40]
private def triD8Page12 : Array Nat := #[0x33d5c66194340,0x33b5ca6294340,0x23f61e6294340,0x23fe1d6294740,0x23f61e6294740,0x3375ce6394740,0x23f61e6394740,0x33f5d8540c810,0x33f5d9540c810,0x36f21d640c810,0x3cf5d5640c810,0x33f5d9640c810,0x3af5d9640c810,0x3af991640c810,0x3af995640c810,0x3cf9d5640c810,0x27fe1d640c810,0x36fe1d640c810,0x35f5d5700c810,0x33f5d9700c810,0x35f9d5700c810,0x33f5d9740c810,0x33f211760c810,0x33f611760c810,0x33fa11760c810,0x33fe11760c810,0x33f5da540c810,0x2bf61a540c810,0x27f61e540c810,0x3af596640c810,0x33f5da640c810,0x3af5da640c810]
private def triD8Page13 : Array Nat := #[0x3cf9d6640c810,0x33f5da740c810,0x33f9da740c810,0x33f5d95210810,0x2bfe195210810,0x27fe1d5210810,0x33f5d95310810,0x3b798d5310810,0x2fee015310810,0x2bfe195310810,0x27fe1d5310810,0x3af5916210810,0x33f5d96210810,0x3af5916310810,0x33f5d96310810,0x3779cd6310810,0x27fe1d6310810,0x2ef20d6410810,0x33f5d96510810,0x33f20d7610810,0x33f60d7610810,0x33f6157610810,0x33fa0d7610810,0x33fe0d7610810,0x33fe157610810,0x36f5da4310810,0x2ef61a4310810,0x33f5da5310810,0x2bf61a5310810,0x27f61e5310810,0x3af5926310810,0x33f5da6310810]
private def triD8Page14 : Array Nat := #[0x36f5927310810,0x27f61a7310810,0x35f1d43244010,0x3af5903244010,0x2bf6183244010,0x3af9903244010,0x27fa1c3244010,0x37bdc83244010,0x35fdd43244010,0x33fdd83244010,0x33fdd85444010,0x33fdcd6244010,0x3bb58a3244010,0x3af5923244010,0x2bf61a3244010,0x3af9923244010,0x33fdda3244010,0x3ee10e4244010,0x2bf6183248010,0x2bf6184248010,0x3af5905348010,0x2bf6185348010,0x377dcc5348010,0x33fdd85348010,0x33fdd85448010,0x27f21d5348010,0x3af9915348010,0x33fdd95348010,0x2bfe195348010,0x33fdd95448010,0x27fa1e3248010,0x2bf61a4348010]
private def triD8Page15 : Array Nat := #[0x27fa1e4348010,0x33fdda4348010,0x3771cf4348010,0x2bf61b4348010,0x27fa1f4348010,0x33fddb4348010,0x2bf618324c010,0x2bf618424c010,0x27fa1c424c010,0x33fdd8424c010,0x33fdd8544c010,0x27f21d424c010,0x33fdd9424c010,0x2bfe19424c010,0x33fdd9544c010,0x27fa1e434c010,0x3bb58a524c010,0x2bf61a524c010,0x3af992524c010,0x33fdda524c010,0x27fa1f324c010,0x3af593524c010,0x2bf61b524c010,0x27fa1f524c010,0x33fddb524c010,0x33fdd8544c810,0x37e1d0704c810,0x3af1d5644c810,0x27f21d644c810,0x36f21d644c810,0x33f5d9644c810,0x3af991644c810]
private def triD8Page16 : Array Nat := #[0x3af995644c810,0x33fdd9644c810,0x33fdd9654c810,0x2bf61a544c810,0x27fa1e544c810,0x33fdda544c810,0x3af596644c810,0x3afdd6644c810,0x33fdda644c810,0x33fdda654c810,0x37e153704c810,0x37e1d3704c810,0x37e1d7704c810,0x37e553704c810,0x37edd3704c810,0x37edd7704c810,0x33f213764c810,0x33f217764c810,0x2bf6183250010,0x27fa1c3250010,0x377dcc3250010,0x2bf6185350010,0x27fa1c5350010,0x33f98c7250010,0x27f21d3250010,0x3b798d3250010,0x33fdd93250010,0x2bfe193250010,0x33fdcd6250010,0x3771ce3250010,0x3bb58a3250010,0x2bf61a3250010]
private def triD8Page17 : Array Nat := #[0x27fa1e3250010,0x33fdda3250010,0x3b758f3250010,0x2bf61b3250010,0x27fa1f3250010,0x2bf61b5250010,0x27fa1f5250010,0x33fddb5250010,0x33f58f7250010,0x27fa1c5250810,0x2bf6185350810,0x27fa1c5350810,0x33fdd85350810,0x27f6187350810,0x36f9907350810,0x27f21d6350810,0x3af9916350810,0x33fdd96350810,0x3af9926350810,0x33fdda6350810,0x33fdda6550810,0x2bf61b5350810,0x27fa1f5350810,0x33fddb5350810,0x37d14f7150810,0x37dd4f7150810,0x2bf6183254010,0x3af9903254010,0x33fdd83254010,0x2bf6184254010,0x33fdd84254010,0x3bb9893254010]
private def triD8Page18 : Array Nat := #[0x3b798d3254010,0x3af9913254010,0x2bfe193254010,0x3771ce3254010,0x3bb58a3254010,0x2bf61a3254010,0x3af9923254010,0x33fdda3254010,0x33f1ce6254010,0x2bf61b3254010,0x3af9933254010,0x2bf61b4354010,0x33fddb4354010,0x3af5905458810,0x2bf60c5458810,0x2bf6185458810,0x3af5907358810,0x3af9907358810,0x33f9947358810,0x3af9915458810,0x2bfe0d5458810,0x2bfe195458810,0x3bb2096358810,0x3bbe096358810,0x3af1d16458810,0x3af2096458810,0x3af20d6458810,0x3af2156458810,0x3af21d6458810,0x2bfe0d6458810,0x3afe0d6458810,0x33f1ce6258810]
private def triD8Page19 : Array Nat := #[0x2bf60e6458810,0x3af60e6458810,0x3af6166458810,0x3afa0e6458810,0x33f5937358810,0x3af5937358810,0x3af9937358810,0x36f1cc7259010,0x3af6187259010,0x33f9947259010,0x3af9947259010,0x2efa0c7259010,0x3af9977259010,0x2efa0f7259010,0x3ee10e4284010,0x2bf618438c810,0x33f5d8548c810,0x2fde05528c810,0x2bfe19528c810,0x33f5d9548c810,0x3bb151628c810,0x3bb551628c810,0x3af591628c810,0x3bb591628c810,0x3bb595628c810,0x3af991628c810,0x3bb991628c810,0x3bb995628c810,0x27fe1d628c810,0x37be1d628c810,0x33f5d9648c810,0x3af991648c810]
private def triD8Page20 : Array Nat := #[0x3af995648c810,0x27fe1d648c810,0x36fe1d648c810,0x33f5d9658c810,0x33f5da548c810,0x2bf61a548c810,0x27f61e548c810,0x3bb996628c810,0x3af596648c810,0x33f5da648c810,0x33f5da658c810,0x36f592728c810,0x27f61a728c810,0x36f992728c810,0x33f5db548c810,0x2bf61b548c810,0x27f61f548c810,0x33f5d85390810,0x2bf6185390810,0x27f61c5390810,0x27fe1d6290810,0x33f5d96390810,0x3af9916390810,0x3779cd6390810,0x27fe1d6390810,0x33f5da6390810,0x3af9926390810,0x33f5da6590810,0x27f61a7390810,0x36f9927390810,0x33f5db5390810,0x2bf61b5390810]
private def triD8Page21 : Array Nat := #[0x27f61f5390810,0x3af10e4298010,0x3af5905498810,0x2bf6185498810,0x2bfa0c5498810,0x2bf20d5498810,0x3af9915498810,0x2bfe195498810,0x2bf20d6498810,0x3af20d6498810,0x3af2156498810,0x3afe0d6498810,0x33f5917398810,0x3af60e6498810,0x3af6166498810,0x2bfa0e6498810,0x3afa0e6498810,0x33f9967398810,0x2ef20d7299010,0x3af5957299010,0x3af5967299010,0x2efa0e7299010,0x3af59053c8010,0x33f5d853c8010,0x2bf61853c8010,0x33f5d854c8010,0x33f5d953c8010,0x3b798d53c8010,0x3af99153c8010,0x2bfe1953c8010,0x33f5d954c8010,0x33f5da43c8010]
private def triD8Page22 : Array Nat := #[0x2bf61a43c8010,0x33f5db43c8010,0x2bf61b43c8010,0x33f5d842cc010,0x2bf61842cc010,0x33f5d854cc010,0x33f5d942cc010,0x2bfe1942cc010,0x33f5d954cc010,0x33f5da52cc010,0x2bf61a52cc010,0x3af99252cc010,0x3af59352cc010,0x33f5db52cc010,0x2bf61b52cc010,0x2bf61832d0010,0x33f5d932d0010,0x3bb98932d0010,0x2bfe1932d0010,0x33f5d953d0010,0x2bfe1953d0010,0x33f5cd62d0010,0x33f58d72d0010,0x3bb58a32d0010,0x2bf61a32d0010,0x3bb58a52d0010,0x2bf61a52d0010,0x33f9ce62d0010,0x3b758f32d0010,0x33f5db32d0010,0x2bf61b32d0010,0x33f5d953d0810]
private def triD8Page23 : Array Nat := #[0x2bfe1953d0810,0x27fe1d53d0810,0x3af59163d0810,0x33f5d963d0810,0x27fe1d63d0810,0x33f5d965d0810,0x3b758e53d0810,0x33f5da53d0810,0x2bf61a53d0810,0x27f61e53d0810,0x3af59263d0810,0x33f5da63d0810,0x36f59273d0810,0x27f61a73d0810,0x3af59032d4010,0x33f5d832d4010,0x2bf61832d4010,0x3af59132d4010,0x3bb98932d4010,0x3b798d32d4010,0x2bfe1932d4010,0x33f5d942d4010,0x2bfe1942d4010,0x3af59232d4010,0x2bf61a32d4010,0x33f5da43d4010,0x2bf61a43d4010,0x33f98e72d4010,0x3b758f32d4010,0x3af59332d4010,0x33f5db32d4010,0x2bf61b32d4010]
private def triD8Page24 : Array Nat := #[0x33f5d8540c420,0x33f5d9540c420,0x33f5d9640c420,0x33f211760c420,0x33f611760c420,0x33fa11760c420,0x33fe11760c420,0x33f5da540c420,0x2bf61a540c420,0x33f5da640c420,0x33f5d95310420,0x2bfe195310420,0x27fe1d5310420,0x33f5d96310420,0x3779cd6310420,0x27fe1d6310420,0x33f5d96510420,0x33f5da5310420,0x2bf61a5310420,0x27f61e5310420,0x33f5da6310420,0x27f61a7310420,0x33f5d94314420,0x2bfe194314420,0x27fe1d4314420,0x33f5d96314420,0x3779cd6314420,0x27fe1d6314420,0x33f5d96414420,0x33f60d7614420,0x33f6117614420,0x33fa0d7614420]
private def triD8Page25 : Array Nat := #[0x33f5da4314420,0x2bf61a4314420,0x27f61e4314420,0x33f5da6314420,0x27f61a7314420,0x27f61a7115020,0x33fdd85448020,0x33fdd8544c020,0x33fdd8544c420,0x33fdd9544c420,0x2bf61a544c420,0x2fda06544c420,0x27fa1e544c420,0x33fdda544c420,0x3bd152614c420,0x3bd552614c420,0x37e153704c420,0x37e553704c420,0x2bf6185350020,0x27fa1c5350020,0x33fdd85350020,0x33f98c7150020,0x2bf61b5350420,0x27fa1f5350420,0x33fddb5350420,0x37bd4f7250420,0x33f98c7154020,0x33fddb4354020,0x2bf61b4354420,0x27fa1f4354420,0x33fddb4354420,0x3af5905458420]
private def triD8Page26 : Array Nat := #[0x39f5945458420,0x2bf6185458420,0x2fda045458420,0x33f9947358420,0x2bfe195458420,0x33f9947359020,0x33f5d8548c420,0x33f5d9548c420,0x3bd151618c420,0x3bd551618c420,0x33f5da548c420,0x2bf61a548c420,0x27f61e548c420,0x33f5db548c420,0x2bf61b548c420,0x27f61f548c420,0x33f5db5390420,0x2bf61b5390420,0x27f61f5390420,0x33f5d96394420,0x33f5da6394420,0x33f5da6494420,0x33f5db4394420,0x2bf61b4394420,0x27f61f4394420,0x3af5905498420,0x39f5945498420,0x2bf6185498420,0x2bf20d5498420,0x2bfe195498420,0x2bf20d6498420,0x2bf20d6598420]
private def triD8Page27 : Array Nat := #[0x2bfa0e6498420,0x33f5d854cc020,0x33f5d953d0020,0x2bfe1953d0020,0x33f5da43d4020,0x2bf61a43d4020,0x33f98e71d4020,0x33fdc96154040,0x33f1ce6254440,0x2bfe0d5258440,0x2bfe095358440,0x2bf60e5258440,0x2bf60a5358440,0x33f5cd6294440,0x33f9ce6294440,0x33f98e7194840,0x2bfa065398840,0x33f9d8540c120,0x2bf2195310120,0x33f9d95310120,0x33fd8d7110120,0x2bf2195310520,0x33f9d95310520,0x27fe1d5310520,0x27f61e5310520,0x33f9da5310520,0x2bfa1a5310520,0x37e54e7010520,0x3bd54f6110520,0x3bd94f6110520,0x27f61e4314120,0x33f9da4314120]
private def triD8Page28 : Array Nat := #[0x2bfa1a4314120,0x2bf2194314520,0x33f9d94314520,0x27fe1d4314520,0x27f61e4314520,0x33f9da4314520,0x2bfa1a4314520,0x37e50e7014520,0x37e90e7014520,0x37b90e7214520,0x3bd50f6114520,0x27f2197115120,0x2bfa185418520,0x3afd905418520,0x39fd945418520,0x2bf2195418520,0x33fd917318520,0x33fd957119120,0x33f1d8544c520,0x33f1d8644c520,0x33f210764c520,0x33f610764c520,0x33fa10764c520,0x33fe10764c520,0x33f1d9544c520,0x33f1da544c520,0x2bfa1a544c520,0x33f1db644c520,0x33f1d86350520,0x33f1d86550520,0x33f20c7650520,0x33f2147650520]
private def triD8Page29 : Array Nat := #[0x33fe0c7650520,0x33f1db5350520,0x2bfa1b5350520,0x27fa1f5350520,0x33f1db6350520,0x3b718f4354520,0x33f1db4354520,0x2bfa1b4354520,0x27fa1f4354520,0x33f9d8548c120,0x33f9d8548c520,0x3b7150638c520,0x3b7550638c520,0x33f9d9548c520,0x2fd606548c520,0x27f61e548c520,0x33f9da548c520,0x2fea02548c520,0x2bfa1a548c520,0x27f61f548c520,0x33f9db548c520,0x2bfa1b548c520,0x33f9d85390120,0x3b7d8c5390120,0x33fd8d7190120,0x3b718f5390520,0x27f61f5390520,0x33f9db5390520,0x2bfa1b5390520,0x33fd8d7194120,0x3b718f4394120,0x33f9db4394120]
private def triD8Page30 : Array Nat := #[0x2bfa1b4394120,0x3b718f4394520,0x27f61f4394520,0x33f9db4394520,0x2bfa1b4394520,0x3bd18c61d0520,0x3bdd8c61d0520,0x3bdd9461d0520,0x3775cc63d0520,0x27f61c63d0520,0x33f9d863d0520,0x27f21973d0520,0x3bdd8f61d0520,0x3bdd9761d0520,0x33f9db63d0520,0x33f9db65d0520,0x3bd18c61d4520,0x3bdd8c61d4520,0x3bdd9061d4520,0x3775cc63d4520,0x27f61c63d4520,0x33f9d863d4520,0x27f21973d4520,0x3bdd8f61d4520,0x33f9db63d4520,0x33f9db64d4520,0x2bfa1854d8520,0x3afd9054d8520,0x39fd9454d8520,0x2bf60c65d8520,0x2bf21954d8520,0x2bfe0d54d8520]
private def triD8Page31 : Array Nat := #[0x2bf60f64d8520,0x2bf60f65d8520,0x33f9cc6214140,0x33f20a7614140,0x33fe0a7614140,0x33f9cc6214540,0x33f9cc62d4540,0x33f5cf62d4540,0x2bf60f52d8540,0x2bf60b53d8540,0x33f5d95210a10,0x27fe1d5210a10,0x33f5d95310a10,0x2bfe195310a10,0x27fe1d5310a10,0x37e5497010a10,0x37e54d7010a10,0x37e94d7010a10,0x33f5da5310a10,0x2bf61a5310a10,0x27f61e5310a10,0x33f5d95310e10,0x27fe1d5310e10,0x33fdd84248210,0x377dcc5348210,0x27f21d5348210,0x33fdda3248210,0x27fa1e4348210,0x33fdda5248210,0x3771cf4348210,0x27fa1f4348210,0x27fa1c424c210]
private def triD8Page32 : Array Nat := #[0x33fdd8534c210,0x27f21d424c210,0x27fa1e434c210,0x33fdda434c210,0x33fddb324c210,0x27fa1f524c210,0x27fa1c5350210,0x33fdd85350210,0x3771ce3250210,0x27fa1e3250210,0x27fa1f3250210,0x27fa1f5250210,0x33fddb5250210,0x27fa1c5250a10,0x2bf6185350a10,0x27fa1c5350a10,0x33fdd85350a10,0x37d1487150a10,0x37dd4c7150a10,0x2bf61b5350a10,0x27fa1f5350a10,0x33fddb5350a10,0x27fa1c5350e10,0x33fdd84254210,0x3771ce3254210,0x2bf60c5458a10,0x2bfe0d5458a10,0x2bf6085458e10,0x2bfe095458e10,0x33f5d8548ca10,0x33f5d9548ca10,0x33f5da548ca10]
private def triD8Page33 : Array Nat := #[0x2bf61a548ca10,0x27f61e548ca10,0x33f5d85390a10,0x2bf6185390a10,0x27f61c5390a10,0x33f5db5390a10,0x2bf61b5390a10,0x27f61f5390a10,0x3af90c4298210,0x2bfa0c4298210,0x2bf20d4298210,0x2bfa0e4298210,0x2bfa0f4298210,0x3ee10e42c4210,0x33f5d953d0210,0x33f5da52d0210,0x33f5d953d0a10,0x2bfe1953d0a10,0x27fe1d53d0a10,0x33f5da53d0a10,0x2bf61a53d0a10,0x27f61e53d0a10,0x33f5da43d4210,0x33f5d95310620,0x2bfe195310620,0x27fe1d5310620,0x37e54d7010620,0x37e94d7010620,0x2bf61a5210620,0x33f5da5310620,0x2bf61a5310620,0x27f61e5310620]
private def triD8Page34 : Array Nat := #[0x33f5d94314620,0x2bfe194314620,0x27fe1d4314620,0x37e90d7014620,0x33f5da4314620,0x2bf61a4314620,0x27f61e4314620,0x33f98e7114a20,0x27fa1c5350220,0x33fdd85350220,0x33f98c7150220,0x33fdcd6150220,0x2bf6185250620,0x2bf6185350620,0x27fa1c5350620,0x33fdd85350620,0x37b14c7250620,0x2bf61b5350620,0x27fa1f5350620,0x33fddb5350620,0x33f98c7154220,0x33fddb4354220,0x2fe6004354620,0x2bf6184354620,0x27fa1c4354620,0x33fdd84354620,0x2bf61b4354620,0x27fa1f4354620,0x33fddb4354620,0x2bf60c5258620,0x3af9915458620,0x2bfe0d5458620]
private def triD8Page35 : Array Nat := #[0x2bfe0d6458620,0x2bf60e4258620,0x2bf60e5258620,0x2bf60e6558620,0x33f5937358620,0x3af9915458e20,0x2bf60e6559220,0x33f5d8548c620,0x33f5d9548c620,0x33f5da548c620,0x2bf61a548c620,0x33f5db548c620,0x2bf61b548c620,0x33f5d85390620,0x2bf6185390620,0x27f61c5390620,0x33f5db5390620,0x2bf61b5390620,0x27f61f5390620,0x33f98e7190a20,0x2bf6184294620,0x27f61c4294620,0x33f5d84394620,0x2bf6184394620,0x27f61c4394620,0x33f5db4394620,0x2bf61b4394620,0x27f61f4394620,0x3af9915498620,0x2bf2055498e20,0x3af9915498e20,0x2bf2056498e20]
private def triD8Page36 : Array Nat := #[0x2bfa066598e20,0x33f9927198e20,0x33f5cd61c8220,0x33f98e71c8220,0x33f5d854cc620,0x33f5d954cc620,0x33f5da54cc620,0x2fe60254cc620,0x2bf61a54cc620,0x27f61e54cc620,0x33f5d953d0220,0x33f5d953d0620,0x2bfe1953d0620,0x27fe1d53d0620,0x33f5da53d0620,0x2bf61a53d0620,0x27f61e53d0620,0x33f5cd61d4220,0x33f5da43d4220,0x33f98e71d4220,0x33f5d943d4620,0x2bfe1943d4620,0x27fe1d43d4620,0x2bf61a42d4620,0x33f5da43d4620,0x2bf61a43d4620,0x27f61e43d4620,0x2bf60f5258640,0x2bf60b5358640,0x33f5cd61d4240,0x33f5cd62d4640,0x33f58d7294340]
private def triD8Page37 : Array Nat := #[0x33f5cd6294740,0x3ef590540c810,0x3bf5d8540c810,0x2ff618540c810,0x3bf9d8540c810,0x3bf5d9540c810,0x3ef991540c810,0x3bf9d9540c810,0x2ffe19540c810,0x3ef215640c810,0x3df5d5640c810,0x3bf5d9640c810,0x3bf995640c810,0x3ef9d1640c810,0x3df9d5640c810,0x3ef9d5640c810,0x2ffe1d640c810,0x3efe1d640c810,0x37f5d5700c810,0x37f5d9740c810,0x2ffe19740c810,0x3bf611760c810,0x3bf615760c810,0x3bfa11760c810,0x3bfa15760c810,0x3bf596640c810,0x3ef5d2640c810,0x3bf5da640c810,0x3ef616640c810,0x2ff61e640c810,0x3ef61e640c810,0x3df9d6640c810]
private def triD8Page38 : Array Nat := #[0x37f5da740c810,0x2ff61a740c810,0x2ff20d5210810,0x37f5cd5210810,0x3bf5956310810,0x37f60d7610810,0x37f6157610810,0x37fa0d7610810,0x3bf5966310810,0x37f5967310810,0x3fe1503244010,0x3fe5503244010,0x3fe50c5244010,0x3fe10d5244010,0x3bf1516244010,0x3bf5516244010,0x3fe1523244010,0x3fed4e4244010,0x3bf1526244010,0x3bf5526244010,0x3fe1533244010,0x3fe94f4244010,0x37f1cc4248010,0x37f1507348010,0x37f5507348010,0x3bf1516348010,0x3bf5516348010,0x37f1ce5248010,0x37f1537348010,0x37f5537348010,0x37f14c724c010,0x37f150724c010]
private def triD8Page39 : Array Nat := #[0x37f550724c010,0x37f90c724c010,0x3bf151624c010,0x3bf551624c010,0x37f153724c010,0x37f553724c010,0x3bf1d8544c810,0x3ef590544c810,0x37f5d8544c810,0x2ff618544c810,0x2ffa1c544c810,0x3efdd0544c810,0x37fdd8544c810,0x3bfdd8544c810,0x3fe150704c810,0x3fe550704c810,0x3ef215644c810,0x3bf995644c810,0x3bf596644c810,0x3ef616644c810,0x3fe153704c810,0x3fe553704c810,0x37f14c7250010,0x3bf58f5250010,0x37fdcf5250010,0x37f1cc5250810,0x2ff60c5250810,0x37f9947350810,0x3bf9956350810,0x3bf9966350810,0x37f1cc4254010,0x3bf98c4254010]
private def triD8Page40 : Array Nat := #[0x3bfd0d6254010,0x37fd0f7254010,0x37f1507358810,0x37f5507358810,0x3bf5907358810,0x3bf1516358810,0x3bf1d16358810,0x3bf21d6358810,0x3bf5516358810,0x3bfdd16358810,0x3bf1526258810,0x3bf5526258810,0x37f1537358810,0x37f5537358810,0x3bf5937358810,0x3ef60c7259010,0x3efa0c7259010,0x3efa147259010,0x3fe1503284010,0x3fe5503284010,0x3fe1513284010,0x3fe5513284010,0x3fe1523284010,0x3fe5523284010,0x3fe1533284010,0x3fe5533284010,0x3ef590548c810,0x37f5d8548c810,0x2ff618548c810,0x37fdd8548c810,0x37f5d9548c810,0x3ef991548c810]
private def triD8Page41 : Array Nat := #[0x37fdd9548c810,0x2ffe19548c810,0x3fb151628c810,0x3fb551628c810,0x3bf591628c810,0x3ef215648c810,0x3bf995648c810,0x37f151738c810,0x3fb152628c810,0x3fb552628c810,0x3bf596648c810,0x3ef616648c810,0x37f152728c810,0x37f552728c810,0x37f592728c810,0x37f596728c810,0x37f992728c810,0x37f996728c810,0x3fb153328c810,0x3fb553328c810,0x3bf9956390810,0x3bf9966390810,0x37f9967390810,0x37f5cf5290810,0x2ffa0f5290810,0x3bf1503298010,0x3bf5503298010,0x3bf1523298010,0x3bf5523298010,0x3bf14e4298010,0x3bf54f4298010,0x37f1517398810]
private def triD8Page42 : Array Nat := #[0x37f5517398810,0x3bf1526398810,0x3bf5526398810,0x37f1527398810,0x37f5527398810,0x37f15173c8010,0x37f55173c8010,0x3bf15263c8010,0x3bf55263c8010,0x37f15273c8010,0x37f55273c8010,0x37f15172cc010,0x37f55172cc010,0x3bf15262cc010,0x3bf55262cc010,0x37f15272cc010,0x37f55272cc010,0x3bf54d62d0010,0x37f54d72d0010,0x37f9ce52d0010,0x3bf59563d0810,0x2ff60e52d0810,0x37f9ce52d0810,0x3bf59663d0810,0x37f59673d0810,0x3bf58d42d4010,0x37f5cd42d4010,0x3bf90e62d4010,0x37f90e72d4010,0x3ef590540c420,0x3bf5d8540c420,0x2ff618540c420]
private def triD8Page43 : Array Nat := #[0x3bf9d8540c420,0x3bf5d9540c420,0x3bf9d9540c420,0x2ffe19540c420,0x3bf5d9640c420,0x3bf995640c420,0x3ef9d1640c420,0x2ffe1d640c420,0x3bf211760c420,0x3bf611760c420,0x3bfa11760c420,0x3bf5da640c420,0x2ff61e640c420,0x3bf5956310420,0x3bf5966310420,0x37f5967310420,0x3bf5916314420,0x2ff20d6414420,0x37f5da4314420,0x2ff61a4314420,0x3bf5926314420,0x37f5927314420,0x37f1507148020,0x37f5507148020,0x3bf1516148020,0x3bf5516148020,0x3bf151614c020,0x3bf551614c020,0x3bf14d6150020,0x37fd0c7154020,0x2ffa0c5458420,0x37f1507358420]
private def triD8Page44 : Array Nat := #[0x37f5507358420,0x3bf1516358420,0x3bf5516358420,0x3bf1526358420,0x3bf5526358420,0x37f152718c420,0x37f552718c420,0x3bf9916394420,0x3bf9926394420,0x2ffa0e6494420,0x3bf54c4198020,0x3bf1523198020,0x3bf5523198020,0x3bfd0e5198020,0x2ffa0c5498420,0x3bf1526398420,0x3bf5526398420,0x3bf15161cc020,0x3bf55161cc020,0x37f15271cc020,0x37f55271cc020,0x3bf54d61d0020,0x37f90e71d4020,0x3bf150610c120,0x3bf550610c120,0x37f54d7110120,0x3bf90c6114120,0x2ff60c5418520,0x3bf1506318520,0x3bf5506318520,0x37f1517318520,0x37f5517318520]
private def triD8Page45 : Array Nat := #[0x3bf1536318520,0x3bf5536318520,0x3bf1d8544c520,0x37f9d8544c520,0x2ffa18544c520,0x3efd90544c520,0x3bf1d8644c520,0x2ffa1c644c520,0x3bfd94644c520,0x3efdd0644c520,0x3bf210764c520,0x3bfa10764c520,0x3bfe10764c520,0x3bf1d9544c520,0x2ff219544c520,0x37f9d9544c520,0x3bf1db644c520,0x2ffa1f644c520,0x3bf1946350520,0x2ff60c6550520,0x3f718f5350520,0x37f1db5350520,0x2ffa1b5350520,0x3f7d8f5350520,0x3bf1976350520,0x3bf150618c120,0x3bf550618c120,0x37f151718c120,0x37f551718c120,0x37f151738c520,0x37f551738c520,0x37f14d7190120]
private def triD8Page46 : Array Nat := #[0x3bfd0c6194120,0x3bfd9463d0520,0x37fd9573d0520,0x3bfd9763d0520,0x2ff60f65d0520,0x3bfd9063d4520,0x37fd9173d4520,0x3bfd9363d4520,0x2ff60c54d8520,0x3bf15363d8520,0x3bf55363d8520,0x37f5cd5210a10,0x37f54d7210e10,0x37f1cc4248210,0x37f1507348210,0x37f5507348210,0x37f1ce5248210,0x37f1537348210,0x37f5537348210,0x37f14c724c210,0x37f150724c210,0x37f550724c210,0x37f90c724c210,0x37f153724c210,0x37f553724c210,0x37f14c7250210,0x37fdcf5250210,0x37f1cc5250a10,0x37f14c7250e10,0x37f1cc4254210,0x37fd0f7254210,0x37f1507358a10]
private def triD8Page47 : Array Nat := #[0x37f5507358a10,0x37f1537358a10,0x37f5537358a10,0x37f1507258e10,0x37f5507258e10,0x37f1537258e10,0x37f5537258e10,0x37f5cf5290a10,0x37fd4d7290e10,0x3fe50c52c4210,0x3fe10d52c4210,0x3fe15232c4210,0x3fed4e42c4210,0x3fe15332c4210,0x3fe94f42c4210,0x37f15173c8210,0x37f55173c8210,0x37f15273c8210,0x37f55273c8210,0x37f15172cc210,0x37f55172cc210,0x37f15272cc210,0x37f55272cc210,0x37f54d72d0210,0x37f9ce52d0210,0x37f9ce52d0a10,0x37f94e72d0e10,0x37f5cd42d4210,0x37f90e72d4210,0x37f5d95310620,0x2ffe195310620,0x3bf5956310620]
private def triD8Page48 : Array Nat := #[0x2ff60e5210620,0x3bf5966310620,0x3bf14d6150220,0x2ff60c5250620,0x3bfd4d6250620,0x2ffa066550e20,0x37fd0c7154220,0x3bf9954358620,0x3bf9915358620,0x3bf1516358620,0x3bf5516358620,0x3bf1526358620,0x3bf5526358620,0x3bf5974358620,0x37f1537358620,0x37f5537358620,0x3bf5d8548c620,0x2ff618548c620,0x3bf9d8548c620,0x3bf5d9548c620,0x3ef991548c620,0x3bf9d9548c620,0x2ffe19548c620,0x3bf995648c620,0x3bf596648c620,0x3bf9956390620,0x3bf9966390620,0x2ff60e6590620,0x3bf98c4294620,0x3bf9916394620,0x3bf9926394620,0x37f5db4394620]
private def triD8Page49 : Array Nat := #[0x2ff61b4394620,0x3bf90c5198220,0x3bf9954398620,0x3bf9915398620,0x3bf1516398620,0x3bf5516398620,0x3bf1526398620,0x3bf5526398620,0x3bf5974398620,0x37f1527198e20,0x37f5527198e20,0x3bf15161c8220,0x37f15271c8220,0x3bf15263c8620,0x3bf55263c8620,0x3bf15161cc220,0x3bf55161cc220,0x3bf54d61d0220,0x37f90e71d4220,0x3bf98e42d4620,0x28101201a03c4,0x203d025010184,0x203a83a030184,(natLimbs [0x20a2,0x8a51703e83902a0c4948]),(natLimbs [0x4,0xe51704c24d072181887]),(natLimbs [0x119102a0d402,0x850c018426107b04418b]),(natLimbs [0x119104a0d402,0x850c018426107b02418b]),(natLimbs [0x45c4888e21a008838,0x30020004788520c210d]),(natLimbs [0x10a8,0x3518a148391220c1088]),(natLimbs [0xa8a2d452,0x855092944610690441ca]),(natLimbs [0x4,0x15002c1a464850ca1087]),(natLimbs [0x1229832,0x1594a23040caa1572089])]
private def triD8Page50 : Array Nat := #[(natLimbs [0x6,0x1560da145548c14a1287]),(natLimbs [0x26d0aa,0x83a0d41d4082a51822c9]),0x8568302a0ca1085,0x12000a3020c20485,0x52140248c0241846,(natLimbs [0x1,0xe50022d465060240a87]),0x81528c0241845,(natLimbs [0x4,0x1d016c1e400aa02e1107]),(natLimbs [0x4,0x15008c1855c810240fc7]),0x70302e03c0680ae006,0x81701e03405706e086,0x70301e03405808e006,0x80f01a02c04706e086,0x10c8560988184,(natLimbs [0x10cd,0x82b0205c0685640c1308]),(natLimbs [0x6,0x2030a478c018c0258247]),(natLimbs [0x185100,0xdb056042b58c40d6009]),(natLimbs [0xb8100,0x1701a8b00ad8140d6009]),(natLimbs [0x132d28,0xdb056051006940d60c9]),(natLimbs [0x220,0x8342590840d51741141d,0x180e2148502705f018f]),(natLimbs [0x8c41712c2ad0e8,0x304e24c9540705f018c]),(natLimbs [0xc0866c1d,0x82b036002658b40c158a]),(natLimbs [0x184105,0x83b00836c15a50ac0549]),(natLimbs [0x44084285d,0x4a04a0203a8ca0b018a]),(natLimbs [0x178,0x2906009c554072570188]),(natLimbs [0x8820d11642103545d,0x45074060388a80c414d]),(natLimbs [0x44084285d,0x4a0540541c0780d414a]),(natLimbs [0x2,0x19b0760ac0d800981807]),(natLimbs [0x130102,0xdb07602c606902b6049]),(natLimbs [0x3,0x82702130354060761587]),0x200d2159c0c060980ec7,0x8400ec3504c80c1586]
private def triD8Page51 : Array Nat := #[0x610d2159c14060980ec7,0x5060a01602b1080986,(natLimbs [0x46e0d0,0x2811e00d080260580ac9]),(natLimbs [0x943026404,0x8a4290218332560522ca]),(natLimbs [0x4,0x834272298602c916c047]),0x5062581602a05e2146,(natLimbs [0x874498,0x308240048f02f0580a89]),(natLimbs [0x4,0x8390083e45b020592287]),(natLimbs [0x93122e04c,0x8341c81d86306603228a]),0x63341f8008b114c186,0xa3015c0283b811161807,0x38008b0ce1804,(natLimbs [0x8c8,0x30040040008b20e1808]),0x24b46440861a0e1806,0xa8c928645161805,(natLimbs [0x232a2d418,0x2102a0083d8220ca28a]),(natLimbs [0x465418,0x250020483861b041809]),(natLimbs [0x1418,0x82002a0083906092a2c8]),0x21820830860a0e1886,0x4303228b0c01245,(natLimbs [0x465418,0x150020883861b021809]),0x147c004581d7021806,0x28f8008b0c81805,0x49147c0045b820201807,0x30013810c81845,(natLimbs [0x20d2,0x8bd024a842aa52140b08]),(natLimbs [0x8f4,0x1202a00055aa525501c8]),(natLimbs [0x515417408,0x2624141a03aa5216210a]),(natLimbs [0x958,0xaa04ca96834075042108]),(natLimbs [0x20d1,0x1104000055aa580e4a88]),(natLimbs [0x284559,0x2ad02822832a520822c9]),(natLimbs [0x4c60c014004,0x1560e13652c8a904210b])]
private def triD8Page52 : Array Nat := #[(natLimbs [0x10a8,0xa0c0128390b54a1108]),(natLimbs [0x2,0x8b5082964610720c1107]),0x300042c831070260c87,(natLimbs [0x8a0,0x11544ad52d060722288]),(natLimbs [0x450958,0xaad0101e832a51144149]),0x91721180c830592286,(natLimbs [0x4f0b6014008,0x4c60d22a52812906210b]),(natLimbs [0x1a002d8,0x4002132832a50240ac9]),0x94a2308d4aa1568486,0x918294554ab4252006,0x90b22980c8b0240346,(natLimbs [0x4,0x1d008c1c558179041b47]),(natLimbs [0x4,0x15016c18554830241707]),(natLimbs [0x8a9,0x8bc0c600c08124142148]),(natLimbs [0x41712c25049c,0x123061845540780c214b]),(natLimbs [0x2f31660e0d4,0xd0aca28c108580d01cb]),(natLimbs [0xc20be0d4,0xd514158c140634b01ca]),(natLimbs [0x30c,0x1a81ae0cc128a80f0188]),(natLimbs [0x1860d4,0xd706604c628a80f0189]),0x8350342498c80e1886,0x8350342498c80e1886,(natLimbs [0x43321241c,0x8095722903b82916818a]),(natLimbs [0x2424,0x839012ae4520740c1288]),(natLimbs [0x835034c59,0x843072084618a80f018a]),(natLimbs [0x43483645c,0x8490681d46206914a04a]),0x10c84c0b213c4,(natLimbs [0x1,0x19d0615a451077041847]),(natLimbs [0x311,0x1922e44b419070921848]),(natLimbs [0x3011950820541a,0x800ac41ec128b554418c]),(natLimbs [0x127a4dc,0x8907201813079161809]),(natLimbs [0x24dc,0x8906c043030761922c8]),(natLimbs [0x8c882506a002b2,0x8b0c160483aaa50a418c])]
private def triD8Page53 : Array Nat := #[0x6000839062081246,0x2820c1e52c850c21447,(natLimbs [0x50a,0x10a0f41b40aa505422c8]),0x300400283a1d0921847,0x296461070921885,0x2052830ca0344,0x81001c0980d41922c6,0x12964286502e1485,(natLimbs [0x1,0xf117a0006aa5a0e0a87]),(natLimbs [0x878,0x800203552d0707e4108]),(natLimbs [0x8e9,0x8bc0e600c081740a2288]),(natLimbs [0x106a069,0x8b30660a0308a02901c9]),0x106a0685c80e1805,(natLimbs [0x4120e400,0x243281c0a382916818a]),(natLimbs [0x84,0x8300320103a060261288]),0x83260c5598480e1806,(natLimbs [0x835034c59,0x8330301c4518c027018a]),0x8350342218c80e1806,(natLimbs [0x128604b,0x2900c1903b2502922c9]),0x9072018081305922c6,0x4454182c1160a85,(natLimbs [0x888,0x30040040002c0541348]),0x9072018100f0592286,(natLimbs [0x126204c,0x83602c1903b0c01d2289]),0x4594182c1140ac5,(natLimbs [0x41a22aa2d41d,0x62142ad4628110b01cb]),(natLimbs [0x559,0x2a5180c2834075022148]),(natLimbs [0x1049452,0x832164ad460845020b09]),(natLimbs [0x4ac554,0x1a2360814628180e2109]),(natLimbs [0x130a0c551,0x2b410a068328c20a228a]),(natLimbs [0x8b4,0x1202a00c5528c80e4ac8]),(natLimbs [0x20,0x3a0e8768328c0561288])]
private def triD8Page54 : Array Nat := #[(natLimbs [0x2,0x8b5092944610720c1707]),(natLimbs [0x9ec18028,0x360f0764648a108128a]),0x300042c839060280a07,0x9152158148005922c6,(natLimbs [0x438559,0x2a5008228328c1164109]),(natLimbs [0x870,0x21564a9405065181348]),0x9b41d4600d0562106,0x4004a328382b01a1047,(natLimbs [0x2042,0x1491520183b0291605c8]),(natLimbs [0x268,0x560e23e4548c01a1048]),(natLimbs [0x97122004000,0x220e00c4790510c210b]),(natLimbs [0x2,0x10a0e42d502865020a87]),0x4006a3282c2d4581287,(natLimbs [0x2083,0x70062824348c0541288]),(natLimbs [0x23885d,0x5a0e8614022c5182109]),0x200286282c2d4581047,0x200306182a2d8581047,(natLimbs [0x4,0x18016c140248107a0b07]),(natLimbs [0x115e,0x2ac30050c61860898288]),(natLimbs [0x5,0x83b008ad1502f0588147]),0x180288ad1502fb008147,(natLimbs [0x4820d41642023545d,0x4a030144302780e424d]),(natLimbs [0x2c0a,0x2b455631178300316008]),(natLimbs [0x3,0x837010ae1502f05b0147]),(natLimbs [0x3,0x837010ae1502f0590147]),0x266039090562185,(natLimbs [0x264018,0x20020010ec1a0542189]),(natLimbs [0x20d0,0x8d516a088481310d01c8]),(natLimbs [0x1068468,0xb00800009aa580e1b09]),(natLimbs [0xa26836,0x8104d01d5281310842c9]),0x25282d0552085,(natLimbs [0x484475,0x500800152a8205a42c9])]
private def triD8Page55 : Array Nat := #[(natLimbs [0x481082,0x8ba0a1814188680e4249]),(natLimbs [0x10,0x1830c1446c890341b88]),0x20028628290b0340dc7,0x160100a4830581b06,(natLimbs [0x1,0x18317815049813000b07]),0x20b08605a0ac4,(natLimbs [0x4,0x1a11a608430148560b47]),0x10d600d2c2b05b0146,0x300218c642b05b0146,(natLimbs [0x115e,0x180298a8c618640e1108]),(natLimbs [0x1,0x21a0e0511608454a42c7]),0x30008b28390b0281207,0x30010b183c820281847,0xb0068a8c601540e1247,(natLimbs [0x43023c030,0x31681cd2a2d4140bca]),0x60028b4d282a40e0c07,(natLimbs [0x10e0,0x30040040020a05813c8]),(natLimbs [0x10d0,0xbc0a000d2a2a0580bc8]),0xbc0a004d2a2a0580c07,(natLimbs [0x2,0x700c00cc600f45a1247]),(natLimbs [0x2410684ca,0x1011b41603a2a212218a]),(natLimbs [0x264018,0x200200282a2a80e13c9]),(natLimbs [0x834235459,0x90c141540a8c10d01ca]),(natLimbs [0x834234058,0x40074143028c80e120a]),(natLimbs [0x1,0x2180e0a94642d50242c7]),0xc0001405a1285,0xc0001405a1285,(natLimbs [0x240841459,0x18a0aa004328c80e424a]),(natLimbs [0x2,0x8b80f41680a8310c4247]),0xb01401402086a020e47,0xa00a4428390ba020dc7,0x1095d010240dc5]
private def triD8Page56 : Array Nat := #[(natLimbs [0x1459,0x55074128088a02a0488]),0x149550105a0dc5,(natLimbs [0x2,0x13017228020864181ac7]),(natLimbs [0x4,0x8a01201909a0c0241087]),(natLimbs [0x2098,0x900ca28885075061088]),0x916028028864181ac6,(natLimbs [0x104cc5e,0x431460c436010248249]),(natLimbs [0x16a098,0xb008628c1e014120489]),(natLimbs [0x13cc58,0xa00a237039258188249]),0xbc0e01300a0924a0fc7,0xd60109e60c4,0x1401504e010341046,0xb90c8b45520c0241247,0xa90c8b455a0c0201287,0x1095d010240f45,(natLimbs [0x2,0x2ca0e014952252080f47]),0x12018098104181286,0x24035010ca0fc5,0x2c0202c4181645,(natLimbs [0x48,0x600b21241a0c0241248]),0x280281a41813c5,0x450120570304,0x1201902e010241046,(natLimbs [0x46681d,0x2502a010382a1124189]),(natLimbs [0x464018,0x20020010389521a0a89]),(natLimbs [0x21a42643685a,0x84a14a0444a8c40e418b]),(natLimbs [0x43484c058,0x40064368528c1121aca]),(natLimbs [0xa082142d420,0x59a144194028c40e224b]),(natLimbs [0x43a84a,0x8040f0b015a8c8104109]),0x2220600102c5184106,0x4b0052300c02c1172007,(natLimbs [0x4,0x14016c280248105a0dc7])]
private def triD8Page57 : Array Nat := #[(natLimbs [0x4,0x1fd04604c002a1120b07]),0x4a3022261518c0590287,0x40c610c19820300b46,(natLimbs [0x1,0x80b026961502c1130287]),(natLimbs [0x504,0x1030260c0c0898540b08]),(natLimbs [0x11f230004000,0x211600c88089214420b]),0x20028b6841040300dc7,(natLimbs [0x2,0x8154a8b40c08b8584107]),0x20030b58448303013c7,0x160124182d0301886,(natLimbs [0x20e91922e255092,0x81500a2d03c2a20c224c]),(natLimbs [0x41d232254018,0x20028488bd0a112134b]),(natLimbs [0x434435422,0x80a141654110611281ca]),(natLimbs [0x868868,0xb0080015281311211c9]),(natLimbs [0xa06a010a5,0xa540a188201050422ca]),0x3000852851040201207,(natLimbs [0x18,0x828c28504860201448]),(natLimbs [0x282082,0x845024194181840e2249]),(natLimbs [0x3402,0x750c0a15290403c22c8]),0xa05419040580ac5,0x5002a96851040580f47,0x80082b0581485,(natLimbs [0x10a5,0xa858a311688b208a048]),0x30008528522d8581087,0x30010518542d4581087,(natLimbs [0x2,0x8d51286a841045180ac7]),(natLimbs [0x28,0x2a108b68528c50013c8]),(natLimbs [0x4,0x1a61000a4602b09f2007]),(natLimbs [0x5,0xb40ea154050220c2247]),(natLimbs [0x2562aa85d,0x950c81d4050220a228a]),(natLimbs [0x1,0x2b1550b116a80a044147]),0x212b0588304]
private def triD8Page58 : Array Nat := #[(natLimbs [0xa14a150d5,0x8840a1940502116410a]),0xcc12c0292a4180b06,0x2802d020581045,0x4ac555025000b05,0x46b046020a40dc5,(natLimbs [0x958,0xaa512a02165021144148]),0xa100111692b4181646,(natLimbs [0xa1546a,0x894354208250250022c9]),0xa100151692a41813c6,0x85a02d840aa44a1646,(natLimbs [0x4,0x1a014c2055c8060413c7]),0x4272298104109b0306,0x104d4550209a1045,0x50d04d455025001346,(natLimbs [0x4,0x1a00ac204ac806041847]),0x30004b28382a02a1087,0x600104a070560a46,0x400503a0905609c6,0x30004b28390b02a1107,(natLimbs [0x10c1,0x10c0f824429a53040a88]),0x300182703a0a4581087,0xc1381f1618310a0a86,0x28b3039a50541646,0x30008b30382a02a1247,0x20028b30482a0240fc7,0x6000849070540c86,0x3001426839042581247,(natLimbs [0x10d20d016010018,0x6030a1510398c302818c]),(natLimbs [0x869068,0xb008001039a540c1109]),(natLimbs [0x434834058,0x4304000d281d092818a]),(natLimbs [0x869068,0xb00800d0398c40c1709]),0x30014268392c0561287]
private def triD8Page59 : Array Nat := #[0x6000849070560a06,0x8d0449180b44,0xa183142540a8c0ae22c7,(natLimbs [0x2860c0,0x900c00c0828c40a1089]),0x6002083070541206,0x20028b64348011615c7,(natLimbs [0x1,0xe0300694328c1164107]),(natLimbs [0x2,0x86004a308210e0301947]),(natLimbs [0x850870,0x8ba12a0102a8c0244109]),0x2002286420180580f47,0x1201a4001a0561086,0x160100c4810580f46,(natLimbs [0x20d0,0x8d21342909a824102188]),(natLimbs [0x1068468,0xb008001412a510c15c9]),(natLimbs [0x28509d,0xa209a060922c54a22c9]),0xb0004a95282c2141ac7,0x300023a45c8210c15c7,0x4810808650615c5,0x40048202d0300dc6,0x40064182d03013c6,0x20028aa4588690615c7,0x160104348390415c6,(natLimbs [0x4,0x10012c1c034830561447]),(natLimbs [0x1,0x1041381cc602a10c6047]),0x6000886070541206,(natLimbs [0x1101,0x53002189598c0248248]),0x342610c60184120b06,0xc008c66070540f46,(natLimbs [0x3050,0x25781c8820934a1088]),0x8261512b3060b05,(natLimbs [0x30,0x18544af039a53061808]),(natLimbs [0x4,0x1a11b028c108602b01c7])]
private def triD8Page60 : Array Nat := #[(natLimbs [0x47446e,0x74124acd29053042189]),0x40050482a0341046,0x4c82d0542184,0x20e08b0540b44,(natLimbs [0x4,0x1a11a6044340a3180b47]),0x10c6021502d3180606,(natLimbs [0x1100,0x4004068c618b0300f48]),(natLimbs [0xc004,0x14615041838a090c1449]),(natLimbs [0x2838,0x4594290a10454a1208]),(natLimbs [0x50c,0x1822141c8228240a22c8]),(natLimbs [0x143060880,0x900c00283aa5116124a]),0x400516c2c0561486,(natLimbs [0x28,0x1a0e8b2852a52080f48]),0x8508708b50615c5,0x40064182a03413c6,0x40068acc602c4341107,(natLimbs [0x2,0x5008008c602c4560e47]),0x40026951582c40a0f47,0xa183101cc108b01f0287,0xa183060445c073180a87,0x1166021682a3180686,(natLimbs [0x4578ab0f6,0x1842c814c6186303828a]),(natLimbs [0x2410690b2,0x1011a8144302f21301ca]),0x4450288b05a4105,(natLimbs [0x888,0x30040040020505813c8]),0x266039090542185,(natLimbs [0x4c8,0x30040040040705413c8]),0x83423540a8c0ae2186,(natLimbs [0x1068468,0xb00800c09a8c80e1209]),0xb0064a94602c21411c7,0x60020a30a05a1086,0x60010a50a05a1086]
private def triD8Page61 : Array Nat := #[(natLimbs [0x902,0x1010ca000c28c80e4248]),(natLimbs [0x870,0x8b5000791628c80e4108]),(natLimbs [0x25c880,0xb004a248528c2540f09]),0xa4602b03413c5,0x50054294601a50013c7,0x20028aa4581a0300f47,(natLimbs [0x164059,0x8a00c01303c252180f49]),0xa00b038c581a2180f47,0x8530103cc5e020248287,0x900d03cc58122180fc7,0x2194050280e4245,0xb01401402407a040f47,0x21540842a800240546,0x160128101202a0fc6,0x2a94050205a4145,0x2c0202d4181645,0x140168391041813c6,0x172280202c44a0f46,0xa00a83e4581a8180f47,0x900c83e458128180fc7,0x41a80a8340e2245,(natLimbs [0x1,0x2b15481d41d0120a2287]),(natLimbs [0x1,0x2b1550b116a83a024147]),0x2c955010580f45,0x109582c44a0f45,0x4a941d0105822c5,0x14955010580f45,(natLimbs [0x25,0x91722a84d0840e41c832,0x510a13103204b03600f]),(natLimbs [0x3245c8a,0xa134210390720c814428,0x3b0213103204b016091]),(natLimbs [0x24a03942a,0x83102a00c1507a0ca10a]),(natLimbs [0x1c1d,0x82a02a0283a85a0ca108]),(natLimbs [0x141d80500464408,0x610c013142907b04418c])]
private def triD8Page62 : Array Nat := #[(natLimbs [0xc218083b,0x83302e02c1285508418a]),(natLimbs [0x18a42a85,0xb06e0ec038002e230308,0x6090841d421063046051]),(natLimbs [0x11950b2080bb,0x830c21814210720ce00b]),(natLimbs [0x141d,0x82a02e0283a85a0ca108]),(natLimbs [0x12501e20ec08,0x80a0ea1542081305418b]),(natLimbs [0x24a03d42a,0x83500204c1507509418a]),(natLimbs [0x60760ac08,0x4f01e03842d08a0e210a]),(natLimbs [0xc26c1b03b04c0ac0b,0x1b00c0042907109420d]),(natLimbs [0x160ac08,0x4f01e03842d070782109]),(natLimbs [0x83d83606006c03,0x9e13447085b04210c]),(natLimbs [0xca0c211c1b,0x8020ee0a83906126130b]),(natLimbs [0x29832,0x5e09545a8a706005c05,0x712813007d0611ee090]),(natLimbs [0x29829,0x5003145a8a706009c05,0x71261300750611ce050]),(natLimbs [0x94423,0x8370141dc0d061281309]),(natLimbs [0x260,0x30016048e0962322448]),(natLimbs [0x182103c,0x8020e258c09832322449]),(natLimbs [0x60a40a40e810,0x82a0047042981122464b]),(natLimbs [0x3111950b20406b,0x800c21814210720ce0cc]),(natLimbs [0x2c1a83500464410,0x610c013142907b02418c]),(natLimbs [0xc218083b,0x83304e02c0a85508418a]),(natLimbs [0x141d,0x2b02e0283a85a0ca108]),(natLimbs [0x8358360600ac03,0x9e13447885b02210c]),(natLimbs [0xb06c0c815,0x80600c1c42884b02c18a]),(natLimbs [0x42a81055b,0x602a418464a510a448a]),(natLimbs [0x1,0xbc122a9830a59184487]),(natLimbs [0x2b83405422c030,0x8442a0ac248a5118448c]),(natLimbs [0x2a00b915421038,0x8500920a52907118434c]),(natLimbs [0x185645609c1081c83a,0x620da0a40104b07230d]),(natLimbs [0x858,0x8bc0b210840a521ba048]),(natLimbs [0x8b015821039,0x700b212400a521b230b]),(natLimbs [0x10a8,0x800e40f0108c1564348]),(natLimbs [0xc20be5590fd0760f405,0x80954a0883906915214e])]
private def triD8Page63 : Array Nat := #[(natLimbs [0x51601c032,0x84506a0141281914158a]),(natLimbs [0x917a0f405,0x805044688308120f2aca]),(natLimbs [0x5450720ac02,0x801084688328120e2acb]),0x51941c420ab5034186,0x4106a3283a811574187,(natLimbs [0x2a04a082460,0x8ad0a20a83984a0d204b]),(natLimbs [0x23443545c,0x8a10aa1083906119294a]),(natLimbs [0x52,0x5505646107a0c215c23,0x831182ac07906902150f]),(natLimbs [0x1b830b08008e0d414,0x8c20f056830549022acd]),(natLimbs [0x370,0x525142ae0ad06118a948]),(natLimbs [0xa40a945308708e0d410,0x5491803e0a8aba0d204e]),(natLimbs [0xdd054023,0x830c323083481156150a]),(natLimbs [0x1b8290,0xab54a41e4288c0a845c9]),(natLimbs [0x12950ac,0x8ab0823055b07904c189]),(natLimbs [0x52c,0x8c917a14553079021888]),(natLimbs [0x54914818830,0x854041050ad84118468b]),(natLimbs [0xac12818830,0x5d041070a984235230b]),(natLimbs [0x41c14018c26,0x21048542102b118468b]),(natLimbs [0x30c85d07a02c01,0xd20ea083010621ea04c]),(natLimbs [0xa822c83283904a00021,0x1a0c16105590d20ea04e]),(natLimbs [0x954896454,0x8590623183a8260d210a]),(natLimbs [0x418,0xaa90b23240b07108c188]),(natLimbs [0x50d85e0560ac08,0x9e41941703e06500130c]),(natLimbs [0xfa01128,0x1722803581609c1043ca]),(natLimbs [0xa722903885,0xd0640f41102d02407401,0x109820c2a06c121312]),(natLimbs [0xfa0d061,0xc02e44f04b01c10438a]),(natLimbs [0x285209,0x209c0c41f02105c0440f,0x10181cc2a08c0c1310]),(natLimbs [0x303f,0x3e05c06c0f001558188]),(natLimbs [0x9bb05c06c0a,0x251314170328309981cb]),(natLimbs [0x880ec1202b02805000,0x1701a82503856458130e]),(natLimbs [0x4a0680b81201a82d052,0x540882503d81b008b0e]),(natLimbs [0xa0e81282a03401400,0x4d82e84203a8ba15018d])]
private def triD8Page64 : Array Nat := #[(natLimbs [0x40f60f416,0x8103c06245a06255820a]),(natLimbs [0xc122c03d83d01601128,0xf40cc0887e09c10450e]),(natLimbs [0x41741903d0440b409,0x1d0040045a07255820d]),(natLimbs [0x3048bd0760ec00,0xe4188198090e227820c]),(natLimbs [0x3004c,0xb0680ec1202b02806c02,0x5402d03a094581590]),0x31662b031823038246,(natLimbs [0x917a0c81e82205a0480e,0x802001664520710b820e]),(natLimbs [0xbf04e83207a00800,0xab95421704207303228d]),(natLimbs [0x48b915212c1c,0x83024c0886a07c11600b]),(natLimbs [0x1421241903d0440b409,0x1042048c0207c10434e]),(natLimbs [0x10a0a114822836,0x5e056068608bb0181cc]),(natLimbs [0xb00588a00960ec12,0x2b028040910d40f600d]),(natLimbs [0x1a02082c452,0x400404ac0207b028b0b]),(natLimbs [0x59,0x21781f02882e02206800,0x8005449545183410434f]),(natLimbs [0x245c8ac1342503a,0x620d2164210cc1160cc]),(natLimbs [0x43405804b0480ac0a,0x1b001654520745960cd]),(natLimbs [0x22e42682205a04809,0xb3a28c1a0721b820d]),(natLimbs [0x680800c41622a42a,0x400760503d80459608d]),(natLimbs [0x10b,0x1201b81883104207800,0x8002804d0402a10b81cf]),(natLimbs [0x60940e81b419,0x3d0040025182155040b]),(natLimbs [0x941001b818,0x83e002002518215581cb]),(natLimbs [0x2c1a,0x3b00800255824582a88]),(natLimbs [0x10508a41141b02f,0x3e0160007884b0381cc]),(natLimbs [0x10f,0x11602b04a0600ba0c819,0x2d0040028a07303820f]),(natLimbs [0x42d0500900d817818,0x83e002002881008f81cd]),(natLimbs [0x588a90b60d01d,0x8040014408207459604c]),(natLimbs [0x915a0c81e82205a0480e,0x8020013e45a07109820e]),(natLimbs [0x27e0940da0c81c,0x82d004030418140e2acc]),(natLimbs [0x20800dc0c41d,0x2e002002798115781cb]),(natLimbs [0x9e01ec1a,0x3005601000ab459604a]),(natLimbs [0x2503a04845a,0xa40b21103d81b008b0b]),(natLimbs [0x41642803604e0620c40f,0x1004542220830581ce])]
private def triD8Page65 : Array Nat := #[(natLimbs [0x5b4544580a90960d01d,0x81b0080022207459608e]),(natLimbs [0x44,0x1622b04a06009a0c819,0x1d0040089a07305820f]),(natLimbs [0x740908b414816420,0x3b0360006207459608d]),(natLimbs [0x5422804a0800dc0c419,0x2e00200140ab10981ce]),(natLimbs [0xd48bc12818836,0x82d0320085207b07820c]),(natLimbs [0x2e45085107a08816,0x8120206a4001222f820d]),(natLimbs [0x245c8ac13425031,0x690a06886207c1160cc]),(natLimbs [0x22c0550900b609015,0x814020b00d20802560cd]),(natLimbs [0x10a,0x1201b81883104207800,0x8001e0390402b10981cf]),(natLimbs [0x245609a12818834,0x85909a2c09302b01820c]),(natLimbs [0x22a42903d0440b409,0x109fa2cc0207c1045cd]),(natLimbs [0x42803505c0940f810,0x8210213c8628b079048d]),(natLimbs [0xa00b609015,0x8140213d45812b008b0b]),(natLimbs [0x4588a,0xa134210410790a816422,0x40a609504d8140d6010]),(natLimbs [0x1470053,0x83e00e004586070341c9]),(natLimbs [0x23d478c25845,0x7a0ce0e8128b700a28b]),(natLimbs [0x24b466c08,0x80a0e20c30881304180a]),(natLimbs [0x495419,0x82102a0030d19a0e1809]),(natLimbs [0x506206c02,0x80232a2c83906b04a28a]),(natLimbs [0xc40b741d83707a02c03,0x800c20b083982302180e]),(natLimbs [0x5a0b08cc,0x8220418406907700180a]),(natLimbs [0xa0ec02,0x8023220483861b041809]),(natLimbs [0x909609415,0x8150200145907b06180a]),(natLimbs [0x4407c4b00b107208814,0x8012241c8c98123828ce]),(natLimbs [0x20b10b81081d,0x21056008e0a3302464b]),(natLimbs [0x45d09,0xa1082083c8540b211020,0x3004826c006040d6050]),(natLimbs [0x1888c8,0x17902e00309077061809]),0xa02e003228b7061806,(natLimbs [0x160d41a,0x8023220883861b021809]),(natLimbs [0x104a0890800ec12,0x82b02a0545907b00180c]),(natLimbs [0x102c45c,0xa114a1542381858e009]),(natLimbs [0x3,0x83e0028c4581d7021807])]
private def triD8Page66 : Array Nat := #[0x3ce09c088b0c00f06,(natLimbs [0x30c81622e050,0x8a50aa11c0b80858e08b]),(natLimbs [0x248,0xbe00e00518107041808]),(natLimbs [0x3,0x82702060458640c0e0c7]),(natLimbs [0x63,0x83004e00320617021808]),(natLimbs [0xc017018c21420,0x3704e0645d07700180c]),(natLimbs [0xe40fa0c81e,0x802002134104d1268b0b]),(natLimbs [0xea16410427,0x3107c00402821268b0b]),(natLimbs [0x822837,0x3e010694108b12781c9]),(natLimbs [0xe916428831,0x50042a88188cc10434b]),(natLimbs [0x21301d42c450,0x8510780495282078434b]),(natLimbs [0x409612c1a403,0x94a18641207609214b]),(natLimbs [0x9042e82084e0620f800,0x8002781c850935048b0e]),0xd0760f406822548b06,(natLimbs [0x160d018,0x82b008002400e4581909]),(natLimbs [0x2408b20b213419,0x3005a00800010c88b0c]),(natLimbs [0x104d05a00a0026d,0x654aa0a03d0a516820c]),(natLimbs [0x54822837,0x3b07c014108412781ca]),(natLimbs [0x209a0ec1e,0x82d000aa4590a45824ca]),(natLimbs [0x215a0c81e,0x802000a845e821268b0a]),(natLimbs [0x42c4500941001b818,0x83e0020015282c0e24cd]),(natLimbs [0xaac1a,0x3b008014100e1268b09]),0x84d0760f406822568b07,(natLimbs [0x426,0x83207a00806822568b08]),(natLimbs [0x10a,0x11402504006e0620f00f,0x1000ac8209350581cf]),(natLimbs [0x85c,0x852081205508c22f2948]),(natLimbs [0x11601a828,0x84c02120950a5079048a]),(natLimbs [0x34039058,0xa00a810240a5459230a]),(natLimbs [0x9c0960920e403,0x434c1a4130b91481cc]),(natLimbs [0x2b82b05404c458,0x61088540a08c10a448c]),(natLimbs [0x48b015821038,0x842061108388cd04434b]),(natLimbs [0x222,0x1501001d0108c1544348])]
private def triD8Page67 : Array Nat := #[(natLimbs [0xba1081c838,0x4b061103028221b230b]),0x10129426c8260e1806,(natLimbs [0x21341922a42a,0x85900c1c52a81908c18b]),(natLimbs [0x42a23c428,0x8054aa2822507a0ca08a]),(natLimbs [0x285d07a02c00,0x44d1446883107094a08b]),(natLimbs [0x15005a8a90a21141a,0x802344350a8aa20ea08d]),(natLimbs [0x83285d07a02c00,0x44d1443483a81504438c]),(natLimbs [0x54088a0ec02,0x8021a22c839065042a8b]),(natLimbs [0x46945c,0x85508436c1a822252309]),(natLimbs [0x8bc1281a421,0x3089a288308cd04468b]),(natLimbs [0x10b51401a820,0x830888541fa82118468b]),(natLimbs [0x2a00ba12818835,0x830a4a2822282235230c]),(natLimbs [0x40a115021842,0x85706c1e4140921ae00b]),(natLimbs [0x2,0x8570700a04c8a634a307]),(natLimbs [0x2aa1a,0x2522b04a0620a217411,0x2d024044268340e1350]),(natLimbs [0x21a02582684a,0x620c44d06207d06438b]),(natLimbs [0x20ec12,0x2b02804090184581349]),(natLimbs [0x8680910b915825030,0x8520920b0418140f294d]),(natLimbs [0x3826c0901041602a849,0x600a8110020714b604e]),(natLimbs [0xc12818834,0x83d05a040d10540f26ca]),(natLimbs [0x6b04a0620d21482c,0x83d05a0503c8a20826cd]),(natLimbs [0xd10ec13425031,0x622722903b01d0726cc]),(natLimbs [0x3022f04a0620b213411,0x2d02407419060c9820e]),(natLimbs [0x411415018,0x8305403c0708413781ca]),(natLimbs [0x304a0620d20f416,0x8105522d0390ac1126cc]),(natLimbs [0x60940da08816,0x8120222d03e0825426cb]),(natLimbs [0x900e91782684a,0x620cc0503913d0726cc]),(natLimbs [0x509107609015,0x814020b00901840e26cb]),(natLimbs [0x6c45509413409415,0x150341a03a83509414d]),(natLimbs [0x11582503106d0440b409,0x19364101588440fa0ce]),(natLimbs [0x1cc9b91582684a,0x620c44d80a0721da0cc]),(natLimbs [0x8488788b215825031,0x620a40828981d0681cd])]
private def triD8Page68 : Array Nat := #[(natLimbs [0x15c0e01801682a849,0x640a0100d283021604d]),(natLimbs [0x69078,0xd914048c120740d6009]),(natLimbs [0x84424846,0x7c0b818c0181c1462ca]),(natLimbs [0x31681cc22,0x1710a60412a1240c600a]),(natLimbs [0x608308,0x1791481c0685640d2a89]),(natLimbs [0x85d090,0x1701a18424a0740d2a89]),(natLimbs [0x242a85904e0a40b,0x8102f22903a06701210c]),0x4a41c81d031820926307,(natLimbs [0x21242028e,0x7c0b818c1982c1462ca]),(natLimbs [0xc58,0xa40e214c22063046308]),0x28038170981845,0xe01842b833161306,(natLimbs [0x185c1b,0x80554a2a0398280c1589]),(natLimbs [0x18417aab81fa0dc1e,0x80700aaa03c06514a14d]),(natLimbs [0x514e0f403,0x8082e6094240780caa8a]),(natLimbs [0x6a078,0xd514048c140780ce009]),(natLimbs [0x185553,0x8370101cc128a80c1589]),(natLimbs [0x2880a80e60cc00,0x5682f048c118180c62cc]),(natLimbs [0xa301dc1b,0x800ad05d45412304184a]),(natLimbs [0xa601ec1a83b04a0ac0a,0x81b00a000308a509214e]),(natLimbs [0x108c1e,0x8030105e0398b0930189]),(natLimbs [0x213,0x83d00e020bc070921848]),0x4a81d01e033830926307,(natLimbs [0xa29c1e,0x8070105e0384a0c4aa89]),(natLimbs [0x8242483103201c04,0xab43322903a0670522cd]),0x122a4205640d2a85,(natLimbs [0x4,0x8442e84824a0740d2a87]),(natLimbs [0x3566a8128,0x820c21820a20fc0f818a]),(natLimbs [0x35683c463,0x8094a62903a06904614a]),(natLimbs [0x41e83645c,0x8490405d03c85518818a]),(natLimbs [0xc205d07a,0xd0c0615038a540ce00a]),(natLimbs [0x1aa84a038c51,0x8530660303c82c0c610b])]
private def triD8Page69 : Array Nat := #[(natLimbs [0x308,0x1241e836412077001808]),(natLimbs [0x2128,0xe30660303c823081808]),0x31662b03e063046046,(natLimbs [0x1,0x1020e40c801069162a87]),(natLimbs [0x25a13421039,0x720c81503581b008a8b]),(natLimbs [0x20620f416,0x818280a88488a225214a]),(natLimbs [0x3582503106009a08816,0x81203a2cc188a90a448e]),(natLimbs [0x3284d0840e41c832,0x500760503580455608d]),(natLimbs [0x612c22039,0x780c41842b81854e00a]),(natLimbs [0x30961101c83c,0x620ca0dc0b80854e08b]),0x91560ec010690b2a86,(natLimbs [0xab41b,0x800ac466451077041849]),0x704e040901e0c2e0c6,0x122ac1d8090b2a85,0x2ad06e0c8c9070921847,(natLimbs [0x3,0x82702034838180c2e007]),(natLimbs [0x1241501e030a2c418,0x8210220283885115418d]),(natLimbs [0x248,0x1e03021541d071554188]),(natLimbs [0xa0ec02800ac465458,0x8155418142907b04418d]),(natLimbs [0xc521542e83b06e0f405,0x8070041c30182302184e]),(natLimbs [0x46542c,0x82204034301077001849]),(natLimbs [0x12502820c402,0x8b05541c4098250b418b]),(natLimbs [0x125028a0d402,0xaa51620542d07305418b]),(natLimbs [0x121142582505605408,0x60b004494590620f60cd]),(natLimbs [0xa13420838,0x3b0400030896455604a]),(natLimbs [0xa85180bc1081c419,0x290024483981232258d]),(natLimbs [0x10588a207408415,0x1000a88e18112c464c]),(natLimbs [0x60908a11c13,0x8101ba2c83b8020d214b]),(natLimbs [0xc446542c,0x8170004830107706184a]),(natLimbs [0x160d41a800ac465458,0x8255418142907b02418d]),(natLimbs [0x24258250560540a,0x85b061808690720d600c]),(natLimbs [0xc96424,0x83104c064030760d2149])]
private def triD8Page70 : Array Nat := #[(natLimbs [0x9e134428,0x831042044030760c210a]),(natLimbs [0xc4c32424,0x836042064030760d214a]),(natLimbs [0x284d,0x820e186c15804542588]),(natLimbs [0x2a14602f042,0x730460083891232258b]),(natLimbs [0x82c455,0x1054470c018212c4649]),(natLimbs [0x3100ba1081c838,0x4b061242b28221b230c]),(natLimbs [0x61d917821038,0x509241cc208c21ba08b]),(natLimbs [0xa1601d028,0x830928742888c504434a]),(natLimbs [0x2903c060418,0x801562aa83a8210b418b]),(natLimbs [0x56108a0ec02,0x802341248328220e2acb]),(natLimbs [0x122c83e,0x83d016002491a0c52ac9]),0x54b41c420ab5054186,0x80092a9683a821574187,(natLimbs [0xac22d41c81500010301,0xd23441ec20ab20ca08e]),(natLimbs [0x242e83d01600309,0xd20ea0430106504438c]),(natLimbs [0x23443545a,0x84224a0ac191720f230a]),(natLimbs [0x400,0xaa94b21641307108c188]),(natLimbs [0x954832454,0x8590029583a8160d210a]),(natLimbs [0x17425031,0x60ac1482491a14b230a]),(natLimbs [0x8bc12818830,0x590920c2488c235294b]),(natLimbs [0x1250e8,0x900d40d0108c1564689]),(natLimbs [0x82cc5c0a315823034,0x540980f0018230381cd]),(natLimbs [0x680ba,0xf01a609032074296009]),(natLimbs [0x42e62cc21,0x814242290382540c600a]),(natLimbs [0x2088ac12427041,0x8c0f818c0980309814c]),(natLimbs [0x609213820846,0x70c060cc1606309814b]),0x4a41c81cc12064266307,(natLimbs [0xc58,0x8a40e014c22063046308]),(natLimbs [0x80c60f401,0x8082460830407309050a]),(natLimbs [0x406707a01c04,0x125086083006180f050b]),(natLimbs [0x680bc,0xf01a60a03407828e009]),(natLimbs [0x80ee0f403,0x800c10520918280caaca])]
private def triD8Page71 : Array Nat := #[(natLimbs [0x20906206403,0x8043281c0a48b704818b]),(natLimbs [0x707a01c04,0x12302a143040680eaaca]),0x4a81d01e033838266307,(natLimbs [0x4a11501cc1e,0x80301048c0c0630904cb]),(natLimbs [0x407508e0cc0e,0x8070018209061826188b]),(natLimbs [0x245482705205c0a,0x120252150338040f210c]),(natLimbs [0x7c,0xc30660303c813081808]),(natLimbs [0x30a,0x1a02e8350388c7061808]),(natLimbs [0x1850d2,0xd30a1250388c7061889]),(natLimbs [0x1aa01f030c51,0x8530660303c81c0c610b]),(natLimbs [0x917216425,0x830c8c0886a07c11600a]),(natLimbs [0x4340588500960ec12,0x2b0280432207459600d]),(natLimbs [0x245805d0440b409,0x10c8610c0207c10434c]),(natLimbs [0x2503404105c,0x8a10a81103d81b008b0b]),(natLimbs [0x4ac12,0x2b02804000ab45960c9]),(natLimbs [0xc12818836,0x82d032000902ab07820a]),(natLimbs [0x245e09a12818834,0x8590804886207c1160cc]),(natLimbs [0x25a08816,0x812032010398321a2aca]),(natLimbs [0xd010,0x4174250320510a81001d,0x81b000481600c40f6090]),(natLimbs [0x24520600960d01d,0x8040012942810b048b0c]),(natLimbs [0x2b04a06109a0c81e,0x8020012b42a07305040d]),(natLimbs [0x5c8a10b60d01d,0x8040014408207459604c]),(natLimbs [0x51,0x11602b04a0600ba0c819,0x2d0040087a07303820f]),(natLimbs [0x2903005b0680ec15,0x8040019542515b028b0d]),(natLimbs [0x122903683207a00800,0x6522a61742207303820d]),(natLimbs [0x740920aa1281902a,0x410806ac082c40f600d]),(natLimbs [0x5b4564580a10960d01d,0x81b0080022207459608e]),(natLimbs [0x44,0x1622b04a06009a0c819,0x1d0040089a07305820f]),(natLimbs [0x740900c916829028,0x8400760503d80459608d]),(natLimbs [0x48b00a212c12,0x2b028041f81245960cb]),(natLimbs [0x588500820f411,0x2d024041f81222f820c]),(natLimbs [0x245609a12818834,0x8590819486207c1160cc])]
private def triD8Page72 : Array Nat := #[(natLimbs [0xd48ac13425031,0x690b20d81012b0083cc]),(natLimbs [0x6801d,0x82405605008aa4596009]),(natLimbs [0x3520f411,0x2d024050398022e2a8a]),(natLimbs [0xa48a20ba0c81e,0x802002174085545823cc]),(natLimbs [0x1681401760d018,0x81b0080047867458190c]),0x67d0760f406812568b07,(natLimbs [0x8b20b213419,0x3003a00800670c88b0b]),(natLimbs [0x1402402d052,0x50088083388cb068b0b]),(natLimbs [0x42882c,0x8430619c55a079184349]),(natLimbs [0x7a0900c21681a,0x83a00a0203a81a142acc]),(natLimbs [0x2240960920e403,0x434c1a40b0b91481cc]),0x85d0760f406812548b07,(natLimbs [0x42e,0x83207a00806812548b08]),(natLimbs [0x194558,0x2a03c45d0390ad0360c9]),(natLimbs [0x5085c,0x8a20800855a0722f2309]),(natLimbs [0x12845509412a0e802,0x8082541940c07509414d]),(natLimbs [0x20ba0ec1e,0x81d000ae4510b45823ca]),(natLimbs [0xaec1a,0x3b008014081411e8b09]),(natLimbs [0x215a0c81e,0x802000ac4568111e8b0a]),(natLimbs [0x5c01681c838,0x40c00750a28a118434b]),(natLimbs [0x187445e0840f213411,0xb9a288398321ba04d]),(natLimbs [0xf410402,0x1d0b812945183502434a]),(natLimbs [0x122d42e83d00133451,0x1a21a17083906504a04d]),(natLimbs [0x17c05a8a90a21141a,0x8021a4690e8aa20ca04d]),(natLimbs [0x43a238428,0x83518a282e506a0ea04a]),(natLimbs [0x43a43545c,0x855084694510611960ca]),(natLimbs [0x30ec8ac13821039,0x740c41b4110bb07a04c]),(natLimbs [0x115424022,0x20be1050a05c118468a]),(natLimbs [0xac12818028,0x84207a0820e1d235230b]),(natLimbs [0x43a024031,0x310780820a81154468a]),(natLimbs [0x142e83d016002e6,0x8a20e4354110650243cc]),(natLimbs [0x5f0b8a0ec02,0x8021a41c45a8120c2a8b])]
private def triD8Page73 : Array Nat := #[(natLimbs [0x22542922a42a,0x85906c1c46282908c18b]),0x107205838849181806,(natLimbs [0xc13425031,0x603445181207d0043ca]),(natLimbs [0x2100b609015,0x814020684f280458134b]),(natLimbs [0x93c06a4560940c417411,0x2d0240442e8040e134e]),(natLimbs [0x8a48bc13425031,0x6d0043c09302c11278c]),(natLimbs [0x18270420620d210826,0x82d0204a4590540e278d]),(natLimbs [0x1825031,0x6d05a048201240f2789]),(natLimbs [0x22f04a0620b213411,0x2d0240400012c10190d]),(natLimbs [0x9a07009010416028830,0x540880c16a07119608e]),(natLimbs [0x21a21622b04a,0x620811103982c11230b]),(natLimbs [0x24f48bc13425031,0x60d043d81680229820c]),(natLimbs [0x11782503106d0440b409,0x193c4141508540fa00e]),(natLimbs [0x13c0740e01a01682a849,0x640a01101a07119608e]),(natLimbs [0x212215825031,0x620a6102518240f230b]),(natLimbs [0x7845c09613209814,0x81602c1903c8090ac10d]),(natLimbs [0x1825031,0x6d05a040910b40f2789]),(natLimbs [0x2582684a,0x620cc0903e8021f278a]),(natLimbs [0x509b0480ac0a,0x11000b00902140e278b]),(natLimbs [0xc12818426,0x82205a0480a07256278a]),0x2545a8b115a2ab036007,(natLimbs [0x3001d,0x8145a8b2c022b4556089]),(natLimbs [0x212c1a,0x83b00a00168810576089]),(natLimbs [0x31c1b,0x807050b61642b854e049]),(natLimbs [0x95c18,0x17010b61642b854e089]),(natLimbs [0x3144b08706009c02,0xa063b41e4342b854e04d]),(natLimbs [0x12b,0x83700e0616c2c22823c8]),0xb0360c8e09922c2447,(natLimbs [0x1821039,0x7900264c098322c2449]),(natLimbs [0x160d418,0x25004588a02d0576049]),(natLimbs [0x222,0x720e1b00e88d1184ac8]),(natLimbs [0x366,0x840e41cc1e812562348])]
private def triD8Page74 : Array Nat := #[0x6c00e40d1608d1184ac7,(natLimbs [0x12c1a,0x839056014002d2561109]),(natLimbs [0x2,0xa0518a1940d071084ac7]),0x1062394650585aa046,(natLimbs [0x23423945c,0x8910ca100a10711960ca]),(natLimbs [0xa55428432,0x54041b02208e118468a]),(natLimbs [0x83828048,0x640a4174108e235230a]),(natLimbs [0xc12014818,0x830824a91628111c468a]),0x7506a0940a8011c4ac7,(natLimbs [0x418,0xa090d23240b07108c148]),(natLimbs [0x39,0xa2002e44d0810c41641a,0x343010902b07119608f]),(natLimbs [0x8586004e,0x800da0d83982257a00a]),(natLimbs [0x4243182403a,0x6106408209101184acb]),(natLimbs [0x1241d,0x825056054082d2560e49]),0x235415460845010b46,0x82094628085a4ac6,(natLimbs [0x1224432,0x845068609588cb0441c9]),(natLimbs [0x59061448,0x4d06e0a462830724aca]),(natLimbs [0x14495c,0x18028a261608c7040e49]),(natLimbs [0x28b,0x8285b2324312b8300e48]),(natLimbs [0x39912814828,0x443012916307119608b]),(natLimbs [0x60a013820030,0x840b8c1c2530514b230b]),(natLimbs [0x609208204310,0x4a431c1d16005304a00b]),(natLimbs [0x2c12,0x82b02a054002d2560e48]),0x105201828849188b46,0x8b108c1e40c8010cc147,(natLimbs [0xd018,0x2804105a0940c810008,0x2541482103a0505f6010]),(natLimbs [0x1682c41281882c,0x8403a06ac0a0840f600c]),(natLimbs [0x11342083c,0x8641281ec0825457600a]),(natLimbs [0x6089a1041e430,0x3b0282503d80457608c]),(natLimbs [0x8c0e899016018419,0x21236008e18122c288d]),(natLimbs [0x44470071,0x3107400c0886142458a])]
private def triD8Page75 : Array Nat := #[(natLimbs [0x41621b021,0x31056008e181144458a]),(natLimbs [0x11342083c,0x8600082503d8145760ca]),(natLimbs [0x6b,0x880e41dc0c06856e008]),(natLimbs [0x1844,0x720ee05c0406856e088]),(natLimbs [0x4,0x9112a1a04381856e007]),(natLimbs [0xc32048,0x8950ce0604380856e089]),(natLimbs [0x2488d917828832,0x51088b70401ad040e4c]),(natLimbs [0x21b42c448,0x8600a41024a82079068a]),(natLimbs [0x2c02a02d04a,0x60081254101a427230b]),(natLimbs [0x20530a906c0e403,0x5681e41305609218c]),(natLimbs [0x8b012019029,0x30a40788288cd04468b]),0x52c0c2041e91a14a4ac7,(natLimbs [0x5d,0xa40a414290a5b008b48]),(natLimbs [0x3d02444a8620ac11c1b,0x380420940c0a700c68e]),(natLimbs [0x20530a904c0a40b,0x1034c1641a07609218c]),(natLimbs [0xb41601c01742904a,0x620a0100d283021604d]),(natLimbs [0x4e,0x840e41c1b88cd064ac8]),0x6e405168a014a4ac6,(natLimbs [0x3714002e852,0x520a012c128345b604b]),0x45683d03d8034a8146,0xa48144022b45a6946,0x3088ac4320545a6946,(natLimbs [0x2,0x1431781cc098010d8147]),(natLimbs [0x124643286904e0a40b,0x8103522502a07701210d]),0x8640a6111598345a6307,(natLimbs [0x6204005a44c,0x8650281d02b80908294b]),(natLimbs [0x12d,0x810c81916d814576008]),(natLimbs [0x19420430,0x3b0281916d80457608a]),(natLimbs [0x152b,0x880e41e04b81856e008]),(natLimbs [0x3,0x880e41e04b82856e0c7]),(natLimbs [0x9f421039,0x700760800581456264a]),(natLimbs [0x14424405e0840e20e411,0x2b0013c8398122c264e])]
private def triD8Page76 : Array Nat := #[(natLimbs [0x82c44d,0x9e470c09831324589]),(natLimbs [0x27d,0x840e41ec15804562648]),(natLimbs [0x4f14402c810,0x82b022448b180238264b]),(natLimbs [0x82c44d,0x109e470c01821324589]),(natLimbs [0x2c430,0x4b0600c2411a4292309]),(natLimbs [0x45e0a00c816424,0x832061208288c235a08c]),(natLimbs [0x42e825,0x31061201b91a1188509]),(natLimbs [0x1609415,0x815024141e91a05a2849]),(natLimbs [0x2c12,0x82b02a048d28305a4ac8]),(natLimbs [0x28545c,0x8900ea124011414b2309]),(natLimbs [0xba15420432,0x50b01441eb0714b230b]),(natLimbs [0x3040,0x69040f58388c257a0c8]),0x212020f783a2c14a4ac7,(natLimbs [0x2,0xf02881cc122bb008147]),0x60d15d8142e8b45,0x3088ac0320545a6946,(natLimbs [0x21442304e,0x505a60cc1607c0c610a]),0x3088ac0320545a6306,(natLimbs [0xd0660f401,0x8002801a0398280a610a]),(natLimbs [0xd0460b409,0x8105b014c1c0730905ca]),(natLimbs [0xd0660f401,0x8005a01a0298180e610a]),(natLimbs [0x5a0b28520940c815020,0x84b0215d3282540f600e]),(natLimbs [0xb40e00ba14825031,0x50080bc1608c40f294d]),0x2f11a41852a2d257a047,(natLimbs [0xb40e01a02e02e852,0x940c01182a07119608d]),(natLimbs [0x141828849,0x660a61025207305230a]),(natLimbs [0x20530a904c0a40b,0x105681e40305609218c]),(natLimbs [0x3b42d45d,0x45094054182c515424a]),(natLimbs [0x508411019430,0x4951341d41d01a0aa10b]),(natLimbs [0x1014c20,0x2ac02628c18123178249]),(natLimbs [0x1010c20,0x2b30662f0098a0258249]),(natLimbs [0x148846,0x620581c09e093170309])]
private def triD8Page77 : Array Nat := #[0x282e81281813c5,(natLimbs [0x1381282282a,0x84a0ea1a80a83a14a2cb]),(natLimbs [0x1088a812a26842,0x8a0ea1a80a83509414c]),(natLimbs [0x4a415226043,0x860f21580c8390cc10b]),(natLimbs [0x24e,0x821181cc1e0130d0ac8]),(natLimbs [0x1682c91642904a,0x6024042c0a0840f600c]),(natLimbs [0x404688b414424836,0x590920104607307230d]),(natLimbs [0x16015016825035,0x50080484601040f60cc]),(natLimbs [0x30a80ac1241b,0x39180aa40c07617224b]),(natLimbs [0xd813b03c,0x846144ad0448c14a234a]),(natLimbs [0x5d,0x50081b18508c45960c8]),(natLimbs [0x365,0x4403c289588d14a8b08]),(natLimbs [0x208,0x2040c804470a52548b08]),(natLimbs [0x852,0x7a0a0102088c45960c8]),(natLimbs [0x4111c025046,0x700c41741183255a04b]),0x614c160388c858e0c6,(natLimbs [0x81042183b,0x550942836409518e0ca]),(natLimbs [0x2081442a041,0x860ec1542409518e0cb]),(natLimbs [0x120014225038,0x8620801425182119820b]),(natLimbs [0xb41600b214825035,0x50080c04601f40f294d]),0x3014042452a2c255a007,(natLimbs [0x22c048,0x6d0600c212182212309]),(natLimbs [0x5c8921141c434,0x834061090408c431608c]),(natLimbs [0x1825036,0x310610820a181184409]),(natLimbs [0x80820,0x814001283121814a8b09]),(natLimbs [0x48921141c430,0x44061290408cb04860b]),(natLimbs [0x12804a,0x8c0e018828a5255a009]),(natLimbs [0xc2944c,0x610d0158288c80e4409]),(natLimbs [0x2,0x8980c21a0388c830e087]),(natLimbs [0xa25843,0x780c21a0288c830e089]),(natLimbs [0x2051,0xa60aa1141c095184408]),0x8b108c2a40c80112c207]
private def triD8Page78 : Array Nat := #[0x3168a844a0a4586946,0x18164022a34a8b05,0x45486d0418034a8286,(natLimbs [0x1,0x8b1128a84120a4586307]),(natLimbs [0x3944c84706206403,0x8074b21905208916e08d]),(natLimbs [0x9407d07c,0x8b90882816383912230a]),0x2545a8b115a2ab036007,(natLimbs [0x11360d418,0x250047c15110059604a]),(natLimbs [0xc,0x91742982a84706009c03,0x1351c0b41642d858e04f]),(natLimbs [0x12889210e0dc04,0x2b854e044590a12a440c]),(natLimbs [0x31c1b,0x807050b61642b854e049]),(natLimbs [0x95c18,0x17010b61642b854e089]),(natLimbs [0x3001d,0x8145a8b2c022b4556089]),(natLimbs [0x14724cd16,0x11642a82c84000810168,0x2c40e81902c91b0360d1]),(natLimbs [0x9901682883e,0x5900244c098323e288b]),(natLimbs [0x226c1a,0x83b00a00150810596089]),(natLimbs [0xb11360d41c,0x81b00a008502c11c1acb]),(natLimbs [0x11ca2c44c,0x865092048510814b230a]),(natLimbs [0x8e017a0540b,0x800582965282d0d64a8b]),(natLimbs [0x208,0x8ea14a19408a55181ac8]),(natLimbs [0x41020429433,0x57012964142d11c1acb]),(natLimbs [0x17a8d00b11341e435,0x59021498530814b230d]),(natLimbs [0x22c04e0700d814829,0x30a52381e30a119a08d]),(natLimbs [0x10bc0c207850,0x5207a46895808504600b]),(natLimbs [0x2c1a,0x83b00a00882820584a88]),(natLimbs [0xe414429041,0x8c0f21b02904919a0cb]),(natLimbs [0x6e02c845,0x740a012c10a0431230a]),(natLimbs [0x8c0dc45a0a41181c83e,0x520a41081051118280e]),(natLimbs [0x10b01080c418,0x3745a03895981140860b]),(natLimbs [0x5a0b045a0940d41502a,0x40c96012682540f604e]),(natLimbs [0x9445a,0x9a0a816c0a2ab008b09]),(natLimbs [0x4,0xa214c1602381858e007])]
private def triD8Page79 : Array Nat := #[(natLimbs [0x2051,0xa60aa3202382858e0c8]),(natLimbs [0xc11682682a,0x5007606c022ab048b0b]),(natLimbs [0x11c22982c818,0x83a0013cc0889230264b]),(natLimbs [0x11c41602844d,0x22c13cc098313247cb]),(natLimbs [0x22c8520940f415028,0x3b0400027c91459604d]),(natLimbs [0x14440c41c,0x8002241cc089123c264a]),(natLimbs [0x9e28805a0a20f81441c,0x822056004898123e264e]),(natLimbs [0x11c41602844d,0x122c13cc018213247cb]),(natLimbs [0x8b21482503d,0x540a13e48d82459600b]),(natLimbs [0x13c5100b41441f029,0x21056044898023e264d]),(natLimbs [0x2d05842904a,0x6b0007d4120742623cb]),(natLimbs [0x24204246a,0xa2158170390bb01a08a]),(natLimbs [0x202b04906c0e403,0x20c2a41407617224c]),(natLimbs [0x41042303c,0x86c0a14985104919a08a]),(natLimbs [0x6e468858,0xa1068090a0521188b0a]),(natLimbs [0x9146805d,0x500960d85282459600a]),(natLimbs [0x22c04806c0a414821,0x32340f02930ad04230d]),(natLimbs [0x202b04904c0a40a,0x1005520d85407617224c]),(natLimbs [0x1280079,0xac0b20116104919a0c9]),(natLimbs [0x2d02e02d04a,0x60080f14181043d230b]),(natLimbs [0x3c14022f02c,0x842128b00808cc0e11cb]),(natLimbs [0x20a214820846,0x790d81482051919a0cb]),0xa406144958a11188b07,(natLimbs [0x3d94002c852,0x7a0a012c1283459604b]),(natLimbs [0x2308b,0x4148230390700d814829,0x42042802883d119a0d0]),(natLimbs [0x3,0x83d0018b4602cd024a87]),0x707a034602c255a046,0x1a0f09502c706a306,0x2214294608b5030b06,0x4f106189462818584a87,(natLimbs [0x5d,0x835072094602c25411c8]),0x1072318508b9028b06]
private def triD8Page80 : Array Nat := #[(natLimbs [0x1c1e,0x80021a324490a211a048]),0x2540f244b83210a306,(natLimbs [0x230,0xbb06a0d4602c254a048]),(natLimbs [0x851458,0x8990ca089508cb064209]),(natLimbs [0x3,0x82d0218f4602cd004a87]),0x2340818254a845,0x2a54244023818704a307,(natLimbs [0x2,0x8d512a31405081164a87]),(natLimbs [0x318,0x4f104a3050c2c5014288]),(natLimbs [0x7428641d,0x82504a304582c254a00a]),(natLimbs [0x410,0x8d91922585480116c208]),(natLimbs [0xa9c16,0x81d1922484680214a849]),0x40aa0d4128c2542846,(natLimbs [0x285458,0x8990ca10880181196089]),0x3168a804a0a4586946,0x6091558042a8b05,(natLimbs [0x2,0x1bc0a060c1a084556047]),(natLimbs [0x1a08c11,0x80058024c602a81062c9]),0x3168a804a0a4586306,(natLimbs [0x20e417056,0x605860cc1608c1262ca]),(natLimbs [0xc0ba0cc19,0x80059060c1408317054a]),(natLimbs [0x1a08c16,0x81302026051833170b09]),(natLimbs [0x6e84a,0x89a0ca1a812802562a89]),(natLimbs [0x134168,0x2c13602a064250780c49]),(natLimbs [0x268,0x2c13601616c250620f08]),(natLimbs [0x40951341d038,0x41a10a1a81280509414b]),(natLimbs [0x4202103c,0x650d40944a80a0a2a8a]),(natLimbs [0x1340f415422,0x8d51342281280a14a2cb]),(natLimbs [0x5441f034,0x13c10628c0602c1262ca]),(natLimbs [0x15907c0c21a021,0x84c1062cc0602c12628c]),(natLimbs [0x41d032,0x40582ac4658310a8549]),(natLimbs [0x228340580ac458,0x840542950a88c10a448c])]
private def triD8Page81 : Array Nat := #[(natLimbs [0x5c8a20e214024,0x824040b10388cb06854c]),(natLimbs [0x50,0x5909a04328a52588548]),(natLimbs [0x434039,0x3a000b1408831568549]),(natLimbs [0x47c,0x6058c245588c8104488]),(natLimbs [0x58c2d454,0x510aa0a0408c82ae0ca]),(natLimbs [0xb185a,0x8a80a2144640882ae0c9]),(natLimbs [0xb91441c428,0x44040b046207b06854b]),(natLimbs [0x5922c050,0x5d04610c1e81234854a]),(natLimbs [0x1829028,0x820841050a9841184689]),(natLimbs [0x20e814550,0x2c6128418388411960ca]),(natLimbs [0x860d41582a420434450,0x910a01c160a5108230e]),(natLimbs [0x32a0b11560d01d,0x804000b05548540e454c]),(natLimbs [0x20a115817817,0x1b020b045a08b0181cb]),(natLimbs [0x86a,0x8a104204406073068b08]),(natLimbs [0x2,0x740680900a0090a2a87]),(natLimbs [0x13c0c41f,0x1000b0c1208c0e2a8a]),(natLimbs [0x1940d20b213419025,0x824056050088a025214d]),(natLimbs [0x720a114822836,0x5e07c02c0084b0381cc]),0x106200086071028b06,(natLimbs [0x13c0c41f,0x1000b0c0a08c0e2aca]),(natLimbs [0x1900920a213419032,0x5b0480ac0a01035210d]),0x831042044060722a8b07,(natLimbs [0x540a04500941001b818,0x83e002005598210981ce]),(natLimbs [0x6441560d01d,0x81b00800160ab40e480b]),(natLimbs [0x2,0x740680900a009082ac7]),0x51620840a2c8246006,(natLimbs [0x1,0xd11421441e073008b07]),(natLimbs [0x64,0x3804a8680b414814025,0x839020b184a8240f600f]),(natLimbs [0x2a41141b81d,0x8340420b80084c0e24cb]),(natLimbs [0x2842c4500941001a827,0x3107c0040282c0e24ce]),(natLimbs [0x21422804a0800dc0c41f,0x1000ac8209350581ce]),0x14a22c421804590486]
private def triD8Page82 : Array Nat := #[(natLimbs [0x1340e01a41602802a,0x49020b184a0714b600d]),(natLimbs [0x1b02b116211010,0x2a42a04c1618010a448c]),(natLimbs [0xe6458,0xa4120144208c2588549]),(natLimbs [0x1,0xd00e0b1411801548547]),(natLimbs [0x2c4510790a814025,0x834020b286a8242b600d]),(natLimbs [0x3080d60ee0e010,0x825030180c02c624e00c]),(natLimbs [0x610c1d42c,0x2104a064500d82ae00a]),(natLimbs [0x4580a41242002c,0x8420840c1608cd04468c]),(natLimbs [0x6c0b085d,0x4106a282211a118854a]),(natLimbs [0x5802e428,0x4b06a294158042a468a]),(natLimbs [0x6a0ac1508a012217008,0x2c30001d0800e21a210e]),(natLimbs [0xe09b02482c050,0x54096040820714a454c]),(natLimbs [0x411415018,0x83e05c041508413781ca]),(natLimbs [0x4221041842e,0x9c0b81cc0181c1462cb]),(natLimbs [0xa2420836,0x9c0b81cc1982c1462ca]),(natLimbs [0x88420836,0x9c0981cc0181c16628a]),(natLimbs [0x9e420836,0x7c0860cc1609c16628a]),(natLimbs [0x25213421041,0x7a0c81ac0a05b008a8b]),(natLimbs [0x3084d0841041e832,0x6007606c0205b048a8d]),(natLimbs [0x28420820f419030,0x3b04166c0205b028a8c]),(natLimbs [0x5428c05a09211818419,0x290040048981238258e]),(natLimbs [0x47d0588a01240c415,0x1000a88c98112c470d]),(natLimbs [0x50d017228025,0x8340216541207b008b0b]),(natLimbs [0xe6458,0xa20e014c208cd044b09]),(natLimbs [0x87486d0b012814408,0x4907c6100382c504600d]),(natLimbs [0x5c,0x8a10a1488d0a54596008]),(natLimbs [0x22c05209210016421,0x490640c1608cd04468d]),(natLimbs [0x2,0x1d0120b0c02821564687]),(natLimbs [0xc5c0a31581a02a,0x4c078002518130581cc]),(natLimbs [0x1028c560330700b001,0x80057818c298130981cd]),(natLimbs [0x202985c0660e00e,0x300054c518230981cc]),(natLimbs [0x1028c5603307007001,0x80057818c298230981cd])]
private def triD8Page83 : Array Nat := #[(natLimbs [0x12a02985c0660e016,0x300074c5181309818d]),0x31662b031823038246,(natLimbs [0x57038829028,0x490402c0908c45960cb]),(natLimbs [0x1940e00e41602802a,0x49040b18488c40f60cd]),(natLimbs [0x12005c,0x8540a0114508cb068b09]),(natLimbs [0x61d11602a421,0x4d044002e183259a04b]),(natLimbs [0x8748690b013410400,0x5c086a280382c306a04d]),(natLimbs [0x22a42a,0x50088082088cb068b09]),(natLimbs [0x122c0520900a213411,0x59874c1907235a04d]),(natLimbs [0x874049,0x3107400162811544689]),(natLimbs [0x3a0700d01801682884d,0x640a01101a07119608e]),(natLimbs [0x4901641d028,0x490415ec1b0a118234b]),(natLimbs [0x6081e421,0x40afa058512b306234a]),(natLimbs [0x1411167,0xa25601c2ba813062349]),(natLimbs [0x202b,0x8350415d8508c8102348]),(natLimbs [0x614a26030,0x8680ac144608e810468a]),(natLimbs [0x2a03642c048,0x620804c1e183029a04b]),(natLimbs [0x912820838,0x864041242ba07118238a]),(natLimbs [0x41414024840,0x6c0ba08c1e81234238b]),(natLimbs [0xc12818818,0x831041054091a11c4a8a]),(natLimbs [0x28800b913420432,0x3084c1d0388cb04860c]),(natLimbs [0x2f116027040,0x6d0610983982431230b]),(natLimbs [0x12bc1201d030,0x8308444020982118860b]),(natLimbs [0x2,0x8980c21a0408c830e087]),(natLimbs [0x1225038,0x40948b18388cb048609]),(natLimbs [0x13820036,0x83094c1cc1680254860a]),(natLimbs [0xae103049,0x4e0e6082522c118860a]),(natLimbs [0x1ec08611209814,0x81602c1e02c8090cc10c]),(natLimbs [0x21b42c050,0x8910c41022282079068a]),(natLimbs [0x1682c03802c852,0x940c01022282035230c]),(natLimbs [0x65906c0e403,0x826c2a4130490c81cb]),(natLimbs [0x20d503507401400,0x4d4274294150951701cc])]
private def triD8Page84 : Array Nat := #[(natLimbs [0x2b02642c048,0x62080a846105225a08b]),0x2b88c2548b44,0xae8084708c2548b46,(natLimbs [0x91a02c852,0x800960c2ba8245b600a]),(natLimbs [0x5781222583a,0x86104a0602c1d7004a8b]),(natLimbs [0x20a012018821,0x30a40ad8508cd04468b]),(natLimbs [0x3030,0x52e140f495a821184688]),(natLimbs [0xa402e82d,0x83902c284728245b600a]),(natLimbs [0x6a02b05007209814,0x816028018502d90cc10d]),(natLimbs [0xb40e01701642904a,0x6a0a0100801a507604d]),0x916410421081198606,(natLimbs [0x4a,0x720a0dc886831184a88]),(natLimbs [0x1bd,0xb208208242181188b48]),(natLimbs [0x510,0x162268410740c814025,0x820048001ba83431604f]),(natLimbs [0x14445809c1042103e,0x52041241b90f119a0cd]),(natLimbs [0x1411018,0x8306e4acc0a181408b49]),(natLimbs [0x3701742083a,0x500960941d81430280b]),(natLimbs [0x18084606807808c16,0x130381c82980c1262cd]),0x958144122a3188b46,(natLimbs [0xa242082e,0xac0d81cc1982c1262ca]),(natLimbs [0xa3a0cc1e,0x8030102a03982317054a]),(natLimbs [0x28908c0d80cc1e,0x30181cc1105c1262cc]),(natLimbs [0x3042303602305804c0c,0xc0e60c8298bc13028e]),(natLimbs [0xc120f411,0x82d02606051803170b4a]),(natLimbs [0x8143484906206403,0x8043882a44a0770522cd]),0xc118c0948a84,(natLimbs [0x3905cc34,0x833070b60508cd0462ca]),(natLimbs [0x22d04d0841041e82d,0x8109e81d0326004b600d]),(natLimbs [0x8b,0x41342104107a0a00ec0d,0x800c093d03a06019608f]),(natLimbs [0x13024f,0x11682504107a0a008000,0x2c40e81827d830c16050]),(natLimbs [0x4f,0x14402d05108c0a20e411,0x290040048981238264f]),(natLimbs [0x45a09a1082083d,0x5b0018027a0740d608c])]
private def triD8Page85 : Array Nat := #[(natLimbs [0x9e28805a0a211814810,0x8290240448980238264e]),(natLimbs [0x1201780b215421041,0x7a0a81402583918234d]),(natLimbs [0x3042,0x720a1231612ad042308]),(natLimbs [0x242,0x1400e8b0c028211a4a88]),(natLimbs [0x2f01621a828,0x4b0612185282235230b]),(natLimbs [0x8b00d816421,0x42061218508cd04468b]),(natLimbs [0x3721602a820,0x8309085116282118468b]),(natLimbs [0x2cc0861120d81c,0x80600c1e4140590cc10c]),(natLimbs [0x2b04642c048,0x690443c8288c23ba0cb]),(natLimbs [0x22111602003a,0x61084141ea83119428b]),(natLimbs [0x6002c8550841021a828,0x44000f583a0714b604e]),0x607a4418388cd064a87,(natLimbs [0x1d031,0x11001481e91014a4a89]),(natLimbs [0x30,0x1642a8420810d414025,0x824000f650307507604f]),(natLimbs [0x22f0410840e01b029,0x20a21241e90f119a0cd]),(natLimbs [0x25602b04f,0x745815c03981506284a]),0x12b02a2a3188b45,(natLimbs [0x65c10423029,0x5c1460cc1607c08618b]),0x81c4122d4546305,(natLimbs [0xcba0cc1e,0x8030060a03c0a30d03ca]),(natLimbs [0x7b20f411,0x82d026060398030d0a8a]),(natLimbs [0x5145c89906e0c414,0x8070121103a0a90ce04d]),(natLimbs [0x13681a83a04a0a80a,0x81a00a0203a05517424d]),(natLimbs [0x16641b03904c0a40b,0x1900c0103c0590cc10d]),(natLimbs [0x4a226841,0x790c82503d81455600a]),(natLimbs [0x6089a1041e430,0x3b0282503d80455608c]),(natLimbs [0x8920f21801d,0x820ae82503d80455604b]),(natLimbs [0x9b13382b029,0x3107200c090823823cb]),(natLimbs [0x20a21020c814,0x8020015c51181238244b]),(natLimbs [0x15c8f80a413818818,0x82a0045844981122470d]),(natLimbs [0x2c03802d030,0x49048550388c42760cb]),0xb00815d8508cb068b47]
private def triD8Page86 : Array Nat := #[(natLimbs [0x6022c04a0700d210824,0x802018502bb0a14ba04e]),(natLimbs [0x55,0x41001890a04a14a8b48]),(natLimbs [0x852,0x8a0a0102088c45b60c8]),(natLimbs [0x614,0x41402484006c0a213410,0x220010483983d02468f]),(natLimbs [0x210,0x414138184111a1184a88]),(natLimbs [0x4da0a816812,0x82500a3285407517424b]),(natLimbs [0x5a0b00e01a01642904a,0x6a0a01101a07119608e]),(natLimbs [0x7b02202b05407209814,0x81602c2903c8090cc10e]),(natLimbs [0x59,0xa4114142108c45b6088]),(natLimbs [0x10817a0a013820842,0x700d81482e83918284d]),(natLimbs [0x211,0x100144ad401821428b48]),(natLimbs [0x1582a04642c04a,0x700c41023982031230c]),(natLimbs [0x852,0x8a0a0102508c45b6088]),(natLimbs [0x256,0x840e417401822542808]),0x944085022d1184a86,(natLimbs [0x2a21181a029,0x84c0581cc518b219824b]),(natLimbs [0x2b21181a021,0x84c0581cc590c315824b]),(natLimbs [0x21429455,0x550aa0203d02517424a]),(natLimbs [0x4f41101a82a,0x84a0ea2540502517428b]),(natLimbs [0x1f22584c,0x8660cc0641c07617228a]),(natLimbs [0x4481281e82a,0x84a10a1941d0a517404b]),0x41e404928a5b008186,0x92a06b002384,0x494c118114a8345,0x85c4210124b6005,0x8620610960c4,0x41d20c8608c40c6086,0x834425832196085,0x430c098211885c5,0x81e430928a57010186,0x141a80a80b04a105,0x186c11810c0a105]
private def triD8Page87 : Array Nat := #[(natLimbs [0x2421,0x29026040bc82306e008]),0x23041506302a105,0x11941941d01b04a106,0x24aa1141d017014186,0x283082202a104,0x283082302a104,(natLimbs [0x13c07b,0x3106c00c000ea1041c9]),0x13cc0d8209a4185,0x294c118160d2105,0x123a83101908e085,0x2831007061304,0x5062042383,0x2831037001304,(natLimbs [0xc11,0x15072043100d2066008]),0x29440d06304a105,0x184c15810c0a105,0x24b0388608c7070186,0x283102102a104,0x283182102a104,0x141941d02b02a105,0x13cc158109a4185,0x231830823032105,(natLimbs [0x3031,0x610860f01104c022048]),(natLimbs [0x550588b41141802d,0x3c054014088340e0a8d]),(natLimbs [0x2459,0xb904049c1c813004348]),(natLimbs [0x1,0x2c82a211415060a92047]),0x41554a2303,0x82b419410ab0a92046,(natLimbs [0x186421,0x4904049c19809024689]),(natLimbs [0x2,0x25902c004180d908c187]),0x812826032063006946,0x8128260320631860c6]
private def triD8Page88 : Array Nat := #[0x1044063046004,0xc19823006044,(natLimbs [0x826051,0xa80ca940902741101c9]),(natLimbs [0x17c,0xa80ea0c8628c810e088]),0x104a0634a6004,0xc19823026004,(natLimbs [0x9c0bc,0x780a415402a58104009]),(natLimbs [0x17c,0x780a4308128c5070208]),0x104a0634a6004,0x3066042,0x109408328284096046,0x60209852c0464ae006,(natLimbs [0x84,0x6108c098640411820c8]),(natLimbs [0x24a04941a,0x825024010840b216098a]),0x816a30862822050206,(natLimbs [0x1078,0x840300ad070830ca0488]),(natLimbs [0x2150,0x1081622d80b2580ce008]),(natLimbs [0x10a8464,0xb104c098621a80c22c9]),0x2141ec32028850c80a87,(natLimbs [0xec,0x610a20d92b0180a2008]),0x8c1050158602f4242147,0x85605014250820541907,0x1281442952a808104007,0x506432051025180bc6,(natLimbs [0x4,0x2b814294403256030187]),(natLimbs [0x4,0x2b814c080eb0c1150187]),0x621148150210024b6047,0x2028b4928a5b008b06,0x20c20104a0814b6046,(natLimbs [0x2,0x2c24a609168a530285c7]),(natLimbs [0x2,0x2a14a609159253028607]),(natLimbs [0x19d150,0x81456296c01250c41249])]
private def triD8Page89 : Array Nat := #[0x41441904a0814b6046,0x11481902a0424b6046,0x6781622a0442d7030287,(natLimbs [0x4,0x2d81622a0430c7050287]),0x2190b492b8014b0b06,(natLimbs [0x59228814,0x813020b64100d306e00a]),(natLimbs [0xc11,0x1507204310172066008]),(natLimbs [0x12a161,0x2585a431c188c0921889]),0x85902c454077030286,(natLimbs [0x4,0x2c81622a03b0c7050287]),(natLimbs [0x3,0x610b00b00c051004a87]),0x9b204800266172086,(natLimbs [0x2835,0x34058068004d5164a88]),(natLimbs [0x1030,0x844058040f5004082008]),(natLimbs [0x54250858,0x8b21004c41107c0d808a]),(natLimbs [0x2,0xc6072084001a908c187]),0x9160494011a9044346,(natLimbs [0x169,0x908a00309040244348]),(natLimbs [0x26e830,0x84a042090da04a022049]),(natLimbs [0x12408412411,0x213680c80c810ca868b]),(natLimbs [0xd4,0xa214a0e019015030488]),(natLimbs [0x2b8,0x8a60cc0980c0a1024ac8]),0x80c819c08a581ee006,(natLimbs [0x4,0x610820d06c0e118e087]),0x1730460430c8a01a1587,(natLimbs [0x90,0xd316a2a05c0a5006008]),0x316a08c11815141586,0x18b5150183,0x51863205a823050286,0x60940a8a0921585,0x40602405c3,0x10194618c5046085]
private def triD8Page90 : Array Nat := #[0x81a150a5816e045,0x1190a90d04a116e086,0x2a40d210c0856914e087,(natLimbs [0x181160,0x1340e61041185c0c6ac9]),(natLimbs [0xd58,0x1341e62cc508230b8188]),0x25518230c1b80c0c6147,0x2032003006944,0x20320031860c4,0x8021640934a6045,0x802164093046305,0x20034a6003,0x2003186083,0x20034a6003,0x2003186083,0x428404928a5b008186,0x52a05b024484,0x494c10a53028485,0x8a90a10614b6045,0x4610640b6084,0x84c8608c3048185,0x8a9099061196085,0x430c088c3048345,0x10188340554ae045,0x20310680ae084,0x54a04c0b8290b2286,0x828430928a57010186,(natLimbs [0x2429,0x290260406c82306e008]),(natLimbs [0x205c0981101e02c,0x464a29580881815018c]),0x829028832a580ce046,0x104e0510680ce085,(natLimbs [0xc11,0x1507204310122066008]),0x24b04c8608c7070186]
private def triD8Page91 : Array Nat := #[0x80c201928a56030106,0x80cc098608c1070106,(natLimbs [0x4,0x83104c0440c8060d2107]),0x64ac004180d908c186,(natLimbs [0x4,0x836042064006260d2107]),0xc3181c84224c185,0x215c0464ac044,0x215c04604c304,(natLimbs [0x4,0x8b902a008d0179044347]),(natLimbs [0x186424,0x81200a00820179044349]),(natLimbs [0x2,0xc6072084001a908c187]),(natLimbs [0xa9058,0x8bc02a082ea061014009]),(natLimbs [0x159,0x6108600249041058088]),0x44b01d001808586946,0x41901d0142c31860c6,0x854894d2c054006006,0x854830c64054046086,(natLimbs [0x2162,0x2c80e81cc11808048008]),(natLimbs [0x2162,0x2c80e81cc19814070048]),(natLimbs [0x204c,0x880e81a058a57030188]),(natLimbs [0x204c,0x880e8184604a7050188]),(natLimbs [0xd0,0x1780aa14c24045006008]),0x80aa30c62823050106,0x85681852c0f80ce046,0x85681a0708c80ce086,(natLimbs [0x2102c45c,0x9104c9580c0880c204a]),(natLimbs [0x205c,0x9810231810826190188]),0x1a80a41152a808084007,(natLimbs [0x3c,0x5218409462838088208]),0x6022960208064a0986,(natLimbs [0x43,0x2856c304640410481c8]),(natLimbs [0x2054,0x9810294403256030188])]
private def triD8Page92 : Array Nat := #[(natLimbs [0x2054,0x9810c084130c1190188]),(natLimbs [0x4940d4,0x55064010ec0420aa009]),(natLimbs [0x1460,0x780aa08861028088208]),0x1d10b0aa02b256022007,(natLimbs [0x43,0x2854c304640510481c8]),(natLimbs [0x55c,0xa214a0480067802e0c8]),(natLimbs [0x40a812c0e00b,0x1e2290385780c4acb]),(natLimbs [0x5,0x61098090082a1064ac7]),(natLimbs [0x4,0x8b21605dc1c813004347]),(natLimbs [0x1,0xb1178040a1061020a87]),(natLimbs [0x1030,0x84c048040c40540820c8]),(natLimbs [0x30c,0x84208e0c0b9809024688]),(natLimbs [0x2,0x25902c004180d908c187]),(natLimbs [0x1059,0xb40f201000122048688]),(natLimbs [0x9b0b445a,0x83a0540505d061044a8a]),(natLimbs [0x1a80a415409,0x113d000812820c9048b]),(natLimbs [0x279830,0x856022060f4056042089]),0x41e404928a5b001106,0x45a212c09254576006,0x409000722944,0x4348504258124b6006,0x8b4860844576085,0x842196083,0x1021188503,0xb44202b3036085,(natLimbs [0x1,0x23032082201a306e007]),0x41101a0aa104,0x282882202a104,0x4161588f85ae045,0x80c2b11f0b44,0xa82479022030ac5,0xb44202b3056045]
private def triD8Page93 : Array Nat := #[0x282902102a104,(natLimbs [0x122d419,0x39046001cc812162389]),(natLimbs [0x15c,0x84206a0c1c9049024688]),0xc01828830732105,(natLimbs [0x245c,0x832046054104490042c8]),(natLimbs [0x8910c414420,0x839026060d182209a00b]),0x1161144316084,0x20c81481429a005,0x1211410442084ac5,0x1104108c2572105,(natLimbs [0x2703b01e032,0x5606c09808a580ae00b]),(natLimbs [0x30c01081e030,0x866040620288c40a0bcb]),(natLimbs [0x49604a0880ea0d412,0x812010210c01221209cd]),(natLimbs [0x4,0x9206a30863828100bc7]),(natLimbs [0x1529,0x25812a00804080584248]),(natLimbs [0x4,0x950643081a8c810a087]),(natLimbs [0x161,0x9206a060488d200a088]),(natLimbs [0xe8,0x8660ac0980c061024808]),0x22703086c0a6105,0x5280a815c08a581ee007,0x11901415c04108e086,(natLimbs [0x2,0xa534aa00c04095130ac7]),0x30463204a8c5070ac6,0x54aa0202184856a246,0x1010c228c5070ac5,(natLimbs [0x202b,0x1102c9452c046002008]),0x80ac30463021050106,(natLimbs [0x1a916609409,0x1900a000a10b906a0cb]),(natLimbs [0x2b908a0cc12,0x81202a000a483208284b]),0x80a210c1105209a0c6,(natLimbs [0x2044,0x740e60cc12038026048]),0x80e894d2a003010186]
private def triD8Page94 : Array Nat := #[0x80e808c120c3190186,(natLimbs [0x4,0x740e60cc14034026047]),0x18244360505a6105,0x28a1a02184856a006,0xa32021845050ac5,(natLimbs [0x24a06a04a,0x832000b203c04212a00a]),(natLimbs [0x4,0x980ea314110c2070107]),(natLimbs [0x3b01982b,0x3604c045288080ac00a]),(natLimbs [0x1860,0x880cc084108c80a81c8]),0x212a0433c092062346,0x21982c061044805,0x1019529257010105,(natLimbs [0xb6032,0x832044320228c20ca089]),0x10244490d1078205,0x2d80c419418a0205a007,0x18244488645462c5,0x696032a57010a85,(natLimbs [0x62032,0x863066000828c5050a89]),0x8b421021c08a5836e007,0x8204640b810e085,0x62d52c0b854e005,(natLimbs [0x2,0x8c81662d4142a50c0607]),0x458226c09254556006,0x4368548458114b6006,0x409000742944,0x42a404928a5b001186,0xb04482a3056045,0x284102302a244,(natLimbs [0xb2449,0x3300a0c1e0103056049]),0x810815134204,(natLimbs [0x4,0x9551c4088082d8580b07]),0x10b084095854e045]
private def triD8Page95 : Array Nat := #[0x21610112b0a84,0x8b0860894556085,0x1021188403,0x1081196083,0xb04482a3036085,0x41181a10a244,(natLimbs [0xb810913210822,0x82902a04c1818904e00c]),0x117020c1908217a086,0x21682084481d056006,0xa3420d014812216006,0x100421a083,0x41041240c80211a086,(natLimbs [0x5423a459,0xb504a0641018306e00a]),(natLimbs [0x4203a,0x7504a0492c0880ce009]),(natLimbs [0xa32044,0x75044088640605a4189]),(natLimbs [0x81282181b,0x260229409080810c00a]),0x812c318108c1070206,(natLimbs [0x204b,0x1102c9452c086002008]),0x812c30463021050206,(natLimbs [0x614225823,0x360004a04880058434a]),(natLimbs [0x16c,0x82044041e2831414188]),(natLimbs [0x4,0x84208a0c81c82078a307]),0xc018408307522c5,0x91642d4183c254a306,(natLimbs [0x1a22e040,0x83105200c0108217a04a]),(natLimbs [0x50c,0x8420920d41047204a308]),0xc058408208d22c5,(natLimbs [0x151,0x1091642d41047204a308]),0x18230308905862c5,0x3062d44c0b854e006,0xb20598b5130a85,(natLimbs [0x28,0x835028b2052071434248])]
private def triD8Page96 : Array Nat := #[(natLimbs [0x453,0x79030b2048830570288]),0x85108194160284096047,0x810099928a5808e006,(natLimbs [0x4,0x740e23041c2c1080407]),0x2c10a810158840ca0487,(natLimbs [0x2153,0x2581622c0820780ee008]),(natLimbs [0x10a9860,0x8c816c084140743422c9]),0x58216028840541906,0x1d10a20e03a078582007,0x11820a03a128582146,0x58214324051080a86,(natLimbs [0x10ad92c,0xa010c005288080e81c9]),(natLimbs [0x4,0x2b814c318101d11501c7]),0x2c40e21602c081004a87,0xb203a8b09a4a85,(natLimbs [0x1162,0x71000620284da0e8108]),(natLimbs [0x4,0x710a1ba1602a1010147]),(natLimbs [0x4d8,0x8410486e03a040582048]),0x5711481e0502c1024ac7,0x81c52c07858e005,0x40e20e0388c858e086,0x5881e150a5816e006,0x5881e1508c816e086,0x81e038a5858e005,0x81c46407858e085,0x5881e158a5814e006,0x5881e1588c814e086,0x8b50417516207a002007,0x8a90414a164076002007,0x85a8b103c063046006,0xc19823006044,0x34a6002]
private def triD8Page97 : Array Nat := #[0xc19823026004,0x34a6002,0x3066042,0x1011620903c098582047,0x231038828130b05,0xc9452c041000985,0x856c30464046042086,0x295038808130b05,0x81c4108c8130b05,0x1d10b0a992c056002007,0x854c30464056042086,(natLimbs [0x15e050,0x8a40f018164091064ac9]),0x5901c422041064ac6,(natLimbs [0x2,0x2c40e2101fd031068107]),(natLimbs [0x4,0x2c80e2140db031070147]),0x4d11682e8482c1044a87,(natLimbs [0xb04f2,0x710a2060f4056042089]),0x5740b2084011c50360c7,0x2b92b439a044,(natLimbs [0xc0,0x72066002b82a2162388]),0x5705422c85e071028387,(natLimbs [0x1940c4,0x8450640c824815024689]),(natLimbs [0x848,0x7504a060488d2000b08]),(natLimbs [0x45e,0x2c0204c85c0a1048388]),(natLimbs [0x2041,0x8208a0940c0250042c8]),(natLimbs [0x2bc,0x720e218c188120da088]),0x5740e21a404061024807,(natLimbs [0x304,0x89506800181809048248]),(natLimbs [0xc1225412,0x130320017a09906234a]),0x18512a0cc5c0b854a007,0xa30c5a828170a85,(natLimbs [0x3406204a,0x89308a0cc1c04500600a])]
private def triD8Page98 : Array Nat := #[0x812a30c62823050106,(natLimbs [0x1800d4,0x8940660d04c813028609]),0xae81e020a5816e006,0xae81e0208c094e086,0x13d0388624b6005,0x1000ae8603,0x2788624b6004,0x43103886b0493c5,0x2308382f4ae6085,0x9e124431032196086,0x2b90205e2304,(natLimbs [0x811,0x81061209400493064008]),(natLimbs [0xc11,0x1030a0e4082f2066008]),(natLimbs [0x154,0x8b2000c14010b9044688]),(natLimbs [0x32c,0x84306400182809044108]),(natLimbs [0x2b8,0x8b20860c4082a217a088]),(natLimbs [0x2,0x4905205001044062847]),0x122d4082f2164a85,(natLimbs [0xcb210c12,0x8120320017904906284a]),0x2ba032396044,0xaf20880880439a0c6,(natLimbs [0x4,0x540a608c0a028006007]),(natLimbs [0x16c,0x864000c0c02069048608]),0x1218c082f40c8b45,0xa94c5a808170a85,0xa30c5a828170a85,0x1a30860e0328685a6007,0x632032863050b45,(natLimbs [0xb6432,0x3306a000d48140c2809]),0xaf01d038a580ce006,0xaf01d0388c80ce086,(natLimbs [0x2754b02484c,0x8206a000c40540a400b])]
private def triD8Page99 : Array Nat := #[(natLimbs [0x4e052044,0x610c20992b0080e204a]),(natLimbs [0xc4,0x540aa0c80125808a008]),0x80aa30862822050106,(natLimbs [0xd4,0x9508a0c80125808a008]),0x812a30862822050106,(natLimbs [0x161,0x920019e049035022348]),(natLimbs [0xea,0x710cc0980c061044808]),0x409208249044002846]
def triD8 : Array (Array Nat) := #[triD8Page0,triD8Page1,triD8Page2,triD8Page3,triD8Page4,triD8Page5,triD8Page6,triD8Page7,triD8Page8,triD8Page9,triD8Page10,triD8Page11,triD8Page12,triD8Page13,triD8Page14,triD8Page15,triD8Page16,triD8Page17,triD8Page18,triD8Page19,triD8Page20,triD8Page21,triD8Page22,triD8Page23,triD8Page24,triD8Page25,triD8Page26,triD8Page27,triD8Page28,triD8Page29,triD8Page30,triD8Page31,triD8Page32,triD8Page33,triD8Page34,triD8Page35,triD8Page36,triD8Page37,triD8Page38,triD8Page39,triD8Page40,triD8Page41,triD8Page42,triD8Page43,triD8Page44,triD8Page45,triD8Page46,triD8Page47,triD8Page48,triD8Page49,triD8Page50,triD8Page51,triD8Page52,triD8Page53,triD8Page54,triD8Page55,triD8Page56,triD8Page57,triD8Page58,triD8Page59,triD8Page60,triD8Page61,triD8Page62,triD8Page63,triD8Page64,triD8Page65,triD8Page66,triD8Page67,triD8Page68,triD8Page69,triD8Page70,triD8Page71,triD8Page72,triD8Page73,triD8Page74,triD8Page75,triD8Page76,triD8Page77,triD8Page78,triD8Page79,triD8Page80,triD8Page81,triD8Page82,triD8Page83,triD8Page84,triD8Page85,triD8Page86,triD8Page87,triD8Page88,triD8Page89,triD8Page90,triD8Page91,triD8Page92,triD8Page93,triD8Page94,triD8Page95,triD8Page96,triD8Page97,triD8Page98,triD8Page99]
private def triH8Page0 : Array Nat := #[0x200403000040020040,0x2110006062000040002,0x120800100048020024,0x209202243a80220021,0x504800000080000400,0x41501200020104a00240,0x2441400000029200280,0x10030004000094003000,0x5827c00000,0x4893c00,0x0,0xa7800000001523d385e0,0x43940000c8,0xb032800000000000,0x0,0x3443c00000000000000,0x7b7cd829221ea3071000,0xa0280000,0x301a200000,0xe0000000000000000000,0x7aec0000000000000406,0x70a200000,0x0,0x0,0x388a000000000,0x0,0x1545cc22300000000000,0x0,0x0,0x0,0xa25a000,0xd107800000000]
private def triH8Page1 : Array Nat := #[0x0,0x0,0x0,0x480000602d4000000000,0x501a800000001ac,0x0,0x0,0x0,0x0,0x1b6102d0000000000000,0x10e60000000000,0xc0000000000000000000,0x90f00ea8231d0a5184a,0x5,0x0,0x16900000000,0x587800000,0xa925000000,0x1a1640000000,0x0,0x0,0xca0080000000000,0x849c0000000030454000,0xfac110000080721849c,0xc8000000000000000058,0x140f60000d0c,0x4017000000000,0x80b58000000000,0x0,0x0,0x52b03b74237c0f4108e0,0x210b3806f01ce6c5960]
private def triH8Page2 : Array Nat := #[0x80e9000000000000,0x0,0x1806200000000000000,0x0,0x1507d0000,0x0,0x0,0x0,0x300a60000000000000,0x0,0x0,0x0,0x98000000000000000000,0x3c1,0x848c0000e1fe00000000,0xc1989440000000000007,0x80,0x1c68058000000000000,0x0,0x202240,0x0,0x0,0x0,0xc12c00,0x0,0x25d4000000000,0x30f480,0x0,0x2c38e0000,0x0,0x70c70000000,0x7bc0000000000000000]
private def triH8Page3 : Array Nat := #[0x70a81b00000000000007,0xc10cb80000000000008c,0x506780000512,0x1c200000000000006322,0x14,0x203a000000000000,0x0,0x2d000000000000000000,0x40000000000003430088,0x688,0x20370,0x281e400000000000000,0x1c1000000000,0x0,0x0,0x43a000050348000000,0x0,0x0,0x0,0x0,0x10024,0x606d7844800000,0xe87f40000803d0000000,0x140afc067,0x0,0x0,0x104c00000000204f0000,0x86800000000000000001,0x28,0x0,0x82a800000000,0x6ba0b851168000102ec0]
private def triH8Page4 : Array Nat := #[0xd0878000302,0x58400000000c0df8000,0x7480000823f584050867,0x60d7800000000000020,0x2085000000000000,0x846a,0x783c00,0x7092000000a240000000,0x859e00bb507c0000,0xc5000000000000000000,0xfc1200000400f2fc2140,0x1042300000000029b,0x0,0x0,0x0,0xa700000000000000000,0x5,0xa1198000000,0x2c7e,0x2c0f800000a7c8,0x0,0xa0330000000000000000,0xaa600000000642480000,0x8,0x80000000000000000000,0x68864000000008a7a,0x0,0x0,0x0,0x4a40000000082e4a0038,0x2f,0x0]
private def triH8Page5 : Array Nat := #[0x0,0x7825c00000,0x0,0x2034ce14e00000000,0x0,0x90000000000000000000,0x74474d6,0x0,0x821f00005830c0,0x800015a3c00000000000,0x78000040040000c016,0x1a00000000000000000f,0x202f560,0x0,0x14618,0xa03080,0x0,0x813e,0x50000000000000000000,0x60522b4,0x0,0x0,0x60000102340000000000,0xa1430000000000000d1e,0x5049,0x681d00,0x5034800000000d850000,0x2e9a7e1511084,0x183ce00000,0x10793e46400,0x10900000,0x0]
private def triH8Page6 : Array Nat := #[0x13cbb000000,0xe0ebd873f3927e145000,0x4076c00000000,0x48000000000000000000,0x221,0x160ad38418000,0x381e2000000000,0x3b5440001b1b000,0x5a55000000000000,0x0,0x846a88e80,0x61960000000,0x3035b03b1e1a90000,0xa00c0,0x0,0x0,0x341720000000000000,0xa8000000000000000000,0x402,0x0,0x4cc0c160ba80002b2c20,0x1d50400000000081,0x0,0x7e000000000000000000,0x83fea14b2a,0x7329800000000000,0x1c24a,0x0,0xdbd800000000000,0x101a8000000000000,0x12000000000000000000,0xf1e842]
private def triH8Page7 : Array Nat := #[0x404300002023c000,0x56c00000000000000000,0x63,0x0,0x1c3020000,0x0,0x1a094ec6e8000000,0xc882b1c591fb00000000,0x10a64,0x0,0x0,0x503b800000000,0x236080,0x5094800,0x0,0x6600182dc00000,0x0,0xc0320000000000000000,0x819c0000000000002,0xd02380,0x30bc0000000000000000,0xa44d84bf,0x4100,0xfe970000000,0x1e03830110000,0x0,0x80000000000000000000,0x568b00000000040a,0x0,0x81cc0,0x2270000000,0x0]
private def triH8Page8 : Array Nat := #[0x0,0x0,0x0,0xf328042ec,0xfb83e400000000000000,0x209c0000000000000d06,0x13600000000000000000,0x602090329836fc,0x0,0x0,0xc3e60000c04a8,0x0,0x0,0x0,0xd6988b4d00,0x80000000000000000000,0xbf000000000000020e8,0x6,0x303c200,0x0,0x0,0xf0f800,0x363fa0000000,0x0,0x201aa0,0x403f00000000000,0x0,0x0,0x0,0x6030000000046000,0x0,0x3647800000000000000]
private def triH8Page9 : Array Nat := #[0x685caa9ec00000000000,0x0,0x2c489480000000081fc0,0x180b284,0xe02f000000000000,0x5fc000000000000534ac,0x1a099000008,0x0,0x23a00000000000019402,0xd,0x0,0x96bc00000000a0340000,0x3,0x0,0x0,0x2d800000000000000000,0x30114282a6024988c0e,0x2102800,0x0,0xef000000000000000000,0x787ac0001b4,0x0,0xa02e000000000,0x609100,0x343800000000,0x0,0x0,0xed2100000000000,0x0,0x0,0x0,0x0]
private def triH8Page10 : Array Nat := #[0x0,0xaa400200000000000000,0x3e8,0x0,0x0,0x0,0x42ba0000000048578000,0x6a19f84b5,0x3802c00000000000000,0x388fb20dd215b000,0xfa35,0x0,0x40000000000000000000,0x281c6000000007814,0x809100000,0x0,0x7081820f800000000000,0x0,0x8000000000209b800000,0x201fd8194806ca90,0x0,0x22000000000000000000,0x2c20922,0x224a000380000000,0x7c80000000000001882c,0xf80000000000004022d4,0xd8550000000000000507,0x553dc00000000,0x883400000,0x0,0x41f7064000000000000,0x15800000000000000000]
private def triH8Page11 : Array Nat := #[0x12,0x0,0xc0ae000000002c156,0xe0000000000000000000,0x2f2a2000000001c6,0x0,0xf52780000000000000,0x80000000000000000000,0x631fcc2f9a20,0x0,0x2075882260000000000,0x0,0x56f00000000000000000,0x17,0x140d800000000000,0x77a80000000000000000,0x3,0x60000000000000000000,0x480aa01faa15,0xc140,0x0,0x0,0x0,0xb480000000000000,0x508280000000000,0x0,0x1000000000000000000,0xf11750,0x1d12e000,0x0,0x119e60,0xf0bc8000000]
private def triH8Page12 : Array Nat := #[0x0,0x0,0xe0640000044410c1600,0x180840000000,0x180cb000000003e468,0x0,0x0,0xc27a00000000,0x101ae0,0x3c3f600,0x23180000000000910000,0x1,0x1f233000000,0x90760000000000000000,0x1a300000000000000000,0x18,0x408200000000000,0xd0c78000,0x783400000000000000,0xe0000604580000000000,0x1064,0x201c80000,0xfc000000000000000000,0x704900000e18600006d0,0x4d3347c000000000000,0x92000000002213cc150f,0x20f3000000000000021,0x0,0x348000020e0000000000,0x5035d81ee0000000075,0x6536204a60000000,0x0]
private def triH8Page13 : Array Nat := #[0x5071000000,0x0,0x41f80000000000000000,0xb8513,0xc032000000001f4e000,0x897c000,0x1b18f0000000000000,0x1009c0000000000,0xa033800,0x50c6,0x8021000000000a0480,0x0,0xe62480000000,0x3b80000308ea0e149944,0x38,0x0,0x0,0x215200000000000000,0x3c2d80000e11d8000000,0x0,0x0,0x0,0x0,0x90fb982780000,0x0,0xbc7c800,0xc6dc000000000000,0x1300200000,0x0,0x983a80000000,0x8a800000000000000000,0xc0273c7af8]
private def triH8Page14 : Array Nat := #[0x0,0xe14f,0xb4000000000000000000,0x16245e2e800002c2,0x8925034a000080638000,0x2900000000160e660620,0xb00000000000000000d1,0x180b,0x0,0xe1280000d03d000000,0x10970000000,0xe580001c46800000000,0xf,0x1bb000000000000000,0x0,0x0,0x163140000000000,0x50dd0000000000000000,0x0,0x0,0x0,0x61bdd0d58000,0x574ac0000000000000,0x3d028000000000000000,0x3c09c617,0x0,0xf08a000000,0x0,0xd2120000,0x0,0x0,0x5036c000]
private def triH8Page15 : Array Nat := #[0x40b14815c,0x28000000000000000000,0xf0250000000000000904,0x8119,0x4000000000000000000,0xf1a52000000006808302,0x2b8d,0x6f000000001218d00000,0x6a,0xc,0x103b8,0x0,0x68534000000000000000,0x0,0xe05380003438600000,0x0,0x0,0x0,0xa80000000060ea000000,0x2500c00000000b0c,0x2b000000000,0x0,0xfaa2000000000000000,0x0,0x0,0x0,0x0,0xbe95000000000,0x1b4601e2100000000,0x0,0xf12800000000607e0000,0xe2de00000]
private def triH8Page16 : Array Nat := #[0x0,0x0,0x0,0x6890400000000000000,0xb6136c24fc1080000000,0x15bd561d9,0x0,0x0,0x800000000000,0x582c40000000000000,0x581bc0000000000,0x600e800000000000,0xa679000000000,0x160a90000000000,0x1ad760000000,0x0,0x3a3be00000,0xc128000000002daf600,0xc0e00000000078498000,0xa02c00001,0x0,0xa146000,0x0,0x4884c00000,0x300af86a000,0x83f00000000000000000,0x4,0x80000000038b4c000000,0x6740000042,0x1fcbd0000000000000,0x0,0x1427e00000000000]
private def triH8Page17 : Array Nat := #[0x0,0x0,0x40000000000000000000,0x1a8c2503c405abc3f,0x0,0x8000000000000000000,0x28258000066c,0x408e00000b215,0xe0f2e10a0000000000,0x0,0x0,0xd4db00000,0x0,0x608c00fc503500000000,0x1,0x708b00,0x0,0x500340001c1de0000,0x42d000000,0xc0d900000000000,0x0,0x0,0x0,0x281780000000,0x188fc00000000,0x621800000000000000,0x0,0x0,0x38800000001a19800000,0x30,0x5f0000000000000000,0xa5a71b50000135700000]
private def triH8Page18 : Array Nat := #[0x1c1310000104d19,0x802c0000000,0x0,0xd97600000,0x138f2000000000000000,0xb8f6000000002842,0x6b284020000000010014,0x4078b839a013b700c50,0x1c366c1e3000,0x900000000000000000,0x4e01b4b0950000000006,0x30b,0x0,0x1000000000000000000,0x28240000000007c,0x0,0x4093a0c2000000000,0x40000000000000000000,0x506,0x2864f83d000000000,0x0,0x12013000000000000000,0x0,0x88dc,0x0,0x0,0x783d800016226,0x56000088d50000000000,0x262,0x1444a000000000000,0x2817e000000000,0x141f500]
private def triH8Page19 : Array Nat := #[0x342f40000000,0x9ba0000000038706c284,0x1d,0xd026800,0xa0000000001a1410000,0xb11080000000000009,0x612f000000000000000,0x0,0x0,0x521700,0x61070000000000000000,0x2081800000000,0xa2000000000000000000,0x20b,0x4d0e00000000,0xda000000000000000000,0x70000000000000000038,0x401,0x4821c0000,0x1a1090000000000,0x80000000000000000000,0x90da,0xc0ba0,0x501900000000000,0x4cbf000000000000,0x0,0x20000000000000000000,0x40ef800000000000090d,0x0,0xc163a0b88000000000,0x0,0x44a80000000000000000]
private def triH8Page20 : Array Nat := #[0x8e800000000000000005,0x41010000000000000a0,0x3059000038322000,0xbca4187000000003e3dc,0x909b00007d3851,0x0,0x0,0x88c400001803800000,0x0,0x2820c000,0x2413a0000000000000,0x58000000000000000000,0x484,0x96c20000000000000,0x0,0x2d848000000000000000,0x0,0x1e20a9c798,0x60000000014418000000,0x206,0x0,0x0,0x0,0x0,0x0,0x60000507580000000000,0x612680000849,0x0,0x281240000210880,0x48716c2a60000000,0x0,0xf2000000000029000000]
private def triH8Page21 : Array Nat := #[0x5828bc3,0x3e80000000000000000,0xab800000000a20300005,0xf0d80000000000000b0,0x0,0x14aa8,0xfc000000000000785700,0x9aee601f1612a81,0x0,0x0,0x40000000000000000000,0x2418,0x10b280000,0x0,0x0,0x70438000020f5,0x0,0x0,0x0,0x7fe02180000000000000,0x80000000000000c17cce,0x1411,0xf1190818c0000,0x0,0x0,0x3a834000000000000,0x1600a0,0xa0000000000000000000,0x307fad7fa004587b082a,0x2,0x8046000000,0x406b400000000000]
private def triH8Page22 : Array Nat := #[0xe9258000283780000,0x4e88400000,0xa1e660130000000,0x0,0x388a40000000000000,0x0,0xc19a000,0x2a3de,0x0,0x328bc00000000b84c800,0x85280000000000000000,0x2,0x7803a4015a86f8000000,0x337ffb06,0x38216000000004c298,0x0,0x0,0x0,0x85f782740,0x80000000000002885400,0x4c00005059,0x0,0x0,0x83180000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x109900000000000000]
private def triH8Page23 : Array Nat := #[0x0,0x102,0xf0148000000000000,0x0,0x6e2ac00,0x42540000000000000000,0x1b000000000000000002,0x71,0x0,0x0,0x0,0x0,0x11e484c8000000000000,0x284c0000000000,0x0,0x0,0x0,0x31855222f00000000000,0x280ec0000012,0xc13,0x6811000000,0x102da000000000000000,0x243e8000000000000,0x0,0x30000000000000000000,0x41d,0x1f00224508f000000000,0x48000000000000000030,0x572,0x1b68284000000000000,0x9c4b,0x60000000000000000000]
private def triH8Page24 : Array Nat := #[0x3f45,0x6057c,0x0,0xc89d40dc0000000,0x0,0xa0c17510000000,0xc0000000000000000000,0x2034,0x0,0x0,0x1a7100003610c000,0x70bd800000000,0x0,0x0,0x0,0x0,0x6034000000003033600,0x0,0x2dc0000000070804845c,0x380003448ea1883a0020,0x38434630e4c3618e,0x0,0x92d40000000000,0x241e400,0x0,0x3f006000000000,0x700001c0200000000000,0x81a,0x1c1b10000000000000,0x168c10000080c00,0x0,0x1e588000000000000]
private def triH8Page25 : Array Nat := #[0x0,0x8000000007231c000000,0x988754f70d151696e3f,0x88800000000000000003,0x80000000040bd000002,0xd09,0x22b00000000000000000,0x4,0x40000000000000000000,0x8561f1c1418900000856,0x880000011c000000006,0x5822c0001010390,0x1470c0000000,0x0,0x0,0x2819200000000000,0x0,0x340ac00000,0x0,0x0,0x0,0x0,0x485bc00000000000,0xe83d8000000000000,0x0,0xc00000000a2e90000000,0x484c,0x1b12c0000000000000,0x1c1c800,0x65d30000000000000000,0xa400000000000000001,0x1804f0000000028]
private def triH8Page26 : Array Nat := #[0x0,0xba5a00000000,0xf2290,0x9a5400,0x0,0x0,0x1021bf0ea80,0x39a2a3077000,0x427f60e391f0,0x2c2720,0x12d5500000000000,0x0,0x0,0x6012000000000217700,0x4340000,0x204a0,0xc0de90dcfc6400,0x845e00000000000,0x0,0x1a1b80,0x6881c000000,0x0,0x0,0x580001439c0000000000,0x6082400000000b0c,0x300e400000000,0x1c0200,0x0,0x0,0x3c0fa000000000,0x1c4a8000000,0x0]
private def triH8Page27 : Array Nat := #[0x23400000000000000000,0x161e500001890a8,0xf4f40000000,0x3e40000000000,0x1c000000000000000000,0x1018b004a42,0xb02a40670000,0x50ed00000,0x0,0x0,0xe101,0x0,0x0,0x0,0x48f00,0x0,0x11dd0000000000000000,0x1,0x1c1d081dde040800000,0x219f0000000,0x8300000c31400000000,0x740000000000001824ca,0x2f2ac0000c1,0x2016000000000000,0x1007600000000602d0,0x0,0x816c0000000,0x9800005858341372185,0x1a,0x40000000000000000000,0x6680000000060b86068,0x4]
private def triH8Page28 : Array Nat := #[0x0,0x943200000000040b6000,0x1c3a8,0x1c000000000000000000,0x80000000000000000305,0x174b0c42e00005077,0x96a06e80000000122390,0xf1,0x0,0x7d98146000091025c1d0,0x7888f583e20000484640,0x783,0x50018000000000000,0x781ac00000,0x476800,0x0,0x97000000000e01400000,0x20,0x507240000000,0x0,0x8025800000,0x141ca00be0000000,0x0,0x1d00000000000002c470,0x132,0x0,0x0,0x0,0x0,0x782cc000131b6,0x0,0x0]
private def triH8Page29 : Array Nat := #[0x2597a000000000000,0x107c80000000000000,0x0,0x11000007b2af0222000,0x1,0x18000000000000004480,0x180,0x3a7c,0x0,0x0,0x0,0x183540000000000000,0x0,0x60f6b83ec00000000000,0x0,0x202f387b800000,0x3425800]
def triH8 : Array (Array Nat) := #[triH8Page0,triH8Page1,triH8Page2,triH8Page3,triH8Page4,triH8Page5,triH8Page6,triH8Page7,triH8Page8,triH8Page9,triH8Page10,triH8Page11,triH8Page12,triH8Page13,triH8Page14,triH8Page15,triH8Page16,triH8Page17,triH8Page18,triH8Page19,triH8Page20,triH8Page21,triH8Page22,triH8Page23,triH8Page24,triH8Page25,triH8Page26,triH8Page27,triH8Page28,triH8Page29]
private def triD9Page0 : Array Nat := #[0x4dd7318810,0x4de7318810,0x4fb7644010,0x4fb7648020,0x4bf7650040,0x6bd640c810,0x4fd760c810,0x6be640c810,0x4fd7610810,0x6bd6414810,0x4fd7614810,0x6bd6444010,0x6be6444010,0x4ff7644010,0x6bd6448010,0x6be6448010,0x4ff7648010,0x6bd644c010,0x6be644c010,0x4ff764c010,0x6bd644c810,0x6be644c810,0x5fb704c810,0x4ff764c810,0x4ff7650010,0x5f77150810,0x4ff7650810,0x6be6454010,0x4ff7654010,0x6ee6254810,0x6be6454810,0x5f77154810]
private def triD9Page1 : Array Nat := #[0x4ff7654810,0x6bd6458810,0x6be6458810,0x6be6459010,0x6be6559010,0x6ed628c810,0x6bd648c810,0x4fd768c810,0x6be648c810,0x4fd7690810,0x6ed6294810,0x4fd7694810,0x6be6494810,0x4fd7695010,0x6bd6498810,0x6be6498810,0x6bd6599010,0x6bd64c8010,0x4fd76c8010,0x6be64c8010,0x6bd64cc010,0x4fd76cc010,0x6be64cc010,0x4fd76d0010,0x4fd76d0810,0x6bd64d4010,0x4fd76d4010,0x6bd64d4810,0x4fd76d4810,0x4fd76d5010,0x4fd760c420,0x4fd7610420]
private def triD9Page2 : Array Nat := #[0x4fd7614420,0x4ff7648020,0x4ff764c020,0x6f6614c420,0x5fb704c420,0x4ff764c420,0x4ff7650020,0x5ef7250420,0x4ff7650420,0x4ff7654020,0x4ff7654420,0x6f5618c420,0x4fd768c420,0x4fd7690420,0x4fd7694420,0x4fd7695020,0x4fd76cc020,0x4fd76d0020,0x4fd76d0420,0x4fd76d4020,0x4fd76d4420,0x6bd6150040,0x4ff7654040,0x4ff7654440,0x4ff7654840,0x4ff7654c40,0x4fd7694440,0x4fd7694840,0x4fd7694c40,0x4fe760c120,0x4fe7610120,0x5fa7010520]
private def triD9Page3 : Array Nat := #[0x4fe7610520,0x6f76110520,0x4fe7614120,0x5fa7014520,0x5ee7214520,0x4fe7614520,0x6f76114520,0x4fc764c520,0x4fc7650520,0x4fc7654520,0x4fe768c120,0x6dc638c520,0x4fe768c520,0x4fe7690120,0x4fe7690520,0x4fe7694120,0x4fe7694520,0x5fa7095120,0x4fe7695120,0x6f461d0520,0x4fe76d0520,0x6f461d4520,0x4fe76d4520,0x4fe7614140,0x4fe7614540,0x4fe76d4540,0x4fe76d4940,0x4fe76d4d40,0x5f97010a10,0x4fd7610a10,0x4fd7610e10,0x5f47150a10]
private def triD9Page4 : Array Nat := #[0x4ff7650a10,0x4ff7650e10,0x4fd768ca10,0x4fd7690a10,0x4fd7690e10,0x4fd7695210,0x4fd76d0a10,0x4fd76d0e10,0x4fd76d5210,0x5f97010620,0x4fd7610620,0x5f97010e20,0x4fd7610e20,0x5f97014620,0x4fd7614620,0x4fd7614e20,0x5ec7250620,0x4ff7650620,0x4ff7650e20,0x4ff7654620,0x4ff7654e20,0x4fd768c620,0x4fd7690620,0x4fd7690e20,0x4fd7694620,0x4fd7694e20,0x5f97095220,0x4fd7695220,0x4fd76cc620,0x4fd76d0620,0x4fd76d0e20,0x4fd76d4620]
private def triD9Page5 : Array Nat := #[0x4fd76d4e20,0x4fd76d5220,0x6bd61d0240,0x4fd76d4640,0x4fd76d4a40,0x4fd76d4e40,0x4fd7694740,0x7bd640c810,0x6fd760c810,0x7be640c810,0x6fe760c810,0x6fc6310810,0x7bd6410810,0x5fd7310810,0x5fd7610810,0x7be4310810,0x6fe6310810,0x5fe7310810,0x5fd7314810,0x6fe6314810,0x5fe7314810,0x7bd6415010,0x5fd7215010,0x5fd7615010,0x5fe7215010,0x6fc5418810,0x6fd5418810,0x7f83244010,0x7f85244010,0x7f85444010,0x7f95244010,0x6fd6244010]
private def triD9Page6 : Array Nat := #[0x7fa3244010,0x7fa4244010,0x6fe6244010,0x7fb3244010,0x7fb4244010,0x5fc7348010,0x6fd6348010,0x5ff7348010,0x5fc724c010,0x6fd624c010,0x5ff724c010,0x7f8704c810,0x6fc764c810,0x7bd644c810,0x7be644c810,0x7fb704c810,0x6ff764c810,0x5fc7250010,0x5fc7350010,0x6fd6250010,0x6fd6350010,0x6fe6350010,0x5ff7250010,0x5ff7350010,0x5fc7350810,0x6fd6350810,0x7be6450810,0x6ff6350810,0x5ff7350810,0x5ff7650810,0x5fc7354010,0x6fd6254010]
private def triD9Page7 : Array Nat := #[0x6fe6254010,0x6fe6354010,0x5ff7254010,0x5fc7354810,0x6fd6354810,0x77f5354810,0x5ff7354810,0x5fc7255010,0x7be6455010,0x5ff7255010,0x5ff7655010,0x6fc5458810,0x5fc7358810,0x6fd5458810,0x6fd6358810,0x6fd6458810,0x6fd6558810,0x6fe6258810,0x6fe6458810,0x6fe6558810,0x5ff7358810,0x5fc7259010,0x7bc7259010,0x7bc7559010,0x6fe6559010,0x5ff7259010,0x7bf7259010,0x7f83284010,0x7f84384010,0x7f85484010,0x7f93284010,0x7f94384010]
private def triD9Page8 : Array Nat := #[0x7f95484010,0x7fa3284010,0x7fa4284010,0x7fb3284010,0x7fb4284010,0x7ed628c810,0x7bd648c810,0x5fd738c810,0x5fd768c810,0x7ee628c810,0x7be648c810,0x5fe728c810,0x7ef328c810,0x5ff768c810,0x6fc6390810,0x5fd7390810,0x5fd7690810,0x6fe6390810,0x7be6490810,0x5fe7390810,0x5fd7394810,0x6fe6394810,0x5fe7394810,0x5fd7295010,0x5fe7295010,0x6fc3298010,0x6fc4398010,0x6fc5498010,0x6fd4398010,0x6fe3298010,0x6fe4298010,0x6ff4298010]
private def triD9Page9 : Array Nat := #[0x6fc5498810,0x6fd5498810,0x6fd6498810,0x6fd6598810,0x5fd7398810,0x6fe6398810,0x6fe6498810,0x6fe6598810,0x5fe7398810,0x6fd6599010,0x5fd7299010,0x7bd7299010,0x7bd7599010,0x5fe7299010,0x7be7299010,0x5fd73c8010,0x6fe63c8010,0x5fe73c8010,0x5fd72cc010,0x6fe62cc010,0x5fe72cc010,0x6fd62d0010,0x6fd63d0010,0x5fd72d0010,0x5fd73d0010,0x6fe62d0010,0x5fe72d0010,0x5fe73d0010,0x6fd63d0810,0x7bd64d0810,0x5fd73d0810,0x5fd76d0810]
private def triD9Page10 : Array Nat := #[0x5fe73d0810,0x6ff63d0810,0x6fd63d4010,0x5fd73d4010,0x6fe62d4010,0x6fe63d4010,0x5fe72d4010,0x6fd63d4810,0x5fd73d4810,0x5fe73d4810,0x5fd72d5010,0x5fe72d5010,0x6fc54d8810,0x6fd54d8810,0x6fd760c420,0x6fe760c420,0x6fd6310420,0x5fd7610420,0x5fe7310420,0x6fd6314420,0x5fd7614420,0x6fe6314420,0x5fe7314420,0x7bd6415020,0x5fd7615020,0x5fe7115020,0x7f84148020,0x7f85448020,0x5fc7148020,0x7f94148020,0x7f95448020,0x6fd6148020]
private def triD9Page11 : Array Nat := #[0x7fa5148020,0x7fb5148020,0x6fd614c020,0x5fc7150020,0x5fc7350020,0x6fd6150020,0x6fd6350020,0x6fe6350020,0x5fc7350420,0x6fd6350420,0x5fc7154020,0x5fc7354020,0x6fd6154020,0x6fe6354020,0x5fc7354420,0x6fd6354420,0x6fe6354420,0x5fc7155020,0x5ff7655020,0x6fc5458420,0x5fc7358420,0x6fd5458420,0x6fd6358420,0x6fd6458420,0x6fd6558420,0x6fe6358420,0x6fe6458420,0x6fe6558420,0x5fc7159020,0x5fc7359020,0x6fe6559020,0x7f84188020]
private def triD9Page12 : Array Nat := #[0x7f85488020,0x7f95488020,0x7fa5188020,0x5fe718c420,0x6fd6390420,0x6fe6390420,0x5fe7390420,0x5fd7694420,0x6fe6394420,0x5fe7394420,0x5fe7195020,0x5fe7395020,0x6fc4198020,0x6fc5498020,0x6fd4398020,0x6fd5398020,0x6fd5498020,0x6fe3198020,0x6fe4198020,0x6fe5198020,0x6ff4398020,0x6fc5498420,0x6fd5498420,0x6fd6498420,0x6fd6598420,0x6fe6398420,0x6fe6498420,0x6fe6598420,0x5fe7399020,0x6fd61cc020,0x5fe71cc020,0x6fd61d0020]
private def triD9Page13 : Array Nat := #[0x6fd63d0020,0x5fe71d0020,0x5fe73d0020,0x6fd63d0420,0x6fe63d0420,0x5fe73d0420,0x6fd61d4020,0x6fd63d4020,0x6fe63d4020,0x5fe71d4020,0x6fe63d4420,0x5fe73d4420,0x6fd6154040,0x6fd6254040,0x5ff7254040,0x6fd6354440,0x6fe6254440,0x6fe6354440,0x5fc7154840,0x5fc7354840,0x6fd6354840,0x5ff7354840,0x5fc7154c40,0x5ff7254c40,0x6fd5258440,0x6fd5358440,0x6fe5258440,0x6fe5358440,0x6fd5358840,0x6fd6294440,0x5fd7294440,0x5fd7394440]
private def triD9Page14 : Array Nat := #[0x6fe6294440,0x6fe6394440,0x5fe7394440,0x5fd7394840,0x6fe6394840,0x5fe7194840,0x5fe7394840,0x5fd7294c40,0x5fe7194c40,0x6fd5298440,0x6fe5398440,0x6fe5398840,0x6fc610c120,0x6fc6110120,0x6fc6310120,0x5fd7110120,0x6ff6310120,0x5fd7310520,0x6ff6310520,0x6fc6114120,0x6fc6314120,0x5fd7114120,0x5fd7314120,0x6fc6314520,0x5fd7314520,0x6ff6314520,0x5fd7115120,0x5fe7615120,0x7bf6415120,0x6fc5418520,0x6fc6318520,0x6fc6418520]
private def triD9Page15 : Array Nat := #[0x6fc6518520,0x6fd5418520,0x5fd7318520,0x6ff6318520,0x6ff6418520,0x6ff6518520,0x5fd7119120,0x6ff6519120,0x6fc764c520,0x5fe764c520,0x5fc7650520,0x6ff6350520,0x5ff7350520,0x6fc6354520,0x6ff6354520,0x5ff7354520,0x5fc7655120,0x5ff7155120,0x7ec5488120,0x7ed5388120,0x7ed5488120,0x7ef4388120,0x6fc618c120,0x5fd718c120,0x5fd738c520,0x6fc6190120,0x5fd7190120,0x5fd7390120,0x6ff6390120,0x6fc6390520,0x5fd7390520,0x6ff6390520]
private def triD9Page16 : Array Nat := #[0x6fc6194120,0x6fc6394120,0x5fd7194120,0x5fd7394120,0x6ff6394120,0x6fc6394520,0x5fd7394520,0x5fd7195120,0x5fd7395120,0x7f461d0520,0x6fc63d0520,0x5fd73d0520,0x5fe76d0520,0x7f761d0520,0x6ff63d0520,0x7f461d4520,0x6fc63d4520,0x5fd73d4520,0x5fe76d4520,0x7f761d4520,0x6fc54d8520,0x6fc64d8520,0x6fc65d8520,0x6fd54d8520,0x6ff63d8520,0x6ff64d8520,0x6ff65d8520,0x5fd71d9120,0x5fd73d9120,0x6fc6114140,0x6fc6214140,0x5fd7214140]
private def triD9Page17 : Array Nat := #[0x6ff6214140,0x6fc6214540,0x6fc6314540,0x6ff6314540,0x6ff5318540,0x6fc62d4540,0x6fc63d4540,0x5fd72d4540,0x5fd73d4540,0x5fe73d4540,0x6ff62d4540,0x5fd71d4940,0x5fd73d4940,0x5fe73d4940,0x6ff63d4940,0x5fd71d4d40,0x5fd72d4d40,0x6ff52d8540,0x6ff53d8540,0x6ff53d8940,0x5fd7310a10,0x7be4310a10,0x6fe6310a10,0x5fe7310a10,0x5fd7210e10,0x5fe7210e10,0x5fd7215210,0x5fd7315210,0x5fe7215210,0x5fe7315210,0x6fc4318a10,0x6fc5318a10]
private def triD9Page18 : Array Nat := #[0x6fc5418a10,0x6fd5418a10,0x6fc5418e10,0x6fd5418e10,0x5fc7348210,0x5ff7348210,0x5fc724c210,0x5ff724c210,0x5fc7250210,0x5fc7350210,0x5ff7250210,0x5ff7350210,0x5fc7350a10,0x6fd6350a10,0x5ff7350a10,0x5fc7250e10,0x5ff7250e10,0x5fc7354210,0x5ff7254210,0x6fc5458a10,0x5fc7358a10,0x6fd4358a10,0x6fd5358a10,0x6fd5458a10,0x6ff4358a10,0x6ff5358a10,0x5ff7358a10,0x6fc5458e10,0x5fc7258e10,0x6fd5458e10,0x5ff7258e10,0x5fc7359210]
private def triD9Page19 : Array Nat := #[0x5ff7259210,0x7bc4390a10,0x6fc6390a10,0x5fd7390a10,0x6fe6390a10,0x5fe7390a10,0x5fd7290e10,0x5fe7290e10,0x5fd7295210,0x5fd7395210,0x6fc4298210,0x6fc5498210,0x6fd4298210,0x6fd5498210,0x6fe4298210,0x6ff4298210,0x5fd7399210,0x5fe7299210,0x7f852c4210,0x7f854c4210,0x7f952c4210,0x7fa32c4210,0x7fa42c4210,0x7fb32c4210,0x7fb42c4210,0x5fd73c8210,0x5fe73c8210,0x5fd72cc210,0x5fe72cc210,0x5fd72d0210,0x5fd73d0210,0x5fe72d0210]
private def triD9Page20 : Array Nat := #[0x5fe73d0210,0x6fd63d0a10,0x5fd73d0a10,0x5fe73d0a10,0x6ff63d0a10,0x5fd72d0e10,0x5fe72d0e10,0x5fd73d4210,0x5fe72d4210,0x5fd72d5210,0x5fd73d5210,0x6fd6310620,0x5fd7310620,0x5fd7610620,0x5fd7310a20,0x6fe6310a20,0x5fe7110a20,0x5fe7110e20,0x6fd6314620,0x5fd7314620,0x6fe6314620,0x5fd7314a20,0x6fe6314a20,0x5fe7114a20,0x5fe7114e20,0x5fd7315220,0x5fd7615220,0x5fe7115220,0x5fc7150220,0x6fd6150220,0x6fd6350220,0x6fe6350220]
private def triD9Page21 : Array Nat := #[0x5ff7350220,0x6fd6250620,0x6fd6350620,0x5ff7350620,0x5fc7150e20,0x5ff7650e20,0x5fc7154220,0x6fd6154220,0x6fe6354220,0x6fd6354620,0x6fe6354620,0x5ff7354620,0x5fc7154e20,0x5ff7654e20,0x5fc7155220,0x7be6455220,0x5ff7355220,0x5ff7655220,0x6fc4358620,0x6fc5258620,0x6fc5358620,0x6fc5458620,0x6fd4358620,0x6fd5358620,0x6fd5458620,0x6fd6358620,0x6fd6458620,0x6fd6558620,0x6fe4258620,0x6fe5258620,0x6fe5358620,0x6fe6358620]
private def triD9Page22 : Array Nat := #[0x6fe6458620,0x6fe6558620,0x6ff5358620,0x5ff7358620,0x6fc5458a20,0x6fd5458a20,0x6fc5458e20,0x6fd5458e20,0x6fd6458e20,0x6fd6558e20,0x6fe6458e20,0x6fe6558e20,0x5fc7159220,0x6fe6559220,0x5ff7359220,0x6fd768c620,0x6fe768c620,0x6fd6390620,0x5fd7390620,0x5fd7690620,0x6fe6390620,0x5fd7390a20,0x6fe6390a20,0x5fe7190a20,0x5fe7190e20,0x5fd7394620,0x5fd7694620,0x6fe6394620,0x5fd7394a20,0x6fe6394a20,0x5fe7194e20,0x5fd7395220]
private def triD9Page23 : Array Nat := #[0x5fe7195220,0x6fc4198220,0x6fc5198220,0x6fc5498220,0x6fd5498220,0x6fe5198220,0x6fc4298620,0x6fc4398620,0x6fc5298620,0x6fc5498620,0x6fd4398620,0x6fd5498620,0x6fd6398620,0x6fd6498620,0x6fd6598620,0x6fe4298620,0x6fe4398620,0x6fe5398620,0x6fe6398620,0x6fe6498620,0x6fe6598620,0x6ff4398620,0x6ff5398620,0x6fc5498e20,0x6fd5498e20,0x6fd6498e20,0x6fd6598e20,0x6fe6498e20,0x6fe6598e20,0x5fe7198e20,0x6fd6599220,0x5fd7399220]
private def triD9Page24 : Array Nat := #[0x5fe7199220,0x5fd7399620,0x5fe7199620,0x7f841c8220,0x7f854c8220,0x6fd61c8220,0x5fe71c8220,0x7fb51c8220,0x6fe63c8620,0x6fd61cc220,0x6fd61d0220,0x6fd63d0220,0x5fd73d0220,0x5fe71d0220,0x6fd62d0620,0x6fd63d0620,0x5fd73d0620,0x6fe63d0620,0x5fd76d0e20,0x5fe71d0e20,0x6fd61d4220,0x6fd63d4220,0x5fd73d4220,0x6fe63d4220,0x5fe71d4220,0x6fd62d4620,0x5fd73d4620,0x6fe63d4620,0x5fe71d4e20,0x5fd73d5220,0x5fe71d5220,0x6ff5258640]
private def triD9Page25 : Array Nat := #[0x6ff5358640,0x6ff5358a40,0x6ff5398640,0x6fd61d4240,0x6fe62d4240,0x5fe72d4240,0x6fd62d4640,0x6fe62d4640,0x6fe63d4640,0x6fd63d4a40,0x5fd73d4a40,0x5fe71d4a40,0x5fd72d4e40,0x5fe71d4e40,0x5fe72d4e40,0x5fd7294340,0x6fe6194340,0x6fe6294340,0x5fe7294340,0x6fd6294740,0x6fe6294740,0x6fe6394740,0x7fc540c810,0x7fd540c810,0x7fd640c810,0x7fd700c810,0x7fd740c810,0x7fd760c810,0x7fe540c810,0x7fe640c810,0x7fe740c810,0x7fd5210810]
private def triD9Page26 : Array Nat := #[0x7fd5310810,0x7fd6210810,0x7fd6310810,0x7fd6510810,0x7fe5310810,0x7fe6310810,0x7fc3244010,0x7fc5444010,0x7fe3244010,0x7fc3248010,0x7fc4248010,0x7fc5348010,0x7fc5448010,0x7fd5348010,0x7fd5448010,0x7fe3248010,0x7fe4348010,0x7fe5248010,0x7ff4348010,0x7fc324c010,0x7fc424c010,0x7fc534c010,0x7fc544c010,0x7fd424c010,0x7fd544c010,0x7fe434c010,0x7fe524c010,0x7ff324c010,0x7ff524c010,0x7fc544c810,0x7fd644c810,0x7fd654c810]
private def triD9Page27 : Array Nat := #[0x7fe544c810,0x7fe644c810,0x7fe654c810,0x7fc3250010,0x7fc5350010,0x7fd3250010,0x7fe3250010,0x7ff3250010,0x7ff5250010,0x7fc5250810,0x7fc5350810,0x7fd6350810,0x7fe6350810,0x7fe6550810,0x7ff5350810,0x7fc3254010,0x7fc4254010,0x7fd3254010,0x7fe3254010,0x7ff3254010,0x7ff4354010,0x7fc5458810,0x7fc7358810,0x7fc7458810,0x7fd5458810,0x7ff7358810,0x7ff7458810,0x7fc438c810,0x7fc538c810,0x7fc548c810,0x7fd428c810,0x7fd528c810]
private def triD9Page28 : Array Nat := #[0x7fd548c810,0x7fd628c810,0x7fd648c810,0x7fd658c810,0x7fd748c810,0x7fd758c810,0x7fe438c810,0x7fe538c810,0x7fe548c810,0x7fe648c810,0x7fe658c810,0x7fe748c810,0x7fe758c810,0x7ff328c810,0x7ff428c810,0x7ff528c810,0x7ff548c810,0x7fc5390810,0x7fd6290810,0x7fd6390810,0x7fe6390810,0x7fe6590810,0x7ff5290810,0x7ff5390810,0x7fc5498810,0x7fd5498810,0x7fc53c8010,0x7fc54c8010,0x7fd53c8010,0x7fd54c8010,0x7fe43c8010,0x7ff43c8010]
private def triD9Page29 : Array Nat := #[0x7fc42cc010,0x7fc54cc010,0x7fd42cc010,0x7fd54cc010,0x7fe52cc010,0x7ff52cc010,0x7fc32d0010,0x7fd32d0010,0x7fd53d0010,0x7fe32d0010,0x7fe52d0010,0x7ff32d0010,0x7fd53d0810,0x7fd63d0810,0x7fd65d0810,0x7fe52d0810,0x7fe53d0810,0x7fe63d0810,0x7fc32d4010,0x7fd32d4010,0x7fd42d4010,0x7fe32d4010,0x7fe43d4010,0x7ff32d4010,0x7fc540c420,0x7fd540c420,0x7fd640c420,0x7fd760c420,0x7fe540c420,0x7fe640c420,0x7fd5310420,0x7fd6310420]
private def triD9Page30 : Array Nat := #[0x7fd6510420,0x7fe5310420,0x7fe6310420,0x7fd4314420,0x7fd6314420,0x7fd6414420,0x7fe4314420,0x7fe6314420,0x7fc5448020,0x7fd5448020,0x7fc544c020,0x7fc544c420,0x7fd544c420,0x7fe544c420,0x7fc5350020,0x7ff5350420,0x7ff4354020,0x7ff4354420,0x7fc5458420,0x7fd5458420,0x7fc548c420,0x7fd548c420,0x7fe548c420,0x7ff548c420,0x7ff5390420,0x7fd6394420,0x7fe6394420,0x7fe6494420,0x7ff4394420,0x7fc5498420,0x7fd5498420,0x7fc54cc020]
private def triD9Page31 : Array Nat := #[0x7fd54cc020,0x7fd53d0020,0x7fe43d4020,0x7fc540c120,0x7fd5310120,0x7fd5310520,0x7fe5310520,0x7fe4314120,0x7fd4314520,0x7fe4314520,0x7fc5418520,0x7fd5418520,0x7fc544c520,0x7fc644c520,0x7fc764c520,0x7fd544c520,0x7fe544c520,0x7ff644c520,0x7fc6350520,0x7fc6550520,0x7ff5350520,0x7ff6350520,0x7ff4354520,0x7fc548c120,0x7fd548c120,0x7fc548c520,0x7fd548c520,0x7fe548c520,0x7ff548c520,0x7fc5390120,0x7ff5390520,0x7ff4394120]
private def triD9Page32 : Array Nat := #[0x7ff4394520,0x7fc63d0520,0x7ff63d0520,0x7ff65d0520,0x7fc63d4520,0x7ff63d4520,0x7ff64d4520,0x7fc54d8520,0x7fd54d8520,0x7fd5210a10,0x7fd5310a10,0x7fe5310a10,0x7fd5310e10,0x7fd6510e10,0x7fc4248210,0x7fc5348210,0x7fc5448210,0x7fd5348210,0x7fd5448210,0x7fe3248210,0x7fe4348210,0x7fe5248210,0x7ff4348210,0x7fc424c210,0x7fc534c210,0x7fc544c210,0x7fd424c210,0x7fd544c210,0x7fe434c210,0x7fe524c210,0x7ff324c210,0x7ff524c210]
private def triD9Page33 : Array Nat := #[0x7fc5350210,0x7fe3250210,0x7ff3250210,0x7ff5250210,0x7fc5250a10,0x7fc5350a10,0x7ff5350a10,0x7fc5350e10,0x7fe6550e10,0x7fc4254210,0x7fe3254210,0x7ff3254210,0x7ff4354210,0x7fc4358a10,0x7fc5358a10,0x7fc5458a10,0x7fd4358a10,0x7fd5358a10,0x7fd5458a10,0x7fc5458e10,0x7fd5458e10,0x7fc548ca10,0x7fd548ca10,0x7fd648ca10,0x7fd748ca10,0x7fe548ca10,0x7fe648ca10,0x7fe748ca10,0x7fc5390a10,0x7fd6390a10,0x7fe6390a10,0x7fe6590a10]
private def triD9Page34 : Array Nat := #[0x7ff5290a10,0x7ff5390a10,0x7ff5390e10,0x7fc54c4210,0x7fe32c4210,0x7fc53c8210,0x7fc54c8210,0x7fd53c8210,0x7fd54c8210,0x7fe43c8210,0x7ff43c8210,0x7fc42cc210,0x7fc54cc210,0x7fd42cc210,0x7fd54cc210,0x7fe52cc210,0x7ff52cc210,0x7fd53d0210,0x7fe32d0210,0x7fe52d0210,0x7ff32d0210,0x7fd53d0a10,0x7fd63d0a10,0x7fd65d0a10,0x7fe52d0a10,0x7fe53d0a10,0x7fe63d0a10,0x7fe53d0e10,0x7fd42d4210,0x7fe32d4210,0x7fe43d4210,0x7ff32d4210]
private def triD9Page35 : Array Nat := #[0x7fd5310620,0x7fd6310620,0x7fd6510620,0x7fe5210620,0x7fe5310620,0x7fe6310620,0x7fd4314620,0x7fe4314620,0x7fc5350220,0x7fc5250620,0x7fc5350620,0x7ff5350620,0x7fe6550e20,0x7ff4354220,0x7fc4354620,0x7ff4354620,0x7fe6454e20,0x7fc5458620,0x7fd4358620,0x7fd5358620,0x7fd5458620,0x7ff4358620,0x7fc5458e20,0x7fd5458e20,0x7fc548c620,0x7fd548c620,0x7fd648c620,0x7fd658c620,0x7fe548c620,0x7fe648c620,0x7fe658c620,0x7ff548c620]
private def triD9Page36 : Array Nat := #[0x7fc5390620,0x7fd6390620,0x7fe6390620,0x7fe6590620,0x7ff5390620,0x7fc4294620,0x7fc4394620,0x7fd6394620,0x7fe6394620,0x7fe6494620,0x7ff4394620,0x7fc5498620,0x7fd4398620,0x7fd5398620,0x7fd5498620,0x7ff4398620,0x7fc5498e20,0x7fd5498e20,0x7fc54c8220,0x7fc54c8620,0x7fc54cc220,0x7fc54cc620,0x7fd54cc620,0x7fe54cc620,0x7fd53d0220,0x7fd53d0620,0x7fe53d0620,0x7fd65d0e20,0x7fe43d4220,0x7fd43d4620,0x7fe42d4620,0x7fe43d4620]
private def triD9Page37 : Array Nat := #[0x580b01c060145,0x4407018050105,0xb020064170540d0187,0xac2a060140c02f0147,0x940c03c1301c5,(natLimbs [0x258260,0x8a0107419020512503ca]),(natLimbs [0x400c0,0x20040001c8541907210a]),(natLimbs [0xc8260,0x8a0d074190104d0c038a]),(natLimbs [0x1502d0,0x6010030188c21507204a]),0x3e0941902a00140487,(natLimbs [0x2c0,0x40081e214804188c0489]),(natLimbs [0x68170501203c0,0xd40a8001c2501a09820d]),(natLimbs [0x1a05c130380,0xd03283049010190c820c]),(natLimbs [0x200741a0641,0x7054120400d02c0a0140,0x400c0200400024070b14]),(natLimbs [0x1,0xa03e8a05102049250b08]),(natLimbs [0x681,0x303a8aa0d0101d0c0b09]),(natLimbs [0x701002c0400c0,0x2004001641a0148a0b0d]),(natLimbs [0x501,0x203e8ba010201d250b09]),(natLimbs [0x4c1,0x203a8ba0d0101d0c0b09]),(natLimbs [0x741c0280500c0,0x20040013c120108b0b0d]),(natLimbs [0xfa2e098200,0x701a800512519060408c]),(natLimbs [0xea2e098200,0x701a8304d0c19060404c]),0x7c1dc008b0408a0b07,(natLimbs [0x190610140400c0,0x2004000200901865180d]),(natLimbs [0x680b0280,0x500c01000122080e0b0b]),0x2508a294820b45,(natLimbs [0x440540b0180,0x40000141ca518013208c]),0x1a039010482ca0c6,(natLimbs [0x400,0xb0140400483294180b09]),0x52800ac1241aa50147,(natLimbs [0x1,0x303a8a826834180c0488]),(natLimbs [0xa82,0x508015a008a294090489])]
private def triD9Page38 : Array Nat := #[(natLimbs [0x2c0,0x40040029406180830489]),(natLimbs [0x681903c0,0xd2041704982a2807018b]),(natLimbs [0x68190380,0xd01c820041704806124b]),(natLimbs [0x1,0xa05c1404c1203c0e0368,0x360d8001c06230822050]),(natLimbs [0x641,0x40480f0368201c066009]),0x8c18a0d07079060a87,(natLimbs [0xfa2e0,0x9822804090641d25050a]),0x500c020040041d060a88,(natLimbs [0xea2e0,0x982283405074190c04ca]),(natLimbs [0x1240b0100,0x18a50750721462208b]),0x28002907a942a05c6,(natLimbs [0xb2140,0x400c010628041ca505ca]),0xe821070301704c6,(natLimbs [0x2c0,0xa014040081c20c810649]),(natLimbs [0x1a03c0,0xda00120198206407050a]),(natLimbs [0x1a0640,0xe03407a00126040604ca]),(natLimbs [0x681,0x905c120368101c0660c9]),0x680f40a80494140b07,(natLimbs [0x701002c0400c0,0x2004001901a018850b0d]),0x680ea0d01430130b07,(natLimbs [0x1,0x404902a00074940f0b08]),(natLimbs [0x741c0280500c0,0x20040019412018840b0d]),0x4c12a0d014300e0b07,(natLimbs [0x681202c0,0xa0100300814230810b0b]),(natLimbs [0x1701d02c0,0x400c0241c8c18014204b]),0x501203d0201e800b07,(natLimbs [0x740,0xa01404008800848c0b09]),(natLimbs [0x1,0x403e8a8228041c2505c8]),(natLimbs [0x5d02c0,0x5010022288c41c8005ca]),(natLimbs [0x2c0,0xa014040041c200820649]),0x3008010002d0b02b0a88,(natLimbs [0xb0100,0x307486230440b46c204a])]
private def triD9Page39 : Array Nat := #[(natLimbs [0x390600,0xb010024148c0b02d200a]),(natLimbs [0x800c02004000b42,0xc0282b0a8300bc07014e]),(natLimbs [0x700,0x3008010002d0b0070a89]),0xb01941c2b0185,0xb01fc07002242b0207,0x3008010002d0ac6,(natLimbs [0x1a02c0,0x40002c054822941301ca]),0xa042a2942d0285,0x2c04000a5414820b47,(natLimbs [0x2c0,0x4008010402d20c2c0789]),(natLimbs [0x1,0x802c0400505294830b48]),0xb02241c2b0245,0xc02004000b42c0ac7,(natLimbs [0x1502d0,0x701000a04072942c050a]),(natLimbs [0x2c0,0x40045d0b4a50b03d20c9]),0xb02406010832041c0588,(natLimbs [0x7003008010002,0xd0b02b0741a0a857194d]),(natLimbs [0xbc1a02c0,0x400c120b0442302d204b]),0x2c0400c8c050810b47,(natLimbs [0x780b414040e40,0x20401a2303005c2d200d]),(natLimbs [0x1,0xe02c0400905230800b48]),0x8940c424130b05,(natLimbs [0xb028050102,0xd0b04720c1204039404c]),0x2c0a0140420d010b47,(natLimbs [0x4c0,0xb228090180420c0c0489]),(natLimbs [0x1280a0240,0x60141041c6b22c83404b]),(natLimbs [0x1a00,0xb028050102c0b4250f49]),(natLimbs [0x740,0xb02406011074048304c9]),(natLimbs [0x1,0xb02809018052100c0688]),(natLimbs [0x700,0x3008010002d0b0070a89]),(natLimbs [0x11c2f0680b4280400c1,0x30402c0481523007204f]),0x6813c288101c8c0b07]
private def triD9Page40 : Array Nat := #[(natLimbs [0x1,0x302c0400d0a230810b08]),0x20a328042a810b06,(natLimbs [0x400b4280,0x40085d0f08c0b42c200b]),0x8c200180b04,0xac8c0b0052005,0x2c040088c060800b07,0xa820a068ca00180b07,0x3008010002d0b02b0a88,(natLimbs [0x1ac0,0xb01000428a50b42c2089]),(natLimbs [0x2c0,0x400417422802942d0609]),(natLimbs [0x7003008010002,0xd0b02a040120ac4d190d]),0xac11a0680428040b07,0xc02004000ac2a0b07,(natLimbs [0x680,0xb01000a042c2942d04c9]),(natLimbs [0x1,0x402c040010a294820b08]),(natLimbs [0x2c0,0x400417040830b4a50789]),0x2c04004a5428830b07,0x1101c830b4810786,(natLimbs [0x4c0,0xb024060110a20c8107c9]),(natLimbs [0x2d0a80,0xda01088510aa3006a04a]),(natLimbs [0x1884702c0,0x400c134288c0b42c204b]),(natLimbs [0x2,0xd0aa814228c42806a008]),(natLimbs [0xf01202c0,0x40088918d0a2302c200b]),0xb028050102d0b00c0f08,0x2c0a01404408800b07,(natLimbs [0x18c0,0xb028050102d0b0250f09]),(natLimbs [0x3c02c8,0xa024060105d42080094a]),(natLimbs [0xa0240,0x60141a0f05222d02030a]),0x2b20485230080546,0x214810b08c0545,0xa01c0500c8c210810b08,0x3681228a50b05]
private def triD9Page41 : Array Nat := #[0x1322a812942c0546,(natLimbs [0x1080,0xa014040008b294820b09]),0x3008010002c0a86,(natLimbs [0x1240,0xb01c0400085294820b09]),0x2104a2942c0805,(natLimbs [0x640,0xb028050110920c810709]),(natLimbs [0x1700,0xb0140400c8a230810b09]),0xe22c812302c0806,(natLimbs [0x640,0xb0280501109200820709]),(natLimbs [0x5,0x7c2805230860b4082048]),(natLimbs [0x5702c0,0x400c4941c8c0542c204a]),0xb08c0a8082045,(natLimbs [0x1,0x240600d07230810a88]),0xb41021880230180207,0xb010022302c0b4800608,(natLimbs [0x5,0x70240600907230800a88]),0x2b03a812942d0146,(natLimbs [0x1,0x302c040010a294820b48]),(natLimbs [0x420bc090180,0x41c1022c132942a208c]),0x2c04004a5060830b47,(natLimbs [0x570c00,0x90180141ca50a82b20ca]),(natLimbs [0x30080,0x10002d0b02a0ac6013ca]),(natLimbs [0x480bc0b0100,0x428132181d2942d208c]),(natLimbs [0x1,0xd0240600107294820a88]),(natLimbs [0x3002c0,0x400457428a50b42c20ca]),0x2406004a5068830a87,0x3f0a058832042c0707,(natLimbs [0x580,0xb024060110a20c810709]),0x3008010002d0a86,(natLimbs [0x1,0x402c0400d0a230810b48]),(natLimbs [0x1240941c0,0x600c5703c8c4282b204b]),(natLimbs [0x5,0x702c040090a230800b48])]
private def triD9Page42 : Array Nat := #[0x9018022302b0a8800688,(natLimbs [0x4c0,0xb024060110a200820709]),0x960c4240703c5,0x2c0a01404408800b47,(natLimbs [0xb2280,0x9018041743907502030a]),(natLimbs [0x3c8,0xb0280901805200250689]),0x2c0a0140420d010b07,(natLimbs [0x4951903d0105c0,0xda14601850760a84418d]),(natLimbs [0x9140d004090,0x113c4d41d0613085210c]),(natLimbs [0x624640e4310205c0,0xda14601850760684418e]),(natLimbs [0x6205c910350,0x3409014010721506210c]),(natLimbs [0x21,0x54480a0168340e8200a8,0x40104a328541d06a050]),(natLimbs [0x184254690da168,0x3a00602088c41c81418d]),(natLimbs [0x2e0a02084c0c8,0x38088501c8c18481194d]),(natLimbs [0x468154348b2108,0x3214601508123107418d]),(natLimbs [0x8b22b0,0x6854a5230ab2a882204a]),(natLimbs [0x20982108a0d0,0x3a021541907a302aa04c]),(natLimbs [0xac8ac0c8380815c180,0x7040aa2148cc1c81210f]),(natLimbs [0xc02e0a0208,0x4c08822148023061048c]),(natLimbs [0x43a094268,0x240a8104906a32800a8b]),(natLimbs [0x2b0308a208a,0xa03c802148c04884034c]),(natLimbs [0x250681,0x70480d0048241d06a00a]),(natLimbs [0x22c0,0x9212020a880204171909]),(natLimbs [0x8,0xb2288521107205062948]),(natLimbs [0x15c2b22c8,0x480815c188020485048b]),(natLimbs [0x1a0360,0xb810258160760580818a]),(natLimbs [0x1a0360,0xb8100c8160760d82818a]),(natLimbs [0x8640,0x96098105c0d15a061309]),(natLimbs [0x1862,0x358260580632061589]),(natLimbs [0x2,0x5c1503581826066008]),(natLimbs [0x4c8800d6298,0x260580159a504a0960cc]),(natLimbs [0xaa20068198400,0xd42d04a0902a05014001,0xe06017824070190a8215])]
private def triD9Page43 : Array Nat := #[(natLimbs [0x608658,0x3609816004c62e06158a]),(natLimbs [0x1842,0x60d8083582694151589]),(natLimbs [0x2b8801a45a1,0x350b01d04a0e8240a8,0x1406804001201a084154]),0x86583609816004c1807,(natLimbs [0x130208358,0xa60d801598c60606054b]),(natLimbs [0x1d86a1,0x22460781485c0c832088,0x1c008003c0e2282c2112]),(natLimbs [0x7283a090,0x2a0501a01000682b0b0b]),(natLimbs [0xaa1c2130320f0220b0,0x1c0080040ab2288b0b0f]),(natLimbs [0x8689,0x60420781084c0c832088,0x1c00800501322c2c2151]),(natLimbs [0x728340e8,0x240a81406804002a0b0b]),(natLimbs [0xae1c2130320f0220b0,0x120700200aa22c2c228f]),(natLimbs [0x19c2d4701,0xa0480a0230022d07180b]),(natLimbs [0x6246417034050110,0x3409014010722c8a418e]),(natLimbs [0xb5254668,0x320a800b06160907180b]),(natLimbs [0x620b5194328,0x3206800b06160507180c]),(natLimbs [0x2,0xc28c0a01f001908b1808]),(natLimbs [0x28c060150,0x340901400041908b180b]),(natLimbs [0x8b2120,0x1c00802aca52082c214a]),(natLimbs [0x4e1222885807002030,0x6080082a8a52088481cf]),(natLimbs [0x42d04a0e8,0x4012aa941aa090a0b0b]),(natLimbs [0x10a4168,0x3a01004aea50b10ba08a]),(natLimbs [0x42905a0e8,0x4012aa9412a09040b0b]),(natLimbs [0x21a22c84c008004f0,0x6054082a8a52088a81ce]),(natLimbs [0x8a2160,0x1c00802aca52082c22ca]),(natLimbs [0x2808c1e0521601c008,0x134072941518082210f]),(natLimbs [0x21582608a0e8,0x4010641107a942ba08c]),(natLimbs [0x610b40,0x6a0ca52308141c60208a]),(natLimbs [0x45e1544805a0d03a040,0x1a010042e8a41e82418f]),(natLimbs [0xa81502f0721201c008,0x40a501cab22882184f]),(natLimbs [0x11a4348,0xb018842008229507180a]),(natLimbs [0x6c0f2288,0x5204aa038a520c2c210b]),(natLimbs [0x1a42d04a0a8,0x14052a04aa50b10aa0cc])]
private def triD9Page44 : Array Nat := #[(natLimbs [0x8410b4128,0x2a0501a0d2ba95050b0b]),(natLimbs [0x1a42905a0a8,0x14052a04aa50b104a0cc]),(natLimbs [0x941b22c8,0x4c04812a8a52282c20cb]),(natLimbs [0x4d03c09814852044,0xf03b062288329484048e]),(natLimbs [0x2094128,0x2a0501a9506a0c2b048a]),(natLimbs [0xac0c2120,0xa2948c094aa200ab848b]),(natLimbs [0x2ac84c04810a82,0x58002b228122948b034d]),(natLimbs [0x590ac8,0xb210020770723017214a]),0x107418822304,0xa88b21002048602307,(natLimbs [0x8,0xb2290721484418822308]),(natLimbs [0x2582d094220,0x481e0581a2a60580828c]),(natLimbs [0x522440f0388520c8,0x2204801588a81e06210e]),(natLimbs [0xc82d094220,0x481e0581a2a60d82828c]),(natLimbs [0x658b02e8,0xa01c84a0982a05810681,0x7034850480a018ab2a93]),(natLimbs [0x1a03c0d214816001,0x901c170a812a2806608e]),(natLimbs [0x148210680d60a8,0x1605a5048070181e60cd]),(natLimbs [0x96a0e8,0x2a06802a8ab21407180a]),(natLimbs [0x4a0680e035832081,0x905c0101c2a63006124e]),(natLimbs [0x1b0680da098,0x2604176300606007600c]),(natLimbs [0x1282a0841b8648420c8,0x2204802ac8a81c8b818f]),(natLimbs [0xac25868138348,0xb210832020720885818d]),(natLimbs [0x61868138348,0x2051801818581ca5818c]),(natLimbs [0x250681,0x70480d0308281e06600a]),(natLimbs [0x1b060140480,0xf0348301c8101a82230c]),(natLimbs [0xa81e868188348,0xb210832008281c8a818d]),(natLimbs [0x1861,0xa8348220580296071809]),(natLimbs [0x8658,0x26060005c0d1660613c9]),(natLimbs [0x6085c1,0x584983601816320613ca]),(natLimbs [0x1,0xa05c120358181e066008]),(natLimbs [0x59865838018,0xb0200558b13e09180c]),(natLimbs [0x1642c85c158498,0x36058062c4f81a07608d])]
private def triD9Page45 : Array Nat := #[(natLimbs [0x1,0xa05c120358381e066088]),(natLimbs [0x1821960d8,0x2606006004f62e06164b]),(natLimbs [0x1842,0x86a0d60d8060a061649]),(natLimbs [0x21,0x960d82606006004f1808]),(natLimbs [0x4f0821a8358,0xa60d801658c81981054c]),0x466832148a159071847,(natLimbs [0x495190528,0x3406801828560907184b]),(natLimbs [0x28c0a0240,0x801c050130320f0220b0,0x120700200061908b1813]),(natLimbs [0x1192088120c8,0x1588b2a86021507418c]),(natLimbs [0x1749,0x60501302a8341c612149]),(natLimbs [0x62464134328,0x340a801828560507184c]),(natLimbs [0x910240,0x801b0320c82207002000,0xf03b071344f217062112]),(natLimbs [0x13c2b2470,0x3c000f03b0713484184b]),(natLimbs [0x2a0841b2581404c8,0x3208812010722d06214e]),(natLimbs [0x21,0xd45d1202805a0d03a040,0x1a010041106a168241d0]),(natLimbs [0xb828848070,0x20085018a519482184c]),(natLimbs [0x494690d22c8,0x4208802146029507188c]),(natLimbs [0x20942608a0e8,0x4021d41d06a942aa08c]),(natLimbs [0x184601268,0x5a0c82230a520507188b]),(natLimbs [0xac8a8070020020c180,0x7074aa214a5c1c82210f]),(natLimbs [0x2502e0a0148,0x4c0481a008529417194c]),(natLimbs [0x43e084228,0x2a050105ea541e830a8b]),(natLimbs [0x2b03c8a2060,0x2a80e2141729484068c]),(natLimbs [0x90160448,0xb2120220c810648a048b]),(natLimbs [0x90230448,0xb2120220c1c2048505cb]),(natLimbs [0x87203809828058,0x18001a0482c1660713cd]),(natLimbs [0x1902c84a0a8160,0x360d80055816301013cd]),(natLimbs [0x1904f0941a04a0,0xb82a05811818258081cd]),(natLimbs [0x1644,0xf0b01584a0a8140460d8,0x18018062da5042096091]),(natLimbs [0x6,0x48700580d83809828058,0x1801800a84f62e071650]),(natLimbs [0x1942c0821a82e0,0x460e00601a56085981cd]),(natLimbs [0x5,0x913c2c0821a82c058120,0x360d806298c81d810550])]
private def triD9Page46 : Array Nat := #[(natLimbs [0x960b825098210,0x88120781a2b60580814d]),(natLimbs [0x320b825098210,0x88120781a2b60d82814d]),(natLimbs [0xac1a03c0d0188,0x1a01800481960807050d]),(natLimbs [0x148210680d01582a058,0x1695832001701c06174f]),(natLimbs [0x4a0841b864090200,0x620c822048081c8b180e]),(natLimbs [0x668,0x260a8160406014170480,0xd06804184aa01cab1811]),(natLimbs [0x4a0ac1a0380d01d8,0x3208190498c01813604e]),(natLimbs [0x6006c1a03685a098,0x2604120158c01c06600e]),(natLimbs [0x1482b2440f0388a20c8,0x2204802a88581e06210f]),(natLimbs [0x5d148210781a05c1,0x20348001c82018a5230e]),(natLimbs [0xa81e86a0d22c8,0x420c822048c81c8a818d]),(natLimbs [0x1842d86a0,0xd019832048223207180b]),0x9607819832305,(natLimbs [0x1742b868148348,0xb210832048c21607188d]),(natLimbs [0x18449868148358,0x560c6004c8123207188d]),(natLimbs [0x87009c0c83c088,0x2c0481c008022c2c190d]),(natLimbs [0x4468340e8,0x240a81406804002c0a8b]),(natLimbs [0xac9122b0320c822070,0x2000f038aa2142c210f]),(natLimbs [0x87009c0c83c088,0x2c0481c00802282c194d]),(natLimbs [0x11601e83a090,0x2a0501a01000482c0acc]),(natLimbs [0xa89622b0320c822070,0x2001404cab2102c214f]),(natLimbs [0x10b4128,0x340e804aa8c0b10aa04a]),(natLimbs [0x10a41683a012,0xb06a8c01c12a050b0b0c]),(natLimbs [0x22c092130,0x320e022a88c2042c228b]),(natLimbs [0x21222885c0c8303f0,0x6080082ac8c2048b81ce]),(natLimbs [0x42d04a0e8,0x4ac12a3281069050b0b]),(natLimbs [0x8680f22c84c0c8380b0,0x6054082ac8c2048581cf]),(natLimbs [0x8a2170,0x320e022a88c2042c210a]),(natLimbs [0x20982104a0d0,0x3a010741a1da302ba04c]),(natLimbs [0x184254690,0xda0c82a008123107180b]),(natLimbs [0xa82002f07c0c838081,0xd210ab01c8c22881184f]),(natLimbs [0x4690,0xd22c8420c81231071809])]
private def triD9Page47 : Array Nat := #[(natLimbs [0x280901a052170320e0,0x2c1c1d13c8c18081210f]),(natLimbs [0x21d45c05a0d03a080,0x2a010ba328a41d06a04e]),(natLimbs [0x681242905a090,0x2a052ba302c01d0ba00d]),(natLimbs [0x780c2288,0x5c08822ac8c22c2c200b]),(natLimbs [0x681242d04a090,0x2a052ba302c01d05a00d]),(natLimbs [0x8750a4168,0x240a81a012aa31040b0b]),(natLimbs [0x1e0308b81c8,0x4208142ac8c2002c214c]),(natLimbs [0x2084128,0x240a81a3107a002b05ca]),(natLimbs [0xa80c21203c088,0x22ac8a2008c22c17068d]),(natLimbs [0x4f03008814852084,0xd03f072288023084034e]),(natLimbs [0x90160448,0xb21201200820708a05cb]),(natLimbs [0x90230448,0xb212012008206485048b]),(natLimbs [0x1a0360,0xb8102582a0760580818a]),(natLimbs [0x1a0360,0xb8100c82a0760d82818a]),(natLimbs [0xb4972448,0xf4050040d020ac2c0a8b]),(natLimbs [0x11039068142450,0x3409014008641d05210d]),(natLimbs [0x20a82104a0d03a080,0x2a028c4142d8b10ba04e]),0x210834ac8c0b51a1107,(natLimbs [0x22405c0c8,0x32808620410c1c8c0a8b]),(natLimbs [0x20a8228300e8240a8,0x1406184142d8b10ba00e]),(natLimbs [0xb01,0x8210824ac8c0b5050e49]),(natLimbs [0x2b82a08a0e8240a8,0x1406184142d8b104a00e]),(natLimbs [0x8240,0x5c08822008c0b22d0a89]),(natLimbs [0x2,0x541c014ac82a012d4148]),(natLimbs [0x8,0x6210004b52b41ca54148]),(natLimbs [0x610388,0xb0148406081c14800b0a]),(natLimbs [0x21860d8,0x8ae2a631860520a604a]),(natLimbs [0x1,0x80522b8a981829808148]),(natLimbs [0x6,0x185b0320f0220b012070,0x202058ac2a028860b50]),(natLimbs [0xbe1860d8,0x8ae2a6958905182828b]),(natLimbs [0xbc1,0x80522b8a98382a056089]),(natLimbs [0x13c1,0x60168340e8240a814068,0x4022a0ae0801d098291])]
private def triD9Page48 : Array Nat := #[(natLimbs [0xc2146098,0x18ae2a6958606183814b]),(natLimbs [0x2146098,0x18ae2a6318906205600a]),(natLimbs [0x1ca0d03a090,0x2a0501a010001d090acc]),(natLimbs [0x1861a2348b2130,0x320f002008204e07218d]),(natLimbs [0x20c008,0x8b42ca04a52101381ca]),(natLimbs [0xac200690b4128,0x3a0100a968204d090b0d]),(natLimbs [0x61a0d03a040,0x1a01008b02d04d0ba08c]),(natLimbs [0x2ba0e8,0x402818b2a50b50404ca]),0x300200a52082a0b46,(natLimbs [0x20a4128,0x3a0100a9505a090b0b4a]),(natLimbs [0x6c1022c0a2108,0x118305a001d2948681cd]),(natLimbs [0x4f06f0,0x12062d0b0a520c2a81ca]),(natLimbs [0x4f4821,0xd069158410b82904a090,0x2a050101d05a0d090b12]),(natLimbs [0x1a4390a41a82a050,0x14152a0b6a501e83410e]),(natLimbs [0x86c088,0x2c04812348920c1a0a8a]),(natLimbs [0x20aa090,0x2a050186105a0d0b0b4a]),(natLimbs [0xae0aa090,0x2a050186105a0d040b4b]),0x848b2108220c2c0507,(natLimbs [0x8,0x6210024b52b41c8c4148]),(natLimbs [0x13c250820b4290,0x88120781a0560609600d]),(natLimbs [0x148422440,0xf20c82204808142d210b]),(natLimbs [0xac2082d0a4220,0x40320781a0560e09608d]),(natLimbs [0x5a8360e8,0x260a81606806002d0acb]),(natLimbs [0x800f60c8,0x1a01800ada50142d608b]),(natLimbs [0x1484f60a8,0x1604800ada50142d60cb]),(natLimbs [0x16a0d83a098,0x2a0581a01800102b0b4c]),(natLimbs [0x13c4206805a0d8,0x3058146302b05407604d]),(natLimbs [0x1a20e8,0x26082b0598c0142d600a]),(natLimbs [0x18437868172348,0xb210832020520a07218d]),(natLimbs [0x202188,0x12022d296052088481ca]),(natLimbs [0x620dc0f01c8,0x3600052042d0aca5230c]),(natLimbs [0x21860d8,0x8ae2a6318681c14604a])]
private def triD9Page49 : Array Nat := #[(natLimbs [0x1,0x80522b8a98181d808148]),(natLimbs [0x1,0x80522b8a98381d828148]),(natLimbs [0x2146098,0x18ae2a695860620560ca]),(natLimbs [0x2470320f0,0x220b01207002002b0b0b]),(natLimbs [0x208a0d03a040,0x1a01008b02d0510ba08c]),(natLimbs [0xae08a0d0,0x3a01000b62ca080e050b]),(natLimbs [0x8270,0x202818b4a50b02a0509]),0x842052b2942d1746,(natLimbs [0x2b42a08a0902a050,0x1a012a4142d8b104a0ce]),(natLimbs [0x218270,0x1206008b4862942a068a]),(natLimbs [0x220840,0xe22c842048307086058a]),(natLimbs [0x240881,0x92248620c8105884068a]),(natLimbs [0xae0b020078120,0x360d808a98c0b20a604d]),(natLimbs [0x941a0620b8260,0x68122a8b58181d80828d]),(natLimbs [0x2c8260660e0,0x6022d6961881d820a8c]),(natLimbs [0xb2098198,0x2805818b5a50a98381cb]),(natLimbs [0xb02b82e0981a0,0x48b40c8a9838298281cd]),(natLimbs [0x8720360e0,0x260a01606006002c0a8b]),(natLimbs [0x2b86a0b8118,0x38018060a2a6942c828c]),(natLimbs [0xae0b8118,0x2805818a9a50b01860cb]),(natLimbs [0x2d0b2188260,0x680d836018c81d810a8c]),(natLimbs [0xac0d82d0a81e0,0x48b2090b58181606600d]),(natLimbs [0xd0320b42a0,0x48b20981e0560d82818c]),(natLimbs [0xf60e8,0x6002b019a50142d608a]),(natLimbs [0x1a,0x560981014170ac2d60c8]),(natLimbs [0x160128360e8,0x260a81606806002d0acc]),(natLimbs [0x1082ba0d8,0x3058066301a015810b4b]),(natLimbs [0x2,0xb608160358c0b4050dc8]),(natLimbs [0x1484f2188,0x320a2d232052048481cb]),(natLimbs [0x720aa0d03a0902a050,0x1a01008a82b01d09820f]),(natLimbs [0x9982f0320f022088,0x1c00800762b0aa07218e]),(natLimbs [0x13c200690b82904a0d0,0x3a0105a3281049090b0f])]
private def triD9Page50 : Array Nat := #[(natLimbs [0x1860a4128340e8200a8,0xa310504a2c0b50ba04f]),(natLimbs [0x6,0x18680e2348b02884c0c8,0x3c1460020812308681d0]),(natLimbs [0x13f0,0x320e2d0b08c2042a81c9]),(natLimbs [0x28,0x340e80402810510b0b48]),(natLimbs [0xae8,0x340e80402810b40e0509]),0x30320c8c2042a0b46,(natLimbs [0x2,0xb4801a8410b82904a090,0x2a061e41680a31090b10]),(natLimbs [0x6106a0aa0902a050,0x18b02d8790542c07a00e]),(natLimbs [0xae0aa0e8240a8,0x14061e4142d8b104a00d]),(natLimbs [0x1841022c84c088,0x2c1418200082308681cd]),(natLimbs [0xad0aa090,0x2a05014a905a01040b4b]),0x87022088c2002a0b47,(natLimbs [0x13c1a42d0,0xa4150440412a0d090b0b]),(natLimbs [0x600a81a0490,0xb4122c0b50101d0aa0cc]),(natLimbs [0x741022c8,0x48b42c2a883c048a81cb]),(natLimbs [0x4d0,0xa41504441070310b0809]),(natLimbs [0xad0,0xb4210447507030154149]),0xa813429050302d4107,(natLimbs [0xa82122e0,0x52121320c8ac0486048b]),(natLimbs [0x13c0e2248,0x68161322883c040f048b]),(natLimbs [0x21081094190,0x404e8a441070310ba0cc]),(natLimbs [0xa80d2248,0x68161320c8ac048b048b]),(natLimbs [0x600ac8,0xa216042108322f010b0a]),(natLimbs [0xac0d2248,0x6210aa22c83c048a048b]),(natLimbs [0x4f82e0,0x4408136298303209048a]),(natLimbs [0x4f04e0a4220,0x68140462c0c81e09494c]),(natLimbs [0x13e0,0xb42206812070320904c9]),(natLimbs [0x1,0x382809814030301a13c8]),(natLimbs [0x1801804e0,0x94220681607805830a8b]),(natLimbs [0x2a04d0,0xb821040b62c03283428a]),(natLimbs [0xa82122e0,0x92122d21883c048a048b]),(natLimbs [0xac8,0xa824850b22d0970122c9])]
private def triD9Page51 : Array Nat := #[(natLimbs [0xad0b4210,0x4056864750703283414b]),(natLimbs [0x2a04d0,0xa821050b62c03104a0ca]),(natLimbs [0xa82122a0,0x92162d21883c0484068b]),0xd02c892180204e0c1948,(natLimbs [0xb50,0x9821084180c41d0404c9]),0x848b2130120c2c04c7,(natLimbs [0x4f0ac0,0xe22486c04830680f04ca]),(natLimbs [0x6082c8,0x92188520c848308a048a]),(natLimbs [0x2a82c8,0xa2248521083c0486068a]),(natLimbs [0xb40e0360,0xb810136298303206048b]),(natLimbs [0x1802,0xd04e0a8140c06a060389]),0x15826060301a0ac6,(natLimbs [0x119a0d03a090,0x2a0501a01000b42a418c]),(natLimbs [0x2,0xa86a130410d42e054128,0x340e8042a81a31060b50]),(natLimbs [0x4f04205a0d03a021,0x342a2da302c4128181ce]),(natLimbs [0x4f22c84c0c8,0x306b0a04c812248c0b0c]),(natLimbs [0xaa05a0d03a022,0xd0b21342a8c42e8181cd]),0x3b0320c8c2042b0b07,(natLimbs [0xa904a0d0,0x3a012b42a8c0b10ba04b]),(natLimbs [0x184100350b81504a090,0x2a050aa028c075060b4f]),(natLimbs [0x4,0xf074088150500e8240a8,0x18b42ca310a4128081d0]),(natLimbs [0x4,0xf2801b8408b01484c088,0x2c285901c80230890b10]),(natLimbs [0x6101f0,0x220a2c0b48c0ac80820a]),(natLimbs [0x28,0x240a81a30180b104a008]),0x302208802302b0b06,(natLimbs [0xaa8,0x240a81a302c0610ba009]),(natLimbs [0x4f0848,0xb0208405081c28800b4a]),(natLimbs [0x8,0xb224004b12a428a54208]),(natLimbs [0x2,0x5428014b082a012a4208]),(natLimbs [0x610940d82e0741e0,0x54160482a0860580818e]),(natLimbs [0x7e8360e8,0x260a81606806002c0a8b]),(natLimbs [0x12810a0d8,0x32082a07d8c0282c604b])]
private def triD9Page52 : Array Nat := #[(natLimbs [0x18441a09820a81,0xf0618c0400a05c08600d]),(natLimbs [0x2a0360b81d078150,0x58100c8220a60d82818e]),(natLimbs [0x1284187c1,0xb20c82204800a82c22cb]),(natLimbs [0x7e8,0x3a0a81a000b1842a0b09]),(natLimbs [0x6160c8,0x1a01800a9a50282c608a]),(natLimbs [0x6c0d60a8,0x1604800a9a50282c60cb]),(natLimbs [0x13c8,0xb20c818aa0a230890b09]),(natLimbs [0x4a120100288,0x2a042c2002a020a5230c]),(natLimbs [0xb0a226c9,0x54050040d020a82d0acb]),(natLimbs [0x1203d47c1b0548,0x3208812010a22c89420d]),(natLimbs [0x2,0xd22c804a8a50b10a1ac8]),(natLimbs [0xa91b81e83a06804012,0xb4110aa26a50b10ba08f]),(natLimbs [0xe81a0,0x1c00808b0892942b040a]),(natLimbs [0x207a0902a050,0x1a00008b42c06104a0cc]),(natLimbs [0x2a81e8240a8,0x1406808b42c0610ba0cc]),(natLimbs [0x81b0,0x1206808b0a50b42b0609]),(natLimbs [0x8,0xb224024b12a4288c4208]),0x388b210832082d0607,(natLimbs [0x1,0xa8b62c8a9818218081c8]),0x609818b62c0a98381c7,(natLimbs [0x1,0x8b62c8a98381d828208]),(natLimbs [0xb58,0xc60d808b21881d810a89]),(natLimbs [0x46605a0d03a0902a050,0x1a01000222b0a82d418f]),(natLimbs [0x7204c0c83c0882c048,0x1c00808a82b01c89820f]),(natLimbs [0x28b0320f0,0x220b01207002002b0b0b]),(natLimbs [0x618691,0x7848104350b81504a0d0,0x3a01000210aa09060b52]),(natLimbs [0x590680e22c052108,0xc2812a040729489820e]),(natLimbs [0x1840f01f0,0x2022c0b4a50ac82820b]),(natLimbs [0x1210410941283a010,0x4292ba942ca090b81ce]),(natLimbs [0x2605a0d0,0x3a01008510aa09040b0b]),(natLimbs [0x2120,0x1c0080280862942b0409]),(natLimbs [0xaa05a0d0,0x3a01008510aa090b0b0b])]
private def triD9Page53 : Array Nat := #[(natLimbs [0x2a0400d42d04a0a8,0x140683022a5079060b4e]),(natLimbs [0x4fa0902a050,0x10022d0b01ea0d0481cc]),(natLimbs [0x13ca08408b2130,0x220b012048301c18224d]),(natLimbs [0x3407c048,0x18b02d2948b07883820b]),(natLimbs [0xaa8240a8,0x1a00108b41e0b10ba0cb]),(natLimbs [0x2054168,0x2a0501a950aa0d040b0a]),0x301204a520c2b0b06,(natLimbs [0x24064140448,0xb2101cc208320489060c]),(natLimbs [0x20070110348,0x921816c288120c8b07cc]),0xa3009a012a0b2814287,(natLimbs [0x81e05a0d0300a8,0x8510aa302c8b40ea04d]),(natLimbs [0x220,0x6c0c832048c0b62c0ac9]),0x22c834a88c0b10a11c7,(natLimbs [0x13e8,0xc01a802252a4210aa049]),(natLimbs [0x2a81e05a0d03a0a8,0x8510aa322d0b10ba04e]),(natLimbs [0x11,0x268142a8c4aa800b08]),(natLimbs [0x20781505a0c03a090,0x2a068c4282c8b504a00e]),(natLimbs [0x2084c088,0x22348906b08230800acb]),(natLimbs [0x11,0x22c820b0182312a0f08]),(natLimbs [0x4f0a8a00551,0x1a81a010aa3089420c]),(natLimbs [0xa8250820b4160,0x48b60881a0a60580824d]),(natLimbs [0xa81,0x60c1f0258c0282c1209]),(natLimbs [0x418,0x207c090298c0a82c0f49]),(natLimbs [0x2082e084160,0x48b6060b20a60d82824c]),(natLimbs [0x1f0268360e8,0x260a81606806002c0a8c]),(natLimbs [0x1a,0x560d80028150a82c6088]),(natLimbs [0x1b60a8,0x16042a025a50282c60ca]),(natLimbs [0x3d0388,0xb2022a2960820889828a]),(natLimbs [0x61104a106e182248,0x620c812020820a0a22ce]),(natLimbs [0x1841704c0d42d0,0xa0210541102a01060b4d]),(natLimbs [0x1642b42d0,0x4000088b42c0950581cb]),(natLimbs [0x6c1722c8,0x40b62c2a80c01f02228b])]
private def triD9Page54 : Array Nat := #[(natLimbs [0x2a0541,0x342d048b42c0950a81ca]),0x2b42d040942c4146,(natLimbs [0x2,0xa04d0a41601095040b08]),0x13429050942c42c6,(natLimbs [0x138290,0x78151a05e0809580184a]),(natLimbs [0xad0,0xb81d040b22d096804149]),(natLimbs [0xa81342a0,0x74162d42102a0104080b]),(natLimbs [0x2a0848,0xb818840b62c0308ac08a]),(natLimbs [0xac8a2148,0x423489c201a0330222cb]),(natLimbs [0x2a0848,0xa818850b62c03302210a]),(natLimbs [0xa81342e0,0x74122d42102a010a054b]),(natLimbs [0x842005c8,0xb8148484c8a2002dc08b]),(natLimbs [0x2a05c8921a0,0x506b0884c8a0308bc08c]),(natLimbs [0xd2248,0x6816130388a03302134a]),(natLimbs [0xb021426074190,0x4a0c13a29084090ba00d]),(natLimbs [0x2b0548a2160,0x42101ac200c22c89c08c]),(natLimbs [0x2b05c892188,0x406b082a88b03302228c]),(natLimbs [0x2c03a0b81a0,0x404d8a8b60809609600c]),(natLimbs [0x2c04e0a41e0,0x50398b46a0809609600c]),(natLimbs [0x601504e0,0x941e0646a088082a600b]),(natLimbs [0x20a2130,0x320c2c2148123065054a]),0x22c822aca5230aa8547,(natLimbs [0x108a0d0,0x3a01004b107a042a054a]),(natLimbs [0x2b22b0320c8,0x12a885c1c1023015210c]),(natLimbs [0x600420b21404c0c8,0x30b0092300a13c81190e]),(natLimbs [0x2a22b0320f0,0x7040ab2108c20485054c]),(natLimbs [0x741722f0,0x92102c024aa20081190b]),(natLimbs [0xb02,0xb22885204800808b0689]),(natLimbs [0xb02,0xb22c8420480054850489]),(natLimbs [0x348a2142,0xac1c100b0072048013cb]),(natLimbs [0x20,0x360e00602090ad8181c8]),(natLimbs [0x20,0x260a01606070ad808248])]
private def triD9Page55 : Array Nat := #[(natLimbs [0x4f06a0,0xb810258160760580824a]),(natLimbs [0x2b0680,0xc82e048260560d8281ca]),(natLimbs [0x2a0941,0x282a05826046058081ca]),(natLimbs [0x5904a0,0xa8140c8120760d82824a]),(natLimbs [0x761a848912148,0x320881202072282c210d]),(natLimbs [0x8708420c8,0x2200102ac8a0b08b81cb]),(natLimbs [0x21a258102108,0x3208812020722c2c214c]),(natLimbs [0x8708420c8,0x2204802a88b81c2c228b]),(natLimbs [0x8688,0xb210802082c2948581c9]),(natLimbs [0x2122288,0x520281080aa2942c210a]),(natLimbs [0x21a22c8,0x420281054aa2942c228a]),(natLimbs [0x8488,0xa21480a06072942c22c9]),(natLimbs [0x4d81485c008,0xb307a048a29415210c]),(natLimbs [0x104a0d0,0x3a01004b107a082b054a]),(natLimbs [0x1842a21201c008,0x2ac8ac1c102948b054d]),(natLimbs [0x4307016042130,0x2002c01ca522c82164d]),(natLimbs [0x1802b21201c008,0xc1c102a88b2948a054d]),(natLimbs [0x748,0xa2148181c83294840b09]),(natLimbs [0x408,0xb2108181c832948a0b09]),(natLimbs [0xaa0b8102,0x58160981e2c60580828b]),(natLimbs [0x2448,0x320881200070b0592109]),(natLimbs [0x861104210660e0,0x60207816096942a608d]),(natLimbs [0x20260a0,0x160605826078b1830a8a]),(natLimbs [0xa80c82e0,0x48160981e2c60d82828b]),(natLimbs [0x20580d8,0x3801808b2076042a080a]),(natLimbs [0x2058098,0x2805818b2096002a068a]),(natLimbs [0x8708420c8,0x2204802ac8a0b20722cb]),(natLimbs [0xac2582a0,0x58120981e2c6058082cb]),(natLimbs [0x2588,0x320881200070b04f2149]),(natLimbs [0xae0a8140,0xc8120981e2c60d8282cb]),(natLimbs [0x8708420c8,0x2204802a88b81c2c228b]),(natLimbs [0x2122288,0x520207208aa2942c210a])]
private def triD9Page56 : Array Nat := #[(natLimbs [0x21a22c8,0x420207208aa2942c228a]),(natLimbs [0x8b22b0,0x7440a5230aa2ac82204a]),(natLimbs [0xa0168,0x340e80401090aa8241ca]),(natLimbs [0x1841082805c008,0x1c2c210a516482194d]),(natLimbs [0x42106a0d0,0x3a0100425074b2820a8b]),(natLimbs [0x2b22a01c008,0xc1c1d2a88529484080c]),(natLimbs [0x20b2170,0x2002ca048429464054a]),(natLimbs [0x2a22a01c008,0x2ac84c1c1d29485080c]),(natLimbs [0x24074160448,0xb21019c24832048a048c]),(natLimbs [0x2307c160448,0xa2140dc248120c8b070c]),(natLimbs [0x1861,0xa8360b02a0480d836080,0x2601851818c81d818191]),(natLimbs [0x68170480d82e0,0xa816040960760580818d]),(natLimbs [0x1861a8360b024068120,0x360c018018081d82180f]),(natLimbs [0x68170480d82e0,0xa816040320760d82818d]),(natLimbs [0x1861,0xa8360b02a0480d836040,0x180180181856081d8191]),(natLimbs [0x1861a8360b8120,0x360c026018163207180d]),(natLimbs [0x2122288,0x520e07204ab2302c22ca]),(natLimbs [0x21a22c8,0x420e07204ab2302c214a]),(natLimbs [0x610b62,0x35826058c60206164a]),(natLimbs [0x2,0x5c1503581826066008]),(natLimbs [0x4f8800d6298,0x2605801658369606048c]),(natLimbs [0x608658,0x3609816004f62e06164a]),(natLimbs [0x185a,0x5081836020d60a061649]),0x86583609816004f1807,(natLimbs [0x13c208358,0xa60d801658c81981054b]),(natLimbs [0x8708,0x320881200090b08b1909]),(natLimbs [0x2448a20c8,0x2204802a88581c2c210b]),(natLimbs [0x8708,0x320881200090b08a1949]),(natLimbs [0x2588a20c8,0x2204802ac840b207214b]),(natLimbs [0x21a22c0,0x9210832048c0b08a81ca]),(natLimbs [0x2122288,0x520c812ac8b2302c080a]),(natLimbs [0x21a22c8,0x420c812ac852302c054a])]
private def triD9Page57 : Array Nat := #[(natLimbs [0x8488,0xa214832042c2308481c9]),(natLimbs [0x4860881904a0d0,0x3a010787509a302ba04d]),(natLimbs [0x1842a2130320f0,0x7074ab2288c2048b080d]),(natLimbs [0x30781485c0c8,0x30b01d01c8c2288113cc]),(natLimbs [0xa0168,0x340e80401070ae81424a]),(natLimbs [0x1802b2130320c8,0x12a88bc1c1d2308a080d]),(natLimbs [0x15c2081084c0c8,0x30b3072308b20485054d]),(natLimbs [0x748,0xa21482202072308b0b09]),(natLimbs [0x408,0xb2108281c80230850b09]),(natLimbs [0x240581,0x122c84208800708a054a]),(natLimbs [0x23058110408,0xa21419c24802088b068c]),(natLimbs [0x2a82104a0d03a0a8,0x4012b4282d8b10ba04e]),(natLimbs [0x209c0c8,0x38b40e2188c0ac81194a]),0x11a20457230490b46,(natLimbs [0x184a186015224860170,0x320c57c1c812308b0a8f]),(natLimbs [0xb4180390941a8,0x340e8002a8c4128115cd]),(natLimbs [0x1503b0,0x320e2a0ac8c0b081828a]),0x30320c812302c0a86,(natLimbs [0x2a82283a090,0x2a05018b02d0610ba00c]),(natLimbs [0x209c088,0x22022d2188c22c18068a]),(natLimbs [0x10e02608a0c03a090,0x2a05070628c8b104a00e]),(natLimbs [0x184142248,0x6c08822008c0488b0a8b]),(natLimbs [0x62144390941a8,0x240a81a0012a3104814d]),(natLimbs [0x170,0x2208808a82b230860489]),(natLimbs [0x2270,0x2208a1210802302c0609]),(natLimbs [0x6,0x108089218812001a0ac8]),(natLimbs [0x8,0xb41c860012d2952a15c8]),(natLimbs [0x6,0x10388b210812002c0608]),(natLimbs [0x1861a2348b2130320f0,0x2030a04c082088681cf]),(natLimbs [0x200690b81504a0e8,0x4021342aa5a0909820e]),(natLimbs [0x610aa05a0d03a010,0x8b02d84d0aa090b820e]),(natLimbs [0x78168340c01a010,0x42a138b02da0904820e])]
private def triD9Page58 : Array Nat := #[(natLimbs [0xa1227002030,0xa04c08a042c2948b81cc]),(natLimbs [0x410b4128,0x3a01004aaa50b282428b]),(natLimbs [0xa904a0d0,0x3a01004ad0aa090b0b4b]),0x3b00200a52082b0b47,(natLimbs [0x1401884c00800208,0xe22c070430729482180e]),0x1180a82f2952d15c6,(natLimbs [0x6c1022c84c048,0x115f0a02280294860b4d]),(natLimbs [0xa92006a1042d0,0x4a0902a0501a0d0915cd]),(natLimbs [0x282a050,0x10b62c06aa54128315ca]),(natLimbs [0xaa8,0x240a81406830610b0b49]),(natLimbs [0x28,0x240a8140683061040b48]),0x301204a520c2b0b46,(natLimbs [0x2204c048,0x18a80722ca520c2c180b]),0x12d0ac302942a15c6,(natLimbs [0x848,0xb0208401c832082c1809]),0x10a0092d2312a41c6,0xd22407218832082b1948,(natLimbs [0x8,0xb41c860092d2312a15c8]),(natLimbs [0x10880d8,0x38018044207606090a8a]),(natLimbs [0xe0260a0,0x16052b0a81260209414b]),(natLimbs [0x10881a0,0x26098163207602090a8a]),(natLimbs [0xa82082d084160,0x40960781a0a60609600d]),(natLimbs [0x4210580d836060,0x6011081c2a4ae09608d]),(natLimbs [0x1088190560a016058,0x1a581c2a4ae0960ce]),(natLimbs [0xbc200320b4210,0x58120a81a0760e09608d]),(natLimbs [0x1ca0d83a098,0x2a0581a018002c2a0b4c]),(natLimbs [0x6881a018,0x700a6942a05407608b]),(natLimbs [0x1b82a0698,0x2a0581061a50282d60cb]),(natLimbs [0x4220360c018018,0x476074ac2a60a09414d]),(natLimbs [0x1828058,0x14ac2a061a58258315ca]),(natLimbs [0x20,0x260a016058306a090a88]),(natLimbs [0x728360e8,0x260a81606806002d0a8b])]
private def triD9Page59 : Array Nat := #[(natLimbs [0x12820a0d8,0x3209800a98c0282d604b]),(natLimbs [0x1b20e8,0x2609810a98c0282d600a]),(natLimbs [0x10560c038098,0x2805814ac2a06a09600c]),(natLimbs [0x1b84a8701,0xb20c82204808282d22cb]),(natLimbs [0xb42b82e0981a0,0x48b0258a98182980820d]),(natLimbs [0x60100320b8260,0x68122c8a98382982820d]),(natLimbs [0x18425086094220,0x68ae0a812076058082cd]),(natLimbs [0xb421032094220,0x68ae0a8120760d8282cd]),(natLimbs [0x610ca806002,0xd0700b6941801c2a608c]),(natLimbs [0xcc2d0618,0x2a058102da501c2a60cb]),(natLimbs [0x1858,0xc60d8002c2d0a8071289]),(natLimbs [0x1858,0xc6098101c1b0b42a6009]),(natLimbs [0x610961a05c8d22c8,0x420c812020a20a07218e]),(natLimbs [0x1881b05c8,0x30b4810a80a01c8ca08b]),(natLimbs [0x184252841b8608,0x921883202072088b828d]),(natLimbs [0x2640,0x740d02405000b02b13c9]),(natLimbs [0x124300bc990610,0x3409014008b41d0a218d]),(natLimbs [0x2,0xa4840982205a0e81a010,0x8510a41ea58b10ba090]),(natLimbs [0x400bc00802808,0x62100a0530aa04a5194d]),0x11a0b42f2952a15c6,(natLimbs [0x2088168340e8,0x402144282d8b00ea08c]),(natLimbs [0x184a18608921b0320f0,0x203070400520a0a22cf]),(natLimbs [0x180390982106a0e8,0x4021d41ea5a0904814e]),(natLimbs [0x23408c1c84c008,0x1c1d2082b29486828d]),0x8300200a52082c0a87,(natLimbs [0x20901f0,0x12062d218a50ac83194a]),0x4a8a50b43015c5,(natLimbs [0x20881505a0a814068,0x2a54282d8b104a0ce]),(natLimbs [0x500d22486c048,0x115f07016802948b828d]),(natLimbs [0xb4188510e4250,0x6a0902a0501a0d0415cd]),0xc0481a00a5068860a87,(natLimbs [0x2007c110348,0x921816c288120c8b070c])]
private def triD9Page60 : Array Nat := #[(natLimbs [0x220841f0388,0xb21016c288120c86070c]),(natLimbs [0x2a86a0b8120,0x360d816022b6302c050c]),(natLimbs [0xaa0b8120,0x2609818ad8c0b205600b]),(natLimbs [0xb02a82e0981a0,0x48b4258ad818158081cd]),(natLimbs [0x68140320b8260,0x68122b8b58381d82814d]),(natLimbs [0x6a0b8118,0x2805818ada50b20560cb]),(natLimbs [0x610b60880d836012,0xb0a98c8b20760606414e]),(natLimbs [0xb50880d8,0x38018044207606060a8b]),(natLimbs [0x61061838098,0x2805814ac120aa06600c]),(natLimbs [0x610940d82e088150,0x58122c81e0a60580818e]),(natLimbs [0x2d4210580d836060,0x6011081d2b0aa06608e]),(natLimbs [0x2a0340c82e088150,0x58122c81e0a60d82818e]),(natLimbs [0x1c01a8360e8,0x260a81606806002d0a8c]),(natLimbs [0x610c81aa018,0x7006029a50a82d608c]),(natLimbs [0x330a98,0x2a0581035a50282d60ca]),(natLimbs [0x610b50880d838018,0x4ac2a4760760a06414e]),(natLimbs [0xb60880d8,0x3801808b20760a060a8b]),(natLimbs [0xb60,0x260a01605830a80d0689]),(natLimbs [0x1ca0d83a098,0x2a0581a01800182d0a8c]),(natLimbs [0x1844aa0d8,0x36002a0198c0282d604b]),(natLimbs [0x6106e826098,0x10a8186300702817600c]),(natLimbs [0x2d8210580d8360a0,0x6022c81d2b0aa06604e]),(natLimbs [0xb5058098,0x2805814ac2a6000d068b]),(natLimbs [0x2d03a098210881a0,0x54142582a0760580810e]),(natLimbs [0x2f0380c826084220,0x68150582a0760e04608e]),(natLimbs [0x6206081a018,0x71a501c2d03c0a608c]),(natLimbs [0x18c2d0618,0x2a0581069a501c2a60cb]),(natLimbs [0xea0d8,0x3209800b58c01c2a604a]),(natLimbs [0x1720e8,0x2609810b58c01c2a600a]),(natLimbs [0x18c622641,0x720c822048081c2a218b]),(natLimbs [0x6e18c2d0681,0x82082a2000aa0407294c]),(natLimbs [0x1b861284208608,0x921883206072308b828d])]
private def triD9Page61 : Array Nat := #[(natLimbs [0x18c618680e2348,0xb210832060a2308681cd]),(natLimbs [0x1848,0x620a2d2320a2008b81c9]),(natLimbs [0x621848,0xb20a2a2320720086828a]),(natLimbs [0x21860d8,0x8ae2a631860520a604a]),(natLimbs [0x1,0x80522b8a981829808148]),(natLimbs [0x8580aa0d03a0a814068,0x4022b0aa080bd09814f]),(natLimbs [0x5805c0c83c0b012070,0x2022a0ae070bc86828f]),(natLimbs [0x2146098,0x18ae2a6318906205600a]),(natLimbs [0x111a0d03a090,0x2a0501a01008142d410c]),(natLimbs [0x1ca0d03a090,0x2a0501a010001d090a8c]),(natLimbs [0x2a0801a42d0,0x4a0d03a028ca050915cc]),(natLimbs [0x1842a485064128340e8,0x4ad0aa042da310b820f]),(natLimbs [0x2003f0,0x320e2d0b08c0ac8181ca]),(natLimbs [0x1861a0388d22c082130,0x320c57c28812308681cf]),(natLimbs [0xad0b024064128,0x340e804aa8c0502ca04d]),(natLimbs [0xaa05a0d0,0x3a01008510aa050b0b4b]),0x30320c8c2042d0ac6,(natLimbs [0x205a0d0,0x3a01008510aa040e0b4a]),0x460572302a1245,(natLimbs [0x204c0c8,0x38a82022c8c0b081180a]),(natLimbs [0x4801a8410b4128,0x240a81a0007a3109078d]),(natLimbs [0x6106a83a090,0x2a05018b01e0b50ba00c]),(natLimbs [0x8c088,0x28b42c2008b0788c81ca]),(natLimbs [0x20800e8240a8,0x14062c0b68001d04078c]),(natLimbs [0x1841022c8,0x4c08822008c21a07060b]),(natLimbs [0x2b42c0901904a090,0x2a052aa311042a800b0e]),(natLimbs [0x2130,0x22088d224802302b0689]),(natLimbs [0x2054168,0x240a81a310aa01040b4a]),(natLimbs [0x204c088,0x22022a22c8c2181a060a]),(natLimbs [0x22064110408,0x921816c28802088b068c]),(natLimbs [0x240881,0x122c842008207086060a]),(natLimbs [0x5903a0b4220,0x6016046282581e09430c])]
private def triD9Page62 : Array Nat := #[(natLimbs [0x5982a0,0x54040e62c2506a09430a]),(natLimbs [0x60158260,0x660c0f62d8080a0a068b]),(natLimbs [0xb4170520,0xa8140f62d8009606068b]),(natLimbs [0x164120390,0xb429054110201e80424b]),(natLimbs [0x1203d0b4102,0xd8b0074ad02a0105820c]),(natLimbs [0x1642b0741022c8,0x40222d0b080c088581cd]),(natLimbs [0x3d0b0190,0x54111d41d02a010a054b]),0xac0f42d040942d4147,(natLimbs [0x2a4290,0x84151041d02a0104080a]),(natLimbs [0x1842103d0,0x9821064110740a800acb]),(natLimbs [0x2a05c8,0x9218842ac8a0308b068a]),(natLimbs [0x610a88,0xb814852108022b020b0a]),(natLimbs [0x2b05c8,0x921a0483c8b0308a068a]),(natLimbs [0x2b0608,0xa2160483c8b03086068a]),(natLimbs [0x164142240,0x821a0483c8b03085048b]),(natLimbs [0x6022c8,0x40b62c2a82501f01228a]),(natLimbs [0x6005c0e0350,0xb429054128340607418c]),(natLimbs [0x2b0540,0xf42d048b42c0310581ca]),(natLimbs [0x2b0781,0x722c848b02d09485c04a]),0xf42d040302c4286,(natLimbs [0x2,0xb03d0b41202031050b08]),0x2a429050302c4106,(natLimbs [0x20b22e0a22a0,0x9426084220741e052152,0x52960641a04211816014]),(natLimbs [0x20b22e0a22a0,0x9426084220741e052150,0xc2320641a04211836094]),(natLimbs [0x12,0x503e85404816011905c0,0xd1846021507a11824190]),(natLimbs [0x13c3,0xc074104230360d826070,0x6000f03907214844b11]),(natLimbs [0x188a,0x50801dc0d83207006030,0x70384f13706215822111]),(natLimbs [0x611804f1358,0x3609816010721506210c]),(natLimbs [0x1062110,0x2201836051c25919244a]),(natLimbs [0x1284,0x90390c60d02464172328,0x51886118107a11814191]),(natLimbs [0x1,0x50408cc0d8320b006030,0x703c4f13706215812110]),(natLimbs [0x15e15826062aca,0xa418152288c29485448d])]
private def triD9Page63 : Array Nat := #[(natLimbs [0x21542c8,0xb8288a8210881e052150,0x421082201072948c4352]),(natLimbs [0x1886107a8ca0e8,0x2acaa41c8a41a81158d]),(natLimbs [0x22d04a0c8,0x2a011aa310641caba04b]),(natLimbs [0x1841e4690,0xd22812a150629507230b]),(natLimbs [0x22e0a22a0981885a0a0,0x2855066102b4111a230f]),(natLimbs [0x2,0xa61283a0882a00611828,0xc2ac844690d41d06a050]),(natLimbs [0x21504c0e83c0a8,0x260b01a0581c028005c0,0xd8260721056822061315]),(natLimbs [0x1a05c120352,0x52960981d8182206600c]),(natLimbs [0x6,0x42d0421303a0d83c0a8,0x260b01a0581c02806008,0xb826074144c822061598]),(natLimbs [0x10b2290941904c0e8,0x3a0982a0581c02801641,0xa0501304865822072156]),(natLimbs [0x19c654250,0x6c0e8360d02c0280600a,0xb164aa2298181e082153]),(natLimbs [0x10b22e0a22a0,0x54108460c83c0a8260a8,0x16050c0490d822076014]),(natLimbs [0x681,0x22a094260641a0520c8,0x28a9250498081e086051]),(natLimbs [0x42c8b8148,0x52128260b01a05816010,0xa92581e8a821834353]),(natLimbs [0x68102308,0xa82509819068148540c8,0x36062a43180822076093]),(natLimbs [0x10b2290941884c0e8,0x360e8260a8160700a018,0x1641404c2a822072156]),(natLimbs [0x20,0x94260641b03a0d834048,0x1c02806020860a072a90]),(natLimbs [0x1942a0688,0xa4250640e8260a816045,0x92ac1404c18820122153]),(natLimbs [0x10b22e0a22a094260,0x641a052150421303a0d8,0x340b00a0180042076056]),(natLimbs [0x8b4290941905c0e8,0x3a0982a0581c028013c1,0xa0480f03864822072116]),(natLimbs [0x20,0x94260641b03a0d834088,0x2c028060208606072ad0]),(natLimbs [0x1902,0xb0490941a8260a816044,0xf2a80f430218201a2111]),(natLimbs [0xa,0x50741222e094260641a0,0x42122b49580822076050]),(natLimbs [0x82c8b4288a819064148,0x581084c0e8360d814070,0xa01800b515822076097]),(natLimbs [0x1,0xd0488b82509819068108,0x48ad0c23183822076090]),(natLimbs [0x1910,0x941b03a0d83c02806004,0xf128aa2ad82822072111]),(natLimbs [0x20b22d0a22a094260,0x64190521604a0982c068,0x1604804941a04a0860d6]),(natLimbs [0x8b4290941885c0e8,0x360e8260a8160700a018,0x13c0f0382b822072116]),(natLimbs [0x4288a825098190,0x6414858108440f02a098,0x2a05814328b820126015]),(natLimbs [0x20b22e094260,0x84220741e05216042112,0x52960a22a06419816014]),(natLimbs [0xb525a0d012068,0x6002c4646141d82180d]),(natLimbs [0xb42c49582a0581400a,0x50786105c2160d07180f])]
private def triD9Page64 : Array Nat := #[(natLimbs [0x881f2581,0x62460b4188440c834088,0x222d80045814711928d3]),(natLimbs [0xb42c4328360d02a004,0x9464611884a60507180f]),(natLimbs [0xb42c43103a09826041,0x8230610341b60107180f]),(natLimbs [0x3b03a0c81c028,0x688404a821362c24cd]),(natLimbs [0x6484c120390b22d8,0x32052a2a90da0a07230e]),(natLimbs [0x9342c8,0xb21303a0d8320700a018,0x1342d04d0aa08648b12]),(natLimbs [0x6442c84c0e8360f0,0xa01801348ba0a2c24ce]),(natLimbs [0xec0e8360e0,0x1c02806004da08648b0c]),(natLimbs [0x4d06a09426084190,0x5214814a8aa29607230e]),(natLimbs [0x15c1e04e062aca,0xa8549441885a088c448d]),(natLimbs [0x8550,0xb22e0a22a08422078148,0x54108460d07232824351]),(natLimbs [0x2,0xd0ae1522e8a21683a068,0x13180a94aa41d06a090]),(natLimbs [0x610b50b2128,0x3a0180a95072a906a08c]),(natLimbs [0x1842d4681,0x24340640e8223107180b]),(natLimbs [0x10,0xb22e0981a05215042118,0x340e1541a8a232824690]),(natLimbs [0x5526e1a4288a8250,0x981906414852128260b0,0x1a058189412a0e071356]),(natLimbs [0x21b26e1,0xa048104288a825098190,0x641485208a581e086052]),(natLimbs [0x551341a0610a8260,0x64190521682c06810b62,0x50741022a08a0e0726d6]),(natLimbs [0x1,0x28250981906a0982c068,0x16062515c8ba0e0726d0]),(natLimbs [0xe49b06c1842a0,0x94260641885a0982c068,0x1604578948aa0e071355]),(natLimbs [0x15c1,0xd06a1222e09426064190,0x4211024ae8381c106051]),(natLimbs [0x22a0680,0xd22a056041281e06600a]),(natLimbs [0x1241e061826046,0x105c0d22a0715a062a8d]),(natLimbs [0x1841e04d8c60c8,0x2600aa81c8a81981158d]),(natLimbs [0x22a0680,0xd8148a05d8381e06608a]),(natLimbs [0x1242b0781,0x822a0721484818aa158b]),(natLimbs [0x611241e0601460c8,0x1600aa81c8a60a06158e]),(natLimbs [0x13d1042107c0d8,0x340b0060205604612a8d]),(natLimbs [0x4f1302105c8a8210,0x881e052168260a816042,0xa03d0c41c846008b4356]),(natLimbs [0xa582c8,0xb825098210881d074962,0xa2aa0641a05215816012]),(natLimbs [0x1152510741b0360d0,0x2c018015c13214aa180e]),(natLimbs [0x15c5606a094260,0x62128260a81605000501,0x34182aa2d83228854495])]
private def triD9Page65 : Array Nat := #[(natLimbs [0x2320b22e094260,0x84220741d0320d818a8a,0xa81906602052150c6095]),(natLimbs [0x490a81,0xe0628b2128360e8260a8,0x16068060107228854192]),(natLimbs [0x49414a0d012068,0x600604668541d82184d]),(natLimbs [0x12507885a0982a058,0x1400121805d41d83184e]),(natLimbs [0x5941f0360d0,0x2207006005704caa184c]),(natLimbs [0x5941d036098,0x1200570501b04caa184c]),(natLimbs [0x13120421078170,0x360d02c0180128612a8d]),(natLimbs [0x4d1301222a094260,0x681485a0982a05810a80,0xf0390660c1b2108b4696]),(natLimbs [0x28c2382d062110320d0,0x22448b6018147096464f]),(natLimbs [0x4904d0ca0d8340a8,0x188604668541d81184e]),(natLimbs [0x1b0610c40e8260a8,0x16040da146041d80184e]),(natLimbs [0x5941f0360c8,0x24070060057050aa184c]),(natLimbs [0x1650720d8,0x2604570850c050612a8b]),(natLimbs [0x4f1330,0x3c000f038ab210aa180a]),(natLimbs [0x1651d42107c0d8,0x34070060014214aa180d]),(natLimbs [0x16456036084220,0x741c84a0982a05810510,0xc0aa8b1748a6008545d5]),(natLimbs [0x28c2382d062110,0x12448b6018247119258d]),(natLimbs [0x42c8b8288a822078148,0x560e1d41d8423282434f]),(natLimbs [0x1844907818a0e8,0x2acaa41c8aa0906158d]),(natLimbs [0x22d04a0c8,0x1a0180a9507418aba08b]),(natLimbs [0xa984a0e81206801858,0x180aba948441d06a08f]),(natLimbs [0x61468184350,0x305d12a1507a088c418c]),(natLimbs [0x5d164498220,0x7875072a8ab230a545cc]),(natLimbs [0x21d42c8,0xb8288a8250981a052150,0x42108320506230a54692]),(natLimbs [0x22b0680,0xd8288505d8181e06600a]),(natLimbs [0x22b0680,0xd828850498381e06608a]),(natLimbs [0x10b22e0,0xa8148560f02a0982a058,0x14306461207602084352]),(natLimbs [0xa,0x5068108288a825098190,0x62162b49580822076050]),(natLimbs [0x12a0982c06816050,0x201250210d2ae0760ce]),(natLimbs [0x1,0xa0420a22a09426064188,0x58ad0c23183822076090]),(natLimbs [0x10b22e0a8250,0x981906c0e8360d01c028,0x6006461285042076094]),(natLimbs [0x10b22e0a825098190,0x68148541084c0e8360d0,0x2c028060064042076056])]
private def triD9Page66 : Array Nat := #[(natLimbs [0x82d0a229098190,0x6c0e8360d8240b00a018,0x1951561684822076055]),(natLimbs [0x1,0xd04a0b82509819062108,0x38a92506981822076010]),(natLimbs [0x82d0a22a06419052160,0x421303a0d8360501c028,0x600650b515822076097]),(natLimbs [0x74122320,0xb22e09426064188440c8,0x36062a43180822076093]),(natLimbs [0x20b22a094260,0x6418852128260b01a058,0x1195254142a04a0860d4]),(natLimbs [0x6a0,0x9426064190320f02a098,0x2a058143208600122a91]),(natLimbs [0x14c0e83c028,0x688c15c67a062c23cc]),(natLimbs [0x570b48,0xf42c8b21303a0d83c028,0x6010a19c0fa04648b12]),(natLimbs [0x15d2b0488419ca,0xb8200f42d8381c8c434d]),(natLimbs [0x1901,0x442c8b21303a0d8380b0,0xa018023c67a04578b11]),(natLimbs [0x1952b0520f23d0a22a0,0x8808672ad0581c8c45cf]),(natLimbs [0x19f03a0d8,0x3c0280602811922c23cb]),(natLimbs [0x8750,0xb22c8a82207814852128,0x2809070a81d60d0d2311]),(natLimbs [0xae1,0xd4690d22e8a21683a0a8,0x13183a30aa41d06a051]),(natLimbs [0x61174258751a05d0,0xd21682a290760d06230e]),(natLimbs [0x16418822072aa1,0xd050ab41e8160c8a45cd]),(natLimbs [0x8750,0xb22e0a22a09426068148,0x521282809064111a2311]),(natLimbs [0x1850b2128,0x3a010da3107a04aa418b]),(natLimbs [0x8250981906c0a8260a8,0x16060c06857a0207134f]),(natLimbs [0x15c210490b8260,0x641884c0a82a044d0b41,0x8308c22e08a02072795]),(natLimbs [0x4,0xd868120408a826064190,0x52142d4a88c81e086090]),(natLimbs [0x6,0x8134212781e42c8b8250,0x981906c0a8260a816060,0xc2a9054a8858228081d8]),(natLimbs [0x8789,0xe0741a8490b22e094260,0x6418816108c60a078211]),(natLimbs [0x8250981906c0a8260a8,0x1604128304da0207278f]),(natLimbs [0x20b82a09822058b62,0xc494a58122b8a981600e]),(natLimbs [0x82e0,0xa826088150320d814308,0xc8b62c811808ae2a6091]),(natLimbs [0x12503e8360d0,0x1a0180112840b5820acc]),(natLimbs [0x2,0xc60d82605800ac2d0a88]),(natLimbs [0x1052110,0x201814709960d16244a]),(natLimbs [0x424328360d0,0x2a0116052840b5810acc]),(natLimbs [0x22c8220,0x740c8241c2c2312b234a]),(natLimbs [0x4128,0x360c82a028c0b52ba049])]
private def triD9Page67 : Array Nat := #[(natLimbs [0x2,0xb4688e0e50560c2d2308]),(natLimbs [0x42a092260,0x5a092a4162c2311a238b]),(natLimbs [0xa310,0xb21283a002d2392ba049]),(natLimbs [0x21882489422062190,0x5a0c83443074088c4ace]),(natLimbs [0x4108,0x3a0982a068c0b52ba009]),0x444ac2d6088c4146,(natLimbs [0x42c8,0xb82a092260841084a0c8,0x1862054162cc1d822311]),(natLimbs [0x42c8,0x4a0982a068c0b52ba009]),(natLimbs [0x1,0xd0490320d0220a2d8b22,0xb8aa0a81d81822056010]),(natLimbs [0xbd0c2322d8b22,0xb8aa0a81d8382205608d]),(natLimbs [0x2960,0xb22e0a815058108440d0,0x28b62c07581822076011]),(natLimbs [0x20b81d2,0x529609815818b5808aca]),(natLimbs [0x4308c82e0740c8,0x360609815808b5828acd]),(natLimbs [0x2307c9,0x90660b22d05211002001,0x1604892451c60d162892]),(natLimbs [0x2,0xc4348d42c8b8290a4150,0x4210822062d06a082310]),(natLimbs [0x2092260,0x6219052051a230a54aca]),(natLimbs [0x2d480a,0x690b22e0a815054108,0x440a2c0768381c106052]),0x8c8b4a54ac4,0x296068ae056062d6007,(natLimbs [0x1,0xa81a2b2320560d828b48]),(natLimbs [0x296098220,0x58b1258b606605808acb]),(natLimbs [0x10c826088150320d8,0x12322c8b580819828ace]),(natLimbs [0x2882282c8b210824002,0xd2448660d814591c264f]),(natLimbs [0x2882282d052110,0x12448b6011c60899458d]),(natLimbs [0x10b22e09224864108,0x460d0320e064688c850e]),(natLimbs [0x1a22d04a0a8,0x160480a95050b4a1a0cc]),(natLimbs [0x42c8,0x4a0a81606a50b52ba0c9]),(natLimbs [0x2b2841a0548,0x920014a190723105294c]),(natLimbs [0x2092260,0x881c8241e2c230a54aca]),0x824868ad818162d6007,(natLimbs [0x1,0xa824868ae0560d828b48]),(natLimbs [0x82e0,0xa815058108440c8340a2,0xd8b01d069818218081d1])]
private def triD9Page68 : Array Nat := #[(natLimbs [0x4308c82c8,0xb8290a815058108440c8,0x36062d8b180822076093]),(natLimbs [0x2,0xc4348d42c8b8290a4150,0x4210678b608232072950]),(natLimbs [0x2,0xd480a00690b22e0a4288,0x1c162c6108c81e086090]),(natLimbs [0x2960,0xb22e0a42a058108440d0,0x28b62c0498181e086011]),(natLimbs [0xb01,0x4348d42c8b815054108,0x42030a8b48c8220760d1]),(natLimbs [0x819054108,0x420b0a8212b2948c8b0b]),0x6a08818a52312a8b07,(natLimbs [0x2,0xd480a042c8b42a054150,0x4210838b207232082950]),(natLimbs [0x82a0922606219042128,0x380c830ad0b8608c440f]),(natLimbs [0x810b22e0a8190,0x421081820a58608c8b0d]),0x296098aa0a6062c6007,(natLimbs [0x601,0x8262a23183829828b09]),(natLimbs [0x20981e0681604494a,0x58ae2a8222d8b181600e]),(natLimbs [0x10ca0d8340a8,0x1211f040890a9810b0c]),(natLimbs [0x2,0xc60d82605800ac2d0a88]),(natLimbs [0x8260,0x781a058110320d814308,0xc8ae2a821808b62c6091]),(natLimbs [0x11c2660,0xb22e0a42905211002011,0x62442d0b18160ca247d2]),(natLimbs [0x1250568360d0,0x1a018011e890a9820b0c]),(natLimbs [0x410b22484a0c8,0x1a0180a950a0b08ea08d]),(natLimbs [0x2a05c102388,0x620418a250a23108294c]),(natLimbs [0x10b8248,0x941e0621905211832040,0xe821084692bc2a822312]),(natLimbs [0x22d0,0x4a0e80602a50b12aa089]),(natLimbs [0x10b422074108,0x460a2d8212b23218280c]),(natLimbs [0x82c8,0xb8290a8160440d0220a2,0xd8b0120418081d818211]),(natLimbs [0x4308c82c8,0xb8290a815058108440c8,0x36062d8b180822076093]),(natLimbs [0x296088160,0x48ad258aa0b605808b0b]),(natLimbs [0x10c822058110320d8,0x12322b8a98082d828b0e]),(natLimbs [0x2891c2460,0xb22e0a42905210824011,0x604508219836049947d3]),(natLimbs [0x2891c2460b828844051,0x64282b045806089947cf]),(natLimbs [0xb0104348d8290a8150,0x38b41281e826020823cf]),(natLimbs [0x11a42c8b822054108,0x460c838530a8088c8b0e]),(natLimbs [0x2,0xd480a042c8b42a054150,0x4210830f22c042072310])]
private def triD9Page69 : Array Nat := #[(natLimbs [0x4290,0x580c824ae0a2322c2849]),(natLimbs [0x4f42e8,0x360c82a028c0b12aa04a]),(natLimbs [0x22d0,0x4a0d83a028c0b12aa049]),0x3c4a90a60c8c0b06,(natLimbs [0x4f42c8,0x3a0982a068c0b12aa00a]),(natLimbs [0xa308,0xb41282a042c2852aa009]),(natLimbs [0xa8a,0x10551011d0a6088c0b09]),0x226068a98182a2c6007,(natLimbs [0x1,0x81a2a22583829828b08]),0x14ab2a9122308a8547,(natLimbs [0x10d42c8,0xb8288a8210841e052150,0x42108220207230a58552]),(natLimbs [0x10b22e0a22a0,0x521503a09848548c468c]),(natLimbs [0xab8410d81d072ab0,0x90ae2c4b307210a5230e]),(natLimbs [0x190154488,0xb400392a8a541e814b0b]),(natLimbs [0x671948,0xa42606c0e8360f00a018,0xb0ab2a98181e082152]),(natLimbs [0x42c8b8288a825098150,0x42118320f02a0982c068,0x16042c0490d822076017]),(natLimbs [0x1a0408,0xa20c820498181d808b0a]),(natLimbs [0x42c8b825098148,0x541084c0a8260b01a058,0x16002c4368a8220760d5]),(natLimbs [0x681,0x2308a2158381d828b09]),(natLimbs [0x10b42608819062130,0x3a0d83c0a8260b01a058,0x1c02806002a22a072156]),(natLimbs [0x8250982206c0e8360c8,0x1c02806002c60a072a8f]),(natLimbs [0x650a81,0xa81b02a0982c06816042,0xc2af0922983820850492]),(natLimbs [0x42c8b8288a8250,0x981a052150421303a0d8,0x3c02806002c81c106055]),(natLimbs [0x303a0d8320b0,0xa01800b207605152acc]),(natLimbs [0x1902,0xb0490981b02a0982c068,0x16042c2a9808201a2111]),(natLimbs [0x2941,0xd0488b2118181d808b09]),(natLimbs [0xb20b22d0a2290,0x94148581084c0e8360d8,0x1c02806020760a084555]),(natLimbs [0x741,0x222c842318381d828b09]),(natLimbs [0x6,0x442606c0e8360f00a018,0xb0aa2ad82822072110]),(natLimbs [0x20b22d0a22a094260,0x64148581302a0982c068,0x1604800b01a04a0860d6]),(natLimbs [0x10a42608819062170,0x3a0d83c0a8260b01a058,0x1c02806002b22e072116]),(natLimbs [0x10a22a094260,0x64148581084c0a8260b0,0x1a05810b28b04a086014])]
private def triD9Page70 : Array Nat := #[(natLimbs [0x6,0x484c1242c8b60c810b12,0xa2a90dc2608a0a076010]),(natLimbs [0x1901442e0,0x621303a0d83c02806004,0xd0b08bc26828220724d3]),(natLimbs [0x1e06c0e8360f0,0xa01800b309a0864134d]),(natLimbs [0x1341,0xa214812a8a504a2c6009]),(natLimbs [0x4e0941ca,0xb2a81860112a0885854b]),(natLimbs [0x10d0350,0xb22c8a82608421078148,0x54108460e0a81c8c8552]),(natLimbs [0x42c8b826052150,0x42118380a8a4688c854d]),(natLimbs [0x1b8428410d825092aca,0xa8b12c81d0760282210f]),(natLimbs [0x164154488,0x440c682ac8c41e824b0b]),(natLimbs [0x9b868120408,0xa2148245607295818b0c]),(natLimbs [0x841,0x28250981b02a0982c068,0x16042c15c8ba0e0726d1]),(natLimbs [0xe49b42a0,0x94260621702a0982c068,0x1604570b08aa0e071353]),(natLimbs [0x570841d06a1,0x222c8404207a0d818b0c]),(natLimbs [0x1522a05a0d8,0x320a80602076062c2a8c]),(natLimbs [0x488a8168,0x260a81606076022c2a8b]),(natLimbs [0x6a0,0x5208aa0498081e2c6049]),(natLimbs [0x4408a2128360d8,0x1a0180164ab81e2c608d]),(natLimbs [0x10da2884a0982a058,0x1600592ac8a81d838b0e]),(natLimbs [0x650688,0xc22a052160760e2c608a]),(natLimbs [0x642941,0x222e04212076062c600a]),(natLimbs [0x4a0,0x4210ab2320760e2c6089]),(natLimbs [0x12,0x52960b22e094262c4b22,0xa2aa0741e05215816010]),(natLimbs [0x4308c82c8,0xb8250940c836062c4b22,0xa2aa0741e05215806093]),(natLimbs [0x6422e8360c8,0x2406806004f0552c164c]),(natLimbs [0x6141f0360d0,0x2207006005704caa164c]),(natLimbs [0xa,0x347e0b825062110320d1,0x92448b425806051c2590]),(natLimbs [0x6422e8360d0,0x2206806004f19d2c164c]),(natLimbs [0x6141f0360c8,0x24070060057170aa164c]),(natLimbs [0x21d4350,0xb22e0a22a09426052158,0x36120741e2c4b08ca092]),(natLimbs [0x8104a0d8,0x32068060107a092c2acb]),(natLimbs [0x22a8360e8,0x600652ad84056824b0b]),(natLimbs [0x194204688,0xa40c682ac8c41e824b0b])]
private def triD9Page71 : Array Nat := #[(natLimbs [0x1744987517825092aca,0xa8b12c81d0722885230f]),(natLimbs [0x21d42c8,0xb8288a8260641a052150,0x42108320509230a54692]),(natLimbs [0x5,0x2128ab2a88c880a54688]),(natLimbs [0x1a05c1,0x203608819818b5808b0a]),(natLimbs [0x1810b22e0721303a0d8,0x3c0a8260b01a0581c028,0x6004d0b02d81a0915d7]),(natLimbs [0x10b22e0a825098148,0x54108460f02a0982c068,0x1604640b10d822076016]),(natLimbs [0x2941,0xa0408a2158181d808b09]),(natLimbs [0x1,0x28250981b02a0982c068,0x1604800b20860e072ad0]),(natLimbs [0x681,0x228852318381d828b09]),(natLimbs [0x10b22e0a8250,0x98190421303a0d83c028,0x600640b28581c106094]),(natLimbs [0x42c8b82a094260,0x68148541084c0e8360f0,0xa01801902c81c106055]),(natLimbs [0xb20b4288,0xa41485c0e8360d82c028,0x6028419607606084553]),(natLimbs [0x741,0x2210830698181d808b09]),(natLimbs [0xb20b4288a4260,0x74148581084c0e8360d8,0x1c02806006560a084555]),(natLimbs [0x74122308,0xb210836058081e2c608b]),(natLimbs [0x82d0a22a094260,0x64148581084c0a8260b0,0x1a05811942c8201260d5]),(natLimbs [0x1,0xa825098220620f02a098,0x2c06816042c600122a90]),(natLimbs [0x15c1,0x2210672ac8c81d838b09]),(natLimbs [0x671910,0xb81884c0e8360f00a018,0xb08fc248ba060715d2]),(natLimbs [0x1960f23d0a22a0619c2,0xc4acabc260881c8c60cf]),(natLimbs [0x3a06c0e8360f00a018,0x19c2cc26818206423cf]),(natLimbs [0x21d4350,0xb22e0942605215042128,0x2a2a0741e2c4b08c60d2]),(natLimbs [0x22c85a0d8,0x3a018013caa056814b0b]),(natLimbs [0x13c204688,0x520d002a839056814b0b]),(natLimbs [0x5,0xc0fe1d45e09424ab2aa2,0xc4b20741d83a048a2150]),(natLimbs [0x21,0xd42c8b8288a8260641a0,0x521484a09094108c4690]),(natLimbs [0x2042e8,0x360e8060107a052c2a8a]),(natLimbs [0x6c0,0xe2acaa60d1aa04848809]),(natLimbs [0x4d868180481,0x229092148c81d828b0c]),(natLimbs [0x681349e42c8b8250,0x981b02a0982c06816042,0xc2a92a41485a02078216]),(natLimbs [0x2781d06a1,0x222c842048c81d828b0b]),(natLimbs [0x1,0x88250981b02a0982c068,0x16042c0484da02072790])]
private def triD9Page72 : Array Nat := #[(natLimbs [0x821054108420c8,0x28b20741d2bc288c234d]),(natLimbs [0x15e8360e8,0xa88ea308b0b50aa04b]),(natLimbs [0x194570a91,0xa0608e4010a60e810b4b]),(natLimbs [0xa81,0x88388e824894220741e0,0x6218574ad8342814a051]),(natLimbs [0x2092250,0x781886a088e4688c4a8a]),(natLimbs [0x1950ba0d8,0x3a0057a310a2382da04b]),(natLimbs [0x4420,0x9225088188641084a0c8,0x3c1d2b04207861822311]),(natLimbs [0x42c8b82489821042128,0x3207078b20723182860f]),(natLimbs [0x2,0xc4348d42c8b42a054108,0x42088115e2d06a082310]),(natLimbs [0x2a0620,0xe23a092250881d078188,0x62052b04c8c42905a092]),0x20e024a88c8b45,(natLimbs [0xae0,0xa8248941e06219054108,0x460c81c292b232824691]),(natLimbs [0x6015c3,0xb51840d07602820a8a]),(natLimbs [0xb52,0x2801a42c8b8290a8150,0x4210578b28381c106051]),(natLimbs [0x4410b22e074108,0x46090220a038622d230d]),(natLimbs [0x81d0,0x4211824ae182808c8b49]),(natLimbs [0x1805,0x72342f4b5076042a2949]),(natLimbs [0x570681,0x8818838a981829808b4a]),(natLimbs [0x6015e0,0x660e80601a50aa2d608a]),(natLimbs [0x180578198,0x2a0581201a50aa2d60cb]),(natLimbs [0x1945,0x7232068a983829828b49]),(natLimbs [0x18206a0d8,0x360057632072802a604b]),(natLimbs [0x1,0x8810578b5818a98081c8]),(natLimbs [0x6,0x810578b5838a98281c8]),(natLimbs [0x2098220781604494a,0x58ae2a81a2d8b181600e]),(natLimbs [0x8260,0x881e058110320d814308,0xc8ae2a819808b62c6091]),(natLimbs [0x125a0d01a018,0x15c494702a41d82180c]),(natLimbs [0x1250628260a8,0x16050015d070a983180c]),(natLimbs [0xa247e0b22e0,0xa429052110320d022091,0x6245800b42c6051c2654]),(natLimbs [0x10ca0d8340a8,0x600570bc2a41d81180c]),(natLimbs [0x3043103a098,0x2a058115c2a41d80180c]),(natLimbs [0xa247e0b829052111,0x62448b429806091c264e])]
private def triD9Page73 : Array Nat := #[(natLimbs [0x8520,0x881c828b1072312a2349]),(natLimbs [0x4128,0x3a018015ea50b52aa089]),(natLimbs [0x6515d0,0xba0e80602a50b52aa08a]),(natLimbs [0x6515c3,0xa91a40d0a602820b4a]),(natLimbs [0x10,0xb22e0922507815042118,0x320e148b30aa091a2310]),(natLimbs [0xae21286092250881c8,0x215d2aa188c42905294f]),(natLimbs [0x8248981e0,0x6201100b107230a54a8b]),(natLimbs [0x6904a0a8,0x160457a950a2842da0cb]),(natLimbs [0x1945742e8,0x2a0581202a50b52aa0cb]),(natLimbs [0x1945,0x72842f4a90a6042d2949]),(natLimbs [0x226084150421182208a,0x8290a8b12bc1e83230f]),(natLimbs [0x1,0xa824578a9818b5808288]),(natLimbs [0x8258,0x3a018015da50aa2d6089]),(natLimbs [0x570620960a8,0x1605a521a072342a60cc]),(natLimbs [0x6,0x5824578a9838b5828288]),(natLimbs [0x15e8360d8,0xb4a0630860aa07604b]),(natLimbs [0x570681,0x882c838b58181d808a8a]),(natLimbs [0x1805,0x72320b8b58381d828a89]),(natLimbs [0x1252962d8b22,0xb8aa0a8218181e05600c]),(natLimbs [0x12,0x5824898210881d078188,0x38ae2a061818160a6010]),(natLimbs [0x12,0x582e0a42a05416042108,0x38b62c06981822076010]),(natLimbs [0x12,0x529607811818b5808a88]),(natLimbs [0x20,0x74308c811838b5828a88]),(natLimbs [0x11,0xf8290a4148440c836090,0x24598041ca2604914710]),(natLimbs [0x2,0xc4348d42c8b42a088150,0x4210678b457232072950]),(natLimbs [0x10b22d0a8150,0x4210808520a230a58b4c]),(natLimbs [0x85209225078188,0x6a0a02209034692a230d]),(natLimbs [0x180570b4a,0x69184010760e810a8b]),(natLimbs [0x2d480a,0x690b22e0a42a054108,0x42041d8b08c81e086092]),(natLimbs [0x4410,0xa414824ae0a2322d2849]),(natLimbs [0x2,0xb884a182489422078188,0x6208571252a061052310]),0x20d028b48c4a85]
def triD9 : Array (Array Nat) := #[triD9Page0,triD9Page1,triD9Page2,triD9Page3,triD9Page4,triD9Page5,triD9Page6,triD9Page7,triD9Page8,triD9Page9,triD9Page10,triD9Page11,triD9Page12,triD9Page13,triD9Page14,triD9Page15,triD9Page16,triD9Page17,triD9Page18,triD9Page19,triD9Page20,triD9Page21,triD9Page22,triD9Page23,triD9Page24,triD9Page25,triD9Page26,triD9Page27,triD9Page28,triD9Page29,triD9Page30,triD9Page31,triD9Page32,triD9Page33,triD9Page34,triD9Page35,triD9Page36,triD9Page37,triD9Page38,triD9Page39,triD9Page40,triD9Page41,triD9Page42,triD9Page43,triD9Page44,triD9Page45,triD9Page46,triD9Page47,triD9Page48,triD9Page49,triD9Page50,triD9Page51,triD9Page52,triD9Page53,triD9Page54,triD9Page55,triD9Page56,triD9Page57,triD9Page58,triD9Page59,triD9Page60,triD9Page61,triD9Page62,triD9Page63,triD9Page64,triD9Page65,triD9Page66,triD9Page67,triD9Page68,triD9Page69,triD9Page70,triD9Page71,triD9Page72,triD9Page73]
private def triH9Page0 : Array Nat := #[0x1022000100,0x10000200000000100000,0x120001010000200220,0x10510002000110000020,0x11220010111,0x1202301001010001001,0x10000000151100000110,0x110100010040,0x200003000010021,0x10000100010100100012,0x10000002000002200,0x1100010000003000000,0x10040000222100001000,0x1000301000000010001,0x2310010000000001000,0x10110000140300000400,0x1012000000000000000,0x500011011103011000,0x500100010000010020,0x30010011152010000,0x1000200103210000202,0x20200400110000000,0x1000000200000030000,0x1000000110122400001,0x2100003021100020014,0x302009010020,0x3001321010010,0x10020000000000001203,0x1000000000010000,0x11001020030000101,0x150021,0x7682845c80000]
private def triH9Page1 : Array Nat := #[0xd0564000000,0xab1091c00000000004c3,0x2072400000000200,0x199be8b30c,0x45fb000000000000,0x20970853c0,0x0,0x0,0x0,0x90a1c000000000000000,0x0,0x0,0xcc00000000301ff00000,0x66a,0x5f23400000000000000,0x0,0x0,0x1187b000000000f057,0x0,0x0,0x0,0x0,0xf4c000094fd40000000,0x38130a365000001,0x9122a002800000000,0x0,0x1506a41d30000,0xe144984b800000000000,0x8e000000000000000000,0x83,0xa80000405fc000000000,0x30c4e812a3e6]
private def triH9Page2 : Array Nat := #[0x600001daa20115c00000,0x303c,0x0,0x55000000000000000000,0xd7,0x615c740ec000000000,0x45ef0000000003471c00,0x3043900003,0xc07140000000,0xd0000000000000000000,0x1655,0x0,0x0,0x303c100000000000,0x4650db5633218ef10002,0x128,0xcddd00000000000000,0x0,0x33c86b10d800000,0x0,0x0,0x0,0x2817300,0x4504c0000,0xc03d0000000000000000,0x0,0xeb3c0000000000000000,0x4,0x0,0xc0000803240000000000,0x297b1e878bbc057570ab,0xc3a3f97000000d9]
private def triH9Page3 : Array Nat := #[0x2b1,0x0,0x0,0x0,0x0,0xd5f00000000000000000,0x9,0x0,0x0,0x0,0x0,0x0,0x17f80000000000000000,0xe,0x3cd38630000000000000,0x0,0x204860000000000000,0x14c88000090b24000000,0x0,0x3135800000000000,0x0,0x0,0x1c01c000009d120,0x0,0xc0000000000000000000,0x1ad37000000000b96d,0x0,0x0,0x40bac00000000000,0x0,0xab5738380b98c128000,0x50f1000000000000003]
private def triH9Page4 : Array Nat := #[0x0,0x0,0x22290000000000000,0x0,0xb081c0000503340000,0x1016ad11d400,0x68000000000000000000,0x886,0x3000000000c884c020c0,0x1806400002855,0x0,0x1492f0000,0x283dd00000000000,0x0,0x0,0x2aa240000205b800000,0x0,0x0,0x2e00002c126613a8000,0x18,0x832f00000f9940000,0x0,0x0,0x2c2cfb065c00,0x283b50000099a800000,0x0,0x3000000000ab03c00000,0x1f300000000000003c08,0x2c,0x0,0x61474000000000000000,0x320d]
private def triH9Page5 : Array Nat := #[0x814a96c2400000000000,0xb259bc00000a28600003,0x3418a20f,0x200002c111c038000000,0x2c22,0x4023257e40000406680,0x0,0x0,0x9f30596f3f6696980000,0x6162a41,0x14432000000000773f0,0x0,0x25ab40000344ae0,0x1f500001803400000000,0x18,0x578c3220000000000000,0x47,0x2026aecbcc0000,0x344d10000000,0x0,0x23cf6000000000000,0x50000000000000285360,0x59551034000000001636,0x8000000000000000000a,0x260190000000009d00,0x1011e00001538900,0x9adc,0x342330000000,0x0,0x0,0x20000000000102000000,0x13c3]
private def triH9Page6 : Array Nat := #[0x0,0x4155800000000,0x0,0x105d4000000000,0x398640000000,0x0,0x10386000000000000,0xb00000000000000a38c0,0x2802,0x0,0x0,0x0,0x1813b000000000,0x0,0x0,0x3448fb332c0000000,0x1575900000d18800000b,0x1025,0xc00006124c0000108680,0xf165,0x5a81c000000000251600,0x270b59434000000000,0x0,0x5a4431420a4000000000,0x606,0x1c3530,0x8a8000,0xc0000000000000017480,0x616c,0xc0964000000002007900,0x2c000000000000000000,0x0]
private def triH9Page7 : Array Nat := #[0x0,0x31620a579000,0x308c800000000000000,0x0,0x0,0xa107000000000,0x37a1200000000000,0x36ded000000000,0x0,0xd1868000000000,0x1c2ce303740000000,0x0,0x1a100000000000000000,0x435a000000000ff0124,0x855a0000000000000,0xe53a00,0x0,0x38c0000f15dc00,0xa399d4e1878000000000,0x87c0000000000000e0a,0x60000000000000000008,0x1500000000000000bda,0x0,0xe02d000000000,0x35d1a00000000000,0x700d40000000000000,0x0,0x58000000000000000000,0x751,0x182710,0x182b000000000,0x0]
private def triH9Page8 : Array Nat := #[0x0,0x0,0xc6000000000000000000,0x280,0x0,0x0,0x0,0x0,0x3c068000000000000000,0x9800005019c00000000,0xd1,0x0,0x0,0x0,0xe18a80000000,0x0,0x0,0x38545000000,0xc4a50000000000000,0xa16d8000000,0x90ba80000,0x0,0x0,0x3811c000000000000,0x83f00000000000,0x81630000000000000,0x32546000000000000000,0x0,0x2ea3900,0x0,0x804d0000000000000000,0x25720e000000000016d0]
private def triH9Page9 : Array Nat := #[0xc604b0d,0x9693800000,0x0,0x1f5fa000000000000000,0x180000000000c06e0000,0xe1,0x0,0x0,0x344ce00000000000000,0x204ec409980000000,0xeb18bf09cc0000000000,0xe9680153,0x280df000000,0x0,0x261c700,0x0,0x3faa0d0f0c00,0xc400008150325c500000,0x604,0x3834e0,0x0,0xa0c580000000000,0x25e1200001da880000,0x0,0x0,0x0,0xa0000000000000000000,0x895,0xd7a0ec00000000000000,0x11d39000014de,0x3b3d40,0x0]
private def triH9Page10 : Array Nat := #[0xe4cb20bb0000000,0x4532c0000000000000,0x0,0x308bc000000000,0x0,0x2dc0000000000,0xcb00000000000000000,0x8,0x0,0x0,0x0,0x9185000000000000,0x0,0x10610000000000000,0x0,0x0,0x402f000000000000000,0x0,0x0,0x0,0x604d400,0x0,0xb097c0000000,0x0,0x11a4b00000000,0x3b0440,0x0,0x430e00,0x795280000,0xf147800,0x10024,0x0]
private def triH9Page11 : Array Nat := #[0xe0000000000000000000,0x801,0x0,0x384000000,0x0,0x0,0x1012400,0xf0de8,0x0,0x3755d1afa1124800000,0x309cbf0fcc000,0x0,0x85620000000000000,0x0,0x315540000000000000,0x0,0x340000612b0000000000,0x119c0000000000000102,0x1427d4,0xc17d80000f09d4000,0x582e1000000000000000,0x24539d0edc00004141,0xc3ce00,0xfa0d40000a0e200000,0xd09b000,0x85c000000000000000,0x572e8340aeba40000000,0x4141c00000000000000,0x0,0x0,0x0,0x0]
private def triH9Page12 : Array Nat := #[0x608a513e500002020e,0x0,0x0,0x0,0x340630,0xa0a38000,0x0,0x18e44420000000000000,0x693740000108740000c1,0x0,0x0,0xb8c1105d600000,0x0,0x144df0000000000,0x905d4000,0x4851f000000000d38c00,0x206e,0x0,0x0,0x0,0xb8eb0,0xd0b600000000,0x0,0x0,0x40000000000000000000,0x3808e5a69400004188,0x0,0x7153a83f9000000000,0x2a4b2d11c800,0xdc651200000448be208c,0x400,0x330f500000897237c500]
private def triH9Page13 : Array Nat := #[0x369bb7a9,0x70b300000000000,0xea3f0000000000000,0x60a10000000,0xf09ac0000903600000,0x1137400,0x2751500000000000000,0x17980000144840000000,0x3c7bc0000000000000d,0x3283600000000,0x708fc0000c8d440,0x0,0x82f900,0x23b000000000,0x0,0xea6f4000000000,0xe400000000000000000,0xe74cec4bd0000000009,0x9b100000000000000000,0x569b105f2000039,0x0,0x0,0x602e40000515ec0000,0x40119034c01f40000000,0x2b4ef00000,0x0,0x2849d0000000000,0x0,0x8c31a000000000000000,0x1da12000000000a76b,0x0,0x1c201]
private def triH9Page14 : Array Nat := #[0x9b930000000000000000,0x0,0x0,0x0,0x100a300000000,0x0,0xc3f60000,0x0,0xb4000000000000000000,0x303,0x0,0x0,0xb00f7000000000000000,0x24e000000000a70fcc29,0x29b784120c0000000020,0x0,0x283cc602b75cfd00,0x24382000000000,0x440000083060000000,0xaa0b00000000000000,0x0,0x0,0x0,0x24258ca1000,0xa1711ed180000,0x3731800000000000,0x10bfc0000000000000,0x2844c0000000,0x0,0xce40000000000000000,0x4,0x2409e90978000]
private def triH9Page15 : Array Nat := #[0x0,0x1410000000000000,0x1837200,0x0,0x3805b0000000,0x0,0xec00000000000000000,0x8,0x0,0xb0951c4e758d740,0x0,0x0,0xe000000000000000000,0x3861900002c4,0x0,0x92ec0000000000000000,0x3,0x46c06c30000,0x21cda000000000000000,0xf01781bb30000,0x0,0xf18740000000000000,0x718140000a02a800,0x25b5200000000000000,0x6480000000000000000,0x30000040960000043038,0x145a3805e9cbe,0xc0000000000000000000,0x70a3,0x0,0x4600002c1ab305c00000,0xc13d00000000010f8103]
private def triH9Page16 : Array Nat := #[0x2,0x0,0xb8012800000000000000,0x3c50,0x0,0x80c00000000000000000,0x1,0x21c2b,0x0,0x20104,0x1d0e6000,0x0,0x0,0x0,0x0,0x0,0x22000000000000000000,0x1c1,0x0,0x0,0x1b55800000000000000,0x0,0x2c38d000000,0x0,0x50af4000000001aa0900,0x2b000000000000000000,0x103c50000344,0x3a4d600000000000000,0x0,0x0,0x1721b00001c05,0x0]
private def triH9Page17 : Array Nat := #[0x0,0x0,0xaf00003347b000000000,0x344,0x74ea0000000000,0xc60f000000000000,0x60000000000000000000,0x420,0x0,0x0,0x0,0x209580000,0x0,0x0,0x2da85000,0x90fdc00000,0x0,0x0,0x0,0x3da6300000000000,0x0,0x8176c00,0x0,0x0,0x0,0x0,0xe7c0000106980,0x61800000000000000000,0x70,0x50b0f98000000000f401,0xc5190000041440000345,0x2852c00002]
private def triH9Page18 : Array Nat := #[0x0,0x0,0x3d5cc00000000,0x40000000000000000000,0x44c2000000000610d,0x0,0x4b000000000000011c3a,0x183,0xa8000000000000000000,0x60c,0x0,0x0,0x0,0x6075e71fa0000,0x3134a3d5d00000000000,0x0,0x0,0xc4000000000000000000,0x95f284be105d0000016c,0x15aa90000000007,0xf6dec000,0x144e1000000,0xbd000000000000000000,0x6,0x0,0x0,0x0,0x2c563000000000000,0x4377800000,0xba900000000000000000,0x800003768c0000000034,0x25c2c000000000507e]
private def triH9Page19 : Array Nat := #[0x0,0x301880000000000000,0x400f0000000000000000,0x3fb00001,0x0,0x2c1d90000000000,0x0,0x383d956a840,0x6cb01c4be24400000000,0x1446601,0x0,0xfc0000000,0x0,0x0,0x0,0x0,0x0,0x215180000000000000,0x241b700000000000,0x135d7,0x178480000000,0x0,0x0,0x0,0x33c817d00000601f0000,0xa801000003c337000024,0xd159,0x0,0x515280000000000000,0x344380000000,0x0,0x0]
private def triH9Page20 : Array Nat := #[0x0,0x0,0x11426000000000000000,0x2085c00000000,0x0,0x0,0x9071800,0x204bc00000000000000,0xc980c0000000,0x11a80d95b800000,0x0,0x1c06a00003c5d8d17ac0,0x381030000000000000,0xe171cc4b600000000000,0x34484,0x0,0x0,0x0,0x0,0x0,0x35a6a000000000000000,0x0,0x0,0xda8040000000028511,0x0,0x0,0x0,0x6070c00000000000000,0x521f929c000000000000,0xc0000000000000000034,0x673480000b890,0x0]
private def triH9Page21 : Array Nat := #[0x0,0x0,0x22d140000003f200000,0x340fb000000000000,0x0,0x213ef00000000,0x80000000000000000000,0x1c0b0a2df,0xa0160000016754000000,0x5b303204092000000000,0x61649dd,0x0,0x3403b000,0x0,0x0,0x25a3000001d411000000,0xff800000000000000000,0x51128838f00002c11718,0x28b27000000000,0x0,0x8173cf99300000,0x94e3a16000000000000,0x7126c00007,0x0,0xf076c0000000000,0x183ae0000000000000,0xc0a740000f0825036100,0x23b18480000000000000,0x71596c51c000025a,0xf8000000000000000000,0x808,0x0]
private def triH9Page22 : Array Nat := #[0x25a000000000f14c0000,0x2a5c7000000000c27384,0x2841620c9241870000,0x23c4e71399041400,0x3d000000000000000000,0x7c8000000003d5,0x55832500000000000000,0x911,0x0,0x1f2400cd000000000,0x2c56c000000000000000,0x29d630000,0x0,0x0,0x0,0xaa83e418000000,0x0,0xd87240000e0c2400000,0x57d00000000,0x0,0x0,0x0,0xdd7ac0000000000000,0x0,0x415e505e0,0x2e0b4000000000000,0x0,0x0,0x41ca000000000000000,0xd3d400000000,0x0,0xe0c500000]
private def triH9Page23 : Array Nat := #[0x3047a0000000,0x5ee3c4576a4000000000,0x4d1e3c0e8e8c,0x0,0x86300000000000000000,0x19,0x0,0xde648000000000000000,0x381b3d16500000,0x0,0x0,0x0,0xe00ebc0000f061400000,0x2c5e,0xa8cf24082000000,0x0,0x5104800000000385ab00,0x0,0x0,0xe16a0c12000000,0x1c099000000000000,0x1698800000000000000,0x0,0x0,0x90e9400000000,0xe1496030530c6e01dc00,0x0,0x0,0xb4000030630000000000,0x677,0x0,0x1c35d913e4000]
private def triH9Page24 : Array Nat := #[0x800335c20775d4000000,0x408b000000000db39,0x17d1200,0x0,0xa0c0400,0xf0aac00001430c,0x80c7c0000000,0xf02a000000000000000,0x0,0x0,0x0,0x0,0x0,0x70ba40000614d400,0x180fa00000,0x907c599df000,0x0,0x0,0x7a381000038396000000,0xf8e9,0x1c16800,0x50695b4000000003c590,0xdaf10000055e92052cc3,0x3,0xc400000000000000000,0x100001407d816180000f,0xa6aac00000000003f,0x0,0xf155000000000,0x1b88800,0x3815bc0000000000000,0x142]
private def triH9Page25 : Array Nat := #[0x0,0x0,0x0,0x6352c000000000000,0xe0942d0f9000000,0xe8a4,0xf6ec4000000,0x2b00003853e00001dd66,0x103ac000021b,0x2814500000000000000,0x0,0x20e9e44c00,0x0,0xedb08107800000000000,0x375bcdc7a,0x51454000000000000000,0x0,0x181290000000,0x0,0x16780000000000000000,0xc08c7,0x1d770000000000000,0xc0000000000000000000,0x24103ed0000000002106,0xe312b0,0x194d3,0x0,0x254d400000000000000,0xf05800000000,0xc0000000000000000000,0xf10000000000000344c,0x24]
private def triH9Page26 : Array Nat := #[0x0,0x0,0x91533819e000000000,0x0,0xc8000000000000000000,0x70e,0x70e6a2a1a0000000000,0x21e00000000000000000,0x20,0x365cf0000000000000,0x0,0x0,0xc0bf400000000000,0x1400000000080b3697e0,0x68c,0x9ec3ca0000000000,0x0,0x0,0x0,0x383fd00000000000,0x0,0x139400000000000,0x0,0x0,0x1bd6b000025c520,0xba399284000000000000,0x25,0x0,0x3c36900,0xf019ad431,0x312b400000000000,0xf8e54]
private def triH9Page27 : Array Nat := #[0x611380000000,0x0,0xdc0000,0x3b4e4300340000898b00,0xf180800000000,0x0,0xf0f6381ce000000000,0x0,0xa0000000000000000000,0x3c599b10,0x0,0x0,0x0,0xa800004930800000000,0x29900003852af7,0x0,0x0,0x0,0x0,0xe70740c4a4fc82c00000,0xd66a400000000101b,0x5c49c000000000000000,0x8063,0x5fd00,0x815080000,0xed0966c00,0x3820000000,0x700280000000,0xe099400000000000000,0x70bd0000,0x40000000000000000000,0x244d8f4cf]
private def triH9Page28 : Array Nat := #[0x165c400002408700,0x140bd000000000,0x0,0x0,0x980c000,0x70ff800000000000000,0xa157800003056c000,0x1c50fd0fa00,0x0,0x44b500,0x0,0x2030c00,0xc516c1830034400000,0x14236000,0x805ede006968d400000,0x4f400000000000000000,0xec0a2bee000008,0x69800000000000000000,0x82f337,0x0,0x610300000a0d9400,0x0,0x0,0x2e2f00000000000,0x81b000000000,0x41cf000000,0x0,0x0,0x31ae2000000000,0x0,0xf1238000000000,0x842f000000000000]
private def triH9Page29 : Array Nat := #[0xe14cc00000000000000,0x0,0x20584000000,0x3310000000000000,0x16904000000,0x3c218,0x90f6c00,0x0,0xc2c5000,0x0,0x0,0x340c5000000000000000,0x1c1a0300040000b040,0x0,0x0,0x10df410bb400,0x0,0x3c523000000000000,0x184480000000000,0x0,0x0,0x0,0x80dbc000000000000000,0x32dfb000000000,0x13da50000000,0x10b2c000000000,0x62bc08080000000,0x0,0x321d900000000,0x80000000000000000000,0x157a,0x0]
private def triH9Page30 : Array Nat := #[0xb09c2442d,0x750000000000000000,0xdd041e00000000000003,0x9540000000000000308,0x294e106012,0x0,0x22a38000000000000000,0x7746000001064,0x280c200000000000,0x0,0x0,0xc000000000000000000,0x451,0xa7189c0000a0b0774050,0x4033c023,0x1ea0cc68a80,0x0,0x901dc000000,0x14070507a80000,0x640d0000000000000000,0x1,0x68c80000000000000000,0x7000000000000000000f,0x1431,0x2c0fd000000000000000,0x427280bd600170000,0x3a4af00,0x9a000000000000000000,0xd0a9954,0x90000000000000000000,0xa04,0x0]
private def triH9Page31 : Array Nat := #[0x0,0x502d80000000000,0x210000000000024f0000,0x3c08f20,0x7178983e2,0x308b000,0xa4000000000000000000,0x70a,0xab03b800000000000000,0x2d7000000000717f2020,0x34,0x0,0x0,0xf000000000000000000,0x3bc,0x48000000000000000000,0x101640000000003b0,0x100000000000001f4df0,0x20be8000000001e42,0x109bc0000ff3280,0x0,0x0,0x5f00000000000000,0x0,0x0,0x0,0x0,0xa0219033800000000,0x0,0x0,0xa0d8fc31200003200000,0xa100000847d295cc0000]
private def triH9Page32 : Array Nat := #[0x30da8000058efac5,0x2409100000,0xb280000000000000000,0xd0ea8000000002ed39a,0x3cdfc00000000,0xd10900,0x917a,0x0,0x1c1ae,0x82b80000000000000000,0x0,0x0,0x100001b387000015b9a0,0xaabc8000000002032,0x0,0x183a10000,0x1462ee00a8c2df00,0x809b40000,0x0,0x0,0x4176418700000000,0x0,0x19298000,0x3c417000000,0x0,0x71328000000000000000,0x0,0x70ad400000000000,0x0,0x1230b00e,0x200e0403ff078800000,0xa110cc25b80cda85d]
private def triH9Page33 : Array Nat := #[0xc0000a960c0000000000,0x7a800000000000000055,0x51,0x304e2,0x0,0x0,0xbb3e40000000,0x7000000000216b6c4990,0x7353f037,0x0,0x0,0x0,0x3024b06a980000,0x0,0x36980,0x0,0x20000000000000000000,0xf4a01c8000068dd745c,0x2c440000000000000004,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf06ec0000000000,0x0,0x60bc4000000,0xa2f8984fc000000000,0x0]
private def triH9Page34 : Array Nat := #[0x28900002881a00000,0x3de000,0x1fd3a00003c2dd0,0xc0df8000000000000,0xcc5c3000000000000000,0x3031,0x343e900000000000,0x0,0x9aa50000000000000000,0x839800000344200003,0x0,0x0,0x0,0x0,0x0,0x80790000000000000000,0x0,0x0,0x0,0x11d00000e064c0000000,0xe,0xd0844000,0x2045b00001a23c000000,0x0,0x0,0x0,0x0,0x0,0xee6c000000002424c000,0x3c3c90000000004,0x2a57e00000000,0x0]
private def triH9Page35 : Array Nat := #[0x0,0x0,0xef21c0000,0x0,0x0,0x0,0x4cfe0000000000,0x185c500000000,0xc11ec0000000000,0x15390000,0x0,0xf0000000000000000000,0x65,0x405700000000000000,0xc83c0000000000000000,0x20000203540000000007,0x3100f4631802bb9ad,0x3c0bf000000000000000,0x1b000000000000000000,0x37,0x1446f,0x0,0x1c00400002a3dc00000,0x0,0xa0fa800000000000000,0x0,0x3436c0000000002071c0,0xf152,0x70460000000,0xd900002c098000000000,0x104,0x0]
private def triH9Page36 : Array Nat := #[0xa600000d8edec12d000,0x12c2700003c5060,0x5a420f8c000000000000,0x4,0xf8780c0c4804f,0x0,0x434f40000,0xe16e800,0x26e6c,0x0,0x0,0x675ad81af00000000,0x73280,0x0,0x934f0000000,0xa7e6a000006751ca844,0xd8cbf46,0x49400000000000000,0x7600000000000000000,0x20053b,0x0,0x0,0xc118400000000,0x0,0xd13bc0000,0xdd0000002c3670000000,0x354460000124d700003,0x0,0x0,0x1219400000000,0x38121000000000000000,0xd3000000000000000000]
private def triH9Page37 : Array Nat := #[0x16,0xf8000000000000000000,0x2048e80,0x0,0xd11d80000000,0xe006c00000,0x0,0x1de14701fc0000000000,0x0,0xe0b50000000000000000,0x51000000000000000000,0x183,0x90d14000000000,0x1150c5810000325f2000,0x142e80000000005,0xad100000000000000000,0x22,0x345030000000000000,0x815714df600000000000,0x41000000000000000000,0x10d5800000000063,0x3406100000000000000,0x0,0x0,0x5590fd5001300000000,0x28,0x0,0x0,0x380af000000000,0xf1f74748000000000000,0xd5621200000000000001,0x1000000000000000b08]
private def triH9Page38 : Array Nat := #[0xae0dd000000000000001,0x26e000000000b149b449,0x9aea00000000000003c,0x840a0000000000000,0x0,0x0,0xe14ec00,0x10398,0x80b5545ff000,0x14e0000000000,0xe8cc5017700000000,0x8245000000000fb0d40,0x0,0x0,0x61000000000000000000,0x38293c0bf89a,0xb0000000000000000000,0x206255b3,0xc007c00000000000000,0x0,0xca10c0000000000,0x0,0x0,0x514a40000000000000,0xc05c00003406c0000000,0x2e5d294e20000000001,0x0,0x0,0x0,0x8000000002c1c8000000,0x1a62a2b000000000e02c,0x3009410]
private def triH9Page39 : Array Nat := #[0x243ff,0x0,0x0,0x747c0000000000000000,0x61a56,0x0,0x711340,0x15800000000341f00000,0x80a9c000000000000061,0x50756c4db,0x0,0x65278,0x0,0xf0000000000000000000,0xf1490000000003504,0xc0000000000000000000,0x2040ba0fb,0x2b053c11b00,0xe664c0000000000000,0x0,0x0,0x0,0x0,0x45300000000000000000,0x40000000000000000010,0xb867240000000000b100,0x2dd51000000000ae,0x10b80000,0x816f800,0x88758,0x509180000000,0x0]
private def triH9Page40 : Array Nat := #[0x2a1e299288000,0x80000000038559000000,0x303d,0x0,0x0,0x0,0x3034c00000000000000,0x0,0x40114000060a8c00000,0x50d00000000000000000,0x14292000034,0x8b800000000000000000,0x85,0x30544000000000,0x0,0x0,0x25a22000,0x63de00002c1470,0x29a00000000000000000,0x2452e104fe0,0x0,0x0,0xd05740000,0x0,0x0,0x1044f000000000000,0x4005000000000000000,0x0,0x0,0x115b400000000,0x0,0x18569]
private def triH9Page41 : Array Nat := #[0x0,0x1023d00000,0x3c418000,0x0,0x43f00000000000000000,0x18,0x0,0x0,0xbd000000000000000000,0x845dba7e40000000005a,0xdc0000615900000d8586,0x80a0695,0x0,0xc15c0000,0x0,0x0,0x0,0x3c2f2000000000,0xa18b00002a0b30000000,0xc4a11b49c000090b43,0x16a80000000000000000,0xc,0xe0cb8000000000000,0x31a42000000000000000,0xb6a9c00000000,0x506d8000000,0x19707c2be000000000,0x0,0x0,0x0,0x0,0x2e400000000000000000]
private def triH9Page42 : Array Nat := #[0x1c3d556ba04,0x0,0x0,0x20fe00000,0x0,0x90aa8,0x0,0x0,0x0,0xf0496000000000000000,0xc0d7,0x0,0x0,0x20a95c0880000000,0x3c0dc,0x0,0x2da8f0,0xe92b980d,0x0,0x0,0x0,0x45e4000000000,0x28860000000000000000,0x180d5000030394c1097,0x25aa3000,0x0,0x1e1000011d0948c0c000,0x27697822330a92c,0x241690000000000000,0x0,0x0,0x24a3000000000d955400]
private def triH9Page43 : Array Nat := #[0x0,0x4640000000000000000,0x2c1e60000000006,0x0,0x363e1000000,0xb400000000000000000,0x23,0x0,0x43830000000009112400,0x22500002,0xa07f00000000,0x58c1c00000,0xb139734000000000000,0x3c,0x1320c0000000000000,0x0,0x0,0x448800003419d0000000,0x2,0x1446e00003c33b000,0x1112c00000000000000,0x34000000000000000000,0x80000f099c000000000e,0xbd75,0xc1088000000000000000,0x30d800000,0x0,0x0,0x131343bac17470132000,0xc0b7a,0x20304000,0x705300000000000]
private def triH9Page44 : Array Nat := #[0x0,0xd0c900000000000,0xe95e00000000000000,0x0,0x2c2c000000000000000,0x0,0x6697400000000000000,0xca000000000f10dc000,0x4000010c1c0000000024,0x9f7b,0x2445a00000000000,0x0,0x84590000000000000000,0xc22400000000000000,0x0,0x245ca0000000000,0xf94e4000,0xe0ac80,0x2c5760000000000000,0x0,0x46000000000000000000,0xc611e92b00000c6aa984,0x8062d,0x0,0x0,0x2018400000000,0x0,0x0,0x0,0x3459ab20700000,0x0,0x3005d00000]
private def triH9Page45 : Array Nat := #[0x784c0000000000000000,0xc693400000000000008,0x0,0x2481d000000,0xe062400000000,0x0,0xe5a8,0x283660000000,0x0,0x0,0x281e80000000000,0x0,0x0,0x0,0x0,0x0,0xa18a400,0x0,0x2c5dd000000000000,0x0,0xf1288000,0x59d1000000000000000,0xe44e400000000,0x2845100001c15100,0x3e23a,0x0,0x2c000000002422600000,0x496b381cc416,0xb0000000000000225450,0x3c4f,0x0,0x0]
private def triH9Page46 : Array Nat := #[0x0,0x1c348000000000,0x99ba0000000,0x301eb00000,0x0,0x3047f0,0x4a0f2dc4000000000000,0x80445000000000000019,0x4422,0xd16a4000000000000000,0x0,0x0,0x1e19f00000016b00000,0x2035c000008596000,0x223710,0x0,0x0,0xd8800000000000f30000,0x414fc000000000000020,0x0,0xb3ac00000000000,0x0,0x4b00000000000000000,0x7f02ec00000000000009,0xd14ac000000001044,0x7400000c59d000000,0x0,0x2c37c00000000000,0x0,0x23970000000000000000,0x117b642e300001,0x503943e1000]
private def triH9Page47 : Array Nat := #[0x1c5b50000000000,0x4ca00000000000000000,0x3e,0x0,0x0,0xa0599c7,0x0,0x296c8000000000,0x1c2000,0x0,0x0,0x0,0x7371c390090c00000000,0xb0,0x31b772d25a8355,0xf033800000906000,0x5d21704f8000000000,0x0,0x1c0650,0x571c8000,0x80000000000000000000,0x87588000056ee,0x0,0x404ff05580000,0x6085400,0x0,0x0,0x282a1c013be5aa0,0x0,0xe54930b780,0xb146c00000000,0x2a2cf00]
private def triH9Page48 : Array Nat := #[0x1063c0000,0x0,0x25458895ac000000000,0x0,0x1178000000000000000,0x18329210f0000,0x250a8000000000000000,0x0,0xc4fcc683d00,0x303780000,0x385dc0000000,0x0,0x0,0x3075800000,0x453100003856,0x405180000000000,0xb9cf2d2000000000f747,0x241a300000000010,0x0,0xa103c00,0xd40000b09d0000000000,0x817,0x0,0x1fdf700000000,0x0,0x174d304c10000,0xe15e4ddad00,0xb4000000000000000000,0xf8e5082310000384,0x20660042343350,0xb17040000000,0x0]
private def triH9Page49 : Array Nat := #[0x0,0x0,0x0,0x0,0x80a7,0x432c0000000000000000,0x0,0x0,0xc0000000000000000000,0x4dc00003e41f81602c48,0xc49f00000a,0x448e2710000000000000,0xb6194000000921010bf0,0xf0000000000000017db0,0x812a85a,0xf8f5c,0x0,0x305c60000000000,0x0,0x0,0x412ec00000000,0x1014200001e3ab00,0x0,0x0,0x3439500000000000000,0x0,0xd012c00000000000000,0x1043,0x40000000000000000000,0x80463153,0x0,0x58d7c0000000000000]
private def triH9Page50 : Array Nat := #[0x16a040000000,0x30000000000000000000,0x20e28000080c,0x808c000000000000000,0x20400000000000000000,0x20471000010,0xd137000000000,0x2c41f00,0x0,0x45bc0000000009179400,0x54000000000000000001,0xf05,0x50000000000000000000,0x9d2,0x0,0x340800000000000000,0xa1234a38e00,0x0,0x0,0xc40000701c69d3200000,0x17,0x0,0x0,0x115e80000000000,0x6c000000000000000000,0x37,0x0,0x0,0x3c1a700000,0x0,0x0,0x0]
private def triH9Page51 : Array Nat := #[0x0,0x2daee0000,0x0,0x0,0x0,0xe077c,0x0,0x5d38634090000000000,0x30ab0000000000000,0xb1044419b000000,0x3ea020000241070000,0x0,0x0,0x0,0xf04ad258800000,0x0,0x0,0x0,0x3d5e8000000000234040,0x0,0x2704300,0x20806934d93000000000,0x382e260a78c4,0x0,0x0,0x9000000000d040663d00,0x1144ced1,0x0,0x304fe0000000000000,0x0,0x0,0x0]
private def triH9Page52 : Array Nat := #[0x0,0x0,0x0,0x0,0x2410d000017b33073100,0x5f00000,0x0,0x0,0x81610000000000000000,0x2,0x4022000000000000,0x0,0x0,0x0,0x506d000000000,0x0,0x21b39,0x3420000000000000000,0x50000000000000000001,0xcbd28cd3f02964133b05,0xa000011cd900002827ed,0x27,0xd83b00,0xa4400000000381b10000,0x10534000060,0x0,0x0,0x90000000000000000000,0x40f,0x90b1a015f0000000000,0x0,0xf05be2cef000000]
private def triH9Page53 : Array Nat := #[0x0,0x0,0x0,0x50b6c00,0x10ff00000b1428,0x380bc000010320000,0x0,0x0,0x0,0x0,0x41244000000,0x28012,0x2182000000000000,0x0,0x8405000,0x90000000000000000000,0x3639,0x0,0x345ec0000,0x0,0x13583c00000000000000,0x1c03e000015d,0x3c143f079c,0x0,0x0,0x1c4b,0x0,0x281910000000000000,0x0,0x12193000030172,0x5109e6dcb0000000,0xd0090000000000]
private def triH9Page54 : Array Nat := #[0x0,0x274a800000000000000,0x0,0x40000000000000000000,0x2818e0000000006047,0xf183adc28201e100f700,0x7f000000000000014470,0xc1ec00002d1d00000342,0xf8000000000000000002,0xa030000002a7,0xf970f41400,0x1a00000000000000000,0x22,0xe6400000000000000000,0x90,0xf409b0110bb4cc0000,0x0,0x0,0x0,0x80c6764b90000000000,0xc010c000000000000,0x0,0xe0a5,0x0,0xc01cc0000000000000,0x0,0x38d980000000008121c,0x2c3000000000000,0x0,0x22b3c82a452000000000,0xc00008d0200000d04d2c,0x103159153]
private def triH9Page55 : Array Nat := #[0x71460000000,0xbb3a80000,0x0,0xcefb8000000000,0x0,0xe046902cd0000000000,0x0,0xf0e1c0,0x858000000001446d0000,0xa73b80000b7,0x0,0x98e3c00,0x3c000000000000000000,0x34623000000000567,0xd68eddd610000000000,0x0,0x3a192000000000000000,0x0,0xe24000000000000000,0x35b30,0x0,0x0,0x10214000,0x0,0x2917700000000,0xc0000000000000000000,0x8042ae1966125,0x36587f0da0407e00,0x0,0x0,0x82620000000004086c,0x90ea40000000]
private def triH9Page56 : Array Nat := #[0x913a400000000000000,0x0,0x717540,0x2809f0000000000000,0x3829c00000000000,0x207a40000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x221990000000000000,0x63f900000000000,0x2fb577001bc000000000,0x181f80000385,0xd221c600000000000000,0x16600000a6abc000090a,0x90000000003945c00002,0x2c03cf0865151,0x1c0d4218340000000000,0x1ede714fa9820f0d76,0x0,0x0,0x25ae60000000,0xcc000000000000000000,0x417,0xba0ed972190000000000,0x43b,0x702fb000000000000000,0x1152,0x0]
private def triH9Page57 : Array Nat := #[0xd9000000000000008244,0x210a8000000001c5,0xc4000000000000000000,0x40e,0x0,0x0,0x0,0x9d05800000000,0x1a84100000000000,0x404e80000,0x81fb0000000000000000,0xfc0000bb028000000003,0xb175c000036b,0x0,0x0,0x0,0x0,0x0,0x0,0x10e0000000000000000,0xea861f00000c01600003,0x7a7,0xf0000104060000000000,0x1c4f,0x0,0x0,0x0,0x0,0xea84400000000000,0x637ac13c0000000000,0x29abc00002e4a4000,0x1dd350000000000]
private def triH9Page58 : Array Nat := #[0x1423900000000,0x30e140,0x0,0x4b454000000000000000,0x80c780000,0x2f4210000000,0xb00c4,0x0,0x0,0x0,0x0,0x2164400000000,0x9012000ff00000000000,0x505b80000000000000,0x0,0x11518000000000,0x234f80000000,0x0,0x0,0x58327e35ec0000000000,0x80bc00000a819,0xd18a00000c1860000000,0x94000037c480000105ce,0xc0c2b01,0xb22000000,0x1f7640000000,0x0,0x0,0x513240000000000,0x0,0xb0840845200000000000,0xf1400000048e280000]
private def triH9Page59 : Array Nat := #[0x105c400,0x0,0x11e1ea08508e00000000,0x5892,0x0,0x0,0x0,0x133fc5fa00,0x0,0x8630e2a8400001968400,0x304d000000000000003,0x0,0xa0000000000000000000,0x20886838c00000805,0x0,0x0,0x793e8238600000000000,0x24213e92ac0137,0x4685400,0x0,0x224db000000000000,0xc785400000,0x0,0xd44c7000000000000000,0x3c1b5307dc25b8997a,0x0,0x64000000000000000000,0xdd3a000000000000037d,0x1c39100000000000001,0x0,0x0,0x0]
private def triH9Page60 : Array Nat := #[0x0,0xa0cf8000000c7,0x50c60000000,0x50c740000f96680000,0x0,0xaa4200000000000000,0xa5b390cd40000000,0x220bb800000000000000,0x2a0000000000d10f7237,0x24593000000000000018,0x1801a0000000000000,0x0,0x80dc7184c0000,0x1c4eb1784400,0x3c45800000,0xa814000000000828a000,0x6,0x0,0x0,0x1faf0000000000d101,0xd082c0000845a0000000,0x340eb000000000,0x90d48000060adc00,0x0,0x0,0x42900000000000,0x0,0x0,0x0,0x0,0x1056000000000361c4,0x1019c0000000]
private def triH9Page61 : Array Nat := #[0x223ef90b48,0xd7577036000038166000,0x50153a62b0000244e89,0x2040900000000,0x902bc000000000000000,0x18300892a,0x205ac00,0xe0b516e4102504d80000,0x8c9d0000000000000382,0x10000000003061700001,0x19cc800000000000b,0x50000000000000000000,0x2037,0x306540000000000,0x82050000,0x54da0000000,0x1c468b08f00000,0x283a60000000,0xca403696ac0000000000,0x14e8000000001c508c13,0xa69680000000000000c,0x0,0x2c58f000000000000000,0x81800000000000000000,0x149c931,0x7104c0000000000000,0x4161400,0x0,0x0,0x604e400000000000000,0x0,0x103be000000]
private def triH9Page62 : Array Nat := #[0x0,0x2c42900,0x108b80000000000000,0xf0e9000000000000,0x30000000000000000000,0x235,0x1db020,0x0,0x20397000000,0x36403ab0000000000000,0xe0,0x312e80000,0x84d50000000008138000,0x2,0x0,0x800000b21d0000000000,0xc63300001c0b,0x481000000,0x2049556b08835e1145,0x0,0x1a9aa396acd9d2,0x123fb8f09c00,0x0,0x0,0x40e20000000000,0x0,0xf69580000000000,0x44c00000000000000000,0x2437d00000000049,0xc8000000822000015cd4,0x3c9,0xb4000000000000000000]
private def triH9Page63 : Array Nat := #[0xa00,0x0,0x21aa400000000,0xc0000000000000000000,0x5152,0x340e700,0x0,0x0,0x40030,0xa7ec0000000000000000,0xe00000000000002c0e47,0x83c000000000813da65c,0xb0fd00000000006,0x0,0x909e4000000,0x0,0xe181c00,0xd0f0080f9de124,0x2c956000000000000,0x35c3b0000000000,0x2e58e00000000,0x80000000000000000000,0xe5b04e43001c14ccdd3b,0x1457300000000038,0x0,0x0,0x0,0xb5680000f75740000000,0xa,0x0,0x0,0x2dcce3159c00000000]
private def triH9Page64 : Array Nat := #[0x14216f0ae9da6f00,0x0,0xd0bf000000000000,0x3843e00000030bf156c,0x0,0xc0082b4e50000000000,0x0,0x80000000000000000000,0xc0f4,0x0,0x508c0000,0x57452c1480000000,0x0,0x0,0x0,0x0,0x201ac000000000000000,0x0,0x0,0xa4000000000000000000,0x30a34000096b825d,0x3dd2600000,0x0,0x0,0x3a8a4000,0x953c4150440f5000000,0x34d5c0000,0x0,0xfa1080000,0x0,0xd4000000000000000000,0xda963f0]
private def triH9Page65 : Array Nat := #[0x80ac0000144d70,0x0,0x3a574000000000000000,0x73000008041000000000,0x80ab8000000000000091,0x0,0x81990000000,0xe8000000000000000000,0x800,0xf86613a2b0,0x30494000,0x1161c0000000000,0x0,0x8182c000000000000000,0x9cf000004473,0x0,0x0,0x918880000000,0x500003da570000000000,0x225a,0x1a3eb000000000000000,0x4981000000000,0x1728600,0xfeb169c00000000203a8,0x201,0x816bc,0xf580000000000000000,0x3000000000000000000a,0x843,0x70d1c0000000000,0x0,0x0]
private def triH9Page66 : Array Nat := #[0x0,0x0,0x2853200000,0x10583000000000000,0x6f09000000000000000,0x3033000000000,0x316fc0,0x3dacf0000000000000,0x0,0x303c2,0xebf400000000028d6c00,0xc0023,0x2564e95a40000000,0x80000000000000000000,0x363f,0xc0000310840000000000,0x80933025c00005072,0xf8ff4000000,0x22a0be000009092823a7,0x30ecc000000002c5,0x159dc00000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf154400,0x5c000000000000000000,0x7f40000705b4000048d,0x3]
private def triH9Page67 : Array Nat := #[0x0,0x40000000000000000000,0xeafc,0x0,0x41d,0x1120000000000000,0x0,0x4095000,0x30706030f0,0x0,0x0,0xcb400000000000000000,0x42f90000000000000018,0x24220000000000,0xc5340000000000000000,0x3189a,0x0,0x0,0x0,0xc00008f2c80000000000,0x1dedaae0000000009054,0x21,0x68df00000,0x0,0xb4000000001c05600000,0xd08,0x0,0xf6978000,0x0,0x3452d0000000000000,0x0,0x0]
private def triH9Page68 : Array Nat := #[0xe000c00000000000,0x0,0x263c1000,0xd20ac00000000000000,0x51a00000000000000000,0xc5e17076a0,0x0,0x0,0xe12ac8167,0xd0cb40000735f400,0x3c12e00000,0x0,0x22140,0x6134c0000c0214000,0x0,0x3c2830000000000000,0x53ed00,0x0,0xf4e00000000000000000,0x0,0x0,0x0,0x600000000000000000,0x8179a02888,0x0,0x0,0x0,0xd11a800009155c00,0xa4000000000000000000,0xd6ebd9dafe09,0x14cd0,0x300f200000000]
private def triH9Page69 : Array Nat := #[0x201d1000000,0x1c5a00000,0xd0c98000000000000000,0x202280000,0x0,0x7b4e8,0x0,0x25ab60000000000,0x0,0x0,0x0,0x0,0x0,0x35d30000000,0xd8000000000000000000,0x1e57000000000060d,0x91410adf90,0xd6c4c462d00000000,0x8000000003a306502680,0x215b,0x225b000,0x2882c000000000,0x1bd0000000000000000,0x3,0x1067b865000000000000,0x415a000001,0x0,0x0,0x8157c00000000,0x0,0x0,0x0]
private def triH9Page70 : Array Nat := #[0x0,0x0,0x20a2000000,0xd15d0000,0x0,0x0,0x40815686caaa000,0x4116b500000215600000,0xe1688cd5000000f0,0xdc4089000000deb00000,0x281ed000000000613,0x50000000000000000000,0x4c500000000000000048,0x14,0x68800000000000000000,0x50a54000000000000028,0x0,0x59a70000000000000000,0x2,0x1cd3a000,0xa00000000068d7000000,0xb4f000000000906b5041,0xd,0x0,0x0,0x90a080000000000000,0xc0cc800000000000,0x0,0x0,0x2045f0,0x802d463dd00000000,0xc163000000]
private def triH9Page71 : Array Nat := #[0x0,0x0,0x0,0x3847e0000000,0xc800000000000003f4e4,0x106,0x0,0x0,0xa09dc0000000000,0x0,0xe0e48000000000000000,0x0,0x720a800000000000,0x0,0x380da000,0x29f0,0x0,0xc00000000000001c8600,0xf101,0x0,0x0,0x0,0x810e8000000000,0x0,0x72d8681b80000000000,0x0,0x3ba3a000038615000000,0x312c800000000,0x0,0x36a7c000080f680000,0x0,0x80000000000000000000]
private def triH9Page72 : Array Nat := #[0x3018800000000010e,0x80000000000000000000,0x41336ace,0x40000000000000000000,0x2c16c48df,0x913c5837891800000000,0x21c29000000000,0x0,0x2450ed0f44,0xbbc0000000000000000,0xc54e800000000000002,0x35a00000000000000000,0x12,0xd97bc00000000,0xd68e8000000000000000,0xb7daba7853d000000000,0x2801604,0x0,0x0,0x3985a0,0x3449e00000000,0x0,0x116c000000000,0x3411400000000000,0x0,0x2860000000000000000,0x1,0x109ca000,0x7409a0000000000f4f40,0x2c54,0x704a6000000000000000,0xf163]
private def triH9Page73 : Array Nat := #[0xb0cac000000000000000,0x0,0x0,0x80b6800009408c,0x0,0x0,0x0,0x0,0xa16e400000000,0x0,0x16000000000000000000,0x2430800002c6,0x5d2b810b0,0xa3a2000000000000,0xa18f0000000000,0x0,0x0,0x98cba46090000,0x0,0x44000000000809240000,0xe3,0x742a3600001c03200000,0x420000000000000020e,0xcf0a45a60000000003,0x10e6cc5e700000000,0x800000000149cd212fc0,0x1845e000000000913b,0x957b4000000000000000,0x0,0xd17a40000508a000,0x488304c0ef4000000000,0x1a3c000000000066a]
private def triH9Page74 : Array Nat := #[0x8f44fd9cd0000000000,0xc9f00000000,0xc241000000000000000,0x1e400000000000000000,0x91,0x50000342c296a6995e7,0x16b7bc1,0x300f000000,0x0,0x7049c83020,0x3df000001d0600000000,0x24462000000000000008,0x0,0x38115b100a82bb00,0xdf897c40000000000000,0x323,0x0,0x0,0x0,0x2450200000000,0x400000000042d1000000,0x9142,0x0,0xa0c440000000000000,0x0,0x2439300000000000000,0x1f0180000000,0x30000000000000000000,0x143430000202d,0xc000050db80000000000,0x4740000000000000e174,0x40d6c000000000000007]
private def triH9Page75 : Array Nat := #[0x1c000000000000000000,0x1010900000c2,0x0,0x8510000000000000,0x365a41e50000000000,0x0,0xe0e2c0,0x28ccf0000,0x0,0x3407a000000000,0x0,0x2a33000000000000000,0x35bb000,0x2a5650000000000,0x0,0x859b000000,0xdec0000003a800000000,0x289c640,0x113b6859f2863b4441,0x4189000,0x0,0x18384000000000000,0x0,0x0,0x4528000000000a0f200,0x0,0x79744000000000000000,0x7c000000000000000000,0x44,0x54000000000000083818,0xa15740000910,0x0]
private def triH9Page76 : Array Nat := #[0xdafc00000000,0x0,0xce800000000000000000,0x1a4c090,0x615f17c6f0000195db,0x100470000000,0x106fc000000000,0x0,0x0,0x0,0x0,0x1867,0x5694c0000c0688000000,0x0,0x142b60000000,0x809f0000000000,0x0,0x456b0000000000,0x0,0x0,0x1ac00000000000000000,0x40,0xc017f00d2012400000,0x0,0xd0980,0x0,0xa02e800000,0x11600000000000000000,0x18,0x3788149416f5c39ca0d9,0xad,0xa8d8e4410000000000]
private def triH9Page77 : Array Nat := #[0x0,0x10000000000000000000,0x511,0x100a490e7800000,0x0,0x0,0x502f800000000,0x0,0x2fc89,0x238190000000,0x34000000000000000000,0x14300000000000000d09,0x20ccc00000000302b39,0x12c4000000000000,0x283ee8150c0000000000,0x1a540000,0x0,0x0,0x1afd6129c00,0x0,0x0,0x10000000000000000000,0x4c600000000000000c05,0x1009c00000000000003c,0x0,0xc0384000000000000000,0x6a00000000060a140000,0x2c5,0xf4000000000000080274,0x13,0x2c2c70000000000,0x10f1c000]
private def triH9Page78 : Array Nat := #[0xdcc0000000000,0x184820000000000000,0x0,0x140e9,0xd1585c2970000000,0x0,0x163901d2011900000000,0x6,0x0,0x750800000c96d00,0x3c25d0000000000000,0x707e400006145c000000,0x295d80000,0xd41c98f6800000000000,0x144f500000000000003,0x0,0x190000000000,0x61b00000000000000000,0x3815a00000000000003c,0x0,0xd149c000000000000000,0xb8f300000000000000,0x0,0x0,0x0,0x0,0x0,0x2c2b9000000,0xc000000000000000000,0x3d9ad60,0x0,0x2a83400000000000]
private def triH9Page79 : Array Nat := #[0x0,0x0,0x682c400000000000000,0x27b00000000000000000,0x804c000000000000008,0x0,0xf1194000000000000000,0x182c8,0x0,0x0,0xc434000,0x312cc00000,0x412800000f71a8000,0x9cdf3000000000d0d040,0x60400005026cc0d15010,0x70,0x9abd00000,0x0,0x0,0x0,0xb0000000000000243cb0,0x436,0xc000084e100000000000,0xd178,0x240d600000000000,0x98ee7c234,0x5533c00,0x0,0x0,0x8035c634e000026a1b0,0x0,0xe09cc0000000000]
private def triH9Page80 : Array Nat := #[0x26000009058800000000,0xebf0000000000a1,0x414dc0000000000000,0x0,0x3b9300000,0x74640000000031bae000,0xa,0x1a9b0ee0000000000000,0x255fa68fea4,0x0,0x0,0xe60000045a5000000000,0xda490000000000000399,0x3,0x995a80000000,0x1c5380,0x3bf00000000000000000,0x201ee000000,0x375cc0000,0xd089c000000000000000,0x0,0xf0a0000000000000,0x68846b00000000000000,0x600000c07bc8025817,0xb,0x794c8000000000000,0x5a7fda840000000fac0,0x0,0x0,0xb13cc000000003007b,0x0,0x163c500000000000000]
private def triH9Page81 : Array Nat := #[0x0,0x0,0x203a260d64000,0x0,0x2c3810000000000000,0x1e3716dc000000,0xde406e8000000001c5f7,0x2c20d00001c5,0x3c4de00000,0xc826a6cb3030d000,0x0,0x712a0000000000000,0xe11700000000000,0x0,0x0,0x0,0x0,0x249c21002cbccb51724,0x0,0x30000000000000080fe0,0xe11a4000030a33418,0x6837000000000000000,0x72c00000000000000000,0xb01800000000000000e1,0x6100000000000002d854,0x302,0x300e500000000000000,0x1406f000,0x70000000000000000000,0x31b3,0xe05f40,0x7909a4ab6aa000000000]
private def triH9Page82 : Array Nat := #[0xb8,0x10309d9c0cc000020264,0xeb40000000011e,0x96064,0x1401d000000000000,0x10000000000000000000,0x49d,0x0,0x0,0x0,0x0,0xb01db02080000000,0x144a300000,0xec24000000000f3ff000,0xc6ab5c4fa8,0x0,0x40000000000000000000,0x40cf,0x37d5200000000000,0x0,0xf15f800,0x0,0x0,0x0,0x284cb138c8000,0x0,0x0,0x0,0x0,0x1412fc6ae000,0x0,0x36584000]
private def triH9Page83 : Array Nat := #[0x7a83800000,0x4e300000000000000000,0x3c,0x80d6,0x0,0x0,0x43c00,0xc7428b00002805900000,0xd7a00000000000000b0d,0xa90c8c0000000000000b,0x720a399d,0x0,0x0,0xf0d3c000000,0x807500000000000000,0x0,0xa4000000001c18200000,0x8e000000000000000c00,0x43fa000000000b,0x0,0xd0a580,0x0,0x0,0x1c81e000000000,0xc1aa0000000000000000,0x3e62100000000000002,0x16700000b00980000000,0x32197f,0x0,0x0,0x0,0x382d600000000000]
private def triH9Page84 : Array Nat := #[0x369a40000,0x0,0x0,0x392cc0000000,0x0,0x0,0x35abb000000,0x2a400000000000000000,0x81,0xa9000000000117376336,0x4500000000000000380,0x1,0x0,0x5e000,0x1a4a800000000,0x7dbf115c80000000000,0x65400000000000001043,0xa19e00000000041,0x587ab480000000000000,0x233,0xd06a0000000000,0x0,0x4758000000000000000,0x3d700000000000000000,0x2c,0x1a550000000000000,0x2814f00,0x152000000000,0x0,0x0,0x205f8000000000000,0x10000304890000000000]
private def triH9Page85 : Array Nat := #[0x245b,0x0,0xa0f9c00000000,0xb0afc000000,0x834d,0x0,0xb81cf4000008328d177c,0x816,0x0,0x0,0x0,0x0,0x0,0x57000000000000000000,0xf0cd0410600002c3,0xe40000000000000f0cfc,0x619d292fd83bc40d,0x0,0x1463200000000,0x0,0x0,0x101c000000000000,0x6036c0000000000000,0x0,0x3c26300000,0xeab439a4f000,0x30b9400000000000000,0x3b9f7688000000000729,0x1c4daa15e1c2f6000030,0x0,0xe00e404d400000000000,0x0]
private def triH9Page86 : Array Nat := #[0x0,0x6c000000000000000000,0xe0d280000cb7,0x0,0x5ac,0x365d0000000000000000,0x0,0x0,0x405400000000000000,0x0,0x2d057f00000000000000,0x373,0xb0000000000000000000,0x975200000000030d3,0x0,0x0,0x30a88000000000000000,0x381dd000000000,0x7077800,0x0,0x0,0x5084800000,0x217e541f6e0908000,0x0,0xbdde4d80000000000000,0x70,0x0,0x25530000000000000000,0xb0086324200000,0x47fc00e000000000000,0x2c0ef0000000004,0x0]
private def triH9Page87 : Array Nat := #[0x0,0x244f800000000050f4,0x0,0x7810697806da04e00000,0x94bc2,0x0,0x18b283e5000000000000,0x60dfd817e3,0x0,0x0,0xc001400000000,0x24113116ee424000,0x95d8582000000000,0x0,0x0,0x0,0x205520,0x81406c052837d4000,0x0,0x0,0x48c84000000000000000,0x5b00000000080f3c0000,0x5a,0x610ec,0x0,0x0,0x0,0x302d980298a3b5413200,0x0,0x16c75812e659e300,0xe5b6]
def triH9 : Array (Array Nat) := #[triH9Page0,triH9Page1,triH9Page2,triH9Page3,triH9Page4,triH9Page5,triH9Page6,triH9Page7,triH9Page8,triH9Page9,triH9Page10,triH9Page11,triH9Page12,triH9Page13,triH9Page14,triH9Page15,triH9Page16,triH9Page17,triH9Page18,triH9Page19,triH9Page20,triH9Page21,triH9Page22,triH9Page23,triH9Page24,triH9Page25,triH9Page26,triH9Page27,triH9Page28,triH9Page29,triH9Page30,triH9Page31,triH9Page32,triH9Page33,triH9Page34,triH9Page35,triH9Page36,triH9Page37,triH9Page38,triH9Page39,triH9Page40,triH9Page41,triH9Page42,triH9Page43,triH9Page44,triH9Page45,triH9Page46,triH9Page47,triH9Page48,triH9Page49,triH9Page50,triH9Page51,triH9Page52,triH9Page53,triH9Page54,triH9Page55,triH9Page56,triH9Page57,triH9Page58,triH9Page59,triH9Page60,triH9Page61,triH9Page62,triH9Page63,triH9Page64,triH9Page65,triH9Page66,triH9Page67,triH9Page68,triH9Page69,triH9Page70,triH9Page71,triH9Page72,triH9Page73,triH9Page74,triH9Page75,triH9Page76,triH9Page77,triH9Page78,triH9Page79,triH9Page80,triH9Page81,triH9Page82,triH9Page83,triH9Page84,triH9Page85,triH9Page86,triH9Page87]
def triD10 : Array (Array Nat) := #[#[0xaf59010,0xaf99010,0xbf18810,0xfe44010,0xbf58810,0xef59010,0xfe84010,0xbf98010,0xbf98810,0xef99010,0xbfd8810,0xfe48020,0xbf58420,0xfe88020,0xbf98020,0xbf98420,0xef50040,0xbf58440,0xbf58840,0xbf58c40,0xbf98440,0xbf98840,0xbf98c40,0xbf58054,0xbf98054,0xbf18520,0xfb88120,0xbfd8520,0xbf18540,0xbf18940,0xbf18d40,0xefd0540],#[0xbfd8540,0xbfd8940,0xbfd8d40,0xbf18a10,0xbf18e10,0xbf58a10,0xbf58e10,0xbf98210,0xfec4210,0xbf58620,0xbf58a20,0xbf58e20,0xbf98220,0xbf98620,0xbf98e20,0xfec8220,0xbf58640,0xbf58a40,0xbf58e40,0xbf98640,0xbf98a40,0xbf98e40,0xefd0240,0xbf58254,0xbf58a54,0xbf58740,0xbf58b40,0xbf58f40,0xbf98740,0xbf98b40,0xbf98f40,0xff0c810],#[0xff10810,0xff14810,0xff15010,0xff44010,0xff48010,0xff4c010,0xff4c810,0xff50010,0xff50810,0xff54010,0xff54810,0xff55010,0xff58810,0xff59010,0xff59410,0xff8c810,0xff90810,0xff94810,0xff95010,0xff98810,0xff99010,0xff99410,0xffc8010,0xffcc010,0xffd0010,0xffd0810,0xffd4010,0xffd4810,0xffd5010,0xff0c420,0xff10420,0xff14420],#[0xff15020,0xff48020,0xff4c020,0xff4c420,0xff50020,0xff50420,0xff54020,0xff54420,0xff55020,0xff58420,0xff59020,0xff8c420,0xff90420,0xff94420,0xff95020,0xff98420,0xff99020,0xffcc020,0xffd0020,0xffd0420,0xffd4020,0xffd4420,0xff54040,0xff54440,0xff54840,0xff54c40,0xff94440,0xff94840,0xff94c40,0xff0c120,0xff10120,0xff10520],#[0xff14120,0xff14520,0xff15120,0xff18520,0xff19120,0xff4c520,0xff50520,0xff54520,0xff55120,0xff8c120,0xff8c520,0xff90120,0xff90520,0xff94120,0xff94520,0xff95120,0xffd0520,0xffd4520,0xffd8520,0xffd9120,0xff14140,0xff14540,0xffd4540,0xffd4940,0xffd4d40,0xff10a10,0xff10e10,0xff15210,0xff48210,0xff4c210,0xff50210,0xff50a10],#[0xff50e10,0xff54210,0xff58a10,0xff58e10,0xff59210,0xff8ca10,0xff90a10,0xff90e10,0xff95210,0xff99210,0xffc4210,0xffc8210,0xffcc210,0xffd0210,0xffd0a10,0xffd0e10,0xffd4210,0xffd5210,0xff10620,0xff10a20,0xff10e20,0xff14620,0xff14a20,0xff14e20,0xff15220,0xff50220,0xff50620,0xff50e20,0xff54220,0xff54620,0xff54e20,0xff55220],#[0xff58620,0xff58e20,0xff59220,0xff59620,0xff8c620,0xff90620,0xff90a20,0xff90e20,0xff94620,0xff94a20,0xff94e20,0xff95220,0xff98620,0xff98e20,0xff99220,0xff99620,0xffc8220,0xffc8620,0xffcc220,0xffcc620,0xffd0220,0xffd0620,0xffd0e20,0xffd4220,0xffd4620,0xffd4e20,0xffd5220,0xffd4240,0xffd4640,0xffd4a40,0xffd4e40,0xff94340],#[0xff94740,0x4a07030084,0x1807030044,(natLimbs [0x682c0d0581,0x602008000a0715818d]),0x200c85c2a0d048187,(natLimbs [0x1508c3c180581,0x602008000a0703028e]),(natLimbs [0x1286,0x8321709034020741018a]),(natLimbs [0x1006,0x832170a8481a0003818a]),(natLimbs [0x200e0682a120582,0x80a040180802000481cf]),(natLimbs [0x2b0b050260b0482,0x80301004000703014f]),(natLimbs [0xd06,0x42e1206830040740818a]),(natLimbs [0x68320d0582,0x8080301004002a03818d]),0x2b150602c14050147,(natLimbs [0x8840150581,0xc080301004000602824d]),(natLimbs [0x6,0x2c14000ac5407168149]),(natLimbs [0x2d0e06816090301,0x60200800302a0501cf]),(natLimbs [0x160642e0d0581,0xc080301004000902818e]),0x168b04a0c0384c6,(natLimbs [0x582,0x80c050200c180700824a]),(natLimbs [0x54180582,0x40c050200c0e0106028c]),(natLimbs [0x8414090301,0x408030801c56010602cd]),(natLimbs [0xb02e0d0582,0x810050200c0e0106018d]),(natLimbs [0x16090401,0x808030e81c560c00814c]),(natLimbs [0x2a0502,0x410060280c180700810b]),(natLimbs [0x1602,0xc140903014080100020a]),(natLimbs [0x1682,0xc14090301408010001ca]),(natLimbs [0xc85c1a0b0401,0xc0a0401808020005018e]),(natLimbs [0x7,0x3410000b458081501c9]),(natLimbs [0x1688840150582,0x80301004000605024e]),(natLimbs [0x2e0d0582,0x80e0502000100212818c]),(natLimbs [0x2b0582,0x40e06020004a0801014b]),(natLimbs [0x2a0502,0x40e06028004a0801010b])],#[0x4a0c038185a2c010048,(natLimbs [0x2d0582,0x80c0502000102501024b]),(natLimbs [0x54180582,0x40c0502000110112828c]),(natLimbs [0xac421b0502,0x40c050200011011282cd]),(natLimbs [0x8034160581,0x602008000a091581cd]),(natLimbs [0x5424110501,0x406020080008091501cd]),(natLimbs [0xa8460b0200,0xc040100014120716028d]),(natLimbs [0xac480a0280,0xc04010001012071602cd]),(natLimbs [0x1a0c85c240d0582,0x80a0401808020003818f]),0x200c85c2a0d048187,(natLimbs [0x8840150581,0xc080301004000605024d]),(natLimbs [0x2c0f84016090301,0x60200800302a05020f]),(natLimbs [0x15890421b0502,0x40c030100400040382ce]),(natLimbs [0x1a0b05016090301,0x602008000e2b16814f]),(natLimbs [0x2c0c85c1a0b0401,0xc0a0401808020005018f]),(natLimbs [0x883c1c0a0482,0xc0501808020003810e]),0x562a0c050602f050148,(natLimbs [0x582,0x80c05020004a0701024a]),(natLimbs [0x6016090301,0x408000e81c550112828d]),(natLimbs [0x56210502,0x40c05020000f011282cc]),(natLimbs [0xb02e0d0582,0x81005020000f0112818d]),(natLimbs [0x2b0582,0x41006020004a0701014b]),(natLimbs [0x14090401,0x80a000801c542501010c]),0x168b04a0c0383c6,(natLimbs [0x1602,0xc140903014080300820a]),(natLimbs [0x1502,0xc120803818080300828a]),(natLimbs [0x2d0582,0x80c050200c100c00824b]),(natLimbs [0xa83c180582,0x40c050200c100106028d]),(natLimbs [0x56210502,0x40c050200c10010602cc]),(natLimbs [0x2e0d0582,0x80e050200c100106018c]),(natLimbs [0x2b0582,0x40e060200c180800814b]),(natLimbs [0x2a0502,0x40e060280c180800810b])],#[(natLimbs [0x5,0x82812080340d07024140,0x503004041c0a8442c192]),(natLimbs [0x2b0a82812088340,0xd060240019188583a04f]),(natLimbs [0x15a3014090320,0xe0482408320c8540048e]),0x90441c4b0640a007,(natLimbs [0x803a1a0c,0x85c2a120803606838120,0xa0281802001207040195]),(natLimbs [0xa83a1c0d01c0b0341c0,0x9050140c002012450b11]),(natLimbs [0xac3a1c0901c09038120,0xa028180200201a458b11]),(natLimbs [0xc86104,0x8200a0481a0e048280a0,0x600800581c1406329814]),(natLimbs [0xd04,0xd06018020024a5410b0a]),(natLimbs [0x90401c0a8300c0,0x1002a0aa940c6483208f]),(natLimbs [0x4a1d0d86,0x905014084820a5418b0c]),(natLimbs [0x2a04815050140a0,0x250318014a541848f]),0x90441c190641a087,(natLimbs [0x541a0c83,0x40a824081c2e1245018c]),(natLimbs [0x250d05,0xc240d00a00320741018b]),(natLimbs [0x14a1a0b84,0x81a82408004a070320cc]),(natLimbs [0x32,0x82c120881a0e048280a0,0x60080030a8c20583a152]),(natLimbs [0x2b0e828120883a0,0xc03004001d4a8583208f]),(natLimbs [0x2b050200c054140,0x5028012c1d4a854185cf]),(natLimbs [0x1208,0xc2c1103009061c40864a]),(natLimbs [0x180561a0c83,0x41485412040e1709018d]),(natLimbs [0x1a0b84,0x81a83010640e8103230b]),(natLimbs [0x34170903,0x5180341204180703200c]),(natLimbs [0xac381a080280f038120,0xa028180200c812428b11]),(natLimbs [0xa83a1c0902c0f0341c0,0x9050140c00ca1a420b11]),(natLimbs [0x1a0903,0xe0683012000e8c408b0b]),(natLimbs [0xe824100581a0,0xc048015019190730204e]),(natLimbs [0x783a1a0903,0x20482408400e8c400b0d]),(natLimbs [0x401506038120,0x9022a0601cc88c4005ce]),(natLimbs [0x1208,0xc2c1103005001c41064a]),(natLimbs [0x5,0x82812080240d07024140,0x50300400b00e2b168a92]),(natLimbs [0x2b07028120802c0,0xd068240230582d82a04f])],#[(natLimbs [0x1586014090441,0x6048240815182c16a00e]),(natLimbs [0xb,0x4560a040960e8182a009]),(natLimbs [0x580f0341c09050140c0,0x1002c16828562a040151]),(natLimbs [0xb4581c81a0,0xe048280a060080038acd]),(natLimbs [0x581e06838120,0xa0281802001205168ace]),(natLimbs [0x2d160a,0xc34838020104075284cb]),(natLimbs [0x560e0520,0xc0300402940b05410b4c]),(natLimbs [0x168b0361a0802,0x81082408760aa503a0ce]),(natLimbs [0x56180541,0x50501408000aa5418b4c]),(natLimbs [0x168a,0xc180a0441c0e8382a08a]),(natLimbs [0x1585,0x80c8341205001a028b4a]),(natLimbs [0x20,0xc0280168ad4a0702a089]),(natLimbs [0x90401606838120,0xa0281802005a06160acf]),(natLimbs [0x56090401,0x50700402945a2c41050c]),(natLimbs [0x1588414090401,0x5050140a94582d82a0ce]),(natLimbs [0x5a2b1208,0x8321102801021641870c]),(natLimbs [0x1585,0x8128341205001a028b4a]),(natLimbs [0x2d0d05,0x106020b0ad180740814b]),(natLimbs [0xb4581c0582a06838120,0xa028180200562a0401d1]),(natLimbs [0x2d160ac34120782,0xa0683400220a8c03a04f]),(natLimbs [0x1581,0x60683012011814408b4a]),(natLimbs [0x2d160ac34100540,0x904810407a0a8c03a00f]),(natLimbs [0x56210501,0x40702412051905400b4c]),(natLimbs [0xb,0x4581d0d04821014181c9]),0x602603060b45,(natLimbs [0xb,0x4541302809068a060489]),(natLimbs [0x983,0x41004000b4566506094a]),0x4213048205a2c128308,(natLimbs [0xb,0x456170400e05070604c9]),0x5a2a0982d0804060688,(natLimbs [0xb4581c81a0,0xe048280a060080038a8d]),(natLimbs [0x168b0541002c0,0xd06800d04e148c04204e])],#[(natLimbs [0xa81c0602c0,0xd060240230110a408b0d]),(natLimbs [0x2d160a83a1b0801,0x604824081e148c04200f]),(natLimbs [0x540a0300,0xe048240a301018400b0c]),(natLimbs [0xb,0x5407028961481842009]),(natLimbs [0xf82,0x5068240a00200a150b0a]),(natLimbs [0x180820,0xc042a0f8b1180a40820b]),(natLimbs [0x4,0x1c0c050240d07024140,0x50300400ac122a168b12]),(natLimbs [0x1503810070301,0x50700402945b0a16208e]),(natLimbs [0x54080381,0x9050140a945a2c41860c]),(natLimbs [0x160a,0x8190a03814148384208a]),(natLimbs [0xb4581c0281206838120,0xa028180200562a0401d1]),(natLimbs [0x80281206838120,0xa028180200562a058b0f]),(natLimbs [0x168b034100781,0xc0a834004a14a504208e]),(natLimbs [0x54148501,0x506018020014a5410b0c]),(natLimbs [0x5a2c1504,0x105014081d06a504078c]),(natLimbs [0x54210401,0x50501408014b0a418b0c]),(natLimbs [0x2c15090441c0c85,0x822050002214814187cf]),(natLimbs [0x2a0a42812070301,0x6068340029182d16204f]),(natLimbs [0x5421048200e0602a0,0xe048240a32142d162010]),(natLimbs [0xf81,0x9068240a00200a150b0a]),(natLimbs [0x20,0xc0280160a94a0a042089]),0x5a2c0d84c0e25060208,0x180980c0202060b07,0x4213038185a2c128308,(natLimbs [0x2c1505,0xc260702805150806094b]),(natLimbs [0x2c1586,0x826070200e108b12830b]),(natLimbs [0x560a0440,0xd06804601d0a8183854c]),(natLimbs [0x40170341a0,0x9002a048b1190727a04d]),0x251641c128184a007,(natLimbs [0x1d0e06,0x90682408482007450b0b]),(natLimbs [0x1d0e04,0x90481400682007458b0b]),0x341241a050007528b08],#[(natLimbs [0x120802a0,0xe0080152940e6441054c]),(natLimbs [0x40088340c0,0x1002b038b14a6584a08d]),(natLimbs [0xe86,0x82482408400ea5418b0a]),(natLimbs [0x401c0d01,0x5068240a00b28a038b0c]),(natLimbs [0x38150901,0x1068240a009e8b038b0c]),(natLimbs [0x200d05,0x4248300a000ea5410b0b]),(natLimbs [0x206838120a02818020,0x11609160aa0e052c9950]),(natLimbs [0x74148340c0,0x1002b048b14b072ca08d]),(natLimbs [0x540b0401,0xd070040295088283880c]),(natLimbs [0x48230f86,0x42c1184818128141870c]),(natLimbs [0x200d05,0x42483012000e8c408b0b]),(natLimbs [0x803a1a0c85,0xc200d168542408030b0d]),(natLimbs [0x1c0d04,0x1068240a00c885038b0b]),(natLimbs [0x1d0e04,0x9068240a00ca84038b0b]),0x341241a05008c038b08,(natLimbs [0x740b0341a0,0x9002a038b1186484a04d]),(natLimbs [0x80240,0xd068015a300e6540880b]),(natLimbs [0xe86,0x82482408400e8c400b0a]),(natLimbs [0x48230f86,0x42c1184818128041070c]),(natLimbs [0x15038120802c0,0xd06804601c590a16a04e]),(natLimbs [0x57168602a0802c0,0xd0680150ae0e8c05204f]),(natLimbs [0x5a100441,0xe0683012000e8c408a8c]),(natLimbs [0x54090440,0x904814601c582d40060c]),(natLimbs [0x2b1506,0x2048240851000a46048b]),(natLimbs [0x2d0682,0xf02412051907400a8b]),(natLimbs [0x168a,0x84b0a04014148183a00a]),(natLimbs [0x168b0541a02a0,0xe00800404e14a503a08e]),(natLimbs [0xbc540e02a0,0xc030040294150a410b4d]),(natLimbs [0x1684011070281,0x107004001d4a2b15208e]),(natLimbs [0xae2a0d868200802a0,0xa0281168b214a503a0d0]),(natLimbs [0xa,0x80e8280a054a83168609]),(natLimbs [0x602d068200e050220,0xa028140294542b83a0d0])],#[(natLimbs [0x178b,0x4540802832148383a08a]),(natLimbs [0xe01,0x9068240a00340a150b4a]),(natLimbs [0x1687,0x883412050018038a8a]),(natLimbs [0x2d0d00,0x5001c0c0a94a0a4101cb]),(natLimbs [0x2d0d06,0x10481000a94a0a03a0cb]),(natLimbs [0x904,0x1c0a0481a0e048280a0,0x6008015018562c169813]),(natLimbs [0x1505214090401,0x50700400294a2c16a08e]),(natLimbs [0xb454180420,0xe0080158760ea505208d]),(natLimbs [0xbc5a200401,0xd0601802014b07410a8d]),(natLimbs [0x602a10824100702a0,0xa028140294582d8520d0]),(natLimbs [0xae2d0c05c280802a0,0xa0281150ae0ea50520d0]),(natLimbs [0xb,0x40e8280a054a1a418a89]),(natLimbs [0x2d15090441f0c85,0x822050101e148340870f]),(natLimbs [0xe02,0x5068240a00340a150b4a]),(natLimbs [0x1687,0x1683412050018038a8a]),(natLimbs [0x20,0xc0480168a9180a03a049]),0xd0481168a9180a03a009,(natLimbs [0xb,0x2206838120a02818020,0x5a2c050ac542f038152]),(natLimbs [0xac541681a0,0xe048280a060080028b4d]),(natLimbs [0xb4581c81a0,0xe048280a060080038a8d]),(natLimbs [0xf0341c0,0x9050140c010004168a8c]),(natLimbs [0x57150681e0802c0,0xd0680168b2148c03a04f]),(natLimbs [0x54148501,0x6068301200148c408b4c]),(natLimbs [0x1688010070281,0x2068340230562a83a04e]),(natLimbs [0x5a2c0d04,0x2048240821008c03878c]),(natLimbs [0x2a1081,0xc0b0241205190a400b4b]),(natLimbs [0x5a070281,0x2048240a30562a40068c]),(natLimbs [0x168a848220f86,0x42c1185014148041070e]),(natLimbs [0x168b,0x3a120803c11024001ca]),0x841e02060b45,(natLimbs [0xb83,0xc1005018b4546412830a]),(natLimbs [0xb,0x4560f02005008b128689])],#[0x2d160781e250601c7,0x21078080003060b07]]
private def triH10Page0 : Array Nat := #[0x8021210200842000020,0x8000000020806102000,0x802000c220940600007,0x6128801100e200083,0xc00204622084000045,0x711a101c000000000002,0x26084010002031802,0x300035808000060100c0,0xc0000d620002010420,0x20882118001886040061,0x1003084011002008000,0x8000108400040100421,0x8500080010800320004,0x19022000400040100060,0x1c020048019004000c4,0xc1048473046000040,0x2021084a11002400001,0x8081000210146580420,0x464500000000000000,0x180001004038c411004a,0x61008820000008042,0x202008800100013012a,0x100a7704420800661441,0x81088231040228c41,0x8422004201902200c00,0x61c08000000044610820,0x10400080210002600000,0x4a2288a3100e042443,0x82009822004e100821,0xc000a2718ae200005,0x8420080001040009022,0x8000000a10b48318820]
private def triH10Page1 : Array Nat := #[0x111211014e00c08181e1,0x38040090015000002003,0x1c19380a0,0x1a0be00000000000,0x11ef000000000,0x0,0xc02d0000111dfb1286,0x286c121ba800,0x58000000003329600000,0x1f12851f50ca2b8c9cde,0xc5100480200000117d8,0x55f422b8000000000000,0x61d497658001650,0xec4057ad17280001806d,0x1809100001c0,0x3053f8276000000000,0x7b00000000000000000,0x600b1c1185e83400006,0x2481e000000000000,0x6dc4800000000000000,0x1a9940000,0x1417300000000000,0xbe34000000000,0x68006201a8000000,0x2800006d4c78099e36d6,0x121f0007c60000502,0xd800000000008a800000,0x33112000000001c60,0x0,0x0,0x48770000000,0x1a1d5000000000]
private def triH10Page2 : Array Nat := #[0x28529570000000,0xacd19580000000000000,0x1a19f80001c06ac88,0x5647200000000000000,0xb706000022878000,0x1d1fe800000000000000,0x0,0x7452a000000000000000,0x0,0x80e1ec81ce23aeb25600,0x416100001,0xb066d9c84e6ace1c4800,0xe9457154c00001,0x4f80000000000000000,0x600003d0f8000000000e,0x2b090f3e82e200001c2e,0x1093e000048134000028,0x6804e0000000008229,0xa1688000000001009400,0x386d2000000500,0x5174a0000000,0x502dc00000,0x3d21e7460000,0xc92b780640,0x0,0xa01100,0x88f546e0000000000000,0xc5efa51cfa06c80000e0,0x4a0000683e4a1c1e030f,0x47c0000000001045ec80,0xc1da1,0x0]
private def triH10Page3 : Array Nat := #[0x1d46c000000000000000,0x0,0x1c7a6000000001007300,0x29a88ff6002800000000,0xa050000000000004d9c2,0x64b5c03da,0x83e60d04000000000000,0x718bc000000001c204c,0x3100000000000000000,0x4000000000000000000b,0x313b05c0000000000a84,0x12dec0000000001a,0x0,0x0,0xaa000000000a92080000,0x923460156085a0000302,0x180b20000000007,0xa04500000000,0xa4241ec70a0000000000,0x616a5036,0x8000000001a44e000000,0x617f,0x0,0x47021200000000000000,0x184,0x285eb31e50a47d72000,0x0,0xb3100800000000000000,0x60ca5b1fe21b2ba4b,0xb71000002c890000000,0x1fdb1b40000000000000,0x7317600000000109]
private def triH10Page4 : Array Nat := #[0x1c12c0b254fd9680000,0x0,0x8d8158e22e00000c0c90,0x7066f8d03f001c811,0x0,0x0,0x3090a000000,0x782120000000000000,0x10dd60000000,0x411970606,0x0,0x707f800000000000000,0x0,0x1609e832340000311760,0x22368000,0x0,0x347b80000,0x12013a8ce00,0x0,0xd0ae5059ee1bc800,0x38000180d00000000000,0x170a0668bdf6f369b59d,0x9ed05a8711819c505327,0x60291a0cc3054,0x80000e0d300000000000,0xad9179400000000191f6,0x5c18b21a2e051630,0x0,0x1a04dcb1d60000000,0x10000000000000000000,0x792,0x0]
private def triH10Page5 : Array Nat := #[0x1be59bd8000000000000,0xc87ae000018591893938,0x33ae8324a1c800009115,0x21a7351720000500bae2,0x6521d880000000074824,0x4d64197b36d56142a08,0x1918cb845e0df2e,0x0,0x60000000000000000000,0x380c200001e62,0x80000000000000000000,0x4c5fca817d1d7,0x3e7b920a98000000,0x0,0x1f1f3837ac424b000,0x392d400000,0x0,0x1e0b6000000,0x2c00e00000000,0x6468c000007476000000,0x1b1523200000000040fc,0x504c0c9,0x1ed36047e2000000000,0x3940000000000112800,0x3830d5927f10e200003,0x5e752000,0x205aa0000308720,0x5800000636e34cac8000,0x39744000000000000018,0x7ead19600007b6a40000,0x5e90c70ed00000ec,0x0]
private def triH10Page6 : Array Nat := #[0x0,0x8000000000000000000,0x85f370c,0x8000000001c0bd800000,0x5012fa0346824,0x1863a000000000000000,0x484c4002a,0xcc9e8000000000000000,0x67a0c608264000000000,0x824ea1280000b47f385,0x80000911d6823600001,0x5cb8000001f4f56d5816,0xc176800000000287a01,0x91400000000000000000,0x547c4000000000000008,0x30754980000100324521,0xe0,0x482b8000000000,0x0,0x380000c18a0000000000,0x88d3447f51f500001a1b,0x1085f800000000447892,0x6cb2de6dc7f400000000,0x56bfd80b00000000053,0x143080000231720000,0x8e0000000000000000,0x26000032634000018102,0x813a000000000186,0x8000000000000000000,0xe14,0x0,0x0]
private def triH10Page7 : Array Nat := #[0x5878c000058808000000,0xfcd9749c01f000000000,0x310240374308a434e70d,0x4000000000409b282fb,0x1860000000010155c03,0x401d600000000000001,0x0,0x0,0xc00d8000000000000,0x0,0x53800000000000000000,0x1c1,0x60dd328048720448300,0x47aa81de104f6cdc3352,0x443b821b368453d10a3,0x4a680001404a0881a000,0x40000000008c7243022d,0x26000000000000004b28,0x8000000000000000004b,0x508004151,0x2621802e600000000000,0x16c6c8817e0000627ec,0x0,0x2019000000,0x8052f0844000,0x340e3d03980000000000,0x507260000581e,0x0,0x4c80000000000000c060,0x6cff000003d,0x1221f00000,0x1e065642d20000000]
private def triH10Page8 : Array Nat := #[0x95c18e556a8000000000,0x414700000cc7,0x6c93a03f40000708c80,0x778a200000000,0x1c2dea1a9d0106217380,0x12c8bd88e8a13c,0x2170ae4c400,0xa05180000000000000,0x87b8000000000f0da800,0x2023021f60000000002,0x110f86ef18872068e000,0x600000000000003058ea,0x16020083de2113807a,0xc473820b048364000000,0x5b6b0000000001ce31,0xa1f51084200001261000,0x58fa29000008da070731,0x1e9eddea31e0207ecb0,0xf650fe00004776000005,0x386d0000000000215,0xe0b38000040ad800000,0x0,0x0,0x1519800000000120db,0x300be00000000000,0x1c04b00000000067672,0x825931f9000000000000,0x3367d160f60000000002,0x603980000a12,0x0,0x0,0x60b08000181e580]
private def triH10Page9 : Array Nat := #[0x550320000,0x6878a2db6201fe00,0xb218a07ae7882,0x48e00000c3e95e12800,0x4a82400000000000000,0x116e000007d71a000,0x2ddad800006955800000,0x119c2581d,0x0,0x34800018db9c08c00000,0x1d14ba047f41,0x3a817c387cc209ad1182,0x72c0000384,0x802f2a4d000000,0x652000,0x1c04e7856a9102800000,0x73c00000000000000000,0x765c000000000000028,0x4c800000000000000000,0x4050800000015f072ec0,0xaa0500000000000001,0x281ebd4c000000000000,0x3b73c00000c69a00006,0xc0f000000000485d6000,0x18c67800000000408466,0x4086800000000,0xb8321819af584a162080,0x1615b8000120cf,0x6101ee00000000000,0xaf6a27000000e3f306c4,0x104,0x415b00000e1840]
private def triH10Page10 : Array Nat := #[0x587bbd05d90782000,0x14017800000000000000,0x69e00000000000000000,0x121c9154ee518378,0x7171,0x1120908f54db38000000,0xf9320000300dc,0x1490300001a970000,0x0,0x5b00000000002d74e000,0xc000000000a0793c3115,0x4133203b200001474,0x800000000637fc01d400,0xedc854000007f9318006,0x1a0,0x0,0x13158ccf6000,0x3087ca00000000022200,0x1dd,0x502cc0000102e00,0x89340d6e890c00000000,0x40e1486a2a20130,0x0,0x4016000007888200,0x0,0x80c4c0d580001a16f000,0x80000000001029800000,0x607,0x547740000000000,0x1b9520000,0x1614c6a17c000000,0x0]
private def triH10Page11 : Array Nat := #[0x0,0x2c04dc31c,0x114a5dc6720000000,0x1264c00000058a00000,0x0,0x0,0x82600000000000000000,0x6006f81df00,0x281bc0000,0x6812600000000000,0x2b1b6000000000,0x105620000000,0x0,0xd5d5987f0000,0xd79c4000000000000000,0x5862,0x9a850000000000000000,0x784ce2228,0x400ac00,0x88000000000000000000,0x8173a18e000010187a02,0x190b38000101853,0x20380000000000000000,0x8000000000000000001a,0xe4d6d85c80000543a,0x1420a80000000000,0x2f8000000002b05c0000,0x1852a000000001cc,0xd200005a88930c780000,0x87409a1c000000000347,0x401c600005,0x0]
private def triH10Page12 : Array Nat := #[0x3b1200000683b80,0x7ea00000000000000000,0x4c,0xa4000000000000000000,0x50,0xe0a0fee40d6000000000,0x60200007064a0000080,0x4,0x0,0x0,0x120cb8000000000000,0x80001807040224000000,0x304a21201,0x0,0xba00000000000002a840,0x1e48d800006dfdc01,0x140d98,0x9b2d037aa0b780000000,0x146160000000000c78d7,0x1e2220000000000000,0x800016c071034a4dc500,0x1021d1e7eec188,0x2b782a4c5a03bc00,0x5283d0d6828470,0x84c80000706b3a031800,0x1073400003,0xdfc3732000000000000,0x8,0x15a20000000000000,0x1b0d400,0x0,0x254380001e5d08000000]
private def triH10Page13 : Array Nat := #[0x1a8000070358,0xcdc8000,0x30000000001006000000,0xa19000000000608978cc,0x82035c8926e0de00001e,0x6110000000000000d,0x531f23c8700000000000,0x2ba09240000000000000,0xed67800012c8c211bc4a,0x78000000000000000000,0x442bf4054f81,0x3071400000000000000,0x5c8000000004045a000,0x12dad8000060b4a09285,0x3ea023f41f600007375,0x288f2000068,0x1d80000c180000000000,0x55b88000000000000132,0x7b22aa23400000,0x2c7e60000000,0xbc019bcda7000004a170,0x60753515be08,0x80000000000000666cc0,0x65800000000000005351,0x7317181f850720a1c310,0x453e6aa0000536720000,0x9d,0x0,0xc4204e3d788380000000,0xf9164a62228000000002,0xc1c,0x1a48c800000]
private def triH10Page14 : Array Nat := #[0x7dc00005943f99f18000,0x438f6000000000000050,0x5800000f21c604dc0000,0x1e19d0000161,0x88000000000000000000,0xfa1cc03,0xa0000000000000000000,0x20dd80001853,0x0,0x65368000,0x0,0xfb800000000000004187,0x51,0xa00000000000000524d2,0x3879a0000298,0x6824002018,0x707b4000,0x445120000000000,0x202000002442adeb8000,0xd822000000000000007c,0xc12e,0x603d8000000000000000,0xf13d707f4000000001,0xc7ba0000000000000000,0x110d5004d0811f7,0xca280000000000000000,0x4000071660000000001c,0x2076,0x5c872024080001364280,0x61281f1424d605bad62a,0x7847a000000000c0,0x3a37c0000196ac]
private def triH10Page15 : Array Nat := #[0x16dcbbf38e0000000,0xc80000000000001c0858,0x2257026e0000622adc02,0x800000000141bfa83a8e,0x1a009a06a,0x1a02998,0x6823d6169000000000,0x0,0x80fc80000,0x1e069bb6f60000000,0x101ef8000000000,0x28b40000243e2000,0x121ea800000,0x0,0xad68160dc80000000000,0x4837c000000001c027,0x121e70000000,0x0,0x6db20000181b7800,0x2678aa00000000000000,0x740bc1ddd00001246,0x2021c0,0xc02a8c6def9ae0000,0x23726000000000000000,0x5c0000000007018d61a1,0x2c7d800000000382ca00,0x1468000110bf00001,0x160e5f82828539800,0x1c2410000000000,0xf180000000000000000,0xc3a5a1bb466b09,0x71cc0020000000000000]
private def triH10Page16 : Array Nat := #[0x586aa00002025e00002c,0x5875bfd31000018a1f,0xd1b4de5b000000000000,0x32bd8e8000000000091f,0xc7fc0000000000000209,0xcd08b4a20be2883617b1,0x13e80000000000001e08,0x5822c000000001e,0xe1380000000000000,0x748539ad00000000000,0x108000000002b8fa0000,0x8120d871d42210581772,0x56591c2320c812cf08d5,0xa1840000000000000471,0xa03fc00004070a21ece,0xa4f403800000697c11a1,0xe000034168e05e80001a,0x7a0c0000131de0c7b,0x0,0xbc0000150e2800000000,0xc09c8000000002c1ca20,0xedce208de00005a93e,0xc6fc000000001a0e3000,0x147a5064e6,0x1a24d80000000,0x51b9000000000000000,0xce00000000000000000,0x1d1ec20,0x1e000000000000000000,0xa1d78000000000000021,0x12000000000b49f00000,0x100e9b16]
private def triH10Page17 : Array Nat := #[0x106f9445e0000000000,0x0,0xe230ec3300000000000,0x631ed8ddb0000,0x1008335468000000,0x116640000284f3820c,0x13e350000000,0x722480000,0x2128c0000000,0x8cd28000000000,0x0,0x1b1fa000005486000000,0xc0328000,0x43c0000000,0x2c2e3e949e923a2081,0x127f067200002488c00,0x1c00f7648ba000000001,0x1037946,0x4c86f41f90,0x34609409300000000,0xa0000027d2e040505720,0x2878e601fbc7c,0x6866c462680000000000,0x732d04036b053a0000,0xc5018000000,0xf400007854c000000000,0x60664b225186,0x0,0x0,0x3a1fb000000000000000,0xe800004373e0000343c,0x1ddc89b224000038]
private def triH10Page18 : Array Nat := #[0x141a0ea4ae0000,0x11e7cf6c600000000000,0x64c067b08b0519f9c72d,0x2470c6a00000a232f37,0x584458d054fe91439acc,0x3068c000000000761,0xe00000c3ae8e358f8140,0x4eb076d,0x4815c000000000000000,0xdf000000000000000000,0x51,0x1216500000,0x703d7e15e000,0x380347a0f88794607d8,0x0,0x648298029000000,0x486a0af8000000000000,0x2f390c1dd16,0x5f6c860a7800000000,0x7e2f8000101e8f800400,0x4057e000050448,0x9a0d80000b45d000,0x61885e00000000000000,0x6c82000006306801a,0x60000000000000037600,0x7344165bb24200000865,0x800016a28383e0d19c74,0x42136aac627f46fae018,0x5033c0000000007d,0x14000000000000000000,0x2827000002d8,0x2e217a00000000000000]
private def triH10Page19 : Array Nat := #[0xa0eb88c490aa8000055b,0x6e02b8892a10bc38068b,0x6a3d20b6069be218ab1e,0x1818a80000000064,0x0,0xa0388000000000000000,0x61cc0b00001cdc880000,0x308,0x38000000000000000000,0x38473200,0x3097800000000183be0,0xac910f6e6e17d8000,0x5811e000000000000000,0x0,0x0,0x12c0d800000000528be,0xc151a1db000000000000,0x85057600000000000004,0x4615430040ae880eaa09,0xae00a407880000707c98,0x7b7e200007830,0xb0ab8e50a000000,0x79b0262ed37083d40000,0x4c65982d5edd18000181,0xcca156d852c2914a0199,0x5f80000000000000437,0x8781601e483c225f10,0x4748029422085073a000,0x8c1d30d63c0000000013,0x80c000018643c0fb801d,0x800000000000002a2cf0,0x86d074600007a42361b6]
private def triH10Page20 : Array Nat := #[0x2812341,0x7135c0000205b8,0x62e2521f04ee0000000,0x3805d00000304fc00005,0x4e71675b,0x2a17a3c69661942b75a0,0x7a37e00006882,0x80000212a00000000000,0x6001e000000000e016,0x51fc900d5217f0429200,0x7a84d,0x0,0x0,0x16560b54100000000,0x1e000800000,0x17600000000000000000,0x52,0x14800000000000000000,0x2a64e00000000140,0xba000000000000010252,0x223be032c0000556,0x4046c0000708bc00000,0xa2380000000000000000,0xe18c000018,0x1c800000000000000000,0x92846000000000000048,0x3a80000a1edb84f51229,0x11a56e83800000000041,0xc9607d5067a000010550,0x281ac0000524,0x70000000000833200000,0x22469852b1ea337da023]
private def triH10Page21 : Array Nat := #[0xe00000000021449480f6,0x20402201d3c71,0x80000000000000000000,0x4779c0000000012169,0x162270000000,0xbc000000000000000000,0x404140000406,0x0,0x6b29c000000886000,0xc0000000000000580ec0,0x5ae00006d19a80798c1c,0x80000000044674620285,0xec800000000000016a0d,0x30,0x1206580000000038608,0x6a35e0000000,0x21160,0x2010a000000000000,0x437f840c2000000,0x3440000000006d3b0000,0x7892200002a81a4921e8,0xa8560000,0x1c9e88000000,0x2028c,0x14238800000000000,0x681a400004060e61388,0x120fa80000000,0x521910000000005575e0,0x1ca0c787a,0x70342000000000000000,0x72a858c0000703820000,0xe071684d4cc]
private def triH10Page22 : Array Nat := #[0x7800002091d80ba00000,0xc125000000000502,0x536ac00088000000000,0xa750104c23980000000,0x18,0x12121d619400000000,0x1459200000000000,0x448000000000000131f4,0xa2390000000000000102,0x684dec53b00001,0xb04c84b1000000000000,0x111cee23df81969,0x11980000be4d00000000,0x71268000000000c,0x41bdd05e2e1048000,0x0,0x5a17361b8536db20d7,0x610a8000000002039200,0x502a9a1c5fc366,0xbd1e800,0x160d48,0x47100001a2143038a000,0x416d843e5403e800010,0x4245000000000,0x1a048322310c7e00,0x6e000000000000000000,0xba1d8000000003b043b1,0x3800002851000000c7e0,0x478600003818aa238312,0xcf049319e18000000002,0x17b8000000003840090b,0x601a00000000006]
private def triH10Page23 : Array Nat := #[0x42e00000000000000000,0x696318da20c3ea000048,0xca186b0e013433d20000,0x1297813c0000000012d,0x780000063ef299a80001,0x1ea83260000406,0x18d6fbf36c00000,0x50100000000000000000,0x1e,0x63600000000000000000,0x1017480001311e20,0xcdc0,0xe2198000000000000000,0xb1c08fe126520e75d51c,0x1014db031a0000481,0x586660000288d800000,0xb30000191e680000000,0xe0000084a74101408fa1,0x844a055ed28120a04886,0xe1b57329a00001d,0x670000000003302431a7,0x803ce085201,0x90f2f0876000000000,0x3e20000000000000000,0xc00001f1201031e00004,0x120a8706894db,0x16175000000000000000,0x4ac00000000000000000,0x18dd3ca4e8223f68,0x4831c8dc100000c094,0x4861fc78000000000000,0x98000000000000000001]
private def triH10Page24 : Array Nat := #[0x10122000000000093,0x580000812a9323800000,0x4c000011d1780000ada,0x10d37d0701c1d8000016,0x61600000000000000000,0x1aa2a80000a88e70,0x1a0bb800000000,0x400000820d8000000,0x1,0x4c720210f800,0xd8000000000000000000,0x78088a0c8f822ba01,0x586d80000000000,0x0,0xb684000000,0x6092e0000,0x0,0x141265b077ec70b47b4,0x689,0xda2d8,0x1c123062000000000000,0x94141a2188c1ba681170,0x5b621412ff858,0xd84bc000047176000000,0xd3800014626000010212,0x30,0x7e000000000f05b3c488,0x852400000052e00007a8,0xb0000000002b7aad923d,0x78817ec5,0x14052000000000080b80,0x6800000107ee30590000]
private def triH10Page25 : Array Nat := #[0x80632000000000000040,0x28800000000000017150,0x95d830043e5,0x485ca00005a206,0x0,0x0,0x21b000000000000018e3,0x20000000000860c84396,0x788b,0x3803de1e480000000000,0x101d600001522c,0x300cd41718000000,0xaa0000602b200006039a,0xe060eb1,0x38000000000000110a80,0x432d21f,0x4000c0000000000,0x1074800000000,0x80000e0f200000000000,0x15036,0xedce8000000000000000,0x3016c40823841a,0x0,0xaac7f800000000000000,0x1205,0x72668e216000000,0x1d0e3347cc00004c32,0x81b180,0x2980001214a000000000,0x18a,0x0,0x80e7800000000000]
private def triH10Page26 : Array Nat := #[0x8d3c0000000000,0x4821ec4d4a010e000,0x486f08636804760,0x8c9e7b25c00000000,0x73237cde648814000000,0x0,0x418f0000121269321c00,0xe5710500001c1d296766,0x282a0000167f0e03f584,0x1d116d,0x1704e50c000000000000,0x60000000000000747a14,0x10ca50000000004817,0x7d1a011eb80000000000,0x56488aa0000185beedcc,0xc78200000000021,0x1658b00000,0x83fe0000101240000000,0x5318c000071746b8a0e,0x17c6000000000000,0x0,0x89f214d0000000000000,0x1c60c98598000018,0xb11f,0x11e70000000000000000,0x60000000000000000000,0x3847521dcd83,0x0,0xf7fa0000466a8000,0x517400,0x0,0x1e0a92c6fe000000]
private def triH10Page27 : Array Nat := #[0x41fe800000000,0x422de03c78a27a08f000,0x6009c00004893b,0x1b541800,0x20000000000000000000,0x54800000000000001d0d,0x504c6f,0x69870d900001812d0000,0x6b,0x3856900cd,0xbdd40864ce2138000000,0xb78dd59c2ea000000000,0x88a0014600001a044686,0x7c00bc10f7,0xc7d8000000004c808000,0xc0000000000000537629,0x51400000244600000025,0x4002d71f1c8,0x0,0x0,0x2827c,0x41000000000000fd800,0x29420000000006,0xfe00000000000000000,0x80000000000000000012,0x8b29948fb6de0000683e,0x1b25a00000000071e107,0x1e8d8800000000,0x0,0x4045000007b5a4,0x0,0x3c48a00000000000000]
private def triH10Page28 : Array Nat := #[0x1b05e000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x284b60000000,0x3815a00000,0x18f805c47dcbf0314000,0xe1a18000081c6aa4806,0x1a1fcf80d251fb401d,0x3db500000000000,0x2488e8d35,0x7083c00000000000,0x0,0x2190116b00004800,0x962c8000000000,0x1680c3f80000294f0000,0x4824e41a4800004,0x34961ad5093000000000,0xf82fee1d7483a3d48990,0x4b8a02280001adb1,0x4e79400000000000,0x38000000000c141203a4,0xb01e0000000000000783,0xca82fc000000001986dc,0x5af38432000000001e01,0xfb1e880000000000001b,0x7370,0x0,0x101ea]
private def triH10Page29 : Array Nat := #[0x43223a1618000000,0x0,0x1e544000,0x432a400000,0xa59880000000,0x222e20000697a00,0x25bc0598000000000000,0x80001609fb61fc000020,0xfcdb,0x0,0xb8000000000000000000,0x480140000386,0x20621a18d0000000000,0x40468000,0xb222000000000000000,0x17107280f061398000,0x6828a603b80000000000,0xc0b9282340000,0x1a0470000000,0x9a0b80000b85580000,0x810c8de7f08ccd9ff800,0xf6c822407b0000000005,0x30a,0xa00000000000001c69e0,0x1820ef328200004b1d,0x26801700f80000000000,0xc067,0x177c200,0xc00000000000000408d6,0x45db204554053183,0x314e40000402b400000,0x12000001b46700000000]
private def triH10Page30 : Array Nat := #[0x16,0x181368000,0x6053c000000000000000,0xf3800000000000000000,0x70718c5,0xc99980000,0x439d050f000000000000,0x0,0xa0f80000a07080000000,0x1810c000016,0x312ec77b8145c1c78000,0x110178073f0,0x10cf4000010e42,0x500e400,0x4083e4dd700000,0x35460000000000000000,0x1,0x16c80000a08680000000,0x1e85e000000000707c38,0x108ec00000a0d18000,0xa83b5c06b80000000000,0x4c80ba105,0xc1088000000000000000,0x28000000000000000000,0x7d0,0x28000181133b20000000,0xe1f400000e0f,0x0,0x72b00a5c42a600000000,0x482ac000000000000038,0x0,0x536b200]
private def triH10Page31 : Array Nat := #[0xed48d5e057439b8f8370,0x33774e1c0e03,0xf800004046d087e00000,0x1471a000000001414,0x1205b800000000000000,0x171c6087e9a88d8000,0x0,0x1c1c2,0x7c87400000000000,0x2040a,0x0,0x38000001d98000000000,0x1593,0x60000000000000316460,0x1f229000000000182d,0x547d641e180,0x203916106000006176,0x40838000000002c3ba00,0x44000000000000000001,0x8c5d747c20000687,0x78000000000000000000,0x9e300286000000000e05,0x4,0x68a0000000003e400000,0x78496000000000000033,0xb481f80000000000000,0xa1030000000006079f11,0x616b4c67c000000000,0x37f440a880000c108000,0x7107eb8da98000000004,0x211,0x1a8a33865800000]
private def triH10Page32 : Array Nat := #[0x33601648000000000000,0x50676e154800010076e4,0x38098000e406e20000,0x2944c01652020ba3e200,0x12c1c9143bd532c75bd,0x8183080160000000,0x1f0b6a059bace88,0x483030177b00c8000,0x20d8ec678ac59800000,0xe21ef442e00000000,0xac7f000010c2380,0x58605e21c352980000,0xe05f0a8236c868000000,0x5c00007002e000033240,0x580,0x85e5092c9b15ed0e18,0xfeb835e00000e70e000,0x2ea0000500f55,0x6d3e23e0081820898000,0x16c5e93214c077d5,0x587da0000000000000,0x5a23200,0x37c226c4654000030218,0xe159483,0x160550,0x0,0x2a191800002143800000,0x46aa0bcfb184c025e80a,0xa15118662000040,0x303ac00004b5360000,0x4a378000000000000000,0x0]
private def triH10Page33 : Array Nat := #[0x0,0x4824b70a528554546e0,0x705f4000000000000,0xe610b00001e024000000,0xa1078d15,0xa168e0000087de000000,0xbe000000000000015098,0x71e38000000000000139,0x140000586a0000000000,0x302,0x5d767cdd08000000000,0x70733a1f580000000,0x61777033bb0c2884440,0x2080043a100eef471,0x9519f21cdb8316000000,0x28522a1de,0x40af0000000000000000,0x0,0xf92e0000000000000000,0x4874200006c6c681308,0x43e6000,0x4132800000000401880,0x65400000000000000000,0x18880407f6000028,0x1adbe,0x41b200000a1ce0000000,0xd381e60000000003b1f5,0x80f800003c4ea0000688,0x1,0x17eed768000000000000,0x190ac8000000005c3dac,0x90ff0bd8000000000000]
private def triH10Page34 : Array Nat := #[0x1d86400000000078,0xe10d,0x6076e00000000000,0x483200000,0x0,0x70000000000000000000,0x18a3,0x160ca80001253e486ba0,0x37232023b0000,0x800000c74f8112000000,0x5c7460a000000000f234,0xeced00000000000001e1,0x60828000000000,0x61eb000,0xbb008c65293693a00000,0x160e,0x18008000000000556dc0,0x61c88b4d200000000,0x14dd980,0x142237567ff5cb,0xc1abb845600000000000,0xc445a300001201000000,0xc09d000000000556,0x18000142267803a00000,0x40600001d0b8402edcda,0x800000000121f9e08032,0x47e1090000000007b08,0x587bc7dd67476400eaa8,0x440ba81b98076b0197,0x62107b15600000000000,0x8f4c1b000000000781fd,0x42320000000000000308]
private def triH10Page35 : Array Nat := #[0x28067cc7ae891000005,0x2168210000000000000,0x3a182f36e80000000008,0x17e000000000d1f21029,0x81b6610dd4088000079,0x2806c0000,0x401c780de00000000000,0x6880001a184e88bf,0x920000000000e53d800,0x5326c0000000015df8f,0x1ca3684e000000000000,0x8c24f56701a1b580000e,0x50800000000000001853,0x5062581027460600007e,0x8280001719e800000000,0xe88e8000120,0x21a500000000000000,0x25b301b9000006c93000,0x60f38000001070,0x0,0x6245e86fde150cc1c60,0x40a6868cc00000000,0x60108821e00,0x73d43fe0000764a0d1cf,0xa00aab2076053c0484cc,0x38834,0x84fe000000001606e000,0x1b930c87fe00003,0x83180000000000000000,0x20000000000000000006,0x1e246a88566a240323,0x88baf1cd80]
private def triH10Page36 : Array Nat := #[0xa3800000000781920000,0x2c9180001f1da80001a0,0xa1e154848,0x350000000001c128000,0xd6b6a1608ef3734c2463,0x1485,0x6ca7800000,0x0,0x0,0x76380000000000000,0x61920000000004473e00,0x9161ddba862e09a28426,0x305b40000084,0x547b200001074e00000,0x52700000000000000000,0xc0b4382c400003288a5,0x3817400000000,0xc069600001372b621700,0x688105183,0x7415400000d46a00,0x6026a22dd8ddf7c7fe,0x5b122154f7644207000,0xfc6116c0773b7e841ab0,0x5648c000040428a88,0x80000000019487800000,0x9361c3f485400005755,0x702da0000405ae000060,0x603c40000000000000,0x0,0x324ee000000000,0x18127000000000000,0x243d600007c6a0adbe8]
private def triH10Page37 : Array Nat := #[0x0,0xe4846bf77a0000000000,0x302a,0x8000021b77b692000000,0x5c3dde23d,0x7a44400,0x78619aca600000,0x46980000000,0x766ae000000001e0638,0xb1d68197a2100000000,0xde1e00001b62e4050ce,0xe8d800000c1b08000,0x12dba80000000000,0xc572691013e47680288f,0x108,0x0,0x2869b5b0800000000000,0xb8000000000000079c34,0x31a90000060d,0x0,0x122078000160818000,0x2a38581a900000000000,0x7298256ac58486fb805a,0x120c1d83d300,0x0,0x5776ee24e000,0xc9f8402101ed16220e80,0x185e0000000000620,0x200000000081af800000,0x4016,0x1561300000000000,0x2fe840e00004a9260000]
private def triH10Page38 : Array Nat := #[0x2054280a000004077f96,0x5e00003890800005376f,0x4813f2200000120d3d96,0xb00000000000001910d7,0xca1,0x106900,0x0,0x1084c000000001014800,0x505d70024864a,0x5803000000000000,0xcc000000000c4cf28368,0x1e08080000613b183,0x48b81980000126270,0x0,0x0,0x237a94ca38000,0x6283a00000b050000000,0x20118000000000c4d6,0x12a2a0000000,0x104ea80000000000000,0xf8560000000008149800,0x4,0x0,0x90d0703100000000000,0xfea6258000061420000,0x1804e800015222a0,0x1a80001a15280001a20b,0x2d8000142,0x91108b3477ba07c80000,0x87e20000283d00000707,0x3867c00002b04450d1f,0x7c32a000000000000]
private def triH10Page39 : Array Nat := #[0x1d021c055c0000000000,0x4482b211b8000,0x0,0x0,0x602f400007075600,0x0,0x0,0x147f1d8678000000000,0x337360000716e8000,0x971d5000000000000000,0x24200d52805001ff2c21,0x8000000006c4f2e09568,0x8231,0x340b0000110c6fd02a00,0x4db728086000000000,0x64cc0000000000000000,0x1604ac]
def triH10 : Array (Array Nat) := #[triH10Page0,triH10Page1,triH10Page2,triH10Page3,triH10Page4,triH10Page5,triH10Page6,triH10Page7,triH10Page8,triH10Page9,triH10Page10,triH10Page11,triH10Page12,triH10Page13,triH10Page14,triH10Page15,triH10Page16,triH10Page17,triH10Page18,triH10Page19,triH10Page20,triH10Page21,triH10Page22,triH10Page23,triH10Page24,triH10Page25,triH10Page26,triH10Page27,triH10Page28,triH10Page29,triH10Page30,triH10Page31,triH10Page32,triH10Page33,triH10Page34,triH10Page35,triH10Page36,triH10Page37,triH10Page38,triH10Page39]
def triD11 : Array (Array Nat) := #[#[0x1fc10,0x1fc20,0x1fc40,0x1fc54,0x1fd20,0x1fd40,0x1fe10,0x1fe20,0x1fe40,0x1fe54,0x1ff40,0x1c0c080400186,0x1c0c080400146,0x300c08001c046,0x4002,0x280c080400206,0x940c040020086,0x240c0804001c6,0x280c0804001c6,0x940c04001c086,0xc042,0x300c080020046]]
def triH11 : Array (Array Nat) := #[#[0x11010000010000020000,0x21301000111001001000,0x43130500001011120112,0xa1000013110030000020,0x101113122030001000,0x3800200000012021700,0x2338d1680000000000,0xc2e800000000001725c0,0xb7c8b254a019800071c0,0x6a8000000000000000d4,0x10,0x760462ee4a2800014f4,0x706e0000652c000000,0xa2f00000000000000000,0x16d3c05200001073,0xe800000000003822000,0x20300000000000034,0x43048000000000000000,0x2a03203e0000000612,0x805a8048000000101780,0x141e580b9081,0x587c0000f698000000,0x0,0xe0000000000000000000,0xa8cc000043ca26,0x1201000000018a780,0xf102,0x60a09188000000,0x1c9a00,0x8d4c00000000000,0x1a340000000,0x8048c62800001a200000],#[0x1014f16e,0x2c000000000000000000,0x301580009fb461da4,0x9913a00000000000f836,0x61a40000000106,0x98d600000,0x60000000000030513f70,0x789,0x3837000000000,0x800011c9000000000000,0x680,0x8370000444a000000000,0xb796,0x42b8000000,0x18b0000000000,0x800000002c35d35b6a80,0x1b1440002bb,0xa0d00000000953600000,0x72d80000000c110,0x32bdb8fc0003512800,0xa7c0000000000175640,0xa000012300000000d55f,0x1a9,0xd2180000000d0c9a5680,0x186f000000000000,0x0,0x6c2a240a89a000000000,0x610d4000000072023039,0x100ec000088,0x2c6a000000000,0x5036c5078900000,0x1d21c000000],#[0x0,0xa0000000000028a10000,0xd2f90d,0x8dac0000000000000000,0x1,0x0,0xca8c0000000000000000,0x84eb,0x5fde00000000000000,0x140830cf00003e600,0x0,0x29e927e7140000000000,0x11efb0,0x14000000000000000,0x0,0x0,0x194780002058,0x8044351bf28000000,0x145580000000ad400,0xe118ea82e4480000000,0x219d051151fc0005ab,0x1ce6c0,0xc20c00053ba0000,0x560000504c0003814000,0x38c84d7b8,0x1e1b400000000000,0x0,0x7bc570aa00000,0x90ce000018300000000,0x0,0x0,0xf0000000000000000000],#[0x362400000000000237,0x0,0x0,0xad300cf963ed6678b800,0x81bcd,0x3205d31bc00000000000,0x196438b,0x80fc0004c9b000000000,0x7d760002a0c8000b125,0x0,0x0,0x60000000000000000000,0x63000000000000000504,0x10,0x1810c00000000000,0x29000000000000000000,0x4,0x315300000000,0x2440000,0x6108000000071a800000,0xc00000003f5000000001,0x3602d000142c483f004,0x1b23ec,0x76c6000000020c9453a,0x0,0x36810000000000000,0x82a40002a810000,0x68480000acdc000000,0x0,0x20be000000000000000,0x768a000049b800,0x24428000a52200000],#[0xb81b2000000000000000,0x41b00000000281b0c0,0x0,0x0,0x0,0x341780000001e5b80,0x7448000000000000000,0x55800000000000000000,0x25a3c3163560000624e5,0x58c00000001,0x9b9800,0xa0f600000,0x3a004000000000000000,0xeb3200000005a2,0x0,0x0,0x0,0x0,0x76b800044744720,0x243a000,0x8270000410700002a940,0x0,0x3c34000,0x681a4608000000000000,0x1,0x401c6c00000003c4c800,0x2632804700000000a,0x284200007d8e,0x0,0x0,0xf07a000000000000000,0x1717c000000],#[0x81940000000c14c00000,0xf91a,0x20e60002007800,0xc8dc6338000000000000,0x22540000000318e,0x330000d81e0000000000,0xfa9c000000000000002c,0x3c5680000001,0x6288000000,0x3296000000000,0xc55c000000000000000,0x3e45800,0x0,0x0,0x0,0xc09a00000,0xd0000000000000000000,0x587,0x0,0x1736800028270000,0x2a732e80003965800,0x1c90d1ac23600,0x80000000000000000000,0x5f8000000000000002cb,0x2a420000d8bc21b21,0xa8834000000000004396,0x2b081500000000000503,0x304a00000002a,0xfe11a00010388000a112,0xa9ba000000071b,0xa36f63c0000000000000,0x90000000000000000001],#[0xa2ae0000000634,0x3c658000000000000,0x0,0x147b0000c634000000,0x0,0x122e000000000000,0x0,0x0,0x48b20000,0x485400000000000000,0x413c0,0xe0a400000000000,0x1e49000,0xb7180,0x91be000000000000882,0x54800000000000000000,0x2d,0x1d52000000000000,0x0,0x2822000000000,0x52400000000000,0x39000000000000000000,0x600300000000a,0xe00000002c5380000000,0x14db8000748,0x0,0x11b800050d30000,0x2e92a20001e334000000,0x46c1b24e8,0x0,0x1aad4000000,0x19de40],#[0x31c780000000,0x1914000,0xf99200000,0xcc0c6000000012d80000,0x3382b4ce00030620f7,0x404c0000000c63e00000,0x0,0x0,0xa2be0eb8000000000000,0x11247f6d60910000,0x91980000000000,0x411785cc226000000000,0xf8e2000000000000000,0x13afca27800,0x3db80000000b1100,0x0,0x0,0x193c0,0xae30000000000000000,0x70bc000000,0x0,0xf0000fac6c2cb8a80000,0x7c0e00018168000508,0xc0440000000000000000,0xb2764fa7400000000001,0x4104412e8308f9,0x226c0000000d03200000,0xf0000000055080001082,0xa88000112e0000000207,0x8d280000000000162519,0x1,0x1a85000],#[0xf060000045b0001428c0,0x809c000000022a4313f,0xe6812d9586e800,0x3e348000007c40d40,0x7550768e,0x2b5800000000c07000,0x8d200000000000000000,0x1cdb000000000000,0x48207d120000000000,0x29ac0001c1240,0x2dc300000000,0x39000000000000000000,0x406d4,0x0,0x6400000000b228000000,0x1c60000000000000,0x0,0xbf18f0000520c000000,0xa17a00002,0x1dad00006017a846,0x23800000000000000,0x831000000,0x0,0x22ac50420000000000,0x1c451ed6000169b40,0x60000000203834730000,0xb5700000000000705,0x12af6ed0341000000000,0x70000000000000000000,0xd08000000000000006a8,0x2c,0xe15dedfb09e6d34],#[0x0,0x50780fb2d1c00,0xad000000000000000000,0x2982307,0xbd5e00000,0xe116,0x19380000000003b800,0x0,0x0,0x61800000000000000000,0x4f540000000000000000,0x0,0x1e034000000,0x0,0x7184,0x0,0x68186b3e00000,0x0,0x0,0x62d40,0x9046,0xd000000000000000000,0x16c5c8,0x0,0x580700000000000000,0x381500000000a16c0,0x0,0xd3000000000000,0x51f7d4e0000e06431b40,0x30b805c6800e8aa0000,0x0,0x144c0000000000000],#[0xc532830000000000000,0x0,0x6238000000000010ab40,0x1,0x6f000038180000018000,0x32d98000000000028,0x400012d31443e0050000,0x461000000007b4,0x50d7000000000,0xe03c,0x5f800000014338000000,0x0,0x5f16c000000000000000,0x3ac838000171d4000682,0x1170000000000000003c,0x142fa052ea8e4195,0x2e4e000,0x18b30000000000000,0x1e0c4a21355c0000]]
def triD12 : Array (Array Nat) := #[#[0x3f,0x0]]
def triH12 : Array (Array Nat) := #[#[0x5800019082020709,0x92a10000014b80000000,0xeaa001820008a12037,0x569bde63000000000000,0x19a8000000001948c105,0x88000000000000000000,0x1135000001940000007,0x9aa000e880000074a001,0x3a40f140f2b,0x3a0000000000,0x200000010dc588000,0x79000000000000000,0xd1e60000000000052400,0x75000000004b8b0c0026,0xed000253800314000003,0x1c6800000000003e4000,0xe800ee70000006100000,0x694872659,0x8000016246480072a000,0xc8,0x2d72be2d8802951c0000,0x6133]]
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
  | 5 => (1,7,0,0,0,0,0,triGet triD5)
  | 6 => (68,6,0,0,0,0,0,triGet triD6)
  | 7 => (597,5,0,0,0,0,0,triGet triD7)
  | 8 => (1588,4,0,0,0,0,0,triGet triD8)
  | 9 => (1184,3,0,0,0,0,0,triGet triD9)
  | 10 => (225,2,0,0,0,0,0,triGet triD10)
  | 11 => (11,1,0,0,0,0,0,triGet triD11)
  | 12 => (1,0,0,0,0,0,0,triGet triD12)
  | _ => emptyPacking
def triI : Nat → Nat → Option (Nat × Nat)
  | 6 => triLookup 1 2 0 4 0 0 (triGet triH6)
  | 7 => triLookup 24 491 3 14 7 3 (triGet triH7)
  | 8 => triLookup 215 4409 3 17 10 3 (triGet triH8)
  | 9 => triLookup 606 12373 4 18 11 3 (triGet triH9)
  | 10 => triLookup 547 5471 5 18 11 3 (triGet triH10)
  | 11 => triLookup 119 1777 4 15 8 3 (triGet triH11)
  | 12 => triLookup 15 151 3 11 4 3 (triGet triH12)
  | _ => fun _ => none
def tri : Forest := ⟨63,12,fun i => triY[i]?.getD (0,0),triC,[],triL,triI⟩
theorem triSamples : properPairs (targetOf tri) (asRow fun j => (tri.samples j).1) (asRow fun j => (tri.samples j).2) := by
  apply chart_pairs <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at5 : block tri 8 5 64 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel

end PEqualNP.Outside.L_meta_48506
