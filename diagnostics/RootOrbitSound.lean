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
    exact nodeVerified_sound g 0 i samples prices syms (by omega) (block_at (rows 0 hk) i (by omega) (by simpa using hi))
  | succ k ih =>
    intro hk i hi
    exact nodeVerified_sound g _ i samples prices syms (fun _ => by simpa using ih (by omega))
      (block_at (rows _ hk) i (by omega) (by simpa using hi))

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

def triY : Array (Bits × Bits) := #[((bitLimbs [0x3fd03ffc083fffe01b,0xfcff81fe81ffe041ffff]),(bitLimbs [0x6d214fc403716c001,0xec77903690a7e201b8b6])),((bitLimbs [0xffe0381fffc0ffe1ec,0x1f01ffff01c0fffe07ff]),(bitLimbs [0xeb603a8b76c0e560e4,0x1500e75b01d45bb6072b])),((bitLimbs [0xc07fc01fffff03fe0f,0xe3f1fe03fe00fffff81f]),(bitLimbs [0x401b4014997a038a0a,0xe2d11a00da00a4cbd01c])),((bitLimbs [0x7fffe00ffffc1ff0,0x3fe0003ffff007fffe0]),(bitLimbs [0x302dab210f8cf81370,0x3aa21816d59087c67c0])),((bitLimbs [0x7ffffff000001fff,0xfc000003ffffff800000]),(bitLimbs [0x7637dbe210421dbf,0x5c004003b1bedf108210])),((bitLimbs [0xff8000000000001fff,0xfffffffc000000000000]),(bitLimbs [0xbc0804020420801fdf,0x9bcd7de0402010210400])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def triC : List ColumnInfo := [(0xff00ffffffffff,0,0,0,11),(0xffffff00ffffff,0,0,0,11),(0xf0f0f0fffffffff,0,0,0,11),(0xf0fffff0f0fffff,0,0,0,11),(0x33333333ffffffff,0,0,0,11),(0x3333ffff3333ffff,0,0,0,11),(0x33ff33ff33ff33ff,0,0,0,11),(0x55555555ffffffff,0,0,0,11),(0x5555ffff5555ffff,0,0,0,11),(0x5f5f5f5f5f5f5f5f,0,0,0,11),(0xaaaaaaaaffffffff,0,0,0,11),(0xaaffaaffaaffaaff,0,0,0,11),(0xafafafafafafafaf,0,0,0,11),(0xccccccccffffffff,0,0,0,11),(0xccffccffccffccff,0,0,0,11),(0xcfcfcfcfcfcfcfcf,0,0,0,11),(0xf0f0fffff0f0ffff,0,0,0,11),(0xf3f3f3f3f3f3f3f3,0,0,0,11),(0xf5f5f5f5f5f5f5f5,0,0,0,11),(0xfcfcfcfcfcfcfcfc,0,0,0,11),(0xff00ffffff00ffff,0,0,0,11),(0xff33ff33ff33ff33,0,0,0,11),(0xff55ff55ff55ff55,0,0,0,11),(0xffaaffaaffaaffaa,0,0,0,11),(0xffff0000ffffffff,0,0,0,11),(0xffff3333ffff3333,0,0,0,11),(0xffff5555ffff5555,0,0,0,11),(0xffffaaaaffffaaaa,0,0,0,11),(0xffffccccffffcccc,0,0,0,11),(0xfffff0f0fffff0f0,0,0,0,11),(0xffffff00ffffff00,0,0,0,11),(0xffffffff0000ffff,0,0,0,11),(0xffffffff00ff00ff,0,0,0,11),(0xffffffff0f0f0f0f,0,0,0,11),(0xffffffffaaaaaaaa,0,0,0,11),(0xffffffffcccccccc,0,0,0,11),(0xfffffffff0f0f0f0,0,0,0,11),(0xffffffffff00ff00,0,0,0,11),(0xaaaaffffaaaaffff,0,0,0,10),(0xccccffffccccffff,0,0,0,10),(0xf0f0f0f0ffffffff,0,0,0,10),(0xff00ff00ffffffff,0,0,0,10),(0xffff00000000ffff,0,0,0,10),(0xffff00ffffff00ff,0,0,0,10),(0xffff0f0fffff0f0f,0,0,0,10),(0xffffffff33333333,0,0,0,10),(0xffffffff,0,0,0,9),(0xffff0000ffff,0,0,0,9),(0xffff0000ffff0000,0,0,0,9),(0xffffffff00000000,0,0,0,9),(0xff00ff00ff00ff,0,0,0,8),(0xf0f0f0f0f0f0f0f,0,0,0,8),(0x3333333333333333,0,0,0,8),(0x5555555555555555,0,0,0,8),(0xaaaaaaaaaaaaaaaa,0,0,0,8),(0xcccccccc33333333,0,0,0,8),(0xcccccccccccccccc,0,0,0,8),(0xf0f00f0ff0f00f0f,0,0,0,8),(0xf0f0f0f00f0f0f0f,0,0,0,8),(0xf0f0f0f0f0f0f0f0,0,0,0,8),(0xff0000ffff0000ff,0,0,0,8),(0xff00ff0000ff00ff,0,0,0,8),(0xff00ff00ff00ff00,0,0,0,8),(0xffff,0,0,0,7),(0xaa005500aa0055,0,0,0,7),(0xc0c03030c0c0303,0,0,0,7),(0x3030303003030303,0,0,0,7),(0x3333000000003333,0,0,0,7),(0x5500550000550055,0,0,0,7),(0x5555000000005555,0,0,0,7),(0xa0a00a0aa0a00a0a,0,0,0,7),(0xa0a0a0a050505050,0,0,0,7),(0xcc0000cccc0000cc,0,0,0,7),(0xcc00cc0033003300,0,0,0,7),(0xf0f000000000f0f0,0,0,0,7),(0xff0000000000ff00,0,0,0,7),(0xffff000000000000,0,0,0,7),(0xaa55aa55,0,0,0,6),(0xaa550000aa55,0,0,0,6),(0xc3c30000c3c3,0,0,0,6),(0xf000f000f000f0,0,0,0,6),(0xf000f000f000f00,0,0,0,6),(0x2222222222222222,0,0,0,6),(0x4444444444444444,0,0,0,6),(0x9999999999999999,0,0,0,6),(0xa5a50000a5a50000,0,0,0,6),(0xcc330000cc330000,0,0,0,6),(0x33333333,0,0,0,5),(0x99999999,0,0,0,5),(0xaaaaaaaa,0,0,0,5),(0xcccccccc,0,0,0,5),(0xf0f00f0f,0,0,0,5),(0xf0f0f0f0,0,0,0,5),(0xff0000ff,0,0,0,5),(0xff00ff00,0,0,0,5),(0xff000000ff,0,0,0,5),(0xf0f00000f0f,0,0,0,5),(0xaaaa00005555,0,0,0,5),(0xaaaa0000aaaa,0,0,0,5),(0xcccc0000cccc,0,0,0,5),(0xf0f00000f0f0,0,0,0,5),(0xff000000ff00,0,0,0,5),(0xaa00aa00aa00aa,0,0,0,5),(0xcc00cc00cc00cc,0,0,0,5),(0xf0000f00f0000f,0,0,0,5),(0xff000000ff0000,0,0,0,5),(0xff00ff00000000,0,0,0,5),(0xa0a0a0a0a0a0a0a,0,0,0,5),(0xc0c0c0c03030303,0,0,0,5),(0xc0c0c0c0c0c0c0c,0,0,0,5),(0xf0f00000f0f0000,0,0,0,5),(0xf0f0f0f00000000,0,0,0,5),(0x3030030330300303,0,0,0,5),(0x3030303030303030,0,0,0,5),(0x3300330033003300,0,0,0,5),(0x3333000033330000,0,0,0,5),(0x3333333300000000,0,0,0,5),(0x5050505050505050,0,0,0,5),(0x5500550055005500,0,0,0,5),(0x5555000055550000,0,0,0,5),(0x5555555500000000,0,0,0,5),(0x9999000099990000,0,0,0,5),(0xaaaa0000aaaa0000,0,0,0,5),(0xcccc0000cccc0000,0,0,0,5),(0xf0f0f0f000000000,0,0,0,5),(0xff00ff0000000000,0,0,0,5)]
def triD5 : Array (Array Nat) := #[#[(natLimbs [0x4,0xbfba65094a1a764c520]),0x0]]
def triD6 : Array (Array Nat) := #[#[0x82fea584211760c810,0x82fea584210764c520,0xd0f65d75991640c810,0xe0fe1d75991640c810,0xd0f65e75991640c810,0xe0fe1e75991640c810,0xa2faa0945d9740c810,0x92fea584211760c810,0x83fea585211760c810,0x89fea585215760c810,0xa3ea9c946183244010,0xa3e6a094dd83244010,0xa3e6a095dd83244010,0xa3e6a394dd83244010,0xa3e6a395dd83244010,0xa3e6a094dda3244010,0xa3e6a394dda3244010,0xc3e66376d4e4244010,0xa3e6a094ddb3244010,0xa3e6a394ddb3244010,0xd2e659951d0704c810,0xd2e295961d0704c810,0xd2e695961d0704c810,0xb2e69874550704c810,0xa2f6989521d644c810,0xc2f6599521d644c810,0xc2fe599521d644c810,0xa2fe999521d644c810,0xa2f69a9521d644c810,0xe0f69487995644c810,0xc2f6a487995644c810,0xd2e659951d3704c810],#[0xd2e295961d3704c810,0xd2e695961d3704c810,0xd2ee95961d3704c810,0xb2e69874553704c810,0xc2fa6295213764c810,0xe0fa5785213764c810,0xcabe60925907358810,0xc2fe60975907358810,0xaabaa0752096458810,0xea364c832096458810,0xd2b659921cc7259010,0xb2be99921cc7259010,0x93baa787591628c810,0xa2faa787591628c810,0xb2baa787591628c810,0xc2fe6264592728c810,0x8afea584210764c520,0x92fea584210764c520,0x83fea585210764c520,0xc2f65094a1a764c520,0xa1fe9594a1a764c520,0xc2fe5294a1a764c520,0x0,0x0,0x36181,0x6e041,0x36181,0x6e041,0x0,0x0,0x0,0x1d8ae102],#[0x0,0x36041,0x16801,0x36ac1,0x16001,0x0,0x0,0x0,0x0,0x0,0x1c101,0x0,0x0,0x6e641,0xa401,0x1e101,0x0,0xbc1,0xbc1,0x0,0x0,0x1c101,0x0,0x0,0x0,0x6e641,0x1ec41,0x0,0x0,0x12001,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x5e041,0x0,0x0,0xc01,0x3e601,0x0,0x0]]
def triH6 : Array (Array Nat) := #[#[0xe]]
def triD7 : Array (Array Nat) := #[#[0x14b9961d0704c810,0x14b996dd0704c810,0x14b9961d3704c810,0x14b996dd3704c810,0x10be989917398810,0x1c3d765d5640c810,0x18bf87991640c810,0x1c3d769d5640c810,0x18bd84211760c810,0x18bf84a11760c810,0x1c3d769d6640c810,0x10ff98dd83244010,0x14f9961d0704c810,0x1cb9961d0704c810,0x18bd9621d644c810,0x18bf9621d644c810,0x18bc87991644c810,0x18bc87995644c810,0x18be87596644c810,0x14f9961d3704c810,0x1cb9961d3704c810,0x18bf84213764c810,0x18bf85213764c810,0x1aac832096458810,0x16ae9220d6458810,0x14be9720d6458810,0x16ae92a0e6458810,0x18bf985937358810,0x12bd96a0c7259010,0x12bd96a0f7259010,0x18bf87591628c810,0x1caf87591628c810],#[0x1caf97591628c810,0x18bf87991628c810,0x1caf87991628c810,0x18bf87991648c810,0x18bd86592728c810,0x18bd86992728c810,0x1c9e649cd6390810,0x18bd869927390810,0x10ff9661f5290810,0x18bc985917398810,0x12bd9620d7299010,0x18bd84210764c520,0x147f95610764c520,0x18bf84a10764c520,0x1cbd76590540c810,0x18fd875d8540c810,0x18fd985d8540c810,0x18ff985d8540c810,0x18fd879d8540c810,0x14fd979d8540c810,0x18fc985d9540c810,0x18fe985d9540c810,0x18ff875d9540c810,0x1cbd76991540c810,0x14fd979d9540c810,0x18ff879d9540c810,0x1cbd76215640c810,0x1c7d765d5640c810,0x197f875d5640c810,0x1e3f965d5640c810,0x1cbc945d9640c810,0x1cbc955d9640c810],#[0x1cbc985d9640c810,0x1cbd955d9640c810,0x1cbe945d9640c810,0x1cbe955d9640c810,0x18ff875d9640c810,0x1cbf875d9640c810,0x1e3d75991640c810,0x16bd97991640c810,0x1e3e75991640c810,0x1abf87991640c810,0x1cbc87995640c810,0x16bd97995640c810,0x18ff87995640c810,0x1cbf87995640c810,0x1d3d759d1640c810,0x1cbd769d1640c810,0x1c7d769d5640c810,0x1cbd769d5640c810,0x16bd969d5640c810,0x1e3d969d5640c810,0x197f879d5640c810,0x1d3f879d5640c810,0x1cbf96e1d640c810,0x14ff965d5700c810,0x1c7f965d5700c810,0x1cbc945d9740c810,0x18ff865d9740c810,0x1cbd84211760c810,0x18fd85211760c810,0x18ff85211760c810,0x1a7d85215760c810,0x18fe85611760c810],#[0x1cbf84a11760c810,0x18ff85a11760c810,0x1a7f85a15760c810,0x16bf97596640c810,0x1cbd765d2640c810,0x1d3e755d2640c810,0x1cbc955da640c810,0x18fd875da640c810,0x1cbd875da640c810,0x1cbd945da640c810,0x1cbd955da640c810,0x1cbe955da640c810,0x1cbf945da640c810,0x1cbf985da640c810,0x1cbd76616640c810,0x1c7d769d6640c810,0x197d879d6640c810,0x1e3d969d6640c810,0x18fd865da740c810,0x18fc9461e760c810,0x18fd9461e760c810,0x18fe9461e760c810,0x1af9861503244010,0x1cfb761503244010,0x1af9865503244010,0x1cfb765503244010,0x1af8946183244010,0x1af8956183244010,0x1af9946183244010,0x1af9956183244010,0x1afa946183244010,0x1afa956183244010],#[0x18fe976183244010,0x1afb946183244010,0x1cf894dd83244010,0x1cf895dd83244010,0x1cfb94dd83244010,0x1cfb95dd83244010,0x1cfb761523244010,0x1cf894dda3244010,0x1cfb94dda3244010,0x13f998d4e4244010,0x1cfb76d4e4244010,0x1cfb761533244010,0x1cf894ddb3244010,0x1cfb94ddb3244010,0x18fe871d8544c810,0x14fe971d8544c810,0x15bc97590544c810,0x1cbd76590544c810,0x1cbf76590544c810,0x18fd865d8544c810,0x1cbf76dd0544c810,0x18fd86dd8544c810,0x18fe87dd8544c810,0x1cbf94dd8544c810,0x18ff98dd8544c810,0x15fa97150704c810,0x1df0541c4704c810,0x1df1541c4704c810,0x1db9951d0704c810,0x1db874550704c810,0x15f897550704c810,0x19bc87215644c810],#[0x1cbd76215644c810,0x1cbf76215644c810,0x19bc9521d644c810,0x19bd9521d644c810,0x18fd9621d644c810,0x1cbd9621d644c810,0x19be9521d644c810,0x1cbf9621d644c810,0x18fc87995644c810,0x1cbc87995644c810,0x1cbf76616644c810,0x15fa97153704c810,0x1dbb74153704c810,0x1db9951d3704c810,0x1db874553704c810,0x15f897553704c810,0x1df054dc7704c810,0x1df154dc7704c810,0x1dba95dd3704c810,0x1cbd95213764c810,0x1cbe95213764c810,0x18ff85213764c810,0x18ff76a1c5458810,0x14fd961507358810,0x14ff965507358810,0x1cbc745907358810,0x1cbc755907358810,0x16ec925907358810,0x1eac925907358810,0x1cbc975907358810,0x12ff985907358810,0x1abf985907358810],#[0x1cbc759907358810,0x18fc871d16358810,0x12fe981d16358810,0x18fc871d56358810,0x1aec542096358810,0x1aec742096358810,0x1aec752096358810,0x1aec842096358810,0x1aec852096358810,0x1aed542096358810,0x1aef842096358810,0x1aef84e096358810,0x16be981d56458810,0x1aec752096458810,0x1eac752096458810,0x1ead932096458810,0x1eae932096458810,0x1eae952096458810,0x16be97e0d6458810,0x1cbd641537358810,0x14fd961537358810,0x14ff965537358810,0x1cbc745937358810,0x1cbc755937358810,0x1eac925937358810,0x1cbc955937358810,0x1cbc975937358810,0x1cbc759937358810,0x1cbd861cc7259010,0x1dad921cc7259010,0x1cbe651cc7259010,0x1dae921cc7259010],#[0x1abd8660c7259010,0x16bf9660c7259010,0x16bd989947259010,0x1abd86a0c7259010,0x1abe65a0c7259010,0x16bd96a147259010,0x16bd939977259010,0x1abe65a0f7259010,0x1af9861503284010,0x1af9865503284010,0x1af8946183284010,0x1af8956183284010,0x1af9946183284010,0x1af9956183284010,0x1afa946183284010,0x1afa956183284010,0x1afb946183284010,0x1cbd76590548c810,0x18fd865d8548c810,0x18fd86dd8548c810,0x18ff865d9548c810,0x1cbd76991548c810,0x18ff86dd9548c810,0x1ead64151628c810,0x16ed96151628c810,0x1eae64551628c810,0x16ef96551628c810,0x1eac84591628c810,0x1eac85591628c810,0x1eac95591628c810,0x1eac98591628c810,0x18ff87591628c810],#[0x1cef87591628c810,0x1eac85991628c810,0x1ead95991628c810,0x1cbd76215648c810,0x18ff87995648c810,0x1cbf87995648c810,0x16ed96152628c810,0x16ef96552628c810,0x1cbd76616648c810,0x18fd86592728c810,0x1cbe64592728c810,0x1cbe65592728c810,0x11ff98592728c810,0x19bf98592728c810,0x18fd86596728c810,0x1cbd65992728c810,0x18fd86992728c810,0x18fd86996728c810,0x18ff879956390810,0x1cde659cd6390810,0x18fd869967390810,0x1ead9220d6498810,0x1cbd9720d6498810,0x1cbd641517398810,0x14fd961517398810,0x14ff965517398810,0x1cbc955917398810,0x1aec5460a6398810,0x1aed5460a6398810,0x14fd961527398810,0x14ff965527398810,0x1abd6520d7299010],#[0x1abd65a0e7299010,0x18fd9761832d0010,0x18fd981d8544c520,0x18fe871d8544c520,0x1cbf941d8544c520,0x18ff981d8544c520,0x18fe869d8544c520,0x14fe969d8544c520,0x1cbc76d90544c520,0x1cbd941d8644c520,0x18fe871d8644c520,0x1cbc76dd0644c520,0x1abd84210764c520,0x1cbd84210764c520,0x18fd85210764c520,0x18ff85210764c520,0x18fe85610764c520,0x167f95610764c520,0x1abf84a10764c520,0x1cbf84a10764c520,0x18ff85a10764c520,0x18fc871d9544c520,0x18fc981d9544c520,0x18fe981d9544c520,0x18fc869d9544c520,0x14fe969d9544c520,0x18fc94a1a764c520,0x18fd94a1a764c520,0x18fe94a1a764c520,0x18ff94a1a764c520,0x18fe871db644c520,0x1cbe941db644c520],#[0x18fd87d9463d0520,0x13f998d4e42c4210,(natLimbs [0x232,0x9515cd154e2f94d62ec7]),0x1cd154e2f81914d45,(natLimbs [0x2328eb,0xfe8fe35cd22fa11a2ec8]),0x3e8fe35cd01922f81d46,0x290be928d41972ce8d06,0x14d56bceb8acd4d0ac86,(natLimbs [0x12cd2c92c52bae0,0xee064d56796764d26bcb]),0x14d4ec56bcacd4d0ac86,0xec2e0ee04ebc4,0x12ccebd2c8ec04,0x14d4ec56c0acd4d0ac86,(natLimbs [0xf80ec0c40c00bc0b,0xbe73e6d6cd6ca8d68d0c]),(natLimbs [0xcd0cbbe7,0x3e67e622fa2ed4d4ebc9]),(natLimbs [0x154e32,0x9cd1cba2fa2ecebd4d48]),(natLimbs [0x150c2fcaf9eb,0x8aedec66c14d44c14d0a]),(natLimbs [0x150c0fdeb9e7d4d,0x5e0de0418017d4d16bcb]),(natLimbs [0xd40d12c6eb92ba,0xe7e46a466e52e22e16e0,0xee06e412cd2cae466bd2]),(natLimbs [0xaf8aefe97e92e3,0x6e2ae0ae02e1e50eeb8b]),(natLimbs [0x2e86e8,0x3e1daf9aeee1c1ceec48]),(natLimbs [0xe,0xccbbe67e622fa118ebc7]),0x1cd1cba32a2fa118ebc6,(natLimbs [0x1acdac9ec6eba,0xe7de79e75e62e22e16e0,0xee05e72ce2cd9e6cec11]),(natLimbs [0x32fb2ede8de89e7,0xde63e1fe11e85e81ec4b]),0x154aef0d0b404,0x30d0accb403,(natLimbs [0xaec0d40d0ac,0x8ac4ab8a3ca33a466c0a]),0xaccb402,(natLimbs [0xd40d,0x12c52b929d299e793408]),(natLimbs [0x6e,0xc6c46b86cd8d72c18d07]),0x6c46b98d72c01c45],#[0xd52c52b92ee4d12cc6,0xd5ac64d13404,0xd5ac5e7a4d13405,0xd40d12c52b81912cc6,0x1900d5ac40d13405,(natLimbs [0xd52c52b,0xae512ed2c80d2e0e6bc9]),(natLimbs [0x12c,0x92c42bd2b8cd4cd12cc7]),(natLimbs [0x12c,0x92c42c12b8cd4cd12cc7]),0x22ca3442,(natLimbs [0x12ec0d12c52b,0x923922d2ceabc0d5e18a]),(natLimbs [0xf80cbe9,0x7a0fe040e00da6baac09]),(natLimbs [0x1752f,0x92c52ba8d690e104ec08]),0x6c72bc6b98d46c81c46,0x1e60ebcec03,(natLimbs [0xc2ebfe5ba57c4,0xbe47e3fe2fa38ec7c30b]),0xec2eb8ebc3,0x1312b82,0xd36616b83,0xb81,0xb81,0x3660132c143,0x1300b82,0xc01,0xc01,0xd16016c03,0xfc2c02,0xfc0c02,0x1602c640fc3,0xab81302,0x14c16bc2,0x14bf465e05e184,0xeb9e19e103],#[0xc1e21e05e156bc5,0xab9e09e005084,0x4d42bd6c04d1e045,0xab85082,0x36acaaf6043,0x2508ac4ab83,0x1e184c26bc3,0x2beeacaaca1ae045,0x12ca6bda026c2e045,0x1a052c82,0x12ca6bda826c2e045,0x1aaee042,0x1a25a04109a004,0x2e10eb82,0xb810c2,0xab810c2,0x2e16e066bc3,0x14acaaee14205e145,0x14c16bc2,0xec4ab82,0x2a00e00ec4e184,0xec54d02,0x14bde06e01e184,0x16bde19e043,0x2ac8a19e043,0x4d4c89c1b68b6285,0x1c894d42,0xc1e056bc3,0x16142c26bc3,0xc00bee043,0x2e041,0xebae7ee04ec1e7c5],#[0x15ee102,0xec6e60ebde604,0xc00bc2,0x0,0x109eb5e103,0x24d0ec42,0x414a05e676044,0xacae666c03,0xab9e09e005084,0x26c16bc2,0x16bcac82,0x3604a042,0xab85082,0x2508ac4ab83,0xc16bc2,0x2c1e042,0xfcac42,0x16c14bc2,0x1e06e016196c04,0xec54d02,0x36066c16bc3,0xbde21e143004,0xbc3002,0x23000c00bc3,0x2e36e102,0x36027302,0x2e72e642,0x36826fc2,0x1e15e042,0x1e11e09e003,0x0,0x0],#[0x0,0x0,0x3e3be2c42e8d68d05,0x1e65e382,0x36af683607601e045,0x3683601e003,(natLimbs [0x15,0x1496cb6836076016c07]),0x3683601e803,0x273360ae083,0x367b60de0c3,0x367b60de783,0x0,0x3686e5360ae604,0x2733602e003,0x3677605e043,0x3677605e743,0x1676c26c1ac14132c106,0x1300bc2,0xbf67f641a436136b86,0x1aa1a49a44131a405,0xbd2b81303,0x2aa1666a4aa44132a406,0xbd4b81303,0xee2c02bd6656b85,(natLimbs [0xd,0x24c04bd676c26c196b87]),0xbf6b81303,0x367d6bc2,0xe77c541703,0x2c441,0x2c45cfc2,0x3c44cfc2,0x3c44cfc2],#[0x3c54e4111c3,0xa912beeb85304,0x1aa1a49a44131a405,0x12bc130ab83,0x2fde11eb83,0x1ec5e442,0x47665e403,0xaec1,0xb2c0fde11eb8b285,0x2aeca45e403,0x26bee6124010eeb85,0x2e6010eeba50c4,0xac40fd2c03,0xe77c541703,0x1901,0xcfc1,0xcfc1,0xe4111c2,0x0,0x1cfc1,0x193c102,0x131ec40fc3,0x1ec5eb9e603,0xebae7cec1e7c4,0x2244212609e084,0x1340c8e6721b2001306,0x6f8e140fd1080c85,(natLimbs [0x13,0xb68361b601e51e046c07]),0x3601e009103,0x6c36836076006f85,0x16b36836001c84,0x12cb68361b6001c8ec06],#[0xec2cc138ec04,0x12f92ed2ccec04,0x3601e009103,0x6c00bc2,0x1941002,0x2e12e006c40b86f85,0x26247302,0x26866242,0x6fa625e026844,0x106e86e25e044,0x1b2e25e11e02e845,0x2686625afc3,0x306e85e76e244,0x1941,0xaece842fd6c04,0x16bde626843,0x2e85e082,0xaecacde79e5de585,0xef8b402,0xe841,0xacda40e183,0x133252e503,0x131110e64acc4,0x11080fc6c8e140f85,0x141e51e043,0x12bb695e112f9e005,0x13416f92cc3,0x1332a42,0x13412f82,0x12bb695e112f9e005,0x6ec7447403,0x360c7402],#[0x1c41,0x7447402,(natLimbs [0x6f,0x86eee7ae5ee58901e447]),0x6c8e79e18abc4,0x16081,0x7447402,0x26001102,0x6a9e44e0c3,0xe5c6ec1b83,0x26001102,0x0,0x0,0x301e15e043,0x1e11e09e003,0x0,0x0,0x0,0x0,0x0,0x1312b82,0xcd6656b83,0x131666a096084,0xcd6156c03,0xfc2c02,0xfea796156784,0xb301,0xe651102,0x0,0xe151082,0x1401,0x1af9e03a843,0xb301],#[0x1341e782,0x4e42cc2bc0c04,0x2cc1,0x1af9e03a843,0x3a841,0x130ab82,0xb810c2,0xab810c2,0xe651102,0xe151082,0xfd2c02,0xc02bc2,0x22cb2832032041cc5,0x32001082,0xbec652052184,0x12182bc2,0xc42b82,0x1e805082,0x2c00bc2,0x2c40b82,0x1100b82,0x1101,0x2c40b82,0x3a051042,0x11041,0x10f32501303,0xe672511081304,(natLimbs [0x1a,0xaef27b25f24ce140fc7]),0x1772a41303,0x7301,0x0,0xe641311083],#[0xe140fd1103,0x1e9668015de804,0x745e826026804,0x4041,(natLimbs [0x13,0x2f84ed6bc2e04d96b87]),0xd96b82,0x1300bf6b83,0xb81,0x2a50132a343,0xbc1300b83,0xbd2b81303,0xc00bde75e61e6c5,0x123a6c16bc3,0xa6c4402e03,0x1e9e602,0xc00bde603,(natLimbs [0xec1e7,0xde59e45e3de2ee0ee048]),0xebae7ee0ee04ec2ebc6,(natLimbs [0xec6e6,0x2e5ae46e3ee2cebde608]),0x34dba57a383,0x1881,0xc00bc2,0xebae7c2,0xd96c02,0xc01,0xc01,0xfea716703,0xfc0c02,0xc00bde21e15e0de046,(natLimbs [0xc,0xbde79e75e61e71e6c7]),0xc00bc2,0xc00bc2],#[0x4d96204c26bc4,0xc00bc2,0xfc2bae940c44,0x0]]
def triH7 : Array (Array Nat) := #[#[0xc00020070801c7149e93,0x80000000001f98194140,0x28200166d84001c0d812,0x1040c0000000000002c6,0x50ba10000000c3d61500,0x9d8a743840570d00038,0x9d4611413789ff3eb32f,0x210b828c64c0be0f9811,0x3030000ed1f80d74181d,0x2b18701dc4902f000555,0x33820000304941000082,0x4e5305b35700020,0x8d0c364e90007e574320,0x1977b1485a41ea1481a9,0x781a855f966812839abf,0x4156919f8bb010155cb0,0xb8002611eeb5b1800034,0x1001315d801846212d0]]
def triD8 : Array (Array Nat) := #[#[0x32f5d9640c810,0x32f5da640c810,0x32fdda640c810,0x23f61e760c810,0x2be6183244010,0x33edd83244010,0x33edd85444010,0x33edda3244010,0x33edda4244010,0x33eddb3244010,0x33e20b7644010,0x33e2137644010,0x33ee0b7644010,0x33ee137644010,0x37c1c4704c810,0x36e1d0704c810,0x36edd0704c810,0x23fa1c764c810,0x26f21d644c810,0x32f5d9644c810,0x32fdd9644c810,0x32f5da644c810,0x26fa1e644c810,0x32fdda644c810,0x36e1d3704c810,0x37cdc7704c810,0x36edd3704c810,0x32f213764c810,0x32f9907358810,0x2bb2096358810,0x2bb2096458810,0x3ab2096458810],#[0x3abe096458810,0x3ab60a6458810,0x3aba0a6458810,0x32f5937358810,0x32f9937358810,0x32f9907259010,0x2af60a6559010,0x32fddb7259010,0x2be6183284010,0x3ab591628c810,0x3ab991628c810,0x32f5d9648c810,0x3ab992628c810,0x32f5da648c810,0x32fdda648c810,0x3abe096498810,0x32f5917398810,0x32f9917398810,0x2bb60a6398810,0x3ab60a6498810,0x3aba0a6498810,0x2bb60a6598810,0x32f9927398810,0x32f5d97299010,0x2bd6046418520,0x23fa1a764c520,0x23f61e4298210,0x33f5d8540c810,0x33f5d9540c810,0x36f21d640c810,0x3cf5d5640c810,0x33f5d9640c810],#[0x3af5d9640c810,0x3af991640c810,0x3af995640c810,0x3cf9d5640c810,0x27fe1d640c810,0x36fe1d640c810,0x35f5d5700c810,0x33f5d9700c810,0x35f9d5700c810,0x33f5d9740c810,0x33f211760c810,0x33f611760c810,0x33fa11760c810,0x33fe11760c810,0x3af596640c810,0x33f5da640c810,0x3af5da640c810,0x3cf9d6640c810,0x33f5da740c810,0x33f9da740c810,0x2bf6183244010,0x27fa1c3244010,0x33fdd83244010,0x33fdd85444010,0x2bf61a3244010,0x33fdda3244010,0x2bf6183248010,0x33fdd85448010,0x33fdd95448010,0x27fa1e3248010,0x2bf61a4348010,0x27fa1e4348010],#[0x33fdda4348010,0x33fdd8544c810,0x37e1d0704c810,0x27f21d644c810,0x36f21d644c810,0x33f5d9644c810,0x3af991644c810,0x3af995644c810,0x33fdd9644c810,0x33fdd9654c810,0x3af596644c810,0x33fdda644c810,0x33fdda654c810,0x37e1d3704c810,0x37e1d7704c810,0x37edd3704c810,0x37edd7704c810,0x33f213764c810,0x33f217764c810,0x3af5905458810,0x2bf6185458810,0x3af5907358810,0x3af9907358810,0x33f9947358810,0x33fdd87558810,0x3af9915458810,0x2bfe195458810,0x3bb2096358810,0x3bbe096358810,0x3af1d16458810,0x3af1d56458810,0x3af2096458810],#[0x3af20d6458810,0x3af2156458810,0x3af21d6458810,0x3afe0d6458810,0x33f1ce6258810,0x3af1d66458810,0x3af60e6458810,0x3af6166458810,0x3afa0e6458810,0x2bf60e6558810,0x33f5937358810,0x3af5937358810,0x3af9937358810,0x36f1cc7259010,0x3af6187259010,0x33f9947259010,0x3af9947259010,0x2efa0c7259010,0x2bf60a6559010,0x3af9977259010,0x2efa0f7259010,0x33f5d8548c810,0x33f5d9548c810,0x3af591628c810,0x3bb591628c810,0x3bb595628c810,0x3af991628c810,0x3bb991628c810,0x3bb995628c810,0x27fe1d628c810,0x37be1d628c810,0x33f5d9648c810],#[0x3af991648c810,0x3af995648c810,0x27fe1d648c810,0x36fe1d648c810,0x33f5d9658c810,0x27f61e438c810,0x3bb996628c810,0x3af596648c810,0x33f5da648c810,0x33f5da658c810,0x36f592728c810,0x27f61a728c810,0x36f992728c810,0x27f61f528c810,0x27fe1d6290810,0x33f5d96390810,0x3af9916390810,0x3779cd6390810,0x27fe1d6390810,0x33f5da6390810,0x3af9926390810,0x33f5da6590810,0x27f61a7390810,0x36f9927390810,0x27f61f5290810,0x33f5db5390810,0x2bf61b5390810,0x27f61f5390810,0x3af5905498810,0x2bf6185498810,0x3af9915498810,0x2bfe195498810],#[0x2bf20d6498810,0x3af20d6498810,0x3af2156498810,0x3afe0d6498810,0x33f5917398810,0x3af60e6498810,0x3af6166498810,0x3afa0e6498810,0x33f9967398810,0x2ef20d7299010,0x3af5957299010,0x3af5967299010,0x2efa0e7299010,0x2bf61832d0010,0x33f5d932d0010,0x2bfe1932d0010,0x2bf61a32d0010,0x33f5db32d0010,0x2bf61b32d0010,0x33f9d8540c120,0x2bfa185418520,0x3afd905418520,0x39fd945418520,0x2bf2195418520,0x33fd957119120,0x33f1d8544c520,0x33f1d8644c520,0x33f210764c520,0x33f610764c520,0x33fa10764c520,0x33fe10764c520,0x33f1d9544c520],#[0x33f1db644c520,0x3bd18c61d0520,0x3bdd8c61d0520,0x3bdd9461d0520,0x27f61c63d0520,0x33f9d863d0520,0x3bdd8f61d0520,0x3bdd9761d0520,0x33f9db63d0520,0x33f9db65d0520,0x2bfa1854d8520,0x3afd9054d8520,0x39fd9454d8520,0x2bf60c65d8520,0x2bf21954d8520,0x33fdd85448210,0x33fdd95448210,0x33fdda3248210,0x27fa1e4348210,0x33fdda4348210,0x33f5d8548ca10,0x33f5d9548ca10,0x27f61f5290a10,0x33f5db5390a10,0x2bf61b5390a10,0x27f61f5390a10,0x27f61f5390e10,0x2bfa0e4298210,0x33f5da32d0210,0x33f5db32d0210,0x33f2097694340,0x33fe097694340],#[0x3ef590540c810,0x3bf5d8540c810,0x2ff618540c810,0x3bf9d8540c810,0x3bf5d9540c810,0x3ef991540c810,0x3bf9d9540c810,0x2ffe19540c810,0x3ef215640c810,0x3df5d5640c810,0x3bf5d9640c810,0x3bf995640c810,0x3ef9d1640c810,0x3df9d5640c810,0x3ef9d5640c810,0x2ffe1d640c810,0x3efe1d640c810,0x37f5d5700c810,0x37f5d9740c810,0x2ffe19740c810,0x3bf211760c810,0x3bf215760c810,0x3bf611760c810,0x3bf615760c810,0x3bfa11760c810,0x3bfa15760c810,0x3bfe15760c810,0x3bf596640c810,0x3ef5d2640c810,0x3bf5da640c810,0x3ef616640c810,0x2ff61e640c810],#[0x3ef61e640c810,0x3df9d6640c810,0x37f5da740c810,0x2ff61a740c810,0x3fe1503244010,0x3fe5503244010,0x3fe1523244010,0x3fed4e4244010,0x3fe1533244010,0x3bf1d8544c810,0x3ef590544c810,0x37f5d8544c810,0x2ff618544c810,0x2ffa1c544c810,0x3efdd0544c810,0x37fdd8544c810,0x3bfdd8544c810,0x3fe150704c810,0x3fe550704c810,0x3ef215644c810,0x3bf995644c810,0x3bf596644c810,0x3ef616644c810,0x3fe153704c810,0x3fe553704c810,0x2ffa1c5458810,0x37f1507358810,0x37f1d07358810,0x37f1d47358810,0x37f5507358810,0x3bf5907358810,0x37fdd07358810],#[0x3bf1516358810,0x3bf1d16358810,0x3bf1d56358810,0x3bf21d6358810,0x3bf5516358810,0x3bfdd16358810,0x3bf1d56458810,0x3bf1526258810,0x3bf5526258810,0x37f1537358810,0x37f1d37358810,0x37f1d77358810,0x37f5537358810,0x3bf5937358810,0x37fdd37358810,0x37f1d77458810,0x3ef60c7259010,0x3efa0c7259010,0x3efa147259010,0x3fe1503284010,0x3fe5503284010,0x3fe1513284010,0x3fe5513284010,0x3fe1523284010,0x3fe5523284010,0x3fe1533284010,0x3fe5533284010,0x3ef590548c810,0x37f5d8548c810,0x2ff618548c810,0x37fdd8548c810,0x37f5d9548c810],#[0x3ef991548c810,0x37fdd9548c810,0x2ffe19548c810,0x3fb151628c810,0x3fb211628c810,0x3fb215628c810,0x3fb551628c810,0x3bf591628c810,0x3fbe11628c810,0x3ef215648c810,0x3bf995648c810,0x37f151738c810,0x3fb152628c810,0x3fb552628c810,0x3bf596648c810,0x3ef616648c810,0x37f152728c810,0x37f552728c810,0x37f592728c810,0x37f596728c810,0x37f992728c810,0x37f996728c810,0x3fb153328c810,0x3fb553328c810,0x2ff20d6290810,0x3bf9956390810,0x3bf9966390810,0x37f9967390810,0x3bf1503298010,0x3bf5503298010,0x3bf1523298010,0x3bf5523298010],#[0x37f1517398810,0x37f5517398810,0x3bf1526398810,0x3bf5526398810,0x37f1527398810,0x37f5527398810,0x3bf1506318520,0x3bf5506318520,0x3bf1536318520,0x3bf5536318520,0x3bf1d8544c520,0x37f9d8544c520,0x2ffa18544c520,0x3efd90544c520,0x3bf1d8644c520,0x2ffa1c644c520,0x3bfd94644c520,0x3efdd0644c520,0x3bf210764c520,0x3bf610764c520,0x3bfa10764c520,0x3bfe10764c520,0x3bf1d9544c520,0x2ff219544c520,0x37f9d9544c520,0x3bf1db644c520,0x2ffa1f644c520,0x3bfd9463d0520,0x3bfd9763d0520,0x3bf15363d8520,0x3bf55363d8520,0x37f1507358a10],#[0x37f5507358a10,0x37f1537358a10,0x37f5537358a10,0x37f1507258e10,0x37f5507258e10,0x37f1537258e10,0x37f5537258e10,0x3fe15232c4210,0x3fed4e42c4210,0x3fe15332c4210,(natLimbs [0xa1ab155c1c9590,0xaf5661c4a25b026a4d0c]),(natLimbs [0xa1ab155c1c9590,0xb05661c4a25af26a4d0c]),0x540a009a9340beacc6,(natLimbs [0xa102f05de7fcc0,0x3026a0c4600b32682c8c]),0x485e7fcc0670da8d06,(natLimbs [0xa96c2d07,0x9ff31606c02520ce1b4a]),(natLimbs [0x5,0x94b2160ac05af4681607]),(natLimbs [0x38854b43e7ecf7,0x98b0760adf0674a41b4c]),(natLimbs [0x122d0d,0x9eb05e07c05cc0da1e49]),(natLimbs [0xa9683cfd,0x9df31606c02520e219ca]),(natLimbs [0x1c833b,0xb0f3ce0fc0c480b01b49]),(natLimbs [0x75de97d27a1f40e7dca3,0x90706e05d7bbf8681e4e]),(natLimbs [0x720cfe79ceb,0x90f021b6243bb0b0148b]),(natLimbs [0x1b4243,0x9e73be0fc08580a4ec09]),(natLimbs [0x7,0x9ff31c129a8be176cd07]),0xcae23c11d7d3517c1c47,0x3820be0ee1c44,(natLimbs [0xc4180,0x2f05de7fcc0be26a1c49]),0x29950c57872a6a1c46,(natLimbs [0x286aa1522,0x9d520af89adb0268aeca]),(natLimbs [0x50d58a,0xae53a2bc39135b601c49]),(natLimbs [0x1542,0xa453aa409a9340c8af88])],#[0x27e2c039071a6a1cc6,(natLimbs [0x50d58a,0xae5202c039135b5e1c49]),0x195c10230be75e1c46,0xf3fe638207517c1c46,0x64195c103a8be7601c47,0xfc183af0ea1c85,(natLimbs [0x12cfd0c,0xa0f052025da3546817c9]),(natLimbs [0x884304d0f,0x9ff301ca1a8d01670d0a]),(natLimbs [0x156211be343e83c0f,0x801a2aee1a9b01670d0d]),(natLimbs [0xe4156227,0x80576accd84343990d4a]),(natLimbs [0x1cbd2b,0xa4f01110d84345770d49]),(natLimbs [0x1cbd2b,0xa4f406fe1a9af5770d09]),0xf4be80dfc350c81cc6,(natLimbs [0x4872ca54c,0xa59773451abb097c8d0a]),(natLimbs [0x2594,0xa994b3465da354681948]),(natLimbs [0x4be965e9650f,0xa0702afd1aa3455f2ccb]),(natLimbs [0x1d00866f8d97,0xa5327ac21a9ae8686ecb]),0x650be3315fa354681907,0x90bcff980da19c5,(natLimbs [0x1,0x43285a849acbb7601c87]),0x7328650b509350c81c87,(natLimbs [0x50d588,0xaf55c1c559db026a1c89]),(natLimbs [0x1c6596,0xa1f41e035f1352681809]),(natLimbs [0x50d588,0xb055c1c559daf26a1c89]),0x542a089a9340c0af86,0xf4be022206e0e30d46,(natLimbs [0x4860f254c,0xa593a8d420bb097c8d0a]),(natLimbs [0x4852ca54c,0xa5f492411acb3468194a]),(natLimbs [0x444067e94d27,0x9ff3de63ca1b286a1c4b]),0xf4be80dfc350e21806,(natLimbs [0x1cbd2b,0xa1f41e04dfab386a1cc9]),(natLimbs [0x681,0xbef4be78dfc3535c1c48])],#[(natLimbs [0x25dc,0xa090134259a3546817c8]),0x720802fd662355601c47,(natLimbs [0x3d2f,0xa1d2a6bc5c45037e1488]),(natLimbs [0x620c0178,0x2ef3fe605c13617c4eca]),(natLimbs [0x4880f8191,0xb005de011a1cc0c88d4a]),(natLimbs [0x4c,0xb29642c6d8ab0f612c15,0x8046a8ced7a344656b8f]),(natLimbs [0x18da1,0xb4167aced9cb3766acc8,0x3f46a8cecfa344656c10]),(natLimbs [0xbe53159a,0xa0502a00d8535a68ac8a]),(natLimbs [0x1d8d,0xb0a0aa029aab3a68ac88]),(natLimbs [0xb62ac55779fb31e05598,0xb20e22bc391352696c0e]),(natLimbs [0xe41c49ab,0xb135eebad82b35644d0a]),(natLimbs [0x1ce59db1,0x75da81cfd98707a00390,0x719644d5c093435e6c11]),(natLimbs [0x398,0xd1ce3745b8ad12e08214,0xb00e41c5c3b80286eb8f]),(natLimbs [0x2d83,0xae5414169aab3a68ac88]),(natLimbs [0x14c0802c6d78,0xaea6aacd590af3614d0b]),(natLimbs [0x29810159a,0xb155c2bcd85355654d0a]),(natLimbs [0x331b5f66f8cf,0x11e13c14338b2a6d4d4b]),(natLimbs [0xce198b30b5ecbd975,0xa2b37628599351654d8d]),(natLimbs [0x5afb37c678af,0x11e1361b828670b34d4b]),(natLimbs [0x2d8b3165d66acc1,0x2f0ce19acc8b31656c0c]),(natLimbs [0x9e1381fd3575ce7dc2b,0xb07072c9c44b3a68ebce]),(natLimbs [0xac154263b105ee79ceb,0x98a6a30420534180ec0e]),(natLimbs [0x13c2703f,0x670cda5983075ce7fce7,0x9b7214d5ca534964ebd1]),(natLimbs [0x131d8b,0x98a6a2c9d7d341823009]),(natLimbs [0x73,0xe4e85cfe8ed16e1dc26,0x810ae1c5d0144286ec4f]),(natLimbs [0x5636b95759ff30acc580,0x71b021c9591352696bce]),(natLimbs [0xe41c49ab,0xb1360ebad7ab35644d0a]),(natLimbs [0x2d7b,0xae5414669aab3a68ac88]),(natLimbs [0x198830b5ccbacfd,0x850ce198600b3b5e2c8c]),(natLimbs [0xb5ccb6cfb19b29641823,0x15622cd6c1d816696bce]),(natLimbs [0x4c4986af,0x25e4bb5169bd2fa4f466,0x8ac71a2d1a2350d61991]),(natLimbs [0x731,0x1622c0578aef39e6b8c8,0x93e23c17821b30cd8d0f])],#[(natLimbs [0x8c6d823045e8bad05,0x81b001ad1c2354a4198d]),(natLimbs [0x988f91da33465652c85,0x82b008e11adafb5c948e]),(natLimbs [0x4c4986af25e4bb516,0x9b21fa2b4ba352a18d8d]),(natLimbs [0x38866,0x7c8c51822f45d686cf5,0x83b048d4282384a41ad0]),(natLimbs [0x2624c09792ed45a6f4be,0x90d141b65da351678d8e]),(natLimbs [0x23e465652c85,0x82b00133495af4a56b8b]),(natLimbs [0x11f232063686d05,0x9eb3a0fecfe924a56c0c]),(natLimbs [0x38,0x69cc4588b015e2bb8cf,0x15e0bc111b0501678d4f]),(natLimbs [0x3b,0x664c4976a2d27a3345e,0x8af0760432a353618d8f]),(natLimbs [0x3846c0d3988,0xb115dc10329b01a18d4b]),(natLimbs [0x12cc1923145d682cef,0x83b01a4ac08654a56c0d]),(natLimbs [0x8caca213,0xb1b62ac3d82b008d519a,0x170e36b98884c4696bd1]),(natLimbs [0xeb9cff,0x98e23c129a8be75e1c49]),(natLimbs [0x14c,0x88310058daf15de7fc1f,0x8157c2bd5dd353614d0f]),(natLimbs [0x531589,0xb055c2bc39543a6a1c49]),(natLimbs [0x5b1550a93cfd,0x98520af89a934b60aecb]),(natLimbs [0xb63ab9d76a473f6634be,0x930e61c89a9b035e1c4e]),(natLimbs [0xd3ae634be,0x930e850c3913575c1c4a]),(natLimbs [0x5672cad8ab155de7ecf5,0x98f29e04579350e36c0e]),(natLimbs [0x16c1582af05d682cfa,0x97f0e0d6c3abeb621c4d]),(natLimbs [0x3984273fa5f496,0x90f0e50dc38727621c4c]),(natLimbs [0xd558dae55d67fcc2,0x97161e6ec4072b5e1c4d]),(natLimbs [0x17cacc18ab0b5eabfd2d,0x9852ea4ec0135b5c1c4e]),(natLimbs [0x1d73,0x9ff31c10230be0e2ebc8]),(natLimbs [0x11dd7f,0xa5731c55c13800e21649]),(natLimbs [0x64763e7dcc7,0x15e08e7bc08750e2ec0b]),(natLimbs [0x3,0xb073e1703a8be0e2ec47]),(natLimbs [0x3103f66c0c1d73,0x9ff37e629a8720e2ebcc]),(natLimbs [0x2c83f062ebdcc3,0x8a7012fa9a84275c1c4c]),0x481a26d76923988d06,(natLimbs [0xdf0,0x3b1666c91a23535c7308]),(natLimbs [0x1ada0f1962ec00,0x724852edd8692469340c])],#[(natLimbs [0x1ada0f1f63bc65,0x8bb001cb49064485340c]),(natLimbs [0x3d06b2cdd7cab,0x940e624738d916e29c14,0x81976e1e43384964eb93]),(natLimbs [0xbc141d85af743e82cc5,0x84707600220bb5676b8e]),(natLimbs [0x1942fe,0x8ff13a44d868937e1909]),(natLimbs [0x1be0762ccd96,0x8fd12617489b0d246fcb]),0x7431115d87286a3446,(natLimbs [0x1902e0,0xb37491121a2bb37d0d49]),(natLimbs [0x50,0x17eeb9cfb94f18e21c1b,0x81885a48d84345766bcf]),(natLimbs [0x5fdb0549e83c63,0x80089a49c1434576eb8c]),(natLimbs [0x1c968c40d5da91d0b,0x8370415568434576accd]),(natLimbs [0x5760d7576a4f42e83c4b,0x80d21a24d8381868b40e]),0x881a25d76923990d06,(natLimbs [0x1c9680bf06aec5d77,0x8cd25108d8383868aecd]),(natLimbs [0x69,0x576acdd73a5f49e85cb6,0x89d5da93491b07281c8f]),(natLimbs [0x1aa,0xab540a05404b30e2ac88]),(natLimbs [0x1527a0d23e3fc63,0x84700111c16925766fcc]),(natLimbs [0x2feae75ce97527,0xa172ee5bc4e890c81c8c]),(natLimbs [0x1942fe,0x8ff13a44dfe897621909]),(natLimbs [0xaec1aeaed49e85d03,0x8bf12e03448650e6b40d]),(natLimbs [0x3d21a3,0x33da74cb996329a4347e,0x8907610b489aed246f90]),(natLimbs [0x3c,0x5672c9d8ca994be7dcc4,0x94f072ed1aa3497cec0f]),(natLimbs [0x25dc,0xb2761e31216929a01c88]),(natLimbs [0x12cad4d,0x96f1fe33490644853409]),(natLimbs [0x744e804cb06e04395,0xac7561c620a40c6b8d0d]),(natLimbs [0x3a29005fb,0xae9986ed1aa349606cca]),(natLimbs [0xa32f81d034,0x965e9650b8d71522641f,0x81700e1dc24b0966eb92]),(natLimbs [0x1cac4d,0x837001c4e8842198eb89]),(natLimbs [0x5f3a1130dd9,0xb33406031acb0c686c8b]),(natLimbs [0x50,0x37c0e4d97a5d3de50c99,0x90f030d4d7434d606ecf]),(natLimbs [0x72087e96c95,0x90714e01c3cb075c1c4b]),(natLimbs [0x2fc,0x4c340602586353641c48]),(natLimbs [0x4c41f636c52,0x89b0f611465af4a16b8b])],#[(natLimbs [0x18d9cb3766acca,0xf5120fecfa8c4a16c0c]),0x9764d2d75a49673406,(natLimbs [0xa0ec750f,0x9f730e0c9af900e4ec0a]),0x760e7c220470e4ec46,0x12eed75a49673405,(natLimbs [0xa0ebb50b,0x9ff31a27cdb880e4190a]),(natLimbs [0x1d7b,0x98715a24213870e41708]),(natLimbs [0x1902e05008eaf8588,0xb015e2ba9a8b31774d0d]),(natLimbs [0x320,0x5c08e2cd58d351a14d08]),(natLimbs [0x2cd595b1562abbcfd,0x98f062bc38935b601c8d]),(natLimbs [0xe72ced8baed42e7ecc3,0x83d041c49a9b035e1c8e]),(natLimbs [0x34f398d18e2b44b,0x82286109c387175c1c8c]),(natLimbs [0x14c0822c4575,0x350a0af8579b05674d0b]),(natLimbs [0x14c082ac5572,0xd057c2bd59d353614d0b]),(natLimbs [0xacad82b055f686d05,0x9f5196b8389442696c4d]),(natLimbs [0x14806bcc4588,0xaee09c14370661a01c8b]),(natLimbs [0x57d2c9d7fa5730e35c54,0x89700e1c21071966eb8e]),(natLimbs [0x39ba173fa33c3e,0x83286e1c388447621c8c]),(natLimbs [0x6aac6d72aeb3fe61460,0xb0f3762159871b5e1c8e]),(natLimbs [0x17cac2d7aaf,0xf4b661c8a8f519601595,0x87b621c5c48352856b92]),(natLimbs [0xd3259c,0xab940c16403356692c89]),(natLimbs [0xce198598,0xb11602bc573356682c8a]),(natLimbs [0xe6cfe59c,0xa0633206403356692c8a]),(natLimbs [0x1b42f035a622c057f,0x19e13c14359ae1a0508d]),(natLimbs [0xb8140278471642c4577,0x90f023469a8b35614d0e]),(natLimbs [0x380b25636b9575,0xa5f404d432134560344c]),(natLimbs [0x5aeb4ba87d069e,0xd33a3f4658bd13e1b413,0x81b2c192c359e55f3453]),0x5994d4590d15614d06,0xae0c8b329aab01a34d07,(natLimbs [0x70,0x17c0c958aaef4be82c35,0x80f03680388d126aac0f]),(natLimbs [0x64,0x967e9750da0d3da3ec76,0x82b00e049a871d5817cf]),(natLimbs [0x68abe,0x9760d5597a5f49e06c05,0x87b63a77419425616b90])],#[(natLimbs [0x570,0xd09992ce58335164cd08]),(natLimbs [0x9a08fe5dc,0xb39003319aaaf6692c8a]),(natLimbs [0xb62f81a8b2a63e978af,0x60da191232b017e508e]),(natLimbs [0x3e,0x46ba76c6d8ab0f60bc08,0x700d419341a34b5c330f]),(natLimbs [0x4d019cb2f49a874f6,0x99d1e192d294417fac0d]),(natLimbs [0x191230,0x380694c78c8bf1a25109]),(natLimbs [0x120594d1962ac3d,0x80085a24d8234b5c904c]),(natLimbs [0x6f85d8,0x33365a3344a3435c7309]),(natLimbs [0x328,0x5fd19a24d81bf4681808]),(natLimbs [0x6f85d8,0x33365a3344a343606fc9]),(natLimbs [0x6be93509a0d19a08c09,0x800e3a24d8434365104e]),(natLimbs [0x71,0x6be9350ba0d1fa33413,0x817006c1596890e5104f]),(natLimbs [0x42881a31c53,0x80089a24d843475d104b]),(natLimbs [0x566eb9d2fa4d42e5b466,0x82d121c4d8394868b44e]),(natLimbs [0x3c,0x964ec654ca5f3ee75cc4,0x94f212cd1aa3497cec0f]),(natLimbs [0x566eb9d2fa4d42e5b466,0x82d121c4d7b9e868b44e]),(natLimbs [0x328,0x5fd19a24dfbb18681808]),(natLimbs [0x72,0xe20d5597a4d42e83463,0x8bd04e03448650c01ccf]),(natLimbs [0x1ecbb5760d5d7cab,0xf49281cc48e71b22dc54,0x81966e1dc2486964eb94]),(natLimbs [0x204,0x3f34060257e353641c48]),(natLimbs [0x1c8213,0xa574166ec90bf7621c49]),(natLimbs [0xe4e95d0b,0xa0b19624320bf7621cca]),(natLimbs [0x1d00810fcdd9,0xb33406031acafc686c8b]),(natLimbs [0x1071c2352624bb4ff,0x9cd15a174086bd5e300d]),(natLimbs [0x2083e4636b9175,0xa4b276403b8c04a41d4c]),(natLimbs [0x638,0x2684cc9892ed3fe734a1,0x13d15a1740877d5e1d4f]),(natLimbs [0x18e09892ed3fe7087e,0x8a313a0cc669b2a1abcd]),(natLimbs [0x14518a,0x2eb41601578411809489]),(natLimbs [0xc700d49892ed3fe73450,0x51277a6f48134d5e300e]),(natLimbs [0x2623846963745d,0x8ab0f613865afb5c940c]),(natLimbs [0x6f85c034365a5747f,0x8ef0da1b48a3635c730d]),(natLimbs [0x1a5747f,0x8ef0d6bb436913988d89])],#[(natLimbs [0x1a5747f,0x8ef0c6bb436913988d89]),(natLimbs [0x37c2e01a1b2d2ba3fc77,0x89f0da1b489b046c6fce]),(natLimbs [0x4be06e0d9d2ba4,0x741e6fcac9391d237c57,0x80938e09c3caf970ec53]),(natLimbs [0x216b28846c820f,0xb1a82ec5587b0960ac00,0x4ce25a56d7f0cd1d6b93]),(natLimbs [0x158dae,0x55d67fcdf99f30a5b4ad,0x88b0a2e05870c0a16bd0]),(natLimbs [0x7e0c1d739f,0xf31e5b4af12f23e3fc5b,0x83702e21c2e8ee18ebd2]),(natLimbs [0x131d882f,0x73ce75cc796d2bc4bc8f,0x8ff17a3b8639c736ec11]),(natLimbs [0xfc5c136,0x60eb9cff96d2bc4bc8f,0x8ff17a3b86394720ebd1]),(natLimbs [0x13199ab2,0x7620bdcd399731e5bc8f,0x8ff17a3b86695e24ec11]),(natLimbs [0x18da1b4167aced9c,0xb3766acca1642283d058,0x3fb3fc4b4af0cd1d6c14]),(natLimbs [0x4b2b6,0x2ac457aaeb3d66eccd98,0x52ca47c828f517e17c0d,0xafd2b6738968ee196c17]),(natLimbs [0x3,0xa0d1a1cf5f852d5e5407]),0x74ba375f8522a1abc6,(natLimbs [0x1d2b,0xa0d21a042c852762afc8]),0x671621cd5faaf8a45407,(natLimbs [0x1f2b19616814e7,0x95b1d61b42abf0c4540c]),(natLimbs [0x3674be6f46b,0x8b0a1afe5c397277abcb]),(natLimbs [0x74ae91d079bd21e2b40f,0x807052e1c3859d5eec4e]),(natLimbs [0x170ac6d2a,0x9c529a17caabf2a0188a]),(natLimbs [0x57d2d1595a5b47683cda,0x12419a154e291b622fce]),(natLimbs [0xdf0,0x38365e3b499ae3989488]),0xe65ae0f69484,0xfa6bbc76933989486,(natLimbs [0x1dda8,0xf49a8cd099ed39a3cc00,0x52f1c0e3499bf86c6f90]),(natLimbs [0x6f81c1,0xb2d27e38d871237e9489]),(natLimbs [0x4c47c8caca5,0x90b05603495af4a56b8b]),(natLimbs [0x11f232063686d05,0x9eb3a0fecfe924a56c0c]),(natLimbs [0x2,0x354628c117a2e9663407]),(natLimbs [0xe0588aee4627b8d7,0x8e0f60429236c6a340d]),(natLimbs [0x12cc1923145d682cef,0x83b00197495814a56c0d]),(natLimbs [0x99636c55,0x87b088d1465af4a16b8a]),(natLimbs [0x31b3966ecd5,0x9907e8d2cfa8c4a16c0b])],#[(natLimbs [0x1902da46,0x2842f81c0b2f4bc5b877,0x8106a2cc291ae176ac11]),(natLimbs [0xfa5dfa4b31651042,0x3b041aad2b124a56b8d]),(natLimbs [0xec9b033,0x96449750e9ed1e438826,0x82f0214b41d80289ac11]),(natLimbs [0x246071c8c4ef,0x1ae11c1c295801a2510b]),(natLimbs [0xba2ec59fa4e25c3b84f,0x830ca920291ae560510e]),(natLimbs [0x6ef169a0c23817021,0x800a38d0d99b03658d4d]),(natLimbs [0x750a00f918a,0x2eb43609578c04a41acb]),(natLimbs [0x14518a,0x2eb41601578751809489]),(natLimbs [0x1d8291,0x40076e0e298599621849]),0x762800ce294530b21847,(natLimbs [0x2,0x40b3ec16c20ccd0d6b87]),0xa6286b016b84,0xd78cc0af67c4,0x90982d802996b85,0x9fda050d6c44,0x5fd41666cc0bfd0c6c07,0x15ed8da027f6c05,0xd80bf4856604,0x8804fca60cc75da186,0x16c282a80a68ac85,0xe5e04d7db00e22c86,(natLimbs [0x2591,0xaf731a04214b0362eb88]),0x2fd55d3435eac85,0x17f6c150505a68ac86,0x298eb9505055654d06,0x29a12f556ac84,0x29a1af556ac84,(natLimbs [0x19ed17,0x19b15c1782331a6c4d49]),0x19cd7db00cd6645,0x33057b343612c85,0x14d1c40c070aebc5,0xa684c5c2382700eb86],#[0x53425e3003,0x53425cec43,0x13029a13025f2c85,0x534262eb83,0x14d097384700ec45,(natLimbs [0xd75,0x9fd41a042b873360e7c8]),0x331409b0a68ac85,0x1c8d85af0e2ac85,0xbe5309f8bf763a186,0x29a130502ac84,0x29a1b0502ac84,0x16bd50519a68ac85,0x19cd85af0cd6145,0x2fd9a0b035f2c85,0xb1ce36c3384b007306,0x738e66c7586b406fc6,0x731c6b84b04e085,0x2d0b94b04e604,0x731c6b84b00e005,0x73b20c25833042996bc7,(natLimbs [0x167f4be,0x93d24c16c20ccd236b89]),0x5516114ba931996bc6,(natLimbs [0x6,0x97d27a4acf8cc35e9087]),(natLimbs [0x7,0x15e13c1acf94c35e1707]),(natLimbs [0x77b5d67f8aa,0x90e13c18a6073b20190b]),(natLimbs [0x11aa,0x9762361066293b5e8d08]),0x523640a62334656bc6,0x7792fc55c845375fc447,(natLimbs [0x4,0x5376125f8ab3f73bc447]),(natLimbs [0x9fe,0x97d27a48a60cc75da448]),(natLimbs [0x1afd3ae634be,0x93d25a403a59d362eb8b]),(natLimbs [0xd75,0x9fd49a4039842360e7c8])],#[(natLimbs [0xca5334be,0x93d244fc5fbb10c81cca]),0x8a5c564939075fc446,(natLimbs [0x4,0x52761c564933f73bc447]),0x308f893986bc4,0x75f219c20cc880eb86,(natLimbs [0xb40e52c33,0x85706e06c0050360ebca]),0xe002804775c9105,(natLimbs [0x2503,0xa073ce664305f17eec08]),(natLimbs [0xd95,0xa0707606c00727612ec8]),(natLimbs [0x1822cad03,0x9eb0d600325810a0ec0a]),(natLimbs [0x598732ca6,0x90704e021f43b728e40a]),0xb3ca75c1865b28aec6,(natLimbs [0x6f9527,0xa07001f02f1ae704aec9]),0x2cae9137caec4,(natLimbs [0x15f9,0xbfb3da761f43b73ce748]),0x167948064182aec5,(natLimbs [0x6bfd22,0xa4708e085fdb00f8eb89]),0x1c1589085a404,(natLimbs [0x2,0xbf37f6874ed89742e747]),0xe12280cc87cebc5,(natLimbs [0x1ca3,0x85706e0428065b3cebc8]),(natLimbs [0x5f3,0x847001402f047b4aeb88]),0xbf740e662806573cec07,0x50965653488d1976ec07,0x967619cf0647603406,0x7086bed80473626fc6,(natLimbs [0x1c4301,0xb3364e5fc8b9e72c7449]),(natLimbs [0x181201,0xbe376e7bc8b863667449]),(natLimbs [0x262,0xbf17e687c8b84366eb88]),0x2c3600b007304,0x2c3600b406fc4,0x180229593b207305],#[0x18022959db266fc5,0xe6582c00e084,0xdfd9ec00e784,0xe6600b00e004,0xdfd9dc00e744,(natLimbs [0x2,0x41b3ec16c20ccd136b87]),0x66309b5e5104,0x661af48967c4,0x94120d841996bc5,0x5fd996136c04,0xc1666cc0bfd126c06,0x1812859917f6c05,0x5f9b04856604,0x1a2684b84598ebc5,0x12cf44b85706ebc5,(natLimbs [0x11d5f4,0xb3d43a25c0384704eb89]),0x1d8689a12e644,0x50b21e0f418b37612ec7,0x259e890c8ec04,0x8824fc6614c75da246,(natLimbs [0xd7e,0x9e731a0c2159e362eb88]),(natLimbs [0x24bf1592724b84f,0x6920d3066705e23244c]),0x883445c22cc75f2246,0x181d85117332245,(natLimbs [0xd75,0x9fd43a0c39844360e7c8]),0xc05305f93f763a246,0xe0d201a60cce0b2186,0xe0d2838cb3f17f2186,(natLimbs [0x12ae503,0x1990de1582c819012c89]),0x1e118234c9645085,(natLimbs [0x4,0xa0633206403850e72c87]),0x67ecb6400427092c86],#[0x228f06699c144,0x228f06e32cfc4,(natLimbs [0xb2341a7b449,0x86d06604c005fd60344b]),(natLimbs [0xf4ba7aca6,0x820844f9c059e25d694a]),(natLimbs [0x4b2f4b683415,0x81b0010ad5872700344b]),(natLimbs [0x2,0x3f960cb6400447092c87]),(natLimbs [0x2,0x4cc0f626c0452398e1c7]),(natLimbs [0x2,0x3fc35682c4c5237ee687]),(natLimbs [0x1141261,0xccc1381ec158970ee089]),(natLimbs [0x11411f9,0xbfb3d86b04b9e7356249]),(natLimbs [0x24bc,0x96926e121f0cc75f2548]),(natLimbs [0x1ccc,0x9792d24c5f8657612548]),0x866e09c00440850c86,(natLimbs [0x15f9,0xbf867a86d0432742e808]),0x8a2e106644090cebc6,0x8a2e642f8bf90cec06,(natLimbs [0xb30e6695729639c6f,0x86d0960343384701618d]),(natLimbs [0x1681cf39cd33a56c77,0x8657e6ff433a0733618d]),(natLimbs [0x2,0xcc71ba134ab948a0e107]),(natLimbs [0x3,0x9cd32aff4ab9e8a0e647]),(natLimbs [0x6,0x95527636d794cd1d6b87]),0xfa1eec55af1996b86,0x34a30a0b23304,0xf6c40a60ccb5c1886,(natLimbs [0x6,0x955276145c68e3616bc7]),0x14d89829430aae05,(natLimbs [0x12e0d75,0x9fb0ba8c2c87a3616bc9]),0x28da94a6cae04,(natLimbs [0x29b1,0x3025fa55c438370ba388]),(natLimbs [0xa6c4bdcf3,0x9d731a574739c736ec0a]),(natLimbs [0x5,0x36261a55ca390d1cebc7]),0x14d89812fd2ba385],#[0x27f6734aa93d1d6c06,0x31b17e1e83,0x59b17f6c03,0xb39a5549e8e35f6c06,0x4bd4e1885714d85,(natLimbs [0x4b074ae834a6,0x81f01a7c2cd81b41600b]),(natLimbs [0x6bad2f,0x80d3fa502c85074ae809]),(natLimbs [0xb30e6438b2b65346f,0x86708e021f394d1ce34d]),(natLimbs [0xafcdfc3874167b4e3,0x99b2be1a1f39e739a38d]),0xe1c664358a4eb85,0xe685fc359411485,0xa4e1e280cc87ceb86,0xa4e6a280bf87cec06,0xe1e448cc8a4eb85,0xe685fc898a4ec05,0xa4e1e288cc876eb86,0xa4e6a288bf876ec06,0x1ccb04e083,0x2d0b94b04e604,0x1ccb00e003]]
def triH8 : Array (Array Nat) := #[#[0x61c287200410006308bc,0x5468f0e0020508100490,0x8a83040c02b2c0400202,0xa9008115b90208808044,0x81080000108007850608,0xa101021a009810c041,0x1468002180861a0018,0x4600812c042300010d93,0x30d800a00100041c3a95,0x86ab071469b1808e0a0e,0x8ee042d980181dd8e0c0,0x6ec0000d001000000008,0x1303cae80261a8e90638,0x8084f0120e57a121e,0x84300652024592f40bc0,0x6dc210df735d0e6cc032,0xa1104d80692033a016c,0xe7f0054ca16101b30465,0x12c601d6851e10008718,0x86aaee9107b203bba0d3,0x20000f84b602586c82,0x93c2c14467ed114d1185,0x122b13290f4d07d67281,0x85a10f33c000000f0181,0x14607750a400005a018,0xab0ff28aa020000782f1,0xeebfa9bd0f020ff2a943,0x848000000000000502c8,0xb12940451cb2d,0xd498460000200f00000,0x85c0000e2872,0xfbd03fb0b3c61880310],#[0xdab10000a07f80082,0x90cef0c7231066487f0,0x9041c14000004,0xee8c0c978ef20c7d0350,0xb299300000000078694,0x1347858a0abd28b00003,0xdbc285b074d09d908d3,0x92b124000000d720af4,0x119813ea0f6a13f910c8,0x6bb02ab0bb000000006,0x60c400009681c863a,0x6061c0fe3070905f0,0xb1000060432a0c804c0,0xf087a011000000005,0x10606acd06a00008a9e0,0xe9fcaf60e300009c132,0xb0640000000000004,0xc9c0000d04f083660570,0xaa0000000060e100003,0xc8c0e720965a8f00006,0xfd0000aaadc125c0491,0xa60004c111000000006,0x708bb6e6c00c6,0x68000070e0000020ea0,0xe11348730000b0d5b,0x44910ba017c0c300000,0x90056deed00000000b,0xe05b000020203,0x310b7807ec73f10970,0xf0b030f90,0x83f000008740000e8570,0x190000a0cb00000000c],#[0xe7bc0df411f885000004,0x39f0baf08f000098792,0xe80000a023013a4e784,0x807a12b80a000008022e,0x83b20d0d875000010dec,0x12300000000401f66c74,0x93400008cab000006788,0x86b80304095000000002,0xe40426c9d30c060622,0x482083714100008005b,0x103606fe67a813b883d3,0x6eedaae000090f7c0210,0xc09cb1073283812d8,0x133d08130cf801efc010,0xa030000a2868832a6760,0x82ee0676eea2eec00006,0x473131b0713877e87b8,0x1056088000008787053b,0x9bd0f55139c00ba7159,0x600116000000c6c8655,0x4a411c000010dd20509,0x6f00000000018ebf0ac6,0x102d06c705abab2e0d6d,0xb840a7000038e95c0d7,0xd010ee76192e0000a,0x279c85f58f0ca14b0910,0xf0ae70ec1,0x5924104ed69900000,0x5d412ee12fd8e80,0x1841feee000080a20,0xa00b0758112f85310590,0xd11af12740868],#[0xa977e7df110e02800000,0xf085fc02000000006,0xc10a0000b10936c90,0xd190890000000070940,0x782000367c30b5b0b4c,0x11b5ab510e50000393a4,0x3a510f411d80da60a3e,0xc1a8760000f03c90bf7,0x5e410e00000000c058a,0x7a0000585d402b90323,0xede013208020e2c0a92,0xaafcc0c183900eb0104c,0xc9e110846e9f09a06f39,0xf150f8a072e00d60272,0x6cb60cef0cc112a00823,0x87d328df84e4037906d8,0xd9e93ba01a0052a83e3,0x76e8378040d6c4d0b92,0x7101e0b668ede,0x26ea0000893d10360,0x2d00000117000000000,0x9890efd0e4301c30fcc,0x4b00003a13f617e03ec,0x80cadeef587200002,0x866f09e4729071c00000,0x886f28527093c,0x208a0000e86100000,0x6df4128a08e405100000,0x28cfcadc00ae6e800007,0x1388a9c00000000e0ad0,0x8e5800003842a02e1,0xd81137800780c200be0],#[0x86c76ca00000000c1204,0xf20000d11e709900000,0x115000000298055ccacf,0x86ddbc99e0c5261a9,0x6f6009f0000000000000,0x8ea00000000e0fa00009,0x90dc0000d0cdf,0x380000b8eca6abd0a50,0xbd605c707cb13da71b7,0x50d3108c00007,0x30a8e126100670340,0xa0d20000000000000,0x2880000503d000000000,0xf01500000,0x5073806e172b0,0x79602f0000000000000,0x70ee00000000ba9db,0x413c0135000041360,0x4a9a0]]
def triD9 : Array (Array Nat) := #[#[0x4fb7644010,0x4fd760c810,0x4ff7644010,0x4ff7648010,0x4ff764c810,0x6bd6458810,0x6be6458810,0x6be6459010,0x6be6559010,0x4fd768c810,0x4fd7690810,0x6bd6498810,0x6be6498810,0x6bd6599010,0x4fd76d0010,0x4fd76d4810,0x4fe760c120,0x4fc764c520,0x4fe7694120,0x4fe7694520,0x4fe76d0520,0x4ff7648210,0x4fd768ca10,0x4fd7690a10,0x4fd7690e10,0x4fd76d0210,0x4fd7694340,0x4fd7694740,0x7bd640c810,0x6fd760c810,0x7be640c810,0x6fe760c810],#[0x7bd6415010,0x5fd7615010,0x7f83244010,0x7f85444010,0x7fa3244010,0x7fa4244010,0x7fb3244010,0x7f8704c810,0x6fc764c810,0x7bd644c810,0x7be644c810,0x7fb704c810,0x6ff764c810,0x7be6455010,0x5ff7655010,0x5fc7358810,0x6fd6358810,0x6fd6458810,0x6fd6558810,0x6fe6258810,0x6fe6458810,0x6fe6558810,0x5ff7358810,0x5fc7259010,0x7bc7259010,0x7bc7559010,0x6fe6559010,0x7bf7259010,0x7f83284010,0x7f85484010,0x7f93284010,0x7f95484010],#[0x7fa3284010,0x7fa4284010,0x7fb3284010,0x7ed628c810,0x7bd648c810,0x5fd738c810,0x5fd768c810,0x7ee628c810,0x7be648c810,0x5fe728c810,0x7ef328c810,0x5ff768c810,0x5fd7690810,0x7be6490810,0x5fe7390810,0x6fc3298010,0x6fc5498010,0x6fe3298010,0x6fe4298010,0x6fd6498810,0x6fd6598810,0x5fd7398810,0x6fe6398810,0x6fe6498810,0x6fe6598810,0x5fe7398810,0x6fd6599010,0x7bd7299010,0x7bd7599010,0x7be7299010,0x5fd7299410,0x5fd73d4810],#[0x5fe7615120,0x7bf6415120,0x6fc6318520,0x6fc6418520,0x6fc6518520,0x6ff6318520,0x6ff6418520,0x6ff6518520,0x5fd7119120,0x6ff6519120,0x6fc764c520,0x5fe764c520,0x5fc7655120,0x7f461d0520,0x5fe76d0520,0x7f761d0520,0x6fc64d8520,0x6fc65d8520,0x6ff63d8520,0x6ff64d8520,0x6ff65d8520,0x5fc7358a10,0x5ff7358a10,0x5fc7258e10,0x5ff7258e10,0x5fc7259210,0x5fc7359210,0x5fe7390a10,0x5fe7290e10,0x6fc5498210,0x6fd5498210,0x6fe4298210],#[0x7f854c4210,0x7fa32c4210,0x7fa42c4210,0x7fb32c4210,0x7fc540c810,0x7fd540c810,0x7fd640c810,0x7fd700c810,0x7fd740c810,0x7fd760c810,0x7fe640c810,0x7fe740c810,0x7fc3244010,0x7fc5444010,0x7fe3244010,0x7fc3248010,0x7fc5448010,0x7fd5448010,0x7fe3248010,0x7fe4348010,0x7fc544c810,0x7fd644c810,0x7fd654c810,0x7fe644c810,0x7fe654c810,0x7fc5458810,0x7fc7358810,0x7fc7458810,0x7fc7558810,0x7fd5458810,0x7ff7358810,0x7ff7458810],#[0x7fc548c810,0x7fd548c810,0x7fd628c810,0x7fd648c810,0x7fd658c810,0x7fd748c810,0x7fd758c810,0x7fe438c810,0x7fe648c810,0x7fe658c810,0x7fe748c810,0x7fe758c810,0x7ff328c810,0x7ff528c810,0x7fd6290810,0x7fd6390810,0x7fe6390810,0x7fe6590810,0x7ff5290810,0x7ff5390810,0x7fc5498810,0x7fd5498810,0x7fc32d0010,0x7fd32d0010,0x7fe32d0010,0x7ff32d0010,0x7fc540c120,0x7fc5418520,0x7fd5418520,0x7fc544c520,0x7fc644c520,0x7fc764c520],#[0x7fd544c520,0x7ff644c520,0x7fc63d0520,0x7ff63d0520,0x7ff65d0520,0x7fc54d8520,0x7fd54d8520,0x7fc5448210,0x7fd5448210,0x7fe3248210,0x7fe4348210,0x7fc5458a10,0x7fd5458a10,0x7fc5458e10,0x7fd5458e10,0x7fc548ca10,0x7fd548ca10,0x7fd648ca10,0x7fd748ca10,0x7fe648ca10,0x7fe748ca10,0x7fd6390a10,0x7fe6390a10,0x7fe6590a10,0x7ff5290a10,0x7ff5390a10,0x7ff5390e10,0x7fc54c4210,0x7fe32c4210,0x7fe32d0210,0x7ff32d0210,(natLimbs [0x5,0x2e97a4e839fe7b9de639,0xe0f82e0780120420d10])],#[(natLimbs [0x310c02,0xf0bba5e93a3e8b9fe7b9,0xde739be6397e5393e438,0xde28340c9352cd342c9a]),(natLimbs [0xf83,0xb0cc320c4300bc2ee97a,0x4e7f9ee7798e0f82e078,0x12046110420e0351499]),(natLimbs [0x3e0c83,0x10c02f0bba5e7f9ee639,0x402781e00441b4bb1492]),(natLimbs [0x310c02f0bba,0x3e8ba1e839fe739be601,0x704f8de2f8ae0f82e078,0x1d4320d0712f9351c9c]),(natLimbs [0x43102aee9782e004,0x4a43a4109b0aec340d4e]),(natLimbs [0x10eaee9782e004,0x4e929da0c420d4640d0d]),(natLimbs [0x2b,0x16bba5e93a1e819fa799,0x460d812fc350d0b02bd0]),(natLimbs [0xe97a,0x46098010eb00d4346b89]),(natLimbs [0x3,0x10c02f0bba3e8b9fe739,0xbe638de28b34d5341410]),(natLimbs [0x3,0xe0c82ee3b8da0f81e029,0xd4d4cc118732cc642c10]),(natLimbs [0x103a5e92a1a0e8,0x2e00446c03410c35104d]),(natLimbs [0x1c443ab3a5a869da0b8,0x11283e9060108350d0f]),(natLimbs [0x685a067f94e438,0x3e044410c420d4346c4d]),(natLimbs [0x3e0ec320c7a,0x5e93a0a20412fcaf148c]),(natLimbs [0xf8320c3a5e7b9be5f8,0xb0246f2ecbf4d4ae108f]),(natLimbs [0x310c02,0xf0bb9fe605314835140a]),(natLimbs [0x310c02,0xf0bb9fe605314851140a]),(natLimbs [0xf8320bf9,0x4e0453108cc0d4b111cb]),(natLimbs [0x3e0c82,0xfe5383e04cc4ecb1148a]),(natLimbs [0x1cc620f8320c7a,0x5e80414ecbf14c522bcd]),(natLimbs [0x460f8320c43,0xbc2ee97a1e7f9ee639,0x4e0f82e0780110bb1494]),(natLimbs [0x3,0x10c02f0bb9fe60521408]),(natLimbs [0x640f83,0x20b889e00b3330b0148a]),(natLimbs [0x3a,0x4e8782194b22c0521208]),(natLimbs [0x3e0ec330c83,0x1e97a4e87a02fcaf148c]),(natLimbs [0x1643,0xe0ec330c92f148532c49]),0xf83b0cc322c52f1487,(natLimbs [0x5314310105a828,0x1c6b31c9356c2b24d0d]),(natLimbs [0x301314bd2ee7f9,0x819d344c135198b32c8d]),(natLimbs [0x1cd434fd19a828,0x1c6b31cab24d5af4d0d]),(natLimbs [0x1cc571092de7d1,0x9e6105411352ccb24d0d]),(natLimbs [0x29fa529,0x41682a00b04d534ab8a])],#[(natLimbs [0xb,0xe2ecb32c8af4d5343308]),(natLimbs [0x1b06839,0xfe618e6058019e341b4a]),(natLimbs [0x19,0x464182602386be346b88]),(natLimbs [0x1c5a1e7d9,0xee6183609be19e341b4b]),(natLimbs [0x123a5687a,0x67982e07808d1b01b4b]),(natLimbs [0x1a,0xe7d9de6181600671c48]),(natLimbs [0x781dc531139,0xfe6097c47044d4be1c4c]),(natLimbs [0x1d0731092de7d19e610,0x941905411352f8bb4d0f]),(natLimbs [0x53143abaa4a769,0x7a4e91414726c1351c4d]),(natLimbs [0x7350d3fabaa44669,0x7a4e91a40726bd351c4e]),(natLimbs [0x14b9,0xfe6092c47041d4be1c49]),(natLimbs [0x1314c12f4bb9,0xfe6091424321c4be1d4c]),(natLimbs [0x2a1a829,0xea7519a60af4d534ac4a]),(natLimbs [0xb,0xe2ecb32c8b04d5342fc8]),(natLimbs [0x1a85,0xf100b32afa12839fe638,0x3e0881200bb8d6342c91]),(natLimbs [0x1be0fabb2caae6bb9,0xfe63a5e919ea7594a403,0x52cc420ec440d0d13416]),(natLimbs [0x100b36c6aee979f6799,0x8e538360f82e07801404,0x4e903410a90aec356c17]),(natLimbs [0x6,0xa125b02b9a067f94a438,0x1111cc684340d4476c50]),(natLimbs [0x51113a5a939fe7a9,0xde6394a40d02cc351c4e]),(natLimbs [0x1945f6bba,0x5e819fe7b986519060d8,0x1109bfa7435a40341913]),(natLimbs [0x1783b6bfa5e7a9d6618,0xb9bfe90350d042170f]),(natLimbs [0x6,0x517850124b22a4a5e7c9,0xee6094344bb8d4be8d10]),(natLimbs [0x1444c2f8b2e94a120c8,0x2e0780912342c0b38d4f]),(natLimbs [0x72910412c38,0x609831c5b3332348d4c]),(natLimbs [0x441083,0xf60980130b08d6346b8a]),(natLimbs [0xb,0x1e97a4a7a9de5390e0d8,0x2e05800d4af0d1aeac10]),(natLimbs [0x1ca4,0x42c1aee0190330718d49]),(natLimbs [0x1b06839,0xfe6181801808d06d19ca]),(natLimbs [0x19,0x464182602356ba346bc8]),(natLimbs [0x1b5ae6939f6779,0x864200149be19e381c4d]),(natLimbs [0x1a,0x16819e676356c6346c08]),(natLimbs [0x716879f67b9,0x860d82801be19e341b4c])],#[(natLimbs [0x12234e95a,0x167982e0780911b01b4b]),(natLimbs [0x6839,0xf67798606006007119c9]),(natLimbs [0x14,0x2a879fe60b32ed351c88]),(natLimbs [0x53143106a,0x1416821c6b36c1351c8b]),(natLimbs [0x3312a0a4e7c9,0xdc679825c9324b112430,0x9c1b05c10911d4be1c54]),(natLimbs [0x1c4b12c0a,0xf2bb9fe60b3341351c8b]),(natLimbs [0x6f1804,0x1a879fe61114d4b31c8a]),(natLimbs [0x1cd434fea,0x1466821c6b34d5af1c8b]),(natLimbs [0x2aca0e7f9,0x82388b2188120331c670,0x5c1066cd4672cf342c93]),(natLimbs [0x6714731e7f1,0x9e6305c1335198b21c8c]),(natLimbs [0x1805e14049104a1e7c9,0xee6083209352f9342ccf]),(natLimbs [0x1442f8b22c0aea778,0x1e00b31c683331351cce]),(natLimbs [0x192b3a869ea758,0x11c4cc2fd352beac4d0d]),(natLimbs [0xbbc1480cd7041444,0x6120d0330b3cd0b22c0e]),(natLimbs [0x1b088da0e7e1ae620,0x881d81600521b63519ce]),(natLimbs [0x13216652126420,0xe82582602356be386b8d]),(natLimbs [0x1d62,0x36879f67a1ae62098220,0x760d82140676fa351b51]),(natLimbs [0x5,0x2123a588da167a1683a0,0x760b81e02448d5b01b50]),(natLimbs [0x101b1e97a,0x4a879f6799d66394a0b8,0x1e00440d2830d4416c13]),(natLimbs [0x1a84,0x96c1a4685a067f94a0f8,0x1111cc0d2826c4351bd1]),(natLimbs [0x1945e124a92979f27b9,0x825c95250938d4be1c4f]),(natLimbs [0x3a5e92a16839fe628,0x2600720ceb06c283604d,0xc8420d434110d11c56]),(natLimbs [0x6517daee97a,0x4a87a067f9ee61946418,0x3605bf0d4b0a0c341814]),(natLimbs [0x5,0xeacdafe97a4e7998602b,0xa8471145bf0d4346b90]),(natLimbs [0x6a17c511424,0x2100bb2afa42839fe779,0x8e4081202352ccb28d14]),(natLimbs [0xae695a4685a0a529,0xa0e810d4b00d0bf330e]),(natLimbs [0x72e95a,0x4e81912bd9d2fe351c4a]),(natLimbs [0x4c695a,0x4685a00fcaf8d6346c4a]),(natLimbs [0x72190416b3a5687a,0x677816cc712fe351cce]),(natLimbs [0x3f2f8b2e979e2779,0x4240a4342342ba352ece]),(natLimbs [0x2ca3127b19c14d,0x1140ae2ecbf2f842110d]),(natLimbs [0x2f8b82d0b,0x2e578e42b864ed36330b])],#[(natLimbs [0x133954438,0xee1a84a00b04ed36ab8b]),(natLimbs [0x2b,0x16c1a0e7e99e6295e518,0xee3685a1181600521410]),(natLimbs [0xac5aee959fe629,0x5652996fc3b140526bcd]),(natLimbs [0x1c8b16bf9fe7a996629,0x50ed8d6fc36140426b8f]),(natLimbs [0xac79fa679,0x8e3685a1295140521c8b]),(natLimbs [0x6c59e67198a578,0xda11cca143b140526c0d]),(natLimbs [0x6c1a568d9fa579,0x4a15cca103b140526c4d]),(natLimbs [0x19cbee94a3e819,0x9e548e8ecbf2bcb88d8d]),(natLimbs [0xb0695a368294e3a8,0x1e00362b83b14aaf330e]),(natLimbs [0x4c5304bd2,0xee7f98a5536a385114cb]),(natLimbs [0x7d1ec63168a3e7c9,0xce60942353b2f8b84d8e]),(natLimbs [0x2f8b82d0b,0x246f95e3b864ed362fcb]),(natLimbs [0x2b,0xfe9513a355014aaf4ec8]),(natLimbs [0xb,0xe2c7a5540bf1493b1888]),(natLimbs [0x19fa5e811,0x1a3681afcb84ed36abcb]),(natLimbs [0x6fdaee959,0xfe61940e03b1485018cb]),(natLimbs [0x1afe7f9,0xe663940ed8d14052168a]),(natLimbs [0x6a6a7696a3e7d9,0xea739863b94e3450148d]),(natLimbs [0x6c7a,0x5679980ed9c140521ec9]),(natLimbs [0x7d6c2a76959,0xfe51cc68c3b140526c4c]),(natLimbs [0xab2839,0xfe6081200352c8521b4a]),(natLimbs [0xb22a4a5e7c9,0xee6094344bb14a352f8c]),(natLimbs [0x920b22b0a1e839fe608,0x320b81e02352f8522ccf]),(natLimbs [0x920b22a0a4e839f2779,0x824381e02352f8522ecf]),(natLimbs [0x2f8b2e94a,0x120b80912352c0522ccb]),(natLimbs [0xbb2cfa5e84a,0xe0880342352c0522c8c]),(natLimbs [0x144bbc8ca0c1c8,0xcd446340b32c0b2120d]),(natLimbs [0x140bbc8ca1c1c8,0x2344b02cb35118b3120d]),(natLimbs [0x85594845908260,0x660980132356ba346bcd]),(natLimbs [0x685a06799d8561,0x1826060fe356c6346c0d]),(natLimbs [0x8b7a56859,0xe8561181a0581182e078,0x910716cd838d1b08d53]),(natLimbs [0x19,0x464182602346be386b88])],#[(natLimbs [0x1c5a1e7d9,0xee6183609be19e341b4b]),(natLimbs [0x123a5687a,0x67982e07808d1b01b4b]),(natLimbs [0x1a,0xe7d9de6181600671c48]),(natLimbs [0x315653116428,0xe6368b62b09a25876094,0xc33306a1984601af6b94]),(natLimbs [0x1a16799d6719,0xb66b15c468ea2f09a253,0xf2ff0668199a19b16c14]),(natLimbs [0x5304,0x2c9b1a839f66105a028,0x11c871acd35ac9b04d11]),(natLimbs [0x19c6,0x2164464db316bda266f1,0x962b05c11352ccb25491]),(natLimbs [0x1ccc,0xc120466c598c1081cd73,0x119c6617f342cdb02c91]),(natLimbs [0x721c467199b,0x16c1af6b9352cd342c8c]),(natLimbs [0x651905,0xf4fdaea819f46798a02b,0x31c8711ceb24d5af4d12]),(natLimbs [0x6,0x3188bf6b8ab67f04cd73,0x119c66103342cdaf2c90]),(natLimbs [0x3316c2afa89a0a6f1,0x9a5e93a328ac17046058,0x62e35a2c6b8e2341996]),(natLimbs [0x297c5594a4f1,0x16428ca2f09c19826014,0xc332388d5af8da346b94]),(natLimbs [0x1c731abea26859ea6f1,0x9c5711a2b05c11836086,0x6a5d8ca2e358e2341ad7]),(natLimbs [0xbbcc5b0a89a0a6f1,0x9c569063a8ac1986c170,0x4605801b4768da352cd6]),(natLimbs [0x297c5594a4f1,0x16418da328bc27066118,0x26014c331ae8da356bd4]),(natLimbs [0x131a89a16819e6759,0xc66697c5693c468ca2f0,0x9c18bf67d3f8da356c16]),(natLimbs [0x236cc6a26859ea6f1,0x9c5595a418fa2e8ac170,0x460d821406d2ee352cd6]),(natLimbs [0x2cf3,0x1a89a067697c5693c469,0x63a8ca2e8ac270661b0,0x5c1383601818da356c19]),(natLimbs [0x297c5594a4e9,0x26358ac2587c19826014,0xc33311a4590611af6b94]),(natLimbs [0x531b1abaa4e7d98a5e9,0x3a4690414724d5b01c4f]),(natLimbs [0x531b067e9da5e93a410,0x411c421c8496c5351c4f]),(natLimbs [0x13,0xfab9aea919f46798a5e9,0x3190731c8654d5af1c50]),(natLimbs [0x4fdaf4b69d66297a4e9,0x1d05c1c85e6b9351c4f]),(natLimbs [0x940cc6520,0x9609808d1906be356b8b]),(natLimbs [0x1905c11db06818,0x160072908bb8d634340d]),(natLimbs [0x6011dae67c9d6518,0x3909bf342352edaf8d0e]),(natLimbs [0x5011c446bca4e819,0x8601bf60a342edae8d4e]),(natLimbs [0x2506819,0xe8259d109b08d6346c4a]),(natLimbs [0x641705111cbb2ccb,0x26a59e652428d4d08d0e]),(natLimbs [0x5c11c416c59e6609,0x19242342352edb08d0e]),(natLimbs [0x33315a559,0x4c468f6368c62987530d,0xc2650a2584609af6b93])],#[(natLimbs [0xa85a16719b66b1,0x5a5711a3e8c2fd3167cd,0x4ff099419967a896c15]),(natLimbs [0x641705,0x11ebe2c9ae692a1a799,0xd64283a09352ed342cd2]),(natLimbs [0x14c105b1a879f6610,0x5a0e821c6b34d5b01c8e]),(natLimbs [0x14c11db06859fa790,0x4a0c441c46f4d5b11c8e]),(natLimbs [0x6dcc5b166b1,0x96630420c6b180d01c8c]),(natLimbs [0x1b5354c5b067f1,0x9c27052086b178d01c8d]),(natLimbs [0x19948cc5a066b1,0x962f09c118019472340d]),(natLimbs [0x190604fdaea859f4679,0x8a08731c6b34d5af1c8f]),(natLimbs [0x5e1713f6bd2da799,0x8a0c42acc714d5ae1c8e]),(natLimbs [0x6dcc5ae67c9,0xe62305c106b104d01c8c]),(natLimbs [0x1b5af287196630,0x961f05c106b124d01c8d]),(natLimbs [0x672cb3,0x1c6705c10d1198d01c4a]),(natLimbs [0x1b4bbe95a4a7b1,0x9663156428ca2587c168,0x36006b1bc506b8b35095]),(natLimbs [0x170d111dae692a1a7a8,0x2190d04d6b02ed342ccf]),(natLimbs [0x6baa1a799,0x441a82b31354d0d1ac0b]),(natLimbs [0x502caa1a09801cb8,0x11c4d1b32834d534ac0e]),(natLimbs [0x170d,0x10fcbb4b7a5e929ee058,0x10a834d6b34d1aeac11]),(natLimbs [0x1b4646869ea328961d8,0x9186f340d12feb0508f]),(natLimbs [0x918bb2c931e92a,0x16829ea671565311a3d8,0xdc2706609842feb05115]),(natLimbs [0x2516521,0x160980109af8d6346b8a]),(natLimbs [0x2516819,0xe845a11c6356c2346c4a]),(natLimbs [0x1063,0x8cc5a0a7f9c63a8a61a8,0x5c11801dc6babe353011]),(natLimbs [0x6b303316b9a,0x4a7f19c569464e8ac270,0x4a0477c4706abc759494]),(natLimbs [0x7,0x71d4418e3316869fe731,0x9c5595c458f6328aa170,0x460a8130294abe351ad8]),(natLimbs [0x1de3,0x8cc5a0a7f9cc558ea2a8,0x5c11808d986abc753011]),(natLimbs [0xccc5d94c4e1,0x2c4590a398d82e89a198,0x460980531af8d6366b94]),(natLimbs [0xcca55946438ea198,0x260293c49afa45ae948e]),(natLimbs [0x685a06799d67295e3a8,0x62fe93c49b0a45b1948f]),(natLimbs [0x31,0x7a5e96653116428fc2d8,0x76118260295c494c3331,0x3a3b0c6358aa4daf6b98]),(natLimbs [0x4fdaea8d9f46f9,0x8a347a18cb8141af148d]),(natLimbs [0xbe6c5b06bda,0xea3b0c4ee95c48b84d8c]),(natLimbs [0x2a3c89a,0x16819e6759a66717a5e9,0x6c468fc2d3f2fd9fa571,0x2c4e8ec319c66e936c1a])],#[(natLimbs [0x7b531b1a8d9,0x84428d18ab8141b0148c]),(natLimbs [0x19cb06829,0xf45e94a36bf14950abcb]),(natLimbs [0x6969,0xfa528d42ebf14950abc9]),(natLimbs [0x1a5691a0a5290a0e8,0x1e00596bb12abc526c4e]),(natLimbs [0x194845906358,0x260312e39afa4dae948c]),(natLimbs [0x1a16819e6761,0x167312e39b0a4db1948c]),(natLimbs [0x14ca5f166531,0x1a4590c398da328bc258,0x460980331af8da356b94]),(natLimbs [0x13f2fda16819,0xe6759c66697c5b11a470,0xea328bc25b18da356c14]),(natLimbs [0x323a89a167a9bc6b1,0x665691a418fa2e8ac230,0x760d82142362ee352cd6]),(natLimbs [0xb,0x3c8ea26819da5f16c469,0x1a430e63a8ca2e8ac270,0x7e0d80149818d6366c18]),(natLimbs [0x1946420,0x960980332356be526b8a]),(natLimbs [0xbf685a,0x6799d826356c6526c0a]),(natLimbs [0xcc6519,0x83982602356be526b8a]),(natLimbs [0x1a16819,0xe6760e2fe356c6526c0a]),(natLimbs [0x3166528,0xf63708a0d4c3319f9495,0x2940d0c268961d826b92]),(natLimbs [0x323a85a,0x167316a3d3f2fd9f9495,0x2940d0c259e66a896c12]),(natLimbs [0x756c6a1a799,0xe66108a0867121521b4c]),(natLimbs [0x726c723c699,0xa6630720c6b104d01b4c]),(natLimbs [0x756baa167d1,0xa65283a08671dd521b4c]),(natLimbs [0x726bb2367c9,0xec2188c1c6b1b8d01b4c]),(natLimbs [0x121ae696a,0x16510ea0935ac152344b]),(natLimbs [0x2ecb2a85a0a0b8,0x160076346834d6b0548d]),(natLimbs [0x120bb48e9ea0b8,0x1600d1a0c784d552ac0d]),(natLimbs [0x6f1924,0x650a9ea3d8d600d13425,0x254a8961eb06b8bb2cd2]),(natLimbs [0x2462ecb2e92a16829,0xea671665312a3f0ec258,0x460b81636836b944ac16]),(natLimbs [0x6a195a0a758,0x2a04d134144ac1ae920c]),(natLimbs [0x14c33316a559,0x4c4a916430ea3309a198,0x2602388d9af8d6346b94]),(natLimbs [0x1c723a89a167b1aa671,0x6c2307a1a85a11836086,0x6a54528d4538d2381ad7]),(natLimbs [0x771d7236869,0xfe729bc598fa2b07a158,0x2a045230294abe351ad4]),(natLimbs [0x7,0x7c8da0a7f9ca6e8ac1e8,0x5600528d98eabc753010])]]
def triH9 : Array (Array Nat) := #[#[0x40b03000d0e02046907,0x70a1303000900081802,0xe1f290f0118001f000a,0x194d13240f2a641a00,0x4030602010c000402,0x21b0401301b35443f06,0x3509016502001824190a,0x5c0024601b101c0f2b00,0x22020605290449032108,0x105000504070703070b,0x101063b167a38001217,0x7560b217501140a0305,0x350903092c0f3a061b01,0x737b0605570b07270100,0xf31b0109762e8a015653,0x17021801002f03010326,0xa82000b7b4082131d00,0x7f0617010001146b01c3,0x2a62fec0c18687c1a790,0x93310bf84673283459d1,0x2200c7c1930a69f03929,0x58a063b7794001c099a1,0xa5c67ae0f098f6a13280,0x8d5041d6da2184f19c7c,0x2520a379066f999056b1,0xa7403bb8563091b191d1,0xcd7118a994215bc190dd,0x84065709241126f5358,0xda267bf14daa192167b1,0x255b2bb1a1d016603300,0x4947420129f179c82845,0x82128aaf9512e00d211],#[0xbed0cc4131a98e50fea2,0xda7124412c40e5e16580,0xfc50ae80db6a109905ce,0x6a40a5808c2045c09ac0,0xb0eba9310e3c0f70abb0,0xefe6d27064b0f879a700,0x94295811459d31b02c80,0x7d94f848dc0000b09401,0x2d0000e528cecdc13f2f,0x6679003ac18f98423b,0x40ce0000b082000000,0x512689b20cd626000000,0x714ca10d3d32000030,0x3868e1e11c1142000000,0x99314a305d900a000020,0xa7171c74181728fa9b9,0x71a99c312d20b3315001,0x7c98500175c13ce06b30,0xa0000d0156078108a55,0xa70a6f0000c0d4a09de9,0xcf7c6fc6c7c95716c2f0,0xf783a9e136e02800005a,0x8fb8dd337e0000809f20,0x627029461dc75426c3a6,0x5d00001903cf7c6a65a0,0x18117000000000663281,0x716220750000d166c0,0xac402eb625000050f500,0x5c90c2d0dcf57d216f10,0xc0884bb069b10f919640,0x5067e01ada6e26,0xbf10400004c6e320500],#[0x730000000090ca937de0,0x6389226753f08d5146e0,0x3500a95a72905010ff71,0x28d37f0000917f000090,0x55e6c1cb2ef18c99894e,0x9200b2e05b10dd70966b,0x2d8057fcfa78ee16fb49,0x6ce65ad8473798e00e10,0x8a304fc147877a50045a,0xfd872848b8f90e099b31,0x78d4e911b138864720,0xbb8152e5a9890d70ece8,0x277976473796b4e25780,0xc8317e875bd10016e0e1,0x8ea01158546690d01d90,0xf97110398858ecf0f45f,0xea168870afe08500000e,0xa1000000000000d78b60,0x4de0f3a0365ebbc0e190,0xad20520000a02420f6d0,0x170075137f1a0a99578,0xe93a1b2148191d30d818,0xa987a9105f4113668100,0x1190b0000d0d6f18721,0x518853a14e604b016091,0x494074101e684ee0d141,0x21284cc11f78486731c0,0xcfa135a0df1020c69221,0x440000520a2c620b7c40,0x61b693000090021086f1,0x56a7919f9725918697,0x3718e60000678e375e00],#[0x3a307ae75dd0f161565d,0x406014d0fa58db417841,0x561095f003717ba13d91,0x62019a0000b921a6c50b,0x80e16e50e8ab7d3724d7,0x643102098db022fc1836,0x9180278e46a04e000081,0x382084000080b7b8f247,0x1840d9000050836098fd,0x4d20e7d11700008b388a,0xe08762554628d01f48,0xedd019b06d0000b09e00,0x582107b902106e179788,0x250000d06f703e0000a2,0x113e5d560000916d09,0xb5604661830000118100,0x8d00000000d1a6000030,0xba14b00cd11ee7,0x990000e805b8de26bc00,0x1d308f190446ca0000d1,0x3fe1a8e77dd08e000081,0xd17330935066a19568,0x6067454134b0300155b0,0x2580e3417d914ba92440,0xa8820d303df855316c1f,0xf1e09cf67c4143877c00,0x8200b6c079a158000008,0xa14157f02a407b71a501,0x9555a7123c0ad107cf6,0x8041a4a799b180f177d0,0x77683876f7325b90100,0x76210600000000bc10a9],#[0x7600006760b559d19ba0,0x7d0000591290cd000091,0x4a07770000816ab6cff0,0x160174e91b88eabf2430,0x52a71f686f090ab2fb1,0x42f0bad0a4f08bda1720,0x33020bb012984a132640,0x25b0543097014f7119c1,0xfe17c513ba19e000040,0xe2b10c7026d0599256da,0x1aa04340eedb3286bdd0,0xe037969032e953902191,0x390a03b591604a776ce,0xbca141413000008990c1,0xcb9048ab29612f4013a0,0x6d50f9678c70e6703466,0x7200ede1a3b1264954ec,0x476ef1685068957f90,0x50000419de0e076bf00,0x885dc0b9b0de0169b1,0xbd104c000020eb00,0x2f32d360a2000002ff00,0x8826c6db5a984f7b6bd0,0x73000080aa1161eccf30,0x116b50537f11000076,0x5f000006cd0000000000,0x2e805a000010c3000068,0x4a6100004802a0d7b6,0x70e0f2c01cf18e6e4700,0xc658407a6dd0c500006c,0xd605e00000000412ba0,0xd06cfa70000060],#[0xc9e089911b8804675500,0x5eb15e0000b97de11570,0x7c1aa1886a131008e6,0x8dd78aaa68b07700c000,0x1b00000a1a60d000000f,0x77f0b1917aa0b48a1530,0x61ca6b00000000f0477b,0x6f90958d72a0e80d5e0,0x9700004ab86192102372,0xc4a03f0e48a00fe017d1,0x98597c004000006769a0,0xbe9e0400000000c08161,0x9e111c010e09ba15906,0xa7d674e76a015a811461,0x43075ae15f802bf0e413,0x5c0000a0a6c055f0bff8,0xbb71850189f153f03781,0x8b0000a0cb515438d65a,0xf6a0a759100601a201,0x4450700000d0d3903cf9,0xbaca62507e0120e13950,0xb830fbc6b0bf54303166,0x40]]
def triD10 : Array (Array Nat) := #[#[0xfe44010,0xef59010,0xfe84010,0xbf98010,0xef99010,0xbf98210,0xfec4210,0xbf58740,0xff0c810,0xff15010,0xff44010,0xff48010,0xff4c810,0xff55010,0xff58810,0xff59010,0xff59410,0xff8c810,0xff90810,0xff98810,0xff99010,0xff99410,0xffd0010,0xffd4810,0xff0c120,0xff15120,0xff18520,0xff19120,0xff4c520,0xff55120,0xff94120,0xff94520],#[0xffd0520,0xffd8520,0xffd9120,0xff15210,0xff48210,0xff58a10,0xff58e10,0xff59210,0xff8ca10,0xff90a10,0xff90e10,0xff99210,0xffc4210,0xffd0210,0xff94340,0xff94740,(natLimbs [0x34ba4d067f3d9dcc64,0x30782c0e0090421c0d10]),(natLimbs [0x9843d2e9,0xb82c011084b01a8d0c]),(natLimbs [0x697499fcf6773190c1e0,0xb03800012088421a8d11]),(natLimbs [0x34ba411e873f9ece,0x86b3016096401c090401,0xf0782c0e0090441c0d58]),(natLimbs [0x863fd2e9,0x3382c011084af1a8d0c]),(natLimbs [0x5ba5d267f3d9d0c,0xe602b9408e4012060281,0x30782c0e0088421a0d58]),(natLimbs [0x69a5d26833f9ecee6,0x32183c16070048210e10]),(natLimbs [0x3e1a6974823d0e8,0x260f0714c6c3f178e0f]),(natLimbs [0xd2e9347a2cfe7b3b9c,0xcde632f94c9e431b8a83,0x4c560a08cc56228e45c1,0x60881404d50cb39a2ca2]),(natLimbs [0x65d299348,0x63f1c8dc662d14824045,0x62309831326b3457ab95]),(natLimbs [0x98abf4ba45167f3d9d,0x4dc6730978aa4e228c45,0xa2a130682c130782c0e0,0x90462210870351b0d22]),(natLimbs [0x8d31,0xd2a8b439fcf26e33984b,0xc57289045a2b13098341,0x60983c160700445d949c]),(natLimbs [0x347,0xa2d0e833f9ccde61258d,0xc5e2b0782c0e0262ae52,0x276329749a42130682c1,0x222be38a44eb159a9ca4]),(natLimbs [0x285409e4e,0xa713797c9e3f1d8cc5c5,0x62309830fe6b34582c55]),(natLimbs [0xa0aed2,0xe7f3d98ca0270782c0e0,0x89a44ea4068425d8d54]),(natLimbs [0x98b1d2,0xe933e9e4ea63299002e0,0xf0581c011084351a2c14])],#[(natLimbs [0x98b050a813f94c801,0x307812210998351a2c50]),(natLimbs [0xd268f45a0cfe77399b,0xcc64e2390c6e2a1381c0,0x1da62a14f4651e8c82c1,0x106824a940e5159aace2]),(natLimbs [0xa14f64d1f8ec6,0xa31130541a0b03808ac4,0x60d04234d598b39a2c17]),(natLimbs [0xa3a5d2,0x2873f9ecc6502282c0e0,0x88b041acce2421a8d14]),(natLimbs [0x57,0x69749a1d027f3d9d0ce6,0x1289041a057e351a2bd2]),(natLimbs [0xfd5e2dd2e933d9d4c65,0x321834160500351a2b91]),(natLimbs [0x6b31d2,0xe9343a04fc662a9488a4,0x115098320d02bf579494]),(natLimbs [0x31d2a873d9b8c,0xa632f1548633168a84c1,0xa0a84402ee6abf571097]),(natLimbs [0x244a0cfc6d359888c4,0x11d0a40a00a6521a9410]),(natLimbs [0xcb655298fc7,0x2350f8642209011789c4,0x6170c264ee253657ab96]),(natLimbs [0xb1d2e7f3c99cc25,0x72813c6a1508501d948f]),(natLimbs [0x2bb4ba34f86,0xf30945f948a03b1b2bcd]),(natLimbs [0x33f9889,0xa8e449c8da5929118823,0xd1b0b851492651299414]),(natLimbs [0x50a813c9c4d,0x2672d95c7e3b0c3f8bc4,0xe230b864ee253658ac16]),(natLimbs [0x1b,0x28d409a8ba5b29118842,0xd11812994998b11a91d2]),(natLimbs [0x50,0xa662e95ca246210b8521,0x90b83c0c49993b589492]),(natLimbs [0x697409f4c,0xa52269046a2106819145,0xe230b20ced7e53292bd5]),(natLimbs [0x29f4aa3cfe7,0x93998ca0471a501d948d]),(natLimbs [0xb14f2713298ca84,0x31b85c2330a0361dac0f]),(natLimbs [0x32f954a,0x645218cc5e1904802645,0xa250e8494a713557ab94]),(natLimbs [0x11b4aa2d0,0xe7f3c9bcc25f289045a2,0xb0782c0e0088bb1a9495]),(natLimbs [0x2bb4aa4cfe793b984802,0x7038024110dabb1a9491]),(natLimbs [0x2b94ba4d0e7d3d9dcc25,0x3200ec1e08cebe1a9491]),(natLimbs [0x58e9749a14f27,0x53008c160088b01a948e]),(natLimbs [0x1a4d16833f9d,0xcde673190c561b0b84c0,0xe0246a14f46a2c8f8441,0xd068229140ed0936a25f]),(natLimbs [0x2853d95c3,0x6110682c0e022d1247c3,0xa13072911a6acc36ac15]),(natLimbs [0x34ba491e8b42a04e,0xe5e2d1247631178a84c1,0xf078240a016535581218]),(natLimbs [0xaed2e9343a04f86,0x9289041a057e3557948f]),(natLimbs [0xd2e9246a2cfe7b3b1a,0x4ce622c95892461c8c84,0xc220e8642a130782c0e0,0x90462210870361a8d22]),(natLimbs [0xd2e9343a04fa5,0x1208a41a057e3557948e]),(natLimbs [0xa35025a28928822,0x60b038094ca4b1978d4f]),(natLimbs [0x28532958a24,0x6210a4340e02b197948d])]]
def triH10 : Array (Array Nat) := #[#[0x98b040860f0050b02,0x48030088590020478d1,0x28c02003910e00e8730,0x4021d0ca852204084dc5,0x872e080000e0408c1800,0x8722400810983041c005,0x96022881000e02127c71,0x6240f52830385040931d,0x6830306013805e176820,0xc0210120000000078012,0x928e8d191820003,0x97c06ee04284404d3000,0x18529045ae3c1ce88,0xd8284037615000000000,0x8400014244000536a11b,0x18d50001cd742db98,0x920765d7c3a164472270,0x3f0001c1404468000461,0x5ad800029598ecf4266b,0x1a11ca32d840d197e06b,0x278fb2a1249ac0000000,0x46ef0ae929eb9f201c5d,0x46021e9f148b2144e109,0x96e19a921900f3841d0d,0x68c2d7233193452d0,0xf01778254d7b23b6a2b4,0xb0316d612c4592062e05,0x82aa02db00540a081eb3,0x80001891781b2839e897,0xd1111668880007467012,0xc34581491322072e481c,0x3859880e5023248f],#[0x50fc0001c288000000,0x75ba4c8000192c800000,0x982a0000533e00000001,0x61577d8b23e62882afb5,0xdc3d32bb14e92ad16f78,0xaf18783cc3a8783a0001,0xb00018e9fc4c0000076,0x46000000000a358e608b,0x6c2d39a52151f978ae8d,0xacf24a00030098000912,0x84a80b75684424800000,0x71000000000000082bf,0x50ba5621eb6cc0000000,0x41350aacbb2a0676a7db,0xfc0a6451b48a7740a293,0x3d0001027b023006c104,0x20f00003072000000063,0x685f816600000067c899,0x7f65b8800ec5002ce172,0x4126870397d36c800023,0xad07f412ed9530be41cc,0x90f6002b1af2b231d4,0x4480bb1d06800021a400,0x60003c3180003924007e,0x4d61578e40000305e804,0x80c0000c090cea6815c0,0xc41176944f4f90fe0002,0x32f73320c262520661f7,0x8188000000142a5c5cb0,0x2e9282bec4f0000c2c6,0x1524c5db0000000,0xc6400000001405800000],#[0x81f66dc800000000000,0xba5b2e82c000064a0000,0x80000003668a34036d5e,0x966ea86e106b5f826318,0x3b0000731e4532ad9568,0xc5c088c00006d37a1158,0x4e14e8160000a0020002,0xb49300000340324d88da,0x46df04fe02e6153b5c7b,0x826c00018850000a2f0,0xda20420082e9673b7000,0xc1abc81131b436306990,0x50c9d05ed07561a4016a,0x3b2d54000083900000a8,0x60749d4392b702dcb,0x38ccb4660000e9ba40f0,0x71e976a225c62033130d,0x18360919a30c0004c,0xddc8a42238d90000b298,0x74e4a1ecdf96b8000e19,0x313845f6a95e02702e74,0xe426a802ab8290ed92d9,0x2980b07ecc8655060e0c,0x669286f207f330fcc16d,0x321f38c64c8740ca977a,0xc25a55693e8060000978,0x44e9b06000000002ca5c,0xb3edadb5ba5236ae0002,0xc159662709f5db,0xc64cc3c400e622ad9c00,0x6e1b4000728399b981c6,0xd6f07da20c000302e7b0],#[0x441103a9772a164c0aba,0x6220443bfcc631a82cd7,0x4e05a0e9080068887701,0x79e05b30000ae02753f8,0xc8d2f43c163e218f11a5,0xcf9da8635f6a73cd4551,0x4078e2b218b8cf0182a0,0xf8d51ecb7f87911fc8ff,0x8000000d4eda7b0b5117,0xa650086e0c99220c5f40,0xde10e85d5c91a974ac88,0x20bb911]]
def triD11 : Array (Array Nat) := #[#[0x1fc10,0x1fc54,0x1fd20,0x1fe10,0x1ff40,(natLimbs [0x296928e8a86827,0xe7a76726e625e524e423,0xe3a36322e2a0e0a0600c,0x464544424181410d4d24]),(natLimbs [0x25e5a5,0x4524e4a44423e3836322,0xc2a241e18100800bcb96]),(natLimbs [0x2968e86827e7a726,0xa66625a56523e3a36221,0xe1a16120e0a0600886c5,0xc4c44402c2830ec48da5]),(natLimbs [0x296928a86827e7,0xa766e66625e565246423,0x22e2a1a16120e0a06008,0xc6858483824201ce0d64]),(natLimbs [0x296928e86807e7,0x25a54524e4a44423e382,0xa2618140c046cfcd8bda])]]
def triH11 : Array (Array Nat) := #[#[0x20000a0a0050b003c080,0x40301340001308140001,0x52921f0f0028c53a5d69,0x1189694d52300028605,0xd772198244474d3d,0x5963e334eb07c,0x4110160000000000000,0x5002f537828000f70000,0x9dda5c2ca078000000e4,0x11c0e8001d460000004a,0x2edaced1000000085e0,0x30e0000a400005616,0x9c2e843aaae67083b002,0x361b000097800081ad8d,0x28b6c20a807000ab7ad,0x6e9fa71fc6800000700,0x150001018c12f8baeab4,0x5744d00030640006174,0xa6c800302a0ab2a968a3,0x194931f0002c8b440c27,0x5a13121900dd11454000,0x8800048200058b80002a,0xa48391a8480,0x4c00120d00048900080,0x171888f7]]
def triD12 : Array (Array Nat) := #[#[0x3f,(natLimbs [0x4a911a24,0x280f9e3a70d9a3260b96,0x2a50992224078e1a3058,0xa12203860a1018202026])]]
def triH12 : Array (Array Nat) := #[#[0xe70800524ad3c7c014e1,0x44000678000011a0012,0x5000c0e0400506007184,0x43d0e480145fd94a7e62,0x4488]]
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
  | 6 => (54,6,0,0,0,0,0,triGet triD6)
  | 7 => (322,5,0,0,0,0,0,triGet triD7)
  | 8 => (426,4,0,0,0,0,0,triGet triD8)
  | 9 => (223,3,0,0,0,0,0,triGet triD9)
  | 10 => (48,2,0,0,0,0,0,triGet triD10)
  | 11 => (5,1,0,0,0,0,0,triGet triD11)
  | 12 => (1,0,0,0,0,0,0,triGet triD12)
  | _ => emptyPacking
def triI : Nat → Nat → Option (Nat × Nat)
  | 6 => triLookup 1 2 0 4 0 0 (triGet triH6)
  | 7 => triLookup 20 101 6 13 6 3 (triGet triH7)
  | 8 => triLookup 124 677 7 16 9 3 (triGet triH8)
  | 9 => triLookup 179 821 8 16 9 3 (triGet triH9)
  | 10 => triLookup 106 523 7 15 8 3 (triGet triH10)
  | 11 => triLookup 24 137 7 13 6 3 (triGet triH11)
  | 12 => triLookup 5 31 5 10 3 3 (triGet triH12)
  | _ => fun _ => none
def tri : Forest := ⟨63,12,fun i => triY[i]?.getD (0,0),triC,[],triL,triI⟩

def signedRename (f : Row → Row) (w : Sig) := nrm true (rename f w)
theorem nrmBin (d : Nat) (hd : allowed true d) (a b : Sig) :
    ∃ e, allowed true e ∧ nrm true (bin d a b) = bin e (nrm true a) (nrm true b) := by
  rcases allowed_four hd with rfl|rfl|⟨_,rfl⟩|⟨_,rfl⟩
  · obtain ⟨e,he,h⟩:=nrm_prime false a b; exact ⟨e,Or.inr ⟨rfl,he⟩,h⟩
  · obtain ⟨e,he,h⟩:=nrm_prime true a b; exact ⟨e,Or.inr ⟨rfl,he⟩,h⟩
  · obtain ⟨e,he,h⟩:=nrm_prime false a (neg b)
    rw [nrm_neg] at h
    exact ⟨e,Or.inr ⟨rfl,he⟩,h⟩
  · obtain ⟨e,he,h⟩:=nrm_prime false (neg a) b
    rw [nrm_neg] at h
    exact ⟨e,Or.inr ⟨rfl,he⟩,h⟩
theorem invNormAt (r : Row) (a : Sig) (hz : bit r a=false) :
    (if bit r (nrm true a) then neg (nrm true a) else nrm true a) = a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,hz,neg_neg']
theorem nrmInjAt (r : Row) {a b : Sig} (ha : bit r a=false) (hb : bit r b=false)
    (eq : nrm true a=nrm true b) : a=b := by
  rw [←invNormAt r a ha,eq,invNormAt r b hb]
theorem nrmPreservesProper {a : Sig} (p : proper a) : proper (nrm true a) := by
  cases eq : bit 0 a
  · simpa [nrm,eq] using p
  · refine ⟨?_,?_⟩
    · intro h
      have h' : neg a=zero := by simpa [nrm,eq] using h
      apply p.2
      have := congrArg neg h'
      simpa [neg_neg',neg,one,zero] using this
    · exact norm_ne_one a
theorem liveNormalizeAt (r : Row) {T k S} (h : Live true T k S)
    (at0 : ∀ a∈S, bit r a=false) : Live true (nrm true T) k (S.image (nrm true)) := by
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (u:=true) (nrmPreservesProper hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have az := at0 a (by simp)
    have bz := at0 b (by simp)
    have cz : bit r (bin d a b)=false := by simp [bit_bin,az,bz]
    have uz : ∀v∈U, bit r v=false := fun v hv => at0 v (by simp [hv])
    have tail := ih (by simp only [Finset.forall_mem_insert]; exact ⟨cz,uz⟩)
    obtain ⟨e,he,eq⟩:=nrmBin d hd a b
    have fresh : nrm true (bin d a b) ∉ (insert a (insert b U)).image (nrm true) := by
      intro hm
      obtain ⟨v,hv,same⟩:=Finset.mem_image.mp hm
      exact hf ((nrmInjAt r (at0 v hv) cz same) ▸ hv)
    simp only [Finset.image_insert,eq] at fresh tail ⊢
    exact Live.binary he (nrmPreservesProper ha) (nrmPreservesProper hb)
      (fun heq=>hab (nrmInjAt r az bz heq)) fresh tail
theorem liveSignedRename (f : Row → Row) (onto : Function.Surjective f) {T k S}
    (h : Live true T k S) (normal : ∀ a∈S,bit 0 a=false) :
    Live true (signedRename f T) k (S.image (signedRename f)) := by
  obtain ⟨r,hr⟩:=onto 0
  have base := live_rename h f onto
  have z : ∀ a∈S.image (rename f),bit r a=false := by
    intro w hw
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hw
    rw [bit_rename,hr,normal a ha]
  change Live true (nrm true (rename f T)) k (S.image (fun w => nrm true (rename f w)))
  simpa only [Finset.image_image,Function.comp_def] using liveNormalizeAt r base z
def undoOrbit (tag : Fin 8) : Fin 8 :=
  if tag=5 then 6 else if tag=6 then 5 else tag
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem signedMovesInv (tag : Fin 8) : ∀ r : Row,
    movedRow (signedMoves tag) (movedRow (signedMoves (undoOrbit tag)) r)=r := by
  fin_cases tag <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem signedGraphFixed (tag : Fin 8) : signedOrbitWord tag graph=graph := by
  fin_cases tag <;> decide +kernel
theorem liveGraphOrbit (tag : Fin 8) {k S} (h : Live true graph k S)
    (norm : ∀ a∈S, bit 0 a=false) :
    Live true graph k (S.image (signedOrbitWord tag)) := by
  let f := movedRow (signedMoves tag)
  have onto : Function.Surjective f := fun r => ⟨_,signedMovesInv tag r⟩
  have E : signedRename f = signedOrbitWord tag := by
    funext w
    simp only [signedRename,signedOrbitWord,moved_eq_rename,f]
  have next := liveSignedRename f onto h norm
  rw [E,signedGraphFixed] at next
  exact next

theorem renameNeg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_neg]
theorem nrmRenameNorm (f : Row → Row) (a : Sig) :
    nrm true (rename f (nrm true a)) = nrm true (rename f a) := by
  cases h : bit 0 a with
  | false => rw [show nrm true a = a by simp [nrm,h]]
  | true => rw [show nrm true a = neg a by simp [nrm,h],renameNeg,nrm_neg]
theorem signedOrbitUndo (t : Fin 8) (v : Sig) (hz : bit 0 v=false) :
    signedOrbitWord (undoOrbit t) (signedOrbitWord t v)=v := by
  simp only [signedOrbitWord,moved_eq_rename,nrmRenameNorm]
  have h : rename (movedRow (signedMoves (undoOrbit t))) (rename (movedRow (signedMoves t)) v)=v := by
    apply bit_ext
    intro r
    simp only [bit_rename,signedMovesInv]
  rw [h]
  simp [nrm,hz]
theorem impossibleGraphOrbit (t : Fin 8) {k : Nat} {S : Finset Sig}
    (normalized : ∀ a∈S, bit 0 a=false) (bad : Impossible true graph k S) :
    Impossible true graph k (S.image (signedOrbitWord t)) := by
  intro j hj h
  have norm : ∀ a∈S.image (signedOrbitWord t), bit 0 a=false := by
    intro w hw
    obtain ⟨v, _, rfl⟩:=Finset.mem_image.mp hw
    exact nrm_bit _
  have horbit:=liveGraphOrbit (undoOrbit t) h norm
  have hS : (S.image (signedOrbitWord t)).image (signedOrbitWord (undoOrbit t))=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩:=Finset.mem_image.mp hw
      rwa [signedOrbitUndo t v (normalized v hv)]
    · intro hx
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hx,signedOrbitUndo t x (normalized x hx)⟩
  rw [hS] at horbit
  exact bad j hj horbit

def orbitTag (p : Nat) : Fin 8 := if h : p<8 then ⟨p,h⟩ else 0
def rowNormal (a : Decor) := bit 0 a.1=false
theorem normalGet {ws} (ok : ∀ a∈ws,rowNormal a) (i : Nat) : rowNormal (List.getD ws i defaultDecor) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => exact bit_zero 0
  | some v => exact ok _ (List.mem_of_getElem? h)
theorem normalDecode (d bits) (ws) (ok : ∀a∈ws,rowNormal a) : ∀a∈decodeBank d bits ws,rowNormal a := by
  induction d generalizing ws bits with
  | zero => exact ok
  | succ d ih =>
    apply ih
    intro w hw
    rcases List.mem_append.mp hw with hx|hx
    · exact ok w hx
    · obtain rfl:=List.mem_singleton.mp hx
      simp only [rowNormal,dbin,bit_bin]
      simp only [show ∀ i, bit 0 (ws.getD i defaultDecor).1=false from normalGet ok]
      split_ifs <;> rfl
theorem rawNormal (g : Forest) : ∀a∈wiresOf g,rowNormal a := by
  intro a ha
  obtain ⟨⟨j,v⟩,hv,rfl⟩:=List.mem_map.mp ha
  obtain ⟨hj,rfl⟩:=selected_entry hv
  have raw : ∀i : Fin 9, bit 0 (inputs.getD i.val zero)=false := by decide +kernel
  exact raw ⟨j,hj⟩
theorem stateNormal (g : Forest) (k i : Nat) : ∀v∈(stateSet g k i).toFinset,bit 0 v=false := by
  intro v hv
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
  unfold readNode at ha
  dsimp only at ha
  exact normalDecode _ _ _ (rawNormal g) _ ((selectLive_sub _ _).subset ha)

theorem rootOrbitSound (g : Forest) (hg : g.mode=true) (ht : targetOf g=graph) : OrbitSound g := by
  intro k i p _ bad
  have E : triMove p=signedOrbitWord (orbitTag p) := by
    funext w
    by_cases h : p<8
    · simp [triMove,orbitTag,h]
    · simp only [triMove,orbitTag,dif_neg h]
      rfl
  have eq : ((stateSet g k i).map (triMove p)).toFinset =
      (stateSet g k i).toFinset.image (signedOrbitWord (orbitTag p)) := by
    rw [E]
    ext x
    simp
  rw [hg,ht] at bad ⊢
  rw [eq]
  exact impossibleGraphOrbit (orbitTag p) (stateNormal g k i) bad

theorem rootOrbitChecked : OrbitSound tri := rootOrbitSound tri rfl (by decide +kernel)
end PEqualNP.Outside.L_meta_48506
