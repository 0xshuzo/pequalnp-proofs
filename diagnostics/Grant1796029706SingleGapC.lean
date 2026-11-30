import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_49219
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
def graph : Sig := (bitLimbs [0xfee8e888,0xf8a8c880fee8e888f8a8,0xc880fee8e888f8a8c880,0xfee8e888f8a8c880fee8,0xe888f8a8c880fee8e888,0xf8a8c880fee8e888f8a8,0xc880fee8e888f8a8c880])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1 && x 2) || (x 0 && x 1 && x 3) || (x 1 && x 2 && x 3) || (x 0 && x 1 && x 4) || (x 0 && x 2 && x 4) || (x 2 && x 3 && x 4) || (x 0 && x 1 && x 5) || (x 0 && x 2 && x 3 && x 5) || (x 1 && x 2 && x 4 && x 5) || (x 0 && x 3 && x 4 && x 5) || (x 1 && x 3 && x 4 && x 5)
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
  if m=6167 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=6159 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=4150 then (x 1) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=4141 then (x 0) ||| (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=4135 then (x 0 &&& x 1) ||| (x 2) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=4126 then (x 1) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 2 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 2 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 1 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2108 then (x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2106 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2105 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2102 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 1 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2095 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=2094 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 1 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2093 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 5) else
  if m=2091 then (x 0 &&& x 1) ||| (x 1 &&& x 3) ||| (x 0 &&& x 3 &&& x 5) else
  if m=2087 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 5) else
  if m=2079 then (x 0 &&& x 1) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2078 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=2077 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=2071 then (x 0 &&& x 1) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) else
  if m=2063 then (x 0 &&& x 1) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=58 then (x 1 &&& x 3) ||| (x 3 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=57 then (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 3 &&& x 5) else
  if m=54 then (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=53 then (x 2 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) else
  if m=52 then (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=51 then (x 0 &&& x 1) ||| (x 0 &&& x 4 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=46 then (x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=45 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 0 &&& x 3 &&& x 5) else
  if m=44 then (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 1) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=39 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2 &&& x 5) else
  if m=35 then (x 0 &&& x 1) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=30 then (x 1 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=29 then (x 0 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=28 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=27 then (x 0 &&& x 1) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) else
  if m=26 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=22 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=21 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=19 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 2 &&& x 3 &&& x 5) ||| (x 1 &&& x 2 &&& x 4 &&& x 5) ||| (x 0 &&& x 3 &&& x 4 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5)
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
  if m=6167 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=6159 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=4150 then (x 1) ||| (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=4141 then (x 0) ||| (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=4135 then (x 0 &&& x 1) ||| (x 2) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=4126 then (x 1) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4125 then (x 0) ||| (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=4119 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 2 &&& x 4) else
  if m=4111 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 2 &&& x 3) else
  if m=2110 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 1 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2109 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2108 then (x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2107 then (x 0 &&& x 1) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2106 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 1 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2105 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=2103 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2102 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 1 &&& x 5) else
  if m=2101 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 4 &&& x 5) else
  if m=2099 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=2095 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 5) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=2094 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 1 &&& x 5) ||| (x 2 &&& x 3 &&& x 5) else
  if m=2093 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 5) else
  if m=2091 then (x 0 &&& x 1) ||| (x 1 &&& x 3) ||| (x 0 &&& x 3 &&& x 5) else
  if m=2087 then (x 0 &&& x 1) ||| (x 1 &&& x 2) ||| (x 0 &&& x 2 &&& x 5) else
  if m=2079 then (x 0 &&& x 1) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=2078 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=2077 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) ||| (x 0 &&& x 4) else
  if m=2075 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=2071 then (x 0 &&& x 1) ||| (x 0 &&& x 2 &&& x 4) ||| (x 1 &&& x 2 &&& x 4) else
  if m=2063 then (x 0 &&& x 1) ||| (x 0 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) else
  if m=60 then (x 2 &&& x 3) ||| (x 2 &&& x 4 &&& x 5) ||| (x 3 &&& x 4 &&& x 5) else
  if m=58 then (x 1 &&& x 3) ||| (x 3 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=57 then (x 0 &&& x 4) ||| (x 3 &&& x 4) ||| (x 0 &&& x 3 &&& x 5) else
  if m=54 then (x 1 &&& x 2) ||| (x 2 &&& x 4) ||| (x 1 &&& x 4 &&& x 5) else
  if m=53 then (x 2 &&& x 4) ||| (x 0 &&& x 2 &&& x 5) ||| (x 0 &&& x 4 &&& x 5) else
  if m=52 then (x 2 &&& x 4) ||| (x 2 &&& x 5) ||| (x 4 &&& x 5) else
  if m=51 then (x 0 &&& x 1) ||| (x 0 &&& x 4 &&& x 5) ||| (x 1 &&& x 4 &&& x 5) else
  if m=46 then (x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=45 then (x 0 &&& x 2) ||| (x 2 &&& x 3) ||| (x 0 &&& x 3 &&& x 5) else
  if m=44 then (x 2 &&& x 3) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) else
  if m=43 then (x 0 &&& x 1) ||| (x 0 &&& x 3 &&& x 5) ||| (x 1 &&& x 3 &&& x 5) else
  if m=39 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2 &&& x 5) else
  if m=35 then (x 0 &&& x 1) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) else
  if m=30 then (x 1 &&& x 2 &&& x 3) ||| (x 1 &&& x 2 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=29 then (x 0 &&& x 2 &&& x 3) ||| (x 0 &&& x 2 &&& x 4) ||| (x 0 &&& x 3 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) else
  if m=28 then (x 2 &&& x 3) ||| (x 2 &&& x 4) ||| (x 3 &&& x 4) else
  if m=27 then (x 0 &&& x 1) ||| (x 0 &&& x 3 &&& x 4) ||| (x 1 &&& x 3 &&& x 4) else
  if m=26 then (x 1 &&& x 3) ||| (x 1 &&& x 4) ||| (x 3 &&& x 4) else
  if m=25 then (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 3 &&& x 4) else
  if m=22 then (x 1 &&& x 2) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) else
  if m=21 then (x 0 &&& x 2) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) else
  if m=19 then (x 0 &&& x 1) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) else
  if m=14 then (x 1 &&& x 2) ||| (x 1 &&& x 3) ||| (x 2 &&& x 3) else
  if m=13 then (x 0 &&& x 2) ||| (x 0 &&& x 3) ||| (x 2 &&& x 3) else
  if m=11 then (x 0 &&& x 1) ||| (x 0 &&& x 3) ||| (x 1 &&& x 3) else
  if m=7 then (x 0 &&& x 1) ||| (x 0 &&& x 2) ||| (x 1 &&& x 2) else
  (x 0 &&& x 1 &&& x 2) ||| (x 0 &&& x 1 &&& x 3) ||| (x 1 &&& x 2 &&& x 3) ||| (x 0 &&& x 1 &&& x 4) ||| (x 0 &&& x 2 &&& x 4) ||| (x 2 &&& x 3 &&& x 4) ||| (x 0 &&& x 1 &&& x 5) ||| (x 0 &&& x 2 &&& x 3 &&& x 5) ||| (x 1 &&& x 2 &&& x 4 &&& x 5) ||| (x 0 &&& x 3 &&& x 4 &&& x 5) ||| (x 1 &&& x 3 &&& x 4 &&& x 5)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  by_cases h0 : m=6167
  · simp only [graphGoal,liftGoal,if_pos h0,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h1 : m=6159
  · simp only [graphGoal,liftGoal,if_neg h0,if_pos h1,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h2 : m=4150
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_pos h2,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h3 : m=4141
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_pos h3,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h4 : m=4135
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos h4,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h5 : m=4126
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_pos h5,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h6 : m=4125
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_pos h6,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h7 : m=4119
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_pos h7,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h8 : m=4111
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_pos h8,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h9 : m=2110
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_pos h9,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h10 : m=2109
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_pos h10,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h11 : m=2108
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_pos h11,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h12 : m=2107
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_pos h12,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h13 : m=2106
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_pos h13,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h14 : m=2105
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_pos h14,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h15 : m=2103
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_pos h15,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h16 : m=2102
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_pos h16,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h17 : m=2101
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_pos h17,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h18 : m=2099
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_pos h18,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h19 : m=2095
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_pos h19,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h20 : m=2094
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_pos h20,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h21 : m=2093
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_pos h21,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h22 : m=2091
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_pos h22,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h23 : m=2087
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_pos h23,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h24 : m=2079
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_pos h24,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h25 : m=2078
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_pos h25,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h26 : m=2077
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_pos h26,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h27 : m=2075
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_pos h27,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h28 : m=2071
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_pos h28,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h29 : m=2063
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_pos h29,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h30 : m=60
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_pos h30,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h31 : m=58
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_pos h31,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h32 : m=57
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_pos h32,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h33 : m=54
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_pos h33,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h34 : m=53
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_pos h34,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h35 : m=52
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_pos h35,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h36 : m=51
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_pos h36,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h37 : m=46
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_pos h37,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h38 : m=45
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_pos h38,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h39 : m=44
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_pos h39,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h40 : m=43
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_pos h40,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h41 : m=39
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_pos h41,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h42 : m=35
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_pos h42,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 5 (by decide)]
  by_cases h43 : m=30
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_pos h43,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h44 : m=29
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_pos h44,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h45 : m=28
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_pos h45,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h46 : m=27
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_pos h46,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h47 : m=26
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_pos h47,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h48 : m=25
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_pos h48,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h49 : m=22
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_pos h49,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h50 : m=21
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_pos h50,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h51 : m=19
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_neg h50,if_pos h51,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide)]
  by_cases h52 : m=14
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_neg h50,if_neg h51,if_pos h52,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h53 : m=13
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_neg h50,if_neg h51,if_neg h52,if_pos h53,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h54 : m=11
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_neg h50,if_neg h51,if_neg h52,if_neg h53,if_pos h54,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide)]
  by_cases h55 : m=7
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_neg h50,if_neg h51,if_neg h52,if_neg h53,if_neg h54,if_pos h55,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide)]
  simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_neg h50,if_neg h51,if_neg h52,if_neg h53,if_neg h54,if_neg h55,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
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
private def pageWord (s : String) (i : Nat) : Nat :=
  let w := ((s.toList.drop (25 * (i/2))).take 25).foldl (fun x c =>
    x * 91 + (c.toNat - 35 - (if c.toNat > 92 then 1 else 0))) 0
  (w >>> (80 * (i%2))) % 2^80
private def asciiWords (pages : Array String) (i : Nat) : Nat :=
  pageWord (pages[i/32]?.getD "") (i%32)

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



def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276676744 * 2 ^ 32 + 4171810944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.or,[2,3]⟩,⟨.or,[0,1]⟩,⟨.and,[6,7]⟩,⟨.and,[2,3]⟩,⟨.or,[4,9]⟩,⟨.and,[8,10]⟩,⟨.and,[2,4]⟩,⟨.or,[1,12]⟩,⟨.or,[0,9]⟩,⟨.and,[13,14]⟩,⟨.and,[5,11]⟩,⟨.or,[15,16]⟩,⟨.or,[4,5]⟩,⟨.or,[18,6]⟩,⟨.and,[19,17]⟩], 20⟩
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

def lowRow (i : Fin 6) : Row := Fin.ofNat 512 (([6, 5, 3, 3, 3, 3] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (([6, 5, 3, 3, 3, 3] : List Nat).getD i.val 0))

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
    (lower : Impossible true graph 12 instanceInputs.toFinset) (gates : List Gate) (o : Nat) (width : gates.length ≠ 14)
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
def K7 := extendKnown [] 4 [(7,[]),(11,[50]),(13,[33,49]),(14,[16,32,48]),(19,[66,50]),(21,[33,65,49]),(22,[16,32,64,48]),(25,[49,66]),(26,[16,48,66]),(28,[32,49,64,16]),(35,[82,50,67]),(44,[32,49,80,16,65]),(52,[32,65,80,48])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V7 : Known true K7 := extend_ok (m:=7) baseKnown low7 (by decide +kernel)
def g15Y : Array (Bits × Bits) := #[((bitLimbs [0xdcbf5f5bfd3fdcbf5f,0x5bfd3fdcbf5f5bfd3fdc]),(bitLimbs [0x8c41a4c9ad838c41a4,0xc9ad838c41a4c9ad838c])),((bitLimbs [0xffffffffffffffffff,0xffffffffffffffffffff]),(bitLimbs [0x7d00291a52107d0029,0x1a52107d00291a52107d])),((bitLimbs [0xebedeafdf3f9ebedea,0xfdf3f9ebedeafdf3f9eb]),(bitLimbs [0xe21ac500b8e9e21ac5,0xb8e9e21ac500b8e9e2])),((bitLimbs [0xb776f5fedfceb776f5,0xfedfceb776f5fedfceb7]),(bitLimbs [0x938f0884698e938f08,0x84698e938f0884698e93])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g15C : List ColumnInfo := [(0,2,13,0,4)]
def g15A : List (List Nat) := [[],[50],[32],[32,48],[48,32],[48]]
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
theorem low15 : Lower true (varsX 15) (graphGoal 15) 5 := lower_forest (g:=g15) (i:=0) (hints:=403442182) (before_sound K7 V7) g15G g15T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K15 := extendKnown K7 5 [(15,[]),(23,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V15 : Known true K15 := extend_ok (m:=15) V7 low15 (by decide +kernel)
def g27Y : Array (Bits × Bits) := #[((bitLimbs [0xff6efeeb7fff8ffff6,0xefeeb7fff8ffff6efeeb]),(bitLimbs [0x4e4026c280485424e4,0x26c280485424e4026c2])),((bitLimbs [0xfff7e7bdbffcfedfff,0x7e7bdbffcfedfff7e7bd]),(bitLimbs [0xb014812d4012095b01,0x4812d4012095b014812d])),(0x0,0x0),((bitLimbs [0x4cbddd57db47fd74cb,0xddd57db47fd74cbddd57]),(bitLimbs [0x14a86d51251e42914a,0x86d51251e42914a86d51])),((bitLimbs [0xc5fd19f6cddbf37c5f,0xd19f6cddbf37c5fd19f6]),(bitLimbs [0x632518b630249f0632,0x518b630249f0632518b6])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g27C : List ColumnInfo := [(0,8,19,0,4)]
def g27A : List (List Nat) := [[],[67],[16],[16,67]]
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
theorem low27 : Lower true (varsX 27) (graphGoal 27) 5 := lower_forest (g:=g27) (i:=0) (hints:=620756992514) (before_sound K15 V15) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K15 5 [(27,[]),(43,[84]),(46,[32,49,84]),(51,[67,83]),(53,[32,65,16,48,83]),(60,[32,49,65,81]),(2063,[66,50]),(2071,[50]),(2108,[32,65,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V15 low27 (by decide +kernel)
def g29Y : Array (Bits × Bits) := #[((bitLimbs [0xf8ef9fedfdb7fff1df,0x3fdbfb6fffe3be7fb7f6]),(bitLimbs [0x272b10255c88124e56,0x204ab910249cac409572])),(0x0,0x0),((bitLimbs [0x7fff6f7ff2eebcfffe,0xdeffe5dd79fffdbdffcb]),(bitLimbs [0x81c4284fa0d1070388,0x509f41a20e0710a13e83])),((bitLimbs [0xf79ffb9e6ffdf7ef3f,0xf73cdffbefde7fee79bf]),(bitLimbs [0x8c6583126b02a118cb,0x624d6054231960c49ac])),((bitLimbs [0xbf77fef79f5f6f7eef,0xfdef3ebedefddffbde7d]),(bitLimbs [0x1a824e809761903504,0x9d012ec3206a093a025d])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g29C : List ColumnInfo := [(0,1,28,0,4),(0,4,25,0,4),(0,8,21,0,4),(0,16,13,0,4)]
def g29A : List (List Nat) := [[],[67],[50],[50,66],[66,50],[66],[32],[32,67],[32,48],[32,48,64],[32,64,48],[32,64],[48,32],[48,32,66],[48],[48,64],[48,66],[48,66,32],[64,32,50],[64,32],[64,48],[64],[64,50,32],[64,50]]
def g29D3 := asciiWords #["##########1qWbJ)80?PiDDmm"]
def g29D4 := asciiWords #["#######2W*KCD*q;fM3)I182g"]
def g29H4 (j : Nat) := if j=0 then 0x18f else 0
def g29D5 (j : Nat) := if j=0 then 0xd1027c10 else 0
def g29H5 := asciiWords #["###*IIniH3m]7,NkYfNcGn76<####################,T<jD"]
def g29D6 (j : Nat) := if j=0 then 0x3904f else 0
def g29H6 := asciiWords #["*%Mj62y*uu&d#/<0yH/T'c,w`###################&+qN5;"]
def g29L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g29D3)
  | 4 => (3,2,2,0,0,5,0,g29D4)
  | 5 => (1,1,2,0,0,0,0,g29D5)
  | 6 => (1,0,2,0,0,0,0,g29D6)
  | _ => emptyPacking
def g29I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g29H4
  | 5 => lookupWord 2 23 1 9 2 3 g29H5
  | 6 => lookupWord 1 23 0 9 0 5 g29H6
  | _ => fun _ => none
def g29 : Forest := ⟨29,6,fun i => g29Y[i]?.getD (0,0),g29C,g29A,g29L,g29I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P3_0 : block g29 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g29B3 : block g29 3 0 2=true := g29P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P4_0 : block g29 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g29B4 : block g29 4 0 3=true := g29P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P5_0 : block g29 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g29B5 : block g29 5 0 1=true := g29P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P6_0 : block g29 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g29B6 : block g29 6 0 1=true := g29P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29T : checkedTables g29 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g29 0 0 0 = true)
  · exact (rfl : block g29 1 0 0 = true)
  · exact (rfl : block g29 2 0 0 = true)
  · exact g29B3
  · exact g29B4
  · exact g29B5
  · exact g29B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29G : graphValid g29 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low29 : Lower true (varsX 29) (graphGoal 29) 7 := lower_forest (g:=g29) (i:=0) (hints:=344270831628) (before_sound K27 V27) g29G g29T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K29 := extendKnown K27 7 [(29,[]),(30,[16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V29 : Known true K29 := extend_ok (m:=29) V27 low29 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((bitLimbs [0xfe7faf77fffbbfbffc,0xff5eeffff77f7ff9febd]),(bitLimbs [0x28070c080040612850,0xe18100080c250a01c30])),((bitLimbs [0xa7b1d7bcdbfe6bff4f,0x63af79b7fcd7fe9ec75e]),(bitLimbs [0x8070d303550092d100,0xe1a606aa0125a201c34c])),((bitLimbs [0x5beef8dbb7cff7ccb7,0xddf1b76f9fef996fbbe3]),(bitLimbs [0x1350b0e442a08e0426,0xa161c885411c084d42c3])),(0x0,0x0),(0x0,0x0),((bitLimbs [0xaba87d9d523df74357,0x50fb3aa47bee86aea1f6]),(bitLimbs [0x12ac6da2a9e8513225,0x58db4553d0a2644ab1b6])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g39C : List ColumnInfo := [(0,32,7,0,4)]
def g39A : List (List Nat) := [[],[33]]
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
theorem g39G : graphValid g39 (boundsBefore K29) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 5 := lower_forest (g:=g39) (i:=0) (hints:=211106232795650) (before_sound K29 V29) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K29 5 [(39,[]),(45,[32,16,49]),(54,[32,64,48]),(57,[64,16,50,33]),(58,[48,66]),(2087,[16]),(2091,[16,50]),(2099,[66,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V29 low39 (by decide +kernel)
def g2075Y : Array (Bits × Bits) := #[((bitLimbs [0x3f6997f9e86ed67ed3,0x2ff3d0ddacfda65fe7a1]),(bitLimbs [0x48800294810280910,0x52902050122000a520])),((bitLimbs [0xdf4e679d13fb6bbe9c,0xcf3a27f6d77d399e744f]),(bitLimbs [0x10041410c4d00020,0x8282189a00040105043])),(0x0,0x0),((bitLimbs [0x56f6d97ec5bd74aded,0xb2fd8b7ae95bdb65fb16]),(bitLimbs [0xb80211008502017004,0x22010a0402e008440214])),((bitLimbs [0xf69b7ce63e36cfed36,0xf9cc7c6d9fda6df398f8]),(bitLimbs [0x32040c22209000640,0x81844412000c81030888])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2075C : List ColumnInfo := [(1,0,26,0,4),(2,0,25,0,4),(8,0,19,0,4),(16,0,11,0,4)]
def g2075A : List (List Nat) := [[],[67],[49],[49,65],[65,49],[65],[16],[16,67],[16,48],[16,48,64],[16,64,48],[16,64],[48,16],[48,16,65],[48],[48,64],[48,65],[48,65,16],[64,16,49],[64,16],[64,48],[64],[64,49,16],[64,49]]
def g2075D3 := asciiWords #["##########1qWbK$S<A>W80;t"]
def g2075D4 := asciiWords #["#######2W*KCD+3[;LC~P_@#X"]
def g2075H4 (j : Nat) := if j=0 then 0x6c else 0
def g2075D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g2075H5 := asciiWords #["##'S>oPybR(aF-y5;Fkki/CHb###################[#HGYw"]
def g2075D6 (j : Nat) := if j=0 then 0x3904f else 0
def g2075H6 := asciiWords #["#########################################################7^G(iTfb}ohs=@9ylv#$-`k[TLw1.NzsCcAhs%XdPIS####-o:Tr?COj1LG+m7`&';mg"]
def g2075L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g2075D3)
  | 4 => (3,2,2,0,0,5,0,g2075D4)
  | 5 => (1,1,2,0,0,0,0,g2075D5)
  | 6 => (1,0,2,0,0,0,0,g2075D6)
  | _ => emptyPacking
def g2075I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g2075H4
  | 5 => lookupWord 2 23 1 9 2 3 g2075H5
  | 6 => lookupWord 1 97 0 9 0 5 g2075H6
  | _ => fun _ => none
def g2075 : Forest := ⟨2075,6,fun i => g2075Y[i]?.getD (0,0),g2075C,g2075A,g2075L,g2075I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075P3_0 : block g2075 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2075B3 : block g2075 3 0 2=true := g2075P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075P4_0 : block g2075 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2075B4 : block g2075 4 0 3=true := g2075P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075P5_0 : block g2075 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2075B5 : block g2075 5 0 1=true := g2075P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075P6_0 : block g2075 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2075B6 : block g2075 6 0 1=true := g2075P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075T : checkedTables g2075 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2075 0 0 0 = true)
  · exact (rfl : block g2075 1 0 0 = true)
  · exact (rfl : block g2075 2 0 0 = true)
  · exact g2075B3
  · exact g2075B4
  · exact g2075B5
  · exact g2075B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2075G : graphValid g2075 (boundsBefore K39) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2075 : Lower true (varsX 2075) (graphGoal 2075) 7 := lower_forest (g:=g2075) (i:=0) (hints:=68853694978) (before_sound K39 V39) g2075G g2075T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2075 := extendKnown K39 7 [(2075,[]),(6159,[66,50]),(6167,[50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2075 : Known true K2075 := extend_ok (m:=2075) V39 low2075 (by decide +kernel)
def g2077Y : Array (Bits × Bits) := #[((bitLimbs [0xefbfbc7efffaf53bdf,0x7f78fdfff5ea77befef1]),(bitLimbs [0x400990010200090080,0x13200204001201002640])),(0x0,0x0),((bitLimbs [0x53d54fb9b3dd7feca7,0xaa9f7367baffd94f553e]),(bitLimbs [0x32144c862520802464,0x28990c4a410048c85132])),((bitLimbs [0x90fec3ef3f5f8bdf21,0xfd87de7ebf17be43fb0f]),(bitLimbs [0x84a20350c05030c909,0x4406a180a0619212880d])),((bitLimbs [0xfed87a65f6b61443fd,0xb0f4cbed6c2887fb61e9]),(bitLimbs [0x24f06a5a1d4154a649,0xe0d4b43a82a94c93c1a9])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2077C : List ColumnInfo := [(16,0,13,0,4)]
def g2077A : List (List Nat) := [[],[50]]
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
theorem low2077 : Lower true (varsX 2077) (graphGoal 2077) 5 := lower_forest (g:=g2077) (i:=0) (hints:=68853956612) (before_sound K2075 V2075) g2077G g2077T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2077 := extendKnown K2075 5 [(2077,[]),(2078,[16,67]),(2093,[84]),(2102,[16,67,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2077 : Known true K2077 := extend_ok (m:=2077) V2075 low2077 (by decide +kernel)
def g2094Y : Array (Bits × Bits) := #[(0x0,0x0),((bitLimbs [0xdefdfcf7fefffffede,0xfdfcf7fefffffedefdfc]),(bitLimbs [0x880848080000400888,0x8480800004008880848])),((bitLimbs [0x6f4e177c79577eab6f,0x4e177c79577eab6f4e17]),(bitLimbs [0x41c61683e6220c9241,0xc61683e6220c9241c616])),((bitLimbs [0xa9b78bcded7ccf27a9,0xb78bcded7ccf27a9b78b]),(bitLimbs [0x10d781320c92362510,0xd781320c92362510d781])),(0x0,0x0),((bitLimbs [0xf522e75b2feb5e5df5,0x22e75b2feb5e5df522e7]),(bitLimbs [0x3430a7a450709a9034,0x30a7a450709a903430a7])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2094C : List ColumnInfo := []
def g2094A : List (List Nat) := [[],[83],[50],[50,82],[82,50],[82]]
def g2094D3 := asciiWords #["$I&EOFoF(sWRV2'*>{({:%2jJ###############;V]Ge%xdL/"]
def g2094D4 := asciiWords #["##++m-$IKa>5pSTWn3Z-u2's{"]
def g2094H4 := asciiWords #["#X*JUrK4u,]JbdoQEOjmU;_C8"]
def g2094D5 (j : Nat) := if j=0 then 0xf else 0
def g2094H5 := asciiWords #["##BcvCd9Ln6g=FVz2+Y'`I-n%/yS}n/%5qN@ljKzV||Lr$JwR}"]
def g2094L : Nat → Packing
  | 3 => (7,2,1,0,0,6,0,g2094D3)
  | 4 => (7,1,1,0,0,6,0,g2094D4)
  | 5 => (1,0,1,0,0,0,0,g2094D5)
  | _ => emptyPacking
def g2094I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 19 3 8 3 1 g2094H4
  | 5 => lookupWord 6 29 5 10 3 3 g2094H5
  | _ => fun _ => none
def g2094 : Forest := ⟨2094,5,fun i => g2094Y[i]?.getD (0,0),g2094C,g2094A,g2094L,g2094I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P3_0 : block g2094 3 0 7=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B3 : block g2094 3 0 7=true := g2094P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P4_0 : block g2094 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B4 : block g2094 4 0 7=true := g2094P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094P5_0 : block g2094 5 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2094B5 : block g2094 5 0 1=true := g2094P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094T : checkedTables g2094 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g2094 0 0 0 = true)
  · exact (rfl : block g2094 1 0 0 = true)
  · exact (rfl : block g2094 2 0 0 = true)
  · exact g2094B3
  · exact g2094B4
  · exact g2094B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2094G : graphValid g2094 (boundsBefore K2077) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2094 : Lower true (varsX 2094) (graphGoal 2094) 6 := lower_forest (g:=g2094) (i:=0) (hints:=70369013139456) (before_sound K2077 V2077) g2094G g2094T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2094 := extendKnown K2077 6 [(2094,[]),(2101,[16,67]),(2105,[16,50,66]),(2106,[50,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2094 : Known true K2094 := extend_ok (m:=2094) V2077 low2094 (by decide +kernel)
def g4111Y : Array (Bits × Bits) := #[((bitLimbs [0x98ed7cdffd5dfffe98,0xed7cdffd5dfffe98ed7c]),(bitLimbs [0xb00868210082b140b0,0x868210082b140b00868])),((bitLimbs [0x5a4e55f1d74eedfb5a,0x4e55f1d74eedfb5a4e55]),(bitLimbs [0x6d6150ea8640ca206,0xd6150ea8640ca206d615])),((bitLimbs [0xf7b7abbfbbfbbe17f7,0xb7abbfbbfbbe17f7b7ab]),(bitLimbs [0x4c780401804481504,0xc780401804481504c780])),((bitLimbs [0xe732e7e8bfb6ac6de7,0x32e7e8bfb6ac6de732e7]),(bitLimbs [0x603067156143358860,0x30671561433588603067])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4111C : List ColumnInfo := []
def g4111A : List (List Nat) := [[],[32,49]]
def g4111D3 (j : Nat) := if j=0 then 0xf else 0
def g4111L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g4111D3)
  | _ => emptyPacking
def g4111I (_ _ : Nat) : Option (Nat × Nat) := none
def g4111 : Forest := ⟨4111,3,fun i => g4111Y[i]?.getD (0,0),g4111C,g4111A,g4111L,g4111I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111P3_0 : block g4111 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4111B3 : block g4111 3 0 1=true := g4111P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111T : checkedTables g4111 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4111 0 0 0 = true)
  · exact (rfl : block g4111 1 0 0 = true)
  · exact (rfl : block g4111 2 0 0 = true)
  · exact g4111B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4111G : graphValid g4111 (boundsBefore K2094) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4111 : Lower true (varsX 4111) (graphGoal 4111) 4 := lower_forest (g:=g4111) (i:=0) (hints:=537133570) (before_sound K2094 V2094) g4111G g4111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4111 := extendKnown K2094 4 [(4111,[]),(4119,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4111 : Known true K4111 := extend_ok (m:=4111) V2094 low4111 (by decide +kernel)
def g4125Y : Array (Bits × Bits) := #[((bitLimbs [0xc4ffcdee6badc4ffcd,0xee6badc4ffcdee6badc4]),0x0),(0x0,0x0),((bitLimbs [0xb8d5f2e59eb2b8d5f2,0xe59eb2b8d5f2e59eb2b8]),(bitLimbs [0x98240c128a0098240c,0x128a0098240c128a0098])),((bitLimbs [0x13772bb9b6c713772b,0xb9b6c713772bb9b6c713]),(bitLimbs [0x1889020108f018890,0x20108f01889020108f01])),((bitLimbs [0x6bed357dd8546bed35,0x7dd8546bed357dd8546b]),(bitLimbs [0x6213420d0100621342,0xd01006213420d010062])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g4125C : List ColumnInfo := [(1,0,28,0,4)]
def g4125A : List (List Nat) := [[],[67],[50],[50,66],[66,50],[66]]
def g4125D4 (j : Nat) := if j=0 then 0x1f else 0
def g4125L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g4125D4)
  | _ => emptyPacking
def g4125I (_ _ : Nat) : Option (Nat × Nat) := none
def g4125 : Forest := ⟨4125,4,fun i => g4125Y[i]?.getD (0,0),g4125C,g4125A,g4125L,g4125I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125P4_0 : block g4125 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g4125B4 : block g4125 4 0 1=true := g4125P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125T : checkedTables g4125 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g4125 0 0 0 = true)
  · exact (rfl : block g4125 1 0 0 = true)
  · exact (rfl : block g4125 2 0 0 = true)
  · exact (rfl : block g4125 3 0 0 = true)
  · exact g4125B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g4125G : graphValid g4125 (boundsBefore K4111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low4125 : Lower true (varsX 4125) (graphGoal 4125) 5 := lower_forest (g:=g4125) (i:=0) (hints:=275416875008) (before_sound K4111 V4111) g4125G g4125T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K4125 := extendKnown K4111 5 [(4125,[]),(4126,[16]),(4135,[32,49,84]),(4141,[84]),(4150,[16,67,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V4125 : Known true K4125 := extend_ok (m:=4125) V4111 low4125 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((bitLimbs [0x5debd49ffbffa7dff1,0xab2ddfde77f7af2efdab]),(bitLimbs [0x465400d028ffc09920,0x5a70f4403a72708f1a9])),((bitLimbs [0x19dbfeffbeeffdf5fd,0xbd6c6dffae75bf2f67f6]),(bitLimbs [0x84aa211e910014215d,0x948c08b2c58ce2f0696])),((bitLimbs [0xffbeebfe5f7d7bea7f,0xd7dff2f7dfab54f3fadd]),(bitLimbs [0x100d8403342a8c231,0xd6c0e13517804873e851])),((bitLimbs [0xf2d67ff1bec1de2d4f,0xf6f6756fbade77d1d676]),(bitLimbs [0x109e57c56034602c64,0xb6961f4aa308b190d666])),((bitLimbs [0xe77f6f52f557039b8f,0x7bb3bad3779bf8df9f29]),(bitLimbs [0x82b88089448d1f209b,0x2062beda501bd8c71f28])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(0,1,2078,0,5),(0,2,2077,0,5),(8,0,23,0,5),(16,0,15,0,5),(0,8,4119,0,4),(0,16,4111,0,4),(8,1,22,0,4),(16,2,13,0,4)]
def g31A : List (List Nat) := [[],[16,67]]
def g31D4 := asciiWords #["############.K>5'&?>*.uvN"]
def g31D5 := asciiWords #["0}/o):h6p(INP=/ndS'W]WNBZ0?tm]qzN]GfmtZMgn9so-pQL-(8BAa9GqH(^|8(v5JT2JN=@f##a6sy-Q~x@{sN^y<]QZ4E=Ii0####(PK[Eky5:yD3%U~3_iIW2"]
def g31H5 (j : Nat) := if j=0 then 0x8012 else 0
def g31D6 := asciiWords #["..DD?Bc:6M8_vL(hgcn#)+a=.&4Uu8c1+9-9I8m5csm4{&s&Q]#####Hh[OtxUn@%IxEdi'gagM"]
def g31H6 := asciiWords #["#####XK=<3k,yn.E?7q}La7sp####%9p0kR4p<6TSrH*GznP=j########'7e4U@2,+H9P%307~#####%4Zdgh?[1+6?CJhQ_ROk"]
def g31D7 (j : Nat) := if j=0 then 0x1f3440df else 0
def g31H7 := asciiWords #["####;8G~6H5OIhnI1Y3{vu+CZ$Xu1ArnMKoI{C^JON8uNYqlo)"]
def g31L : Nat → Packing
  | 4 => (2,3,3,0,0,3,0,g31D4)
  | 5 => (16,2,3,0,0,8,0,g31D5)
  | 6 => (7,1,3,0,0,8,0,g31D6)
  | 7 => (1,0,3,0,0,0,0,g31D7)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 5 0 5 1 0 g31H5
  | 6 => lookupWord 4 67 1 9 4 1 g31H6
  | 7 => lookupWord 3 47 0 8 3 1 g31H7
  | _ => fun _ => none
def g31 : Forest := ⟨31,7,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4_0 : block g31 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : block g31 4 0 2=true := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_1 : block g31 5 1 15=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 16=true := (@block_merge g31 5 0 1 15 g31P5_0 g31P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : block g31 6 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : block g31 6 0 7=true := g31P6_0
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
  · exact g31B4
  · exact g31B5
  · exact g31B6
  · exact g31B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K4125) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 8 := lower_forest (g:=g31) (i:=0) (hints:=206561872390) (before_sound K4125 V4125) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K4125 8 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V4125 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((bitLimbs [0xdffff7e7ad7bb7f7ff,0xf7febe9faaf7fcfd5fc7]),(bitLimbs [0x80092c0916a0165b57,0x22fe3498088292294dc7])),((bitLimbs [0xfddfbffffffdffbbff,0xfffbefff77bfbf56ffff]),(bitLimbs [0xd98043360890408480,0x8f01891766358956b24d])),((bitLimbs [0xff3f7f595affdbdda9,0x9bbffbfadfec43efe47a]),(bitLimbs [0x5c591c2162f800e28,0xb8b882c0bf8e42e5c43a])),((bitLimbs [0xfb7d4dbef7ef5c6d93,0x9f5f57e2df5befbbe3bc]),(bitLimbs [0x74706a882341ba8151,0x11ca5366405a7eba63b0])),(0x0,0x0),((bitLimbs [0x9eb0f5bbbe2e3dc665,0xec5d3e37f8ccf8bf9893]),(bitLimbs [0x6f11e4ce9519619531,0xe435af66b450309f9892])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(0,1,2094,0,6),(0,2,2093,0,5),(0,4,2091,0,5),(0,8,2087,0,5),(0,32,2063,0,5),(32,0,15,0,5),(0,36,11,0,4),(32,2,13,0,4)]
def g47A : List (List Nat) := [[],[50]]
def g47D4 (j : Nat) := if j=0 then 0x27a6014c21 else 0
def g47D5 := asciiWords #["#G9bgT]MJI~~ttf?A;9LtH#29#######################?p"]
def g47H5 (j : Nat) := if j=0 then 0xa0 else 0
def g47D6 := asciiWords #["#####*CcJ#BXJEJKo?6Vei/Iy"]
def g47H6 := asciiWords #["#######*gG;v{:SaR>-ik@RE2"]
def g47D7 (j : Nat) := if j=0 then 0x163440df else 0
def g47H7 (j : Nat) := if j=0 then 0x3ce5a else 0
def g47L : Nat → Packing
  | 4 => (1,3,3,0,0,0,0,g47D4)
  | 5 => (4,2,3,0,0,6,0,g47D5)
  | 6 => (2,1,3,0,0,6,0,g47D6)
  | 7 => (1,0,3,0,0,0,0,g47D7)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g47H5
  | 6 => lookupWord 1 19 0 7 2 1 g47H6
  | 7 => lookupWord 1 3 0 6 1 1 g47H7
  | _ => fun _ => none
def g47 : Forest := ⟨47,7,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4_0 : block g47 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B4 : block g47 4 0 1=true := g47P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 4=true := g47P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 2=true := g47P6_0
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
theorem low47 : Lower true (varsX 47) (graphGoal 47) 8 := lower_forest (g:=g47) (i:=0) (hints:=105553519708678) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 8 [(47,[]),(55,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((bitLimbs [0xf7ff6ffffff7ffff8f,0xf7fffddf7fdfff5fe3ff]),(bitLimbs [0x24119c05958a08208e,0xa7febc184041425183af])),((bitLimbs [0xfff7fcffff7f7ffbff,0xfdcffffbffefefff7fe5]),(bitLimbs [0x11a226906274901110,0x50410361cf8fa53e78e0])),(0x0,0x0),((bitLimbs [0x1cfedff47b8dbea6fd,0x3e7f3236adf7f8ec9e7b]),(bitLimbs [0x3d41ba6a4413372701,0x5e8f320e2c0a38cc9e53])),((bitLimbs [0x6c9eb7cadddef47ff2,0x7b3b1facfb355ff0fd5e]),(bitLimbs [0x90163b9f292bea0a40,0xe12d05ad333468e0755e])),((bitLimbs [0x9fbdbfa934bbfdd47a,0xbefbcfe7e5f814abdc9f]),(bitLimbs [0x80ce8008f7598dea24,0xb9926883a3fa142bcc1d])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(0,1,2106,0,6),(0,2,2105,0,6),(0,8,51,0,5),(0,16,43,0,5),(0,32,27,0,5),(0,24,35,0,4),(0,40,19,0,4),(0,48,11,0,4)]
def g59A : List (List Nat) := [[],[84],[67],[67,83],[83,67],[83],[16],[16,84],[16,67],[16,67,83],[16,83,67],[16,83]]
def g59D3 (j : Nat) := if j=0 then 0xcc1760c83108010 else 0
def g59D4 := asciiWords #["#%_)ik~Iq|JZpK6(4RmtgLi(k&{@QC~sUcg[9Z8/-7#e<>UjNS&7#6pVcx)~&cL#4BQ/I.dVoDn#|UXpW|$)EG/d}=5c(2)fr;{6&{%IaAu290dEZQ.G>8YeH1vJ(,g{=7]uE7YGC~YV62v570JwD{.ib3%BJg3#Uh3]0+K[=sL<//|#/#Td4-q7.}+dT3.MTKXwlV7D0jElFy3@sm@TrkllcRdgKe;oW###)QJ$-qP@aO*O$4#-G<lafV#################3KhLbRky"]
def g59H4 (j : Nat) := if j=0 then 0xe0 else 0
def g59D5 := asciiWords #["#wI|1~h(zKYauy>hdZ@0~*B~&*%lSC_>HW`hg6MqOynaS]%H9F%`>4fqfU+V}8Pg{$;{,W+yiEQ0RU$vtkp.q=QiJxs74FBbzz|p%4^]ymq]tO.:,sXDV/#}h(?'z#7p@z}-;dI>3w?c/`)JTO*]Lz'Pg=<6O?JaMJ@ljhN-zA*q?16*')%{w^Y`i$-ONY(v^2*D?|Zg0ccZuWtsZbQr[keQvG+@3*#&8#TofL_2s^<$|cl>n@GI=~4|Mm&]%gqLYbmc,3E.pvSXvYGi9QY#a8h^G;Y$,-^{Avv[U+}$%R7+%jb=lFR.)i]UDPH.qe_k{&Rl./||&6Qz;/HK>CL3~Vkn|)&0bJ*1tSA_.%&4|tl{e5xRg_Pa>W{%`BQ0e8g6qI+T?ouh=HJTlTQ;",
"&km>C$=(P;?kwlCfg1i<K@*Dn/jJ2hPcDwOKPin[%M~|c1Ly2M(C6ixgiQ.r=Yew[Ksnvyy.hPa(F|*}`i`]et.u4upkI3)Hif;9.W`R3iJ@b1^D>06|qA/g4<omO##-K4/vZ([$i[jk0b/v$r`r@%&Qfm&4|^4e#ooJi.]xvN>[]LQ#$;#,JO~`R|[Xswlr|bQY`z1Z#$CrvR;%8ymV4O>S[vg^Bvt|i&Vt]=raQ1+f{Ofe;I9.95).oC#88WhoKVH;zYKej`TUu-UUXkt##############&oYqW8=mQM'"]
def g59H5 := asciiWords #["#############&d}lxlSWl:N+####)(p$97NPb|xQtAs_+s-Ie#7e{bI/w=v]q5=K1'vv5Xc4ZH###*n[mht}Sd,FmxR0fjN_z=3####1DQG-&FG9vuGFr#S|]nRN##%h:?qW1<cpYjXymX{0K90R?%qk9c)j/y?TqzuAu@`_MCvJT)####t+[5iBX=)(2D-;L@F2PP|############&<p@4NqCq>3Pw#####+jv8GMJPMJyx:Q7qsTQV######m2V^NEE4QxN`uIuX8I|(G0q'W,}6iWJQeV+<7DX:JS([#########-{0w7iY8bh=KS%xB#%W|/&R0w@BOo]r7>({G2-|r^"]
def g59D6 := asciiWords #["0s0X4ejwGU2z~('q]kwlo]GUD/K%Tz-Y=Z9]h}Krn3i{J)N?O7*Dcb`)Q<[JF}u(b_jB_T&Ye}P,<AX+OtZ%yN-0}@40{mv&V$hL,-]9>|^eEgj;h=Klta/83JVF*%I{Y9hv1c:0.%?c2r(Y)9&f=q$T2`i4qfLcjr_'MZwY|}GqipE#vJcs@R(Hj)vc_uA_`Qt{KS^)$?vW$dUVw4G}EfWIa$Gei|7-X$lB-P?eV<]<HNs0&3t.'?7&KX+kHPdhKb30?ImE,Aj:Kd>srGM-T8c?DW[J.Bm)A<LPoRTBwKqD%`_62}?#1`1^F>|za>^''d/t###############Ie~IdERV(ow"]
def g59H6 := asciiWords #["#vMr8ML|a'8vkq5VDn#gjU+<;##$l$O1NT((5iD&[.$=UL_,-1#*QxLd(<p|RTkC<~pwh=6#XS8##$&wHI2Nc*mAKc1L0r'tv|+l#:fKeZ@#5PJrprhf8)2^#CZ5*/V;x}Mo#)f~69/A7/Nc2M&r#+.t{.L:`W{St5}'2,Mb'%.^;rv####)<wWnwwizg/]XT$g?#))L#$stSsJ)cd34xOmNtpl#2w#@,'pb/fjfr$ZLN,SyhCe].k-/+A$/8CQseS5xGQx<Y=a;*GaBOxL######{W{ID+}{/IkTW(v|N&a.Kz7BJGY-#3+:NH,OY2+jZ,^d$0=4r:PucR[sC&~l-L{CGn@x+###%$gf'^L>Wz`EdvrP<?H(`0'.UTdlRfjGMdPj48TPp8,]7Ei",
"#EYLmg`z&R>~G7CW?vB;2I:6v###%Tj2pyQrvpQPYNA+&av%t~--@V*]U^1akB]`(Kt$ptx[1og#########MG{@=X)bUc<ugOzI0Z{p+Ab+SyK>@KP)s.y#7r*`]'#od*@q$L%mc^PX3FEAS.wwwP####################&zjJb"]
def g59D7 := asciiWords #["*9V&G_AB+Y[m^`OF.CBy.qV@Q.,RXe6MKW`w{p:Gv#BG8&fQ`A################**Rw{(2$h"]
def g59H7 := asciiWords #["#$w;x_?}(TO+S-~8I$Sv3cd+-/o~Qi7T3Sl19ZkeQ3][#7#hjT)xna]@|I':+E(DfTyZyvgat0#%Dj%~QaUs#j+3eF$g>Mq3a.xO##XIRIL]sMh_,&_K_LBEd>`s8*v[Y;<0MiNc{ZIcx:7]Z0:G-x)0SUu^blH4&,V~qD)R)Cegb$x#%P?zC987#4fiP}ENRd88Vrop########################%"]
def g59D8 (j : Nat) := if j=0 then 0x405f else 0
def g59H8 := asciiWords #[",fYtC|B3Ydn8z)g-*R$$$i~sf.2Cq#z&J[8sE-`@O@5r[~+^F:#########'beYg89g|+CEt3e{"]
def g59L : Nat → Packing
  | 3 => (1,5,3,0,0,0,0,g59D3)
  | 4 => (26,4,3,0,0,8,0,g59D4)
  | 5 => (73,3,3,0,0,10,0,g59D5)
  | 6 => (31,2,3,0,0,10,0,g59D6)
  | 7 => (6,1,3,0,0,8,0,g59D7)
  | 8 => (1,0,3,0,0,0,0,g59D8)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 4 0 0 g59H4
  | 5 => lookupWord 11 173 2 13 5 4 g59H5
  | 6 => lookupWord 34 223 6 15 7 4 g59H6
  | 7 => lookupWord 18 89 7 13 5 4 g59H7
  | 8 => lookupWord 6 37 4 11 3 4 g59H8
  | _ => fun _ => none
def g59 : Forest := ⟨59,8,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P3_0 : block g59 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B3 : block g59 3 0 1=true := g59P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P4_0 : block g59 4 0 26=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B4 : block g59 4 0 26=true := g59P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_4 : block g59 5 4 69=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B5 : block g59 5 0 73=true := (@block_merge g59 5 0 4 69 g59P5_0 g59P5_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_0 : block g59 6 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_3 : block g59 6 3 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_17 : block g59 6 17 14=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B6 : block g59 6 0 31=true := (@block_merge g59 6 0 3 28 g59P6_0 (@block_merge g59 6 3 14 14 g59P6_3 g59P6_17))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P7_0 : block g59 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B7 : block g59 7 0 6=true := g59P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P8_0 : block g59 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B8 : block g59 8 0 1=true := g59P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact g59B3
  · exact g59B4
  · exact g59B5
  · exact g59B6
  · exact g59B7
  · exact g59B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 9 := lower_forest (g:=g59) (i:=0) (hints:=105759677354506) (before_sound K47 V47) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K47 9 [(59,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V47 low59 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[((bitLimbs [0xe51fceffd8f7ffcff3,0xbfe5ff47e7ebb6e8afff]),(bitLimbs [0x9aaa89409c08381b59,0xfe45f5439921a0a0afcb])),(0x0,0x0),((bitLimbs [0xdffdff9f3f7ffdfffd,0xf7fff5fffefffb77def7]),(bitLimbs [0x422121ee99f3409040,0x22b34406aee596352f6])),((bitLimbs [0x7fe6f9fef7feb73bee,0x7dfbfbfa9bde4fbf755b]),(bitLimbs [0x88c5c4088c94de7039,0x1bb34332981a2e1f2553])),((bitLimbs [0xfefb3f7dfffffff57f,0xfeff5ffdfdfdffdfffae]),(bitLimbs [0x490deb4604c014230,0x64c04a9c54d5a3dcdd2c])),((bitLimbs [0x619ef1f2ced2e2fef3,0x7965fb2a67b2cfae3b5d]),(bitLimbs [0x8e404bfc3787f04683,0xc1669d382785466e3a1d])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g61C : List ColumnInfo := [(0,32,29,0,7)]
def g61A : List (List Nat) := [[],[66],[48],[48,66]]
def g61D7 (j : Nat) := if j=0 then 0x3f else 0
def g61L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g61D7)
  | _ => emptyPacking
def g61I (_ _ : Nat) : Option (Nat × Nat) := none
def g61 : Forest := ⟨61,7,fun i => g61Y[i]?.getD (0,0),g61C,g61A,g61L,g61I⟩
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
  · exact (rfl : block g61 4 0 0 = true)
  · exact (rfl : block g61 5 0 0 = true)
  · exact (rfl : block g61 6 0 0 = true)
  · exact g61B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 8 := lower_forest (g:=g61) (i:=0) (hints:=457743123349524) (before_sound K59 V59) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K59 8 [(61,[]),(62,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V59 low61 (by decide +kernel)
def g2079Y : Array (Bits × Bits) := #[((bitLimbs [0xc75b7795dffdebf7d,0xff7959fc7b5e417e63bd]),(bitLimbs [0x980100542310300c29,0x60210910411c403c4391])),((bitLimbs [0x72bebd69bb62b5efbf,0xf67776fbd6e53793b6d8]),(bitLimbs [0x184828bd007020206,0x9610046b066015033448])),((bitLimbs [0xffce4bde9f7f0ce05a,0xd1bfbf2dbdbebb15d967]),(bitLimbs [0x542701620acc516850,0x8105916198863b109127])),((bitLimbs [0xab3773cfe2de7bd2f2,0x3fabc3b785bbeeed3e07]),(bitLimbs [0xc7e09a1029820a9670,0x10aa428402b102e52e06])),((bitLimbs [0xd7cfecd674f36bb3ec,0xad86ed0ffdb5dce8cd7a]),(bitLimbs [0x8403885c069e1c189,0x2d02600cb5408cc8c878])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2079C : List ColumnInfo := [(0,4,2075,0,7),(0,8,6167,0,7),(0,16,6159,0,7),(1,0,30,0,7),(2,0,29,0,7),(0,1,4126,0,5),(0,2,4125,0,5),(4,0,27,0,5),(8,0,2071,0,5),(16,0,2063,0,5),(1,2,28,0,4),(1,4,26,0,4),(2,1,28,0,4),(4,8,19,0,4),(4,16,11,0,4),(8,4,19,0,4),(8,16,7,0,4),(16,4,11,0,4),(16,8,7,0,4)]
def g2079A : List (List Nat) := [[],[67],[50],[50,66],[66,50],[66],[16],[16,67],[16,50],[16,50,66],[16,66,50],[16,66]]
def g2079D4 (j : Nat) := if j=0 then 0xe0e6510c420c910 else 0
def g2079D5 := asciiWords #["&}@Ez4SqO}O'Oom*/CtWHAMwV+/D'j1/eB+m<HzyQ`OaY}IEYc$s2*%2<q#&Zi+[Kh}11lwMbl@###########H1e[*`Mq/k9yUQ"]
def g2079H5 (j : Nat) := if j=0 then 0x400647 else 0
def g2079D6 := asciiWords #["#xuYj3_S{qFbodbo8PJ'>4vt9.&OG?|vmId>PD)'L.s#KnBd14%d7/~U6JQNG*>O|{DnnPzW<=$0QF>U.;wvc;YIwPyD=-`ncP'i,RRf:i1IIXV4Xc<e(yJe5;p.##%nEFal5y9u_(LP&Pwx8rm@-R*PU}PfV>t6VHU>(:mB[czUoC/$@=SV6Vzyy%-.4nZ&.SRy&mk:##%7hhp94qL&/VSqZN{G9:E*H06vM'FsZm0=/UkL:~kz]$QZ-C#5g'LLq0Tm.|$tPx+QO3HQ@7(########$MBaW90;cm&P$E&<U"]
def g2079H6 := asciiWords #["######%f~1/_z)^@+J_QhLy3Q"]
def g2079D7 := asciiWords #["0s6qqx#ND<GFSgb'RL|+6~'{M/Jva1HUb/4)invMg.QyV6NN`=$1L~)+~z#orXvLQ?'2+'`}m=.-kl[t<y<vN]bXG,_C-d[7d@[V$pJN-BHe4^d%UGnC*#Mg6m?_h&|W=?G=`rjV-f{JO[,lo$AWE5#.@&ddFZ&jk`jmqU%;xpjfGvi)pM<hBm8hpII$*eP'.dcyh+zs%_Z'#<K0/5,:sa.n20`rjJBT3*>^9*y*mVXnTgwVbzMXw.w`>P&hYtO)dSUA1Aa)9;B;2D5};Zz#1}sIQpDJlV2qs;`S9,xF+61}#############'bBJ?Mc?WunL"]
def g2079H7 := asciiWords #["(7xaOI]Qxlw></ntsV*v5K<#W#;}/~%b%SO+Q,+EX7|nM7YO$S##8X{kF22qcrWzZa3];GY&ire"]
def g2079D8 := asciiWords #["#</S:Pr'l,qr0RX?B;p?+;ieH#########%>JVZ?-/Ik0Q<rQ`"]
def g2079H8 := asciiWords #["####%c-hyYy&E+~lpVq_Gy`w:###########Brj79$pO){E)}/-&_`6cUbhwl=pg{ZUG/fz2g)Y#Z0Won8q?9US_Oebs%F4~J=BM#&1%._O`-8lhN=oMhu7P0NCa}##*,HX[d.D|7Uk5AXZfW)5AvH###################(TNWsH"]
def g2079D9 (j : Nat) := if j=0 then 0x20c4100bf else 0
def g2079H9 := asciiWords #["#######v]-1I[mRZ.m=9fTD0:"]
def g2079L : Nat → Packing
  | 4 => (1,5,5,0,0,0,0,g2079D4)
  | 5 => (7,4,5,0,0,8,0,g2079D5)
  | 6 => (17,3,5,0,0,10,0,g2079D6)
  | 7 => (15,2,5,0,0,11,0,g2079D7)
  | 8 => (3,1,5,0,0,7,0,g2079D8)
  | 9 => (1,0,5,0,0,0,0,g2079D9)
  | _ => emptyPacking
def g2079I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 5 0 6 0 2 g2079H5
  | 6 => lookupWord 2 13 1 9 3 2 g2079H6
  | 7 => lookupWord 6 37 4 12 5 3 g2079H7
  | 8 => lookupWord 8 83 3 12 4 4 g2079H8
  | 9 => lookupWord 2 11 4 10 2 4 g2079H9
  | _ => fun _ => none
def g2079 : Forest := ⟨2079,9,fun i => g2079Y[i]?.getD (0,0),g2079C,g2079A,g2079L,g2079I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P4_0 : block g2079 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B4 : block g2079 4 0 1=true := g2079P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P5_0 : block g2079 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B5 : block g2079 5 0 7=true := g2079P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P6_0 : block g2079 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P6_2 : block g2079 6 2 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P6_3 : block g2079 6 3 14=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B6 : block g2079 6 0 17=true := (@block_merge g2079 6 0 2 15 g2079P6_0 (@block_merge g2079 6 2 1 14 g2079P6_2 g2079P6_3))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P7_0 : block g2079 7 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P7_10 : block g2079 7 10 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B7 : block g2079 7 0 15=true := (@block_merge g2079 7 0 10 5 g2079P7_0 g2079P7_10)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079P8_0 : block g2079 8 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2079B8 : block g2079 8 0 3=true := g2079P8_0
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
  · exact g2079B4
  · exact g2079B5
  · exact g2079B6
  · exact g2079B7
  · exact g2079B8
  · exact g2079B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2079G : graphValid g2079 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2079 : Lower true (varsX 2079) (graphGoal 2079) 10 := lower_forest (g:=g2079) (i:=0) (hints:=344270832130) (before_sound K61 V61) g2079G g2079T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2079 := extendKnown K61 10 [(2079,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2079 : Known true K2079 := extend_ok (m:=2079) V61 low2079 (by decide +kernel)
def g2095Y : Array (Bits × Bits) := #[((bitLimbs [0xe3bd2d7dd47dd8f9db,0xcf8cbe7dbfe05b43db71]),(bitLimbs [0x204288220028020199,0x208103831808b001331])),((bitLimbs [0xd3ddebffe6bc53bff,0x316607dfaa355ab66c67]),(bitLimbs [0x944100c7c1ac3c46,0xf607000a0450b24c46])),((bitLimbs [0xfed3be6d6fd0bfc6d7,0xd8f9f5a2ddffb4dc9b8e]),(bitLimbs [0x80444140406501202,0x40d0a00284323054888c])),((bitLimbs [0x994277ab2fafbaa736,0xfe77df76700ba73926da]),(bitLimbs [0xe2281129c9000f8d1c,0xb8084e44500186292252])),(0x0,0x0),((bitLimbs [0xec27cde3afe6574125,0xe6666aa7bb1d39afb495]),(bitLimbs [0x50339407309f41c021,0xc42400afec8b418fb481])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2095C : List ColumnInfo := [(0,32,6159,0,7),(0,2,4141,0,5),(0,8,4135,0,5),(1,0,46,0,5),(2,0,45,0,5),(4,0,43,0,5),(8,0,39,0,5),(1,2,44,0,4),(1,32,14,0,4),(4,8,35,0,4),(32,0,4111,0,4)]
def g2095A : List (List Nat) := [[],[32,49]]
def g2095D4 := asciiWords #["&TCF:3#+lulo|IO7{z-AtE|&C*i$+]4;N#p/rtv>Q6{jv2(2vj-4X^U}KITg5:4<]_%/~$8l|+2##############<yU@'kvr(Yv"]
def g2095D5 := asciiWords #["#w&v9gFxKM_,og8h6<./<I$w@-}O`MJj+q4f5FO}16:OYMAYT4%LeWBdVPr.JbTDS`p?j0LVg)i/^*:pCNN`AK#)MNwy+,aMR^]#%p]}'<r1wlK+r^_gljseu}aDU&gf7Zxo-)N,=uDu<k=+X)>-:A%_5vS<F[[/ut[gn'Z`4#g9V[V+9&'9;hS]Quk-PXG|2D|;/+&=&m=U<z[RLY99{l4Gnjg>_jS{1)i(eWA|ww;4}XY,InQB`>C%sy#tNij/=p1)1$'gH?h^,j)7`Xz'Noo3Z|aL[G{5lwA,>7?XB'J0%507.kdNL&8{Bc'c*]42N300s#(&3{k:t_H>Mvg{y&dnc<=zYE#####################$gS-"]
def g2095H5 := asciiWords #["#k4AeHI#);+G16(}pXC(gp'C7#############'`L9@M[[gjGF"]
def g2095D6 := asciiWords #[")[kdia)mJn)sCOC/b3f~$,Z0b/sp)|;F1{mK4S->O~>Wq8VklL,C&HK<FH-(@Pr>;P~*5*M,4<]+GG`,]{Z0N#Vl$eECo}(o3/W1(W9&lMJ'8M)mPvdnb2*XUA=P6/>,Lk4_@8^Gtt6blzM6.=o66p*vezk*qE)fC{Sesb>tEy;_Dts#:ub`+P)~Je5*ZJrH9dR8^P,w#<=qSW5gF^HpF_8#,|Z`sP&go#u,PhU^0}X`4k7X,-4)?w<Uc|&US.CeYB46j;wX|_%scpi6@L=##rm[fZpRYc$5V2Do(7Lz?nRO#jWH@2wbW+I{FJQpLp>phLBK@$@6RbHlhb6K?IG#/NPjjM]:dG&q,;?/7`tiK}waNX{zBKp+989#bkpkLjfuw%UOabps}YBGT)u&",
"#z?gFdvxA2PSfB./yGJ;;R9fX#####################,sD>"]
def g2095H6 := asciiWords #["##*6QdI%fFH:Vjh<R'K|B9$3E#-Hd%]*Sks(y/utU-uZRg<'pX##Urh'HNW#>xPdILLxJXJ@jHR##################92}3bE;#####&zhiSM+jC+Ey2q>35p'O)0S{H)*0OpN~5ou5jF^`+'jba*%a=VfV).GB=4qGJQZ)Yq>Lq^####################Px~S>"]
def g2095D7 := asciiWords #["0zuR]eQsYz]qhfc|z8q'okm~Q%PbVw=x@vF-$Nh~?mK(dS8+es%]nDu((q~YfpN-|q:oZ;ve(=K$lc*CQJ^s%D)C:|C)^{H#?**@#AZt/V0r:5DZuHQY&li'X4jHp%bw',UGx-vc={1`b%C0}|<;J<######3g0}5p8D0fBZ6#,M()e"]
def g2095H7 := asciiWords #[".wG~C)P<8iQ%xk/3]]Cm@{%a<##'~QAY+-pO|FV*{hViU#`uyw+BD;ADl%nEKJ_ICx#j}peB{)Z###$>(N2'>aH#i>kqWCT<cAN~######$TF9]('pM@,I0$XeO'w*%MEr:`jxvVH'3YV8uLWp3cwf&=h63jmxxJyH5`^P/<jYV1<tr####?eg_`>hj2)'_1#iMNOj&L#####B{80^j1FmGUB#27ggtBZ$hrp{n21{UoH)_h_#V8p?o0*{.:0/M1K;hX&_'hd'@oSc1GZIh&lY2dggJ:*q++R~<0Xe^<t<Q~##############./$4A:F-~Rg"]
def g2095D8 (j : Nat) := if j=0 then 0x3f else 0
def g2095H8 := asciiWords #["%+ZRU?h{8XS2;1L[bPn.<n@Jn*vG?4>zZ<q@nS9.d1-:iGrZK1####################5Y&2v"]
def g2095L : Nat → Packing
  | 4 => (10,4,4,0,0,6,0,g2095D4)
  | 5 => (35,3,4,0,0,10,0,g2095D5)
  | 6 => (35,2,4,0,0,11,0,g2095D6)
  | 7 => (14,1,4,0,0,10,0,g2095D7)
  | 8 => (1,0,4,0,0,0,0,g2095D8)
  | _ => emptyPacking
def g2095I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 29 2 8 4 0 g2095H5
  | 6 => lookupWord 10 107 3 11 6 1 g2095H6
  | 7 => lookupWord 12 179 2 11 6 1 g2095H7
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
theorem low2095 : Lower true (varsX 2095) (graphGoal 2095) 9 := lower_forest (g:=g2095) (i:=0) (hints:=211106769666562) (before_sound K2079 V2079) g2095G g2095T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2095 := extendKnown K2079 9 [(2095,[]),(2103,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2095 : Known true K2095 := extend_ok (m:=2095) V2079 low2095 (by decide +kernel)
def g2107Y : Array (Bits × Bits) := #[((bitLimbs [0x3a733fefe5df352f7c,0xa9f34b2f749baf59e45a]),(bitLimbs [0x682218000420aa2d10,0x910000260618a9588448])),((bitLimbs [0xe93fede89f5edd77ed,0xd4c7e85a49fd79a43cbe]),(bitLimbs [0xd80650488840006d,0x482c44050e040a43092])),(0x0,0x0),((bitLimbs [0xffcc3c7bfa6df3db53,0xfa3af6d08f67f94edba1]),(bitLimbs [0xc20240ad1500112b00,0x3a1000148b0509484a21])),((bitLimbs [0x9eaaf635fab13e9d87,0x6f8d5fa5bff286f31347]),(bitLimbs [0x11112150c09040100c,0x4005de81102206231106])),((bitLimbs [0x58d9c8bbb6d26accb6,0xcdb722daac610cbfc634]),(bitLimbs [0xaee550a0aa480b0482,0xcaa332296c4d4097c634])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2107C : List ColumnInfo := [(0,32,2075,0,7)]
def g2107A : List (List Nat) := [[],[65],[16,67],[16,48,64],[48],[48,65],[64,16,49],[64,49]]
def g2107D7 (j : Nat) := if j=0 then 0x3f else 0
def g2107L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g2107D7)
  | _ => emptyPacking
def g2107I (_ _ : Nat) : Option (Nat × Nat) := none
def g2107 : Forest := ⟨2107,7,fun i => g2107Y[i]?.getD (0,0),g2107C,g2107A,g2107L,g2107I⟩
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
  · exact (rfl : block g2107 4 0 0 = true)
  · exact (rfl : block g2107 5 0 0 = true)
  · exact (rfl : block g2107 6 0 0 = true)
  · exact g2107B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2107G : graphValid g2107 (boundsBefore K2095) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2107 : Lower true (varsX 2107) (graphGoal 2107) 8 := lower_forest (g:=g2107) (i:=0) (hints:=316728336712194) (before_sound K2095 V2095) g2107G g2107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2107 := extendKnown K2095 8 [(2107,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2107 : Known true K2107 := extend_ok (m:=2107) V2095 low2107 (by decide +kernel)
def g2109Y : Array (Bits × Bits) := #[((bitLimbs [0xf7dffff4b7fee2a7b3,0xdd7ebce6a3ef1b81cd97]),(bitLimbs [0x800000002000,0x402802000809800090])),(0x0,0x0),((bitLimbs [0x9882c12ff2df3dffdf,0xa39962fb9c316e5f82ea]),(bitLimbs [0x102707250825420b1a,0x9040a91261421b820a])),((bitLimbs [0xf3ac03ff6e49bef87c,0xff66db595c11ce363b71]),(bitLimbs [0x4f00580221ca018004,0xed068650050084242961])),((bitLimbs [0xde6bab911f735dc7e3,0x67f36305714bb56f710c]),(bitLimbs [0xb530024eb6360948ed,0x734002161c1344f7104])),((bitLimbs [0x3fbffcabce74192823,0xa6939d83fe8ee6f8744b]),(bitLimbs [0x68cdc8089a49905223,0xaa0315189aa21270544b])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g2109C : List ColumnInfo := [(4,0,2105,0,6),(8,0,2101,0,6),(0,16,4141,0,5),(0,32,4125,0,5),(1,0,60,0,5),(16,0,2093,0,5),(32,0,2077,0,5),(1,16,44,0,4),(1,32,28,0,4),(48,0,13,0,4)]
def g2109A : List (List Nat) := [[],[84],[50],[50,84]]
def g2109D4 := asciiWords #["(g3b&ml;Z7i9kiFD=.B=~CgJ~'4?%|&mIE}$4>vf#YFv4;I=X#/M/n*GA'4s'i&*[ydG/-3494n############DlaRE/*-IW#;4"]
def g2109D5 := asciiWords #["#xryV&=6CNE4Un|Hu<y1`g=_C.&Om*0@aIzBB'^&1~L1`J>P:3#=Gqe#(j~s5vKns_x#Z-Xp^(N0Q)zP/q>GgZWtDW/A+jDEi87x%YN~12pA1*D$<O(0,MQ}Truti#a%d.@{R#&i|'&t/N%;8_=hRx'Kunn03{b6$,?/J<lQv[mmj2S'L?DCl+OY*IneL@-YXpm1cXMk)L7h&'6=c&9ZTphK#3HN@0XQk#Tvvc:ITNZ*{}%`Pw8:(*{N_y#~LzsE_Y*&WwMph_)3x*>.ZKQ+.f{Am~SL-jl9Z/JH/yRXWx;;(TvQD]X$o/Jk[Y,17DwX|gRhO(.86lo;nF_?ptT$?_[-i:8?nU*G/J~$O/X:>^n;C?o,v=7iIz/%$f`@({EA$y@%zJtlxH^dZ>=&",
"+3]+lj'?wuIUoqZ4&zxT}~hb^.u#awR0u2kXN,T%li4wuX1m%:+r*zn@XOPmkWQe3lF%;D#zH=8(SV]zv{lFyo[@S{~y.tSvzO>B,CzPD/EkmQ,9KUI=9@/M]c3nZ(p(]@d'zVe~O'A0RI4fS'2W15'QCDHE^sajP&{,`733RY+WHy4##z6s)-bJEM`z~4_X9)d;=dNK&Qj;cqLP4<R0Y(nEP+.1v_[4f#&ih+Cz#`#Q=9cz#Q/i@uXLoJ']/S&uX?}`_&5bf&h]IjI[s=?##yWI.JL&SNR*cOSb%/]S(z}l%Hqq'U(T5FMPjhhBx0iKxo`J/%RnKedytG}Z<%qrNASM&]H}:}#AZJeyY):V#{K;^|>xm,ofrk3"]
def g2109H5 := asciiWords #["$hrp{n21{PV[9+)xg6fm[rWfB#################pioQd{HF#+J2Z^>,P?dG%8&wg2wrtE]Nn#+-iQTqxvDJ[P|@MSYhQ`O~^m###2MGJ2x*:$>/#y>97Xzw.PR######^)<L6^v[3-]S/m(eIV+##################'eN45rJ"]
def g2109D6 := asciiWords #["&6E2OvvBWFS](<AX#Qr0)^VIk/sw3Tt})P#bhM|p6#:SQxCeAB/^N;''GK;tNH8]LX<onMW0$Ds,9{T#UR_'Ak|un(ecaV:3OXsd*F,Q6jUp2M]MHdn,4sYYh++]0#kqcI-2YThPsG+49=yr:uw<(;(isJ&Ok%4{D4(4Ab03zf6'^7a%,+0EHgQz&yiqzoI?(aMNrKTT$h<3Wkd/ZAfnPSZ9v20t0H;/.*>t+V>>Ilz@4aS}#2/{.WRJ2(#M/lE9j|6pHJY0FDNp/bwlaa]$k)~GaB)+g|^0[Qf:+R<WNpT'%K#C<:X6ZRFL~`sh9%(@HU[dE#F>^^vKF^N$:kjAk)0LgtnU7<*%R?,a`@[P#Ss$ugWKkB9sWF`%`ZP/ZobOZR_cL73|U7C%vELD",
"(;ZJ|^Ze6/b>3)Ja.#piDp8CM$k*JO`N@6_ZgH4F4_+>k[[=$f(Ax#Y]al816?SK2oqb>Cd,LJI&W|}Vh&8eIUB>^w+58]g@-hxH*%O_}dqqL3x?`?xcJ>u.T'jKA$jIwMT)^41O5L4k0@Ip+i%SU.#-B6(5MH;{bzFl:;eQ6z{N[/V$,rhg.~`xKv%XrWSdr~H6p2f-###2BlhHuGJypwDESJC@/o6?+"]
def g2109H6 := asciiWords #["'30iCBlf*quKQhoM45dZ:be-R#######&;q<W)4q5O4v7rr(0%+kUuP*Cd3@DTZ|Ys*:CXA6r0K$htQpcqQo4K&K;)FWJ<E$8m.P'2b6K:f$-7.djufgUVPr@N7/~'QvQsH{e/X&17H^2}S#=6zV|@0Id=~N&`O<5%jSd@$:3ZSyuMA)U2r6P>1d^5^K(D6CYSk^c|@1'$sn#v,f-xfm&Kl9<KLYFVGm;####')wa*2k^dn`/`skC*aa*%-a}e[HNM`wN>{;tO<Y;*#-8V>$:W0+rT21<C{'lp(8x3FPUO%_*)l;<'c'}`1~56p'8XeS_Q.oI###################<Hq0_M"]
def g2109D7 := asciiWords #["0q<&OLb^GJ*qyH8i}ENCitu}(#W{xWZDjTPj93dVV#cF}Qt,E?&1LsPEy*GA/Sx=l[MXVj|aEEs#AibAoa4MRf<lu;yf1*]q3*yu'Puf3)`jhystBMnC/TL$5t$2w*X*){Ny^abu9U1Ytj`I9Y`3K=####################%;+VQ"]
def g2109H7 := asciiWords #["'5JS9f/iw[vcHP);,L3S|:wHS#iyexWE5T0AiXkUQ9O.G;Go?n#$2Xyys-*F'X0TN'&2$RINYu7#lY~4wOw%*9l<XNcEzgr)oL3'(}T_>U+Zr%l%ib^t@sve2/dw+##<%V&:4Y?W,4V{^MdQ@(k'2t(;YUN(;E0wlY``I'fB':XNnwa(qfs=Nnh~Tcl5sQ%a:^x.&bU@#################>Kd2~a<E"]
def g2109D8 (j : Nat) := if j=0 then 0x805f else 0
def g2109H8 := asciiWords #["####YCdz=UUsmU=-og]R/IZ8@##'NwH/T?dnWB3lo&L~12h64X####Cx[(NwtvH}c`h;bD.1$K(################/l<2Sg[G}#####%VSg'?N~B$a1;mg)R@9-#]L/$c[]}gV:(+Y,ll<Um:}v.######################&e="]
def g2109L : Nat → Packing
  | 4 => (9,4,4,0,0,7,0,g2109D4)
  | 5 => (77,3,4,0,0,11,0,g2109D5)
  | 6 => (48,2,4,0,0,12,0,g2109D6)
  | 7 => (12,1,4,0,0,10,0,g2109D7)
  | 8 => (1,0,4,0,0,0,0,g2109D8)
  | _ => emptyPacking
def g2109I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 3 109 1 10 4 2 g2109H5
  | 6 => lookupWord 26 149 7 13 7 2 g2109H6
  | 7 => lookupWord 18 103 6 12 6 2 g2109H7
  | 8 => lookupWord 6 97 1 10 4 2 g2109H8
  | _ => fun _ => none
def g2109 : Forest := ⟨2109,8,fun i => g2109Y[i]?.getD (0,0),g2109C,g2109A,g2109L,g2109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P4_0 : block g2109 4 0 9=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B4 : block g2109 4 0 9=true := g2109P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P5_0 : block g2109 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P5_1 : block g2109 5 1 76=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B5 : block g2109 5 0 77=true := (@block_merge g2109 5 0 1 76 g2109P5_0 g2109P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P6_0 : block g2109 6 0 6=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P6_6 : block g2109 6 6 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P6_25 : block g2109 6 25 23=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B6 : block g2109 6 0 48=true := (@block_merge g2109 6 0 6 42 g2109P6_0 (@block_merge g2109 6 6 19 23 g2109P6_6 g2109P6_25))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P7_0 : block g2109 7 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B7 : block g2109 7 0 12=true := g2109P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109P8_0 : block g2109 8 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g2109B8 : block g2109 8 0 1=true := g2109P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109T : checkedTables g2109 8 := by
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
  · exact g2109B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g2109G : graphValid g2109 (boundsBefore K2107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low2109 : Lower true (varsX 2109) (graphGoal 2109) 9 := lower_forest (g:=g2109) (i:=0) (hints:=35253226045444) (before_sound K2107 V2107) g2109G g2109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K2109 := extendKnown K2107 9 [(2109,[]),(2110,[16,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V2109 : Known true K2109 := extend_ok (m:=2109) V2107 low2109 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((bitLimbs [0xbff8fdf6e3acd8bbff,0xbfc5c51bcbdd97a9ef5d]),(bitLimbs [0x86d073f2a1081012b9,0x26e0051b0b9d83a84948])),((bitLimbs [0xbefff52cfb4ee2f5bb,0xf37fbe4cd6fcf94ed2df]),(bitLimbs [0x380d14044a05c2e512,0x111b1e04c6707846829d])),((bitLimbs [0xeb7f9adf9cdb7fc6df,0x297a79f5ba234fde6fa6]),(bitLimbs [0x6b3a8a11984e0702c5,0x296a28c498030fdc6726])),((bitLimbs [0x550fcfdf7dfb874e5f,0x7cf35be235b3fa73dd70]),(bitLimbs [0x1583830e34a181498f,0x147153e031a1f233dc50])),((bitLimbs [0xef0d5fa30675ff1e05,0xde8e7fbfed6b34b530e2]),(bitLimbs [0xa00d6da326756a1400,0xd8056b3fe46a142130e2])),((bitLimbs [0xf2d7295649e063f964,0xf6c8e2c76d0ea3673f9b]),(bitLimbs [0xc2c42865d7c0608944,0xe390c0c36d0ea1473f93])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(0,32,2079,0,10),(0,1,2110,0,9),(0,2,2109,0,9),(0,8,2103,0,9),(0,16,2095,0,9),(4,0,59,0,9),(0,4,2107,0,8),(1,0,62,0,8),(2,0,61,0,8),(8,0,55,0,8),(16,0,47,0,8),(32,0,31,0,8),(0,36,2075,0,7),(0,40,6167,0,7),(0,48,6159,0,7),(1,32,30,0,7),(2,32,29,0,7),(4,1,2106,0,6),(4,2,2105,0,6),(8,2,2101,0,6),(16,1,2094,0,6),(0,9,4150,0,5),(0,18,4141,0,5),(0,24,4135,0,5),(0,33,4126,0,5),(0,34,4125,0,5),(1,2,60,0,5),(1,4,58,0,5),(1,8,54,0,5),(1,16,46,0,5),(2,1,2108,0,5),(2,4,57,0,5),(2,8,53,0,5),(2,16,45,0,5),(4,8,51,0,5),(4,16,43,0,5),(4,32,27,0,5),(8,1,2102,0,5),(8,4,2099,0,5),(8,16,39,0,5),(8,32,2071,0,5),(16,2,2093,0,5),(16,4,2091,0,5),(16,8,2087,0,5),(16,32,2063,0,5),(32,1,2078,0,5),(32,2,2077,0,5),(40,0,23,0,5),(48,0,15,0,5),(1,18,44,0,4),(1,34,28,0,4),(1,36,26,0,4),(1,40,22,0,4),(2,9,52,0,4),(2,33,28,0,4),(2,36,25,0,4),(2,48,13,0,4),(4,24,35,0,4),(4,40,19,0,4),(4,48,11,0,4),(8,36,19,0,4),(8,48,7,0,4),(16,36,11,0,4),(16,40,7,0,4),(32,8,4119,0,4),(32,16,4111,0,4),(40,1,22,0,4),(48,2,13,0,4)]
def g63A : List (List Nat) := [[],[16,67]]
def g63D4 := asciiWords #["'Sm%@^Mn;*GD]d<[uxRn|;6g9)P#(-q=^Da(_z{W$~Q%k_+:J2#7w|F'W*P7%En[RhPHYsy;=f+-l]='F)2z5gFO5e3GMH+EF</B+05{Vf8/ACjyyp<V'p=f)tT89+C#x]8i*,:{=S$|&{_:.<q-H&#$N0}^nDr^f<}474tp#va&dn*#####################7{XY"]
def g63D5 := asciiWords #["&r4RDBn5`DK@/5gM3>mlKi{e_+=[)s4uxr].3AZ/2RUW/j4b+8#f58--p9_+qG6@JyDP-P7>Z%0'G%T{([}O9F'71WMv'SK%'z.2%$%_lDWl7L3{Tzfr'hDum#`i}%8O1Hy.{=cB}wko(AmB8bvI4M%VgNNa)azjTA+HQPf<-tlq_OZ,l60l8X$4)zEl~{$DhuN6jcuo+GN~.91yC;|7Vx_'5k?f@m^t2&YT;MH~34^P^4P~;ZB9*7_}E'(OgzZj|_]}3$]hC+(9_ABk8m%#-PhYR^>Eqqd{*t8lyh=EA_%p*F3bbY2Js339R'6@z|$R&w8f~+zbI/C@(]&Vk<x80MIX;pDz3a.Gh5Qz&p_nEoy^CKh_{[1S_Mk0*fD@))ZCx8,BiiF/C#fY|`fy",
"&sHPaVHU#R7{7010z8iJ|[w{}+5;eiPsM-mAU`zXRJ[@QDE/V_'pwv9$Uz}CMh)h]*1Jllzfap]#lN`1ll$=6}FcMZ>W47'E2ilq'JP'z%3{|QyY{APK_OwH,3xBS&2`}or.%wm>([G80P^+Qv:7}I&b'>hD=+QB4C)]fl](T`oOSO^-j.:p5fP/s&_;&znk$:t]ZJ8>*/jyDWa{hFwV0+x8a7>T-#BH$*:8ZC4-SS<vzbsV+<LE[*bOM3#KJRNJ1pELzNr.1Oi:+3iX^di#@xr,Pi3D1M'+=)$EUX^m?>}V+gylISP0|7aEhs21rS25MOdPL.aY,udA`~[Hz#UwI/brs[fCh?%L0|k6_HkZ1WjKSbe~ZYJ93]H'THn[[A(cC2sT}7k8bC&{PYB0",
"+%+oUpR4J2(fvs02S,3=UD|(o(?X0;mJs9`o*PQ1|2Be+CJWhw.QHa^5;W9z-kkQki,Cp<^1g+}.U1|lSo]a?uEqw9:2s}*-`fSr'Zo)Za';gG4<Z[A4x+Xh5D*}f)5gIAJd?jPOwgVfe^aH&-iF|f#+n|#V@gJMAVP8D#KdYC9~{*E'Zz?ok.h@MqxP]chWt`TpxN%o#########)55bPJOlVc^`cST;"]
def g63H5 := asciiWords #["######5}AJ(k%$muT|,F@_P&^"]
def g63D6 := asciiWords #["-}Om2rf=9O%Cn&jy]5&qk0yRb+*%Eh<9Y~O'EUqQpzaOW),lLS+05{Vf8.zyvLRY5%(cgq:~D4l&6u0.6?ZX$g;*~C@'#MvXYY,$#wf?kSI=/Sf8^TH>~8^?wGxSJ%c'Xf39LXS);8u[`:G&3zH~v<$lhykMT4,`Lm{7X-XVu,SQTHW,*qI#P4$JPCmqX=>_x;8uNh^<.Y3v,ld<Dw{%}v(-8[6N/P_9H-}Ow;+0UOajf^<B4fEY3M1;a'$'U~u'/-YY|}iJ-P<PUY90mg6)QP$s7pv#C5zT)zyN>GQRfGZ[%}BXO.pmi_V)|.bS]]5bEa9Oa#w4ug+qm+=69?P:&5QWOZ0j'/$lj/1[;&yV[f.Ntv~?EP[WWlm(/Nz{B0ICuac:n&PL~^QBL-3R",
"'IV+;8+OV8x+epnt]S{5/w`qP09(FTI6L1.t6fvqm;5F+pB/_}-}P%E,7v}%1AG;SV&m@BJ/Uh7+*%Eh9jdG*r>Bjp.&zmH@-96-+<k*KX[,:,sksYk|7&fHx9AMj0}2Ll>jA=ZGa_h@Sc)b=%OF}L#x(DES?`lwAJ:L3DyPZH#*1Q;(?Po2.u5N1?Mw$|DQ)mV#3pAU$n?}Dj4w)?P3}+4XKJ49N*#gg#{k'F(0{ZRJjJ6{;LxB^/Vs,l/JCovXz8Xf/h=<4hC:_e,m--%-}Oc(oIHgXhsng?d17lAvR'#r$<l/9>$2m#B[0B)>j#r_*Sv#?*:+];a=eWNG/-Qdpe_*l2(95b0T9'o-kU%Ap^(jzGPX>m+f{IH#vn;O_|*qDXBd@NeyLT`hOD.n",
"%yJPeo*MqQ{0:&1-@q~fW2:8A'JP'z%4V'EWV*a?CGSVZRfXvk*U'OZS}JS~axd7#4z2#0z&ve|.-FD{oU1etDtWzm@h~NVz(XU4*Mhl|k?5Lzrr9vidH-.za&^Z2-j7[GS70Zc*NiC,tt}O-F`,k-*+*~5AU#ZYl'Ypx<d6u/LR2YB)fco{uxrP^,?>SmI{p{d>Mxz4#vdu$bdFJ2=UcQg]iO2m5(l0Z%c%n9t|S$F2@|3<p=-wgDe&bi(/Ppo[/so4L4^Cp<~m9(s|EOp&}VP((Z%r%PB9rv^Gr^YV4CU@,/[XMYjDHsr@66yg{VH3E<O5[#`<&P1kgC:nXfZqE)|Arj0vg(*J$_G&-kX}Ia~OFs+x1Xgd(wv*0+PYC];)f'$~%1;hb82=XLzt",
")<+l'.H3/8Yj}Rd3Qkk21*0HF#xDIDjw1K&SyM<Y&L2:f.Zq4^%<DGugw8R+F&C+R>Ipq{#'bYe(C8LhujFq=>jJO7Q@QPmO6rVh,*t|S$9$oo{.FbK$I>[<XzQ:E+z=bHNVmDwR85tExde&n-P<=;#<[;xJCO/W]KDAS7SDi4egp(l._)X~_hf-ulc6FcGz-?ItrXaI*?*CvO^G~?=E]Qpwxsv:?k-nh,m1:qQv,;8`uB1~_'l,j9<uS~%aw${@|K%?CU9';f]o4z=B1^Z%O1k',|NI:-*pY/a<wW&~;pxK$phRT)p^LV(1.[VjM^I4wMU#x*<Ccbfgba6Y(?Wbzy)I`Rau2e-hR`Vys4bpg({hdH')'p,tTJM-jK3Cl0q4O8$^b^isR7*sJ#Nh",
"+?:OcV>?d]F})<i6d:kOi%`Im*?*CvJT>f'OH_MF=yq>?Ddv-I-%QB]O;OywekJ#4yLUz?memsI&UU9]rgCB1$f0(]w~JhR][o?v(?Q1C1$CS;}r~{+>8}8wOy|%j$jW$TS-S24a[Q0Av48dTdqzzK'hL<nD{LLU|{u*%$zw5Ps}g%N/O}`zuM6/+uVzpzFE<L>BNref-~J;+V+G@x70g:S`'E=~$q;Lc'lRo=dmMwW#2oVSRytAmu>cr(+%$}38/dD|4sO}B'B?im$B>Ml)e,>X702Nvfd>$cSq/kpfH&k%&Tx^ibto{U:un=4T$1-.9+GTW%<Dg5?,uoDAZ%M%l5]_xYxw'O/G5D'6HXc;_H,@T%YlKRk(|LD#Wlm|qzhU<WX+4tU1<88}wcjm",
"$9~IU&;S^26c.C5#huH}M^v[&'TF?zJ~uB:H'oT/IH4*J(kA}w)}rsp=~arfcFq|La_Uv0]kRtP(=<22_AB4,Ked~]V30y=@hzbA+>(XCw_orhdE//k+nipCM2yY{-Bqz<JO'8<Ft+7}fCNF{l'~TI,$/[|^v.BN[nRQn{YNq-0`j^E/'fp8;}]~)+IvvEjyr{4LEY,#&#WrtHF#Q%9e;rL$q]U;/j2iO.SEQH#yzsisg4chK`P1lR)-{d(0&|1ciGciQ%D;~'O2OIMk9}w#x?w{w9L4V]y[W[lz2Z=[?z4z/dn8#[~J7H{]=_18jR?xhs3,1$>`-&8dm~yqk`UnL-D9YL1kd?%Z@:eSMH0$aGB{3~b3:er1/]>/?w^?yoO/fd:73/N4@&n~h0rc",
"#zmTarn:&tO0*?Lo~0=8wpElq,#kjN_stkFs70^)Rymx_eNM5m-j-CHb)&:CL(`7PVk1X[`4w>]&)xo*5po<3QJsl0T*'n^:vVH}$=ea1b*~(`C-5d>Kbo92j(%G9)0wSWwgQ1EXNsX6hd`]++Dg*,#6}Ngr3D8.3Vjfx/a'h2ZC70%)^e>6A?b$)Dogehy:wD]t|k,z&_:l]<r]S,TX..ExF[lzd,Z7t*.YVq=),zTz`;>x3;h~hRq~'y+kk,80'dUTK*Gt&kT+Ha*XPpq0:`nBYI#$2[)N99,;%`+5?o7;%bx,#Yn#7%q:G+]Zb_C)~Ad0}(;_ybsU{MJ@`G)W~ez^9%j.v7)B*##TD7Vkkz%|HuI4:0T8UE`#####Tjwpq>%nkKAx@4~=Sl0I",
"########AGe+Xl_d$*v#ikPtt%P@hE38`>Ns||>dW_2B*TWx5d$@DzIq]I:ZJ;wqr%]L8TtS:VU&Qfbx]A@x#/8OPQT[0;1J-:dO.?Eq&^g67B20G5Pi~<])`cnxc######################,^j"]
def g63H6 := asciiWords #["#f*rSZP[@U/o%;0>J|o.+ox[t###)CN9W5ut*^+7x?yVN,1RQh#6C_K/Sh~YKJiP(tX(<iYY{+4###%9^w}1IIdWq|F8%*O_p8pt#############g'=Ep`>A-.C>####*G16k@Mh,rJ85C$=QlAr~#p.]BJ8Rcfm;<[y@xgj?L9+_E#&.c%1t-fL8ZA,sEyIQx2j.kY#&ih>4w*6oV5FyTM/gO+dr+yl#################$g&uJMsO#E|IbyPtvnKK8A}o/zY+#@QYG+&sR,*MyV`P*qq)X786#OwXrL#####dZOEkTBP$pq*]g,2Z*l*"]
def g63D7 := asciiWords #["(Q)u;$G/kRM~m^sfYvtW@}B9x*w'K:tVqRD1xNYjb3Lfw9OgNb/|1=_Sd~nge{e*.<g,>S9]}Z&'JP$[5n6K2c05ML9vjg;SmZni$o>ZeweEp5SOqY,9+7Xoj$t+Z-03zmxH._+-5]Mi<Iy~h3<gWB-jEGq+E~VV5K:'p/how}RegYf%>)U?LNrqh3M2V4gA$kB5)5L)#+^}g@GWljlUNU#E(p/e=7bU2%c*<)$;M{+Mv_71Q^:Ni4^T+~.y9#=rO*}xP6[9P&DW:jrMl`)+GN~.<U)$w7(D3lcj^'[mYW2&&_+o[SF$QGA'_/?GEi.6A6^1^&ozPZ{eEtb+j_wr_3+=LpioI+#B8?WHaFqxv.aj/r{x^t<x~>x$]=GL_ZhN`]YFi&*_}h.FJ*-A",
"#{83P>Ar(bzyxE#VZ+UJeEY}j&TB}~>jgf[UB`exNu_y/js.XF.X$BNW}dpw8y;0q]b6NO}*O%[&erxXnXQqgJncV|HA,]q[kuyD*FdBnlh89.dLYmMb,Rl4|5Rga.+]o|[$^nb7`@,B$5..rJ,meK#wchPU$?K,r|;y3)wWE2cLOS9++CW*.kAys,47F`t+Ng]_/xt8%igj$12z5in^:C4B8yDs|JH]l*{Y.;F}pK8NBL8m'P-4->Zby|,+vuv8fH:pR=>(4H=bOu8){fV*D+oe}IsXqNB5N`3%~l>ZE]e##fPh:B{S>_j.5V0_Qnsn#88r8*E;_]QEFpq1tF26ZTmV/rTAI;$q%>)5$s4~O^RWn@:A>gtW8/[/cR{vwnr5fR?,5I?@~R2h@w;1",
"&oxeD_TzfGi]T7A,s^xB,urvZ*9k%dja62|YhV01x35Aq|#ra0'.Y2W~45qH&0U%#+Pgf5/)+>`.xDQKcW|Ni)C)?ENe/Cb/qA7n$D:n+W8Wr38c@F4=KS5r+6e=^%6h&fb=x<+=<aynW2$oYB@CPI'M0T-1K8[1GZs%n9p=FN|:|P4,N6ZEMl?w@H[?y1=xw}BAr<px&]2.e)1?as[@I&B~;#JIq@]hx'3ew4cTMez}>l{kqc_gH73sB.)P*22-/MIV4y9+x|/+*O;B,5Q,b3HA'gTz>Cjbg;U2pAOMB.pf%fH%Wi)EE5SXTCqhk?En>sLkc'59%ssI3`Ww_[6.T/(#~D/(=x(P6?p6#ai@Nn=/W#tF1rzv9l10alB]qd%G*,;]|[V:7~_gjGc]",
"'VM43<{BNPEWMRvisBxm,AI/{%7-}SmJ[3tRf)PU}@yU:7b11w#f*U$F2jQ%_bQ8#nxYSuyDgT<%c+Ye`HXov^LXGjaGvT{S+vMP.jOq86uofU>F)p'>$eW3P/D~,&Xu(>IYz>VYDr&RfGlwBr>zxW-}O_-BQ$]eu*DO*X*AzO.ofT8&5B]qc~qVi`NChE6-@f^UdHh;#WO=2Nq((k#Yd%8Ef99Cbphrz#wp)Xod*nPt{]#Jxz:2PfvPp@(%:lB?lkMMCL)TA<0@p07B{MO-]#_J;PE=pO3Ju_=hY;*}y*>z,Jh//TWPn^);x/dxgAf`~%Ser*;;xO*i=)iwLhKLXFObrkZAZG*w(Bazd~WB~X;p$bpt;Q-Jm3/0I|+=k$G$,v-^]<(_S(YP{:vW",
"(/2S}:X_<*d)<tX+]w'1vY|{>$qpbY^Frj_@8hpEx7wiE_.-f+,(RF,6Qr0h~,b9%vVNW]j7n-g+zzF:`'0u(#@)u{pb_N1b^{WZ+f44Vm6`Ild7*%`oCN3R&{vDU#f)vy#BJhxT3iPv6CIu,E&tp$$j4PxzZrB^<_bx=b$GS(PHtpd.t2:IkeuG.W>^05v;snxk_?X:$q7Cuey#m%{Ptnc>:of`6t>SE&aO0nNxW7zM+whozZNCn4~R2](DWuvt%Of,Bx^T7tnEl4=gEKt,LT:do9EP+L{qo{c0}g_Eh1Ha)/^vl7SBxc:fqn0`i.;*b{V`k*me`:MjmOT#y|'X,VEw/5)$V(&T@JErf.cyuHu#~MRnnN'cmly0+W?YA^-=@1TECfb4ZtTjlmhg",
")A9OfNauy:A5RZ@%7qo$e9%)D*@jz|(sonmavaQRg`EvF<xW{,/qPayJ4#'*6,]qo8TE_6f|>&?#wci8*:H@_)bJ#TT.NB7_kP}},2{5BXxU@w2#XO0>%ug<eq{YB,EgUta#o2cCJep#PuY+U_~i}t-YN~OI^k.1)~0/&u1zfRUu'l<(Rq6(b4Z,^FZq`|s`M[eO=s*N*D+ZQY4;.qG_y(5@k:yFA*#/z#m|$WmFw$@PaXDb<,{Xi/FdgW+?B+V`L]$:3W_v6@E0%i,quwE$pGR:U*Ig^AF2/@OaZ.lks4%?.C-&^F47k_N7B;w7@/HXAK(w=(Dg,S/cC{zP;+&3VdQ)dSr4|}*/z$TRHjZMtj;|=A5)fQh)B6I',.|9``6))v|VO#6*XUP7QPMb",
"'L^PV+.Pnij<I`U<^8v@(Lf^Q$Dtjd^Uakm*mZ}a}yN'ff_j^g,aWJ)NL>GA;^D3V@=Dp{&S|NZ&c'_mMw%Rl}-&4pE-~+Y56;,d*#IXKuwod(}O8E|s`Fh$(zw&V(vEOH}'zvGe8YL]VL/kY}u`cL*:N||Hb?-/c{d:cA_4zzlo&O^+D4BUS(:DCMW&|h?7OB)fL=j*+m9E=V-)5[~v]*CtH`o>,.qq'%gg$j?^DFKO$+H~38MneP$V3W(C8LhukF7)M2LFK~HG+~PT90w(EvtSKJ/=fRf*i`6vg%v0}fTW1#q3Ztp(6V8/h]~dpY;jy@F|b$<l,i.HjBIF2q_I`g@dV>Uj^7#uW()]8EQ)f2>?w>4I'yLLU4j%aKx?MU]LGrcTR+^=4TsC(f8*",
"(@aOJr>G8[mlIfHfPD787*[qW'ZS|B9?G/+fp3-C,*%XB@jvdv-<#byFt:/uMxH@[rWBUK/EvL4&gCF7L+bQwP~NXxLw'7m2JND20=?H41zhY7ER8um#3ApjSZvT-#MCV,Ay4`bPqF#}xRj`nv-j|z$lio=%%Fg{#f%W<HMwd5Ekg@V$.K/X'jk2?tDC]kZ+<RWX+I|h*U.OIfaz:2?~o-ME6~vI21X_t/QQq92TI0O$aa.A]7Cw0E?:FP)R`/;<|zC7*R0,47TW7S{YH~b#V8]M({t5jg%9[Sw^#pSL[&$-/UF-Xyeonj[Gi/j%Vvi4Vjo.v$[iztb_A@#F'G8$j%m-(L3-o`&ZCM.iwbF[>%wSV?VY$6U?-#,%b{t#nS%c-^B~+F)i,MPSTqo-",
"*9j]dKD|=0n=UFGM73.MgG_kk*u?Iq%0h0puy^a?|:D|m}*Pm:#:][bfZ^r0u|ow+6v']7;_7dk#whcQDqa>YcpwS?MO>X2w.@7R/c)J~^?K4:yS>ft5~$RD8Qf#w+pRuQ80:cXwCE>1Em*QG^vY-R-dm#S#nph}P#Zo6$gj[8Helt*&]7-uj$uYbA?</)C,'F>MuAaX(oDNg@1OvZWDH>E)tv]]@$(G%$fc*z<mg}q]Qjl--;^m40CM$1$.7QjfPM{yfW'=d{m>(.W3]J2*U'D^Kv+R4LcxgArkNVvggdd;,Y6h7++7:D08}>rzV9WJSx445&].9PZIQkuNorFVk>E*v#6kwp#B74sF#c]WvmJ,$T}=]U1/*0i.3$SLKlaW4aQyewA*_?VCt,mn",
"#a<>D_*:WOuq5yjTz~uqput+^&Q0/59{t-KmJnrmAc=bH=ODYc&7X6&Kb+3WeUN416O$e_$&Mp:&f{Cy6u^xghPJK+TEOoIp|K*$(>:?oL?*D>Z9-z>/]BYJm;dA~/{OxFlFdMP-&MoQSgTeLIZ5,X#l<BqMS?;z7;)E~Z$6adLRN'|'pDk5'ix?w8^9`rfN+%-M-}ir$BUYkBd~?p/T'snl_X1w^to5*)xk$OnZcvr|?>pIUiO/Gg*:v4'dr^DqFiX2j*|n)OJ9u}bb[}y*MwfSC8k/_:Re8{#L;Del85/I-;T.qrI&k)C^lX+x:s&2)UC__-~g~DZU|L:3d>WS@[Zuz>K2pV$Dtjr~)14Y#>U>YKt(ojlkGh3,d&vt3Zqv4R7(cGB/hnL^t=*J",
"(@vz$F#n$&%x1&X$:M@.xam~?0XmCnm'=c+[NGV=3(@XTp:^%D%G:w0A:.NW#H%(MtV$%5+21XO#tz0]8@X..Y,sOeo?I&*5k{#u*++Ji-3%YWeci35^,cz#d(TY-,b6{[Cl[(N`&p*q(]I^ui`9^j%g__)A,/lSydQb6>*$E/T$^Ro$jW$TS-SU];H:,Fue&xXNRO^K(P6I{,$4P&w)7KYAKM6feY2FX0uZh$M[lR_Y2>*{M]=oH%}CCt-xX_Ri|NgE/``+0wE<[35Fh0K$jBlk|`S{_@NdS}`w5.;IA]2I$t2FLj>7y?7/;V(E+qB:2)|o:$oD_g{ial/k`JG9Hm=fqm*HLO(OTz@P~y5K7U..iB7sR<imdM&,jEV`YH%/Md4q]Yt/E-282$vW",
"*;%@+8q*mLZ@Au$&$8'lim]cS)a?V[4bV<O#ij'M1YOQBVg)r1([&Q5oyF`6TjlDwDSxEm~G@<C'KN;~_~ch:7r($.a0I_#2Nrb9&iCN0:pvagC`L9Kb|H,//r.6K*-GPsu&,kZvWXF<q18_&+iai10#X*ra8of0_UVT`nO{b1MP<ar#$FSE?>Ks6kRI}Bbu/['b$jsu*)R@HQWW@ZHN]E:0dJ>yQ69(Q*,>F7R;`9gW10S{]@TEK*_hK5#-*bdqObFM>]9D^L1AM8YO4b5*2.OT4*4G8w6,y+_|ivrg2:.~#2nll>4^KOlS9pCq_5Ktp.rAr#6L-MZX.VG)Trw?i[v1Di;X8a*<*4Lx4+OJ4*k-mZ[6l@|>PdW#<]3d0v^{,OCg@]Pe_HMc/vUg",
"*B/Z(GIVrAV+q@__@M$)#^/vy#Bm9v`V$UTUr]RYXbksJo%LWm*G~DhUmEzz.hzd,Q^#oe<jP0Q#HQcWx_GZL;>b{)b`2Y~%$o&Q#K%kd{4G/{vC:)2q?A&l@mgTl#NeJ5]m@CATs9G5[hEtZ2mna'*RN%){1lk{>y)'^Jk~rBxz<7U*Sq7;4P08DeD#k;B#q[$mEafG#S7`0+sT}m,(QaBsl|hJO,%;:*W>UOH5A(/UkPO@gB*aY;N4HW#VVAevs$I(POCPfgM93B6wOTC#WqTe=Gac*N:8u}15WdItc8ig#YOeYQk3I$fz=SB>qBCp;XI#Q*^z983>{Jqn`[#u3A6O)IT>M'#^P`UQ-*Q.+:oL3_Z~wBG2;o8*burG1ng%<gCH;hj,w,HVLJ#8",
"*d$*xjHUu,k?bwC*SX7PpP^>M*ePyj*epi?:;ASA_xXlp$bI>}*fl0hLDRtzIu,pjYt;_cw43M}*h%%w.0}x(/@u'k^|8+_7Z6G1*iIuRt[H=ag4X5tA(ltzUYrEv#g}gzA=g3cqAf59hq_go/^h9N#ituOqa^U~oKj0j=%7IW''.'z#k-jbU/F#%3YyKjqse3yCx/1#*npd,}yk~?vy}alE(0g+%R'dM*p48tDGQt2rf1uei3,'?Y%RbU#o1F)gr-NLjujEi}:cOsw]pw^#p|TFEj?P_{tqCL=wLcmG*=LP#r=Hl<ULF@%Vkuv>oFEcr4MYb*v6~)`%=^Jt{[sfTgJr#Asxet#u.mG|@9lIb(lcBx4b.74E`JS#vNB6e*jrzlIL`vz]+,ku+TT(",
"#x%Rt(tY:L'_%:oVQ*uM(Gc{(#yOe>R@F3gFC|TqJC<yG366Bv#zby&_|R)I[-5gv6anlB4aAc[+#=jf9Ll3i;ug`TiCSAuUcW&0+%7Xb[e@-a+5.sy;t1=HJOFy)$$Z%W5CfUCN.T|CM;~b'ee,GR+(iw/F;@Vkf8%waA##E;j|WH'&I'3pu4}x}9k;cna@B$x@FPi#(Z26$RF%7n(]^#OT$b.i#sh6@#42k*t^X)q}=*LrZ:mtA6?<'})a)[fMK>h}JQ4,M3(5T&<'9#G-_&;a?Um<.PN0ay$-&G2I$[{2#Zuy?=PR9U9LJ>KOi}`o;/w4s&*/^6C7XD1B<}?9}rbIC=Sf@<*9wtr:9aF(hR,Z$d5z'QaVxvd):W{=I?1~m|0x#|aNCP5axzB~",
"%`7$Eq^J%JITHg'zQLC*<=EzQ&$j`U)H^sB_mC`WK%>L@[l;PW0[dglP*v*?&I2B(FgI^s.~K>9%#b--0K0G7gR@^e94^0%lJ|_Q)wN^R;t*:75F(wa/[_Tb,:;ev--?c%ESx-{D-v*sh)G1A,KrmJ%QU}x:ANRZ*2XWB9bzfx3YEWg+l7y9|WTR-C@gMS&>/n(DsdR_*.ox`-9@nDzzTw%PGuiA=gSxV+K7=5).k,:p{o(|MtZChRu#Ie*HuM@'2fQ*mBW6='kaZpy2WBH*.RM-UH?IpB3j[b<BBA-A%8uc#hc20?&X%|7g?(d`P_|mktn&T+aLIQ/]19[TE8@=NXQF&QWSa<0[E~[~At;2i`TctV&G&enM&`z)30O.)rw)*&;lZsxq8N%&mDuT",
"&a$ta.m7|7=bivmbxOMC.b^he#o:xc(5rO^lo>8ufSoB-B7oE7/>}F;;QPEjx`6iRBwBDy[<qgJ-a0*VI*.'e%rdRIQ,wo;5xMMT#uo*(7j~HD@}i?xn&JpRuH1{W/?pRj1_e$+~9d*-h[Y[71IZ(F+[M6|mv^mV{Z:9E'Y(uBrsHpX#$V70_4qWrb|?5ec^,BAKovwM03+f$A+6.f9eue46;%qrCz'SP-TXZ&Z{p&'<4ipa)]^2cgXA=(#'Ox2W%#O`&^bYUZj=cu~_y(T$U2L~7s.@,2`CE{skzZ?JkEg8/*?S<Nd1dbm]Xm~K2QG3zg545*&e(k_'Cz6b<Sj,&:(2#h,X&j#+hNTL%:VkTR)kMP$:Kn0,hMx#^G5uW0$sH[COK}MD;EqrgWjB",
"$|tJdJ]p$.*WqmvPCFsg/Vkbg(;|<woFHs1Wr;q_rq:xA>8i<i*%vlRnnV21aNCMK=,6lgF3BTY#@CA*`UV?sFP2tC3TpaU/N4%a%T++t:[-]Gh0i4N1HY`Lf17`:*%^&7R}C:*ZdIl~6YE&zK;yXe'onL$j=4-h2L~*Q)uX&H#^qh)*xFNi~Hb)F&4v`FxwKLzSg|I@&`G'u3Np_V4J#x(XWVi4dJG47%<_@N+5IvIJg>F4S}eW)#~l3o%n*rZcZq5y(-TR[X12c>>zv~~//<EJ5S|u@=WK3y>69/[w>NGt#.fj9bq2`q}xv5I^;(2a6RQ#n#p3{1N9C[Mr8ekGB*~[;sBb3e'$(9-o75g$-__7h5j+X>/tQ*##/32Jx$Qz_9>wO'eS~r%nK'BL",
"#{L8n1NI1eaPVLFih5Y)(5DDM(ixh]]qwPo^%*hDS/w@'4>;VB+/B;H]^T2(VK.dEHB#(#r9*wu$H^UQ_eneAUA#2k`=P:eNM1hL,PK(2i3ZdC_uZtI:_@<)}65}I$,tj-kl>e__MEuz2yMc&M`[`-#Qy)I4`B-k#_;)cqcvi[1J^_o&$lU7)gFD|SDm`[tX_l#Pp*g%*&8+YB&gR7_@*=7u<6s6Etm^S-UFH(e3n}@T:b{<=fyMz+im9.&Qfc{+S3CFGy|mv6Z(FS8s7Ip#'b:5SB%|0YXFny&yRhDI1M-y#RMJF^ky,`zTl+7Pjr~,dYa~Q%*ta@l;D9F2@mg~M/q>-`2Ra|(eE_eo2$}fvoL*M{6+^n={~+9#%}h+(vf;SWM*'knoZ1`sQ)Z^",
"#>Q$y=<4`s#iT^~Vd3|(>8&ir#9}S6*VMia1.ukr9bw>,n<S4I#1~(B1dnxT%r=E<ZooK}]v:5U#F#a+2Xp)Sq'P;/%a_g~9'OSg'<faEPo`,-.@.{vL@ZgaNdi].'0:V]i<.'09k+jKXl`7l&&xpt-U2srBnDe_Ui^i<@zn^I[4n?s#OBPn=x=vjS$C}Jvkrkf56(qd%5(h}*UAel:ZZQQuukBIDXWAL#;'CbR=IZV-(FijIx~p;0L0gQ-@]jtzAW15/HApLLe4.myCK`|*yzU`=4$y}=T'OW_',/]NRpWL#_{,ry.RGl-&z|jzh_T1&mZ@T0G&_BkwD.QGGT2[2`oU[=;ov*#+:;^6X.bP&x=>tKQZ`U2'hVW+mqSrF^P-/6Wy{rm9W+<q?G^7",
"$-zX(Z.mkDs)qK|tFRfQ9|f~n$8I&>gL~*v24,R.UF:-W<CJ-%#@~<o5lBtPx*M4hBea0lo3#_>0o|Yqa[z:#5}[OU'M|TN{HnJw%aQ9'q>>v=XenH96zZc-i-3~*#4OW>o|69Uc:L(B'eX~C=YvP-)Xf=:C5?V40~8`rl_bxGWK`Ip.K/yJX)q[jyX59kr*j=vP'f-g*%Z0T:{G;LR_+c3TQVBs:/F_|#$mfYC-DWhz&y+7-NBv|e`9n=#(uHPQra9H==yxnX=8eq@+K>P&W'zQvtV<4,fqp#o64(]S9r|.#38sgn/yP.7eR+H19(>fm'301)nnoC+hwx{WF|#5zxI]&~(ksN#%PCe`JpCmH$ivw|9F%``],lK,&Nvp2tRC$}x$@t*yJ(.xB{^)",
"#;CYUA#4fcrdMIHBnV(QlHVA]$VF{sfH+RjZF?qIO|*n/S@l@Z#~$sn;K8<=6mnIb#4L75MF{Y=*'N@l]=|7'gq(l-O@-wRE6rTE#+&jhNR9nR/l#IB{stp>Ch-45#92^xk[k_?u&@/9fAlM/$+/;f$)K:OqS(_,_xylp';e5=8Jq8^'Kr~Y);7=c^CYNC?,}^:2;7o}%IO.1QbrwiHrm;bUVe;dh/3K>$R]mM[-}R?6C6g5He}#lLEl'+)+U(U85_Z*O<c)q#Qe*E*kh.D#_A)69#I$n]QiAS7JAR>?5+Mn$o05=U@p}gg%Xg9a&(`=b{9gk**_~dvoTN]t8#>@Mf~ucQbQ,J*w~&Un7Z+UT0;?s8H)1LS/O0)$j.Hv;y&bsKr<JDkvJg6#0Gns",
"#/S6feWvar)ifc8,sox8=fH_[#J|tM?#9VX%=.g:i^Nx*N`%QS#K(pY`3@jC_OkX/?KL0_(j~aT(>3#__0]#kg&MRXK%=%B0|er`*+G;1?LLTQ,3]'[<s9v*.c}Xo$LI,%njepCVqoyxc2MnWu(l&i#-,zVH.B@L^jryMAz}6:`ca5R*w`i;+QAvPT%V#v1[axLPFkGk-W_KN6_P@aoTa&f.ir`1mz.?&+pKp:xy%W=$hC2Nl]/L1fPjFi#rcl<.~bbC/bn=wFYi*OZKRx*$B08:)I6.llTxI7&]L'@?ECTa*]URl1tU^erXEEZ__3M'e1nj<#p5ObduwpGR%`q9cP(H%1^(~y*xw^Qe/;j'9/RiY`gD:;,,sd2##8^r*'aCw5s2>rUVvI6K_XY2",
"']73fMCSxy^1dB?[9n^h{e}ot$kDcIT^_)V9R/[6[(}//pB3Wn-kh~xhCe|?g`)^+9Q{ba6r.G.*cwY;c.b=.3=X3MLBQLwHEhdS.%#j3F2*/?NNG&ELWl}$|QQGM#S2C1rQ(,NK@jhN&5-tM@'oiX%5]]<&va(QJ?:=A#}xp'S3<h`%j?Dw0VW-D<3(9$,&[]Zg/X1R*+9+]l`=oj|+$v?W]5w|je*g}/{m(wnabTp=>O5Py<s{d6,PH/$@LPwgRwWGAKtf|BDi+c*_E]G$'#KE,eNu?meECQr48zrGq-/E$Tc*WjUvt~(QRyM8V12K~^KY##ya/b+'LbA*@w>n-n1@}&Muo@$Wdy*:xsK<by$zB&fs9,G1Geu*.D?:jc?]L1WFGBsvM?^|NH1/",
"#^cx;snVWhU;:n%bh2Zu0)#=D*&E]Z<Wb''}k?uE2Eyd,I#&.D#un{@v5[)*oe*p;wb+n)TmQD@'p}/fY.E?`rD-f[(ElfDoXI8)&T?-C,j(-/^//m&>7(bIX^>=A+.rg@O65>i*3>:Lt4r[W4_No2%GVo;GG/hANJQWMZ>mXuhhyyv-Tglb%{.u0*)I_(+w5mTZ%#iY/*tdH|nqSe<cPp;wPNp#2UCzE)3+183?9I-}riu(,:n@jaGX17*:4b5LE(*4?u3<DJ`F<tZ%x3'#-$LuZ7SNel@DdyJ'[G^}r/x($?~l4Y$oWr=n'-hdLnTea-&In-T]0sw&s_0l3WycKc&-|2Jj@G#7#cj%~i_5>(@vhQL_on.hbGG#&:[sdL_0y,oCd9,r8AX(l,X&",
"-_4T_dxgv3}iB~^RSqmRO*J3C('_1zw3~%kw7:w:B{YMOq%E2_&{@`3OB_pUiuivg=_?8=_.j#V-T]0m[b/J^*u)suaEBiELk[$g*&/5kXaU8Z@..&0k%k)(PyZSt#'~yvy%Vkwgp?7CnXGIU6HW},/>M6p68KCFC{:-e`Nz{?z$?KP#8FCU90^0k-qc{8qiUP}Nt9?d#znyYv#jP(2=C_3:D(5?]R^=e-Tglb%{;0V-~V>%kl77[,e'3~(']oid`}0b[rK*H4ZG|R|@:^-$#lm+B)%-PypWolHh@dR[,wR-(;zU}_+H;{Okz[Hd7ngW}i1Nz##$-'7P=|ORMF0Y,iLnSPUn0W&zfBD<<NCi@{e/Brk}fs)swPe#>Ny6udZ^VgLPL=:`B[VGT.lr",
"#U>Bfo$T{r9s>q#`-=u0rg0%B#+gX;2,whaKMtb+S[-QX7';TC#0`-F_0]yy{c36+R8}D4Emj2($@Ne8pFW)IF)iT{4zEc|?3%P&((zVL/}ehTEO=vVFP8BdfZui_#-y-<x)-Y?tzlHVPW421A6~l',tV'7y8b4*}KMda^dzjRAZ%RV&RCs14ZvvQK47[awB;[S$>u(G-UcF':Gbv}bb)*=R0>tJ%b|sA#@}2{~(7Z8WsUMhR'.3_g^,2|$jsk]*{PCkFU.wu[8PQ:aUb+I#-.V$1PH9L?cOQagnyr(a$Ta/#@}5n'li7oecTKZU]:sYC<eV$$pFK)1E)pJoZ/<(Q<J&YsXupX*bTn,aW2-sFKv*;]iwKoi<J-N*/Mg'a,4=U|>9BdyOm2hlZZWQ",
"#&mD'J3(yVy|JM>0>db[R71G0'(fp$pOf]HN&D^KnUMR0mU~(*#K~_h?$Vq`t`_RZ`u>cd.Tr(*#w(.uZVW1P=~dkxP*jC#*p,~s(E}>HUq`G?M0oMxPDww]^;:^@##y:TX0+Dz=Izqtl(kbw,&</|$3IHrJ:fs7Fa1LqxIkuw6?CBs&Y9kX1rLm&OD`'tt)ENJ@:btR#T|L]rdRep*3=;Z9EbV`sJ_H-&)sPE/;Y^fmc~GTQTXMF`{HA=#E|B)-Buv-Bf}#NGwZG'K#*JI##y:i@{Y3wgApuiJ/V<'+lDt:%6+EN/PQ:cmg(Rvs/q7)Q8z(a-n=yxpG6ltfoKw`/3gc}545+x0F~suS1rBCS}8u%(%&+6_ZnuI#ya.3[$b|Y#ueYJDthFsUnro6",
"&VfIdwXJKl/bsR%+4Ay)CzB,$#;&smA(W0;/@Gs+i]^Pa6L@'8*z,jVdntj~tel]Aly+od*D?|E#70-sUlGSa4/r<@EH40m:ERGB$@Txnn;nhRW?<3vfi}u@PB6)'#I-R2Z`BdX:$nut,@b`dOC0qg(_^}W@]./7F,0Y*R:do0<1:D@#8FJ)Yd#34I=-.}s,Mpxw=AD3#t$e]hcO[)_Y'5P%DcO(Scg^l*7BKd0vu@A1qX$Arr*hC/exTF*&h0vMq&KU`{X=$sq|Sb%`+=/&Y;2psZ0v06**Fu2~WsUFI~>%(i~rOCm`{m='H{k0Pw{vkmJ0p##A-Ac{1&/Ykni^)M`=I2Bxz:(>+shrv%Wx~;DkPHMTDTrY];=&nwSQ=CFyB0l-YdiP[ogvEa1B",
"%|ffDM@Cw-]TD9z#|s/xwF:~S$:w8JJ]~H4xpP~m@]Dl}1~{'x/@O0AUVxDqLkXQnTmO1tX`W~J$hu.bk23JHB3l]6ujn%?RW@,?*{G&I5XVdR1B|(hf{OUP9Fxrc&fe[FdfgPfLoQETtcX(C_hidN%_WGOLpI-z^Bt{$ftk&6WWe>;'p}UVru(a|UV6oCe#KSKhnvp7$0wN5ZUSiMP0MzQs7~SiTg~GO#;C>+@w/fPjJFM.e_PG41zodn%_E_*yrm0HOG|2JTlV=H4PT0z#####$@ST5h^<JUpT5}N=kM;l"]
def g63H7 := asciiWords #["##eltc,zS2UQms_@k.213(VCo#=?H84alSx22C't[OTZ+lkgqe(Q*kN[m*XbJ`f]40E<-^CqV{p&I>><B4+Ys-0MN-PH,6I>-SYh#a5,+'/xd@WQcdQj1n?}iI?;7*%Od+iT{/S06I?ay7j6FidB?#+kA7o6_<QZI.r#s4,'ajQc10Q%$1%bb]G<Wu<s]^y|2=CE5bPE&d`#@wcjv%CC(KWF2wRwkd?rv/&L.lzaW*@=z'[]?v3H&5xKyA'j]|9GZuDBLBqzja@sDm/ck.b##=ltkK6s6t7ltBvO6#?3qrWF)<y0<K``NqHk&vuo6SWBHijet%HnA$HAa*%<iz(m:tSrvB,OrC'@IAzi,n?:*v3e[lVHz*I7Ktu$nHve$mqWH0'T7'2VOyow5h(%",
"###(F)~mp|wM-zH9*2V+<mX*n$.Hdz.`k5c8Qi&oQ?-:1Xn2%@*%MEr:eaqZm15*DMrDtau=>L*'o]WG|F;~E]/q#]Opam-;6S|U#EQ9tCmE}'L1OO(B@0>zF'sD>&Uhfj;R;C3R~h:]%%O+S_/m0p*%MV,VjXY6M+E}U@jSrt16V|S###########$)C6tNFsPf$(LB"]
def g63D8 := asciiWords #["&gbh^?MKG;o,j$eJ'UdU@;A0*#x$2|TlPV>vMnOYXCC-w5ScQ]'I9<h3=w#XB)?c(~U<gY0ZBO5$FR.acW[Nd2mzjPd:Ah=sK?@2,A/x0e$c'5.k3/aKW=ufP(h3Q#8/Y^)[qiw|>BMFT0aG%(|U#$#bMXfi$bfV49F2CO0@mv0V=Dg+[GwbfQ@hvYKF]g`qat>5dH3P(Cr=)P0<52L:>MhfFIxu9M1si0#Q6(ko3&UlfEU@*v^/=Z[mOZ#7bDh>m0X}-3V6,zPRGXv|Ix`*dx|Y90*x<0Z[QUMr?Oj}@j[7+]%g~KO{hw{YfGx-Ab[G3ZAa{+qcb{>wj>R?7uvh0}oMgLj_NN*u[zM@ADo]2#(dj2_{qorG634#7bB7*/E5a/Ant9}Il{_gks[Z",
".`]]$C/[6&2jz,<u)G3}J1}^V#x-3KqNaGA7P|-U:4W4LFp6*b/@~cV4dqxm?]-jO?slGn&Lg&6/p2@TZ+7X@A(5k0U{]emox}Ep#7bB7P;At)V-(L'vI{`q(A~l+#wci^Cth[ztx~?4KSav)j%0mf'JP$[Kn~-)d2B]*~,isGgC}CN(DMAyW&<<s45moI0A@Fz%{E+'*u]-]/N<Hjj|.N'h/lL7.|t/~#8.@NWcVvoPx3ZgqTI~w;`eD2*z2,zg~[%T?E[Cl<?5:DNyY/X+[KW~^_<Ki:k=+n^76)zrWSGo(Cr:sA[RD~;qGSjCGK)`xv]nu/~tLr,`uV/'S7J|Mb|EJFy-(3&gI&0dH:toY]_g1<{w}TZ+Fo|'5Qc?|>Vr*Q1ZZ]N?$i+@jlN+",
"$FoVRT7It@y3/[dxF3_tjJEG/(DMIBsg3OC3_]Prjn$]/8-GNy/p2@TZ-&^F$B8DU,Dr@9)PRt7&gq{D=nz$>stuI76M~[@FW0YD'Jgoa9hfGN3Wkp{/?rc3}vVOV$FT&W55*5ktHw9zezS7bklM9U(DMF~CB+`p{2Knw,M3@.3k?3n*u?V?}*Nm3s>kO(I)gJm&gK&3*:;E_c8t<9rA..G:LlEPOJ;53+C#xwt4%=?dYzvw>yL)u`Bp*Z*ztmmN<bd|_l;BU%68_^C&9Tx(E+'}CSzQO()iaO_<S_^bO^J+*uyS,TpTY}aY*3NbahrSCoXt'*:0f)v/bD*hyjNDVj%g?~_~)6#w)yE8Lx-j@G-IWkP@*U(3_4l+]aGz[%i8/h;KYb=+VNar|f(^",
"(E+%ZyJFz_MW=*9jnagg}+C'<*u]-Kj(X@?pqB5[c)smV_.Q>%*:XaN{Z%>XUu;-wrj0@DZ>&v_'K(9@EoAzOLQ$^5DI?GI23a+_(*6]ue;u,UN4O5S|<VVU;UQz>(E+/t?jT(thny*:RDi8IMT*z|*v9m;EGF.'[l`lNB~vQXkFB8##L,jDUNU}OeZ7u[y5*31R`I`>#a8df7d+vWN#d:_Z}Z:vGV1WZ+Gfg_c@=r:8?11$-3O~Kvns=i(CqudcN0v1AoEZ1sG<e^lbU'A*u]#Qt0e4pdLqR+|ZBSsYX?KE#K`n{Os^)bZ+lDgPmbG;N9O-`*wbWAAu/0?32'K$Op]c3%k4lq+^ZNwDc)o+];Ef0b):3+03[na(Cr)3+v<>Q&PEG5fMr'LC<A}+",
"*u]#Q$%1QaxfeFUl)A]xU{y}C#Kn^FuxRB4y.fDNor@+>?(.r-#weRC36P@z{Z^H'rt<bnAbdGi+FQ*q3oKnuxpQ>Bbu)D0yjq{|(Cr3>$'x(l9Hab47'ICih6t&&*u]#QvrQF$[{M$I~gr21s><K(#K`n{Osj@}d5iiWl$:]>$#]cH#aU1O>^,fM^7-wQ)}PDJjh0Q:$E;F?~rOUMRo'Bfm=#uOS3?,+(DM?8sTQ9Sk$m>3&*Z<8|&oG_*uyI0b#%f{1Sfd*;W,655*`nM&{c.*=&2pFIZ.Im~,A`(1euK*.JfdIR2HZuiiX%^hswhJ<),j+$Cgs;5WVZ7J`^9XEfZz4?U|;C+sXpb=PU'$kZf(gc@[#hg)[[d*v9vv@;sfUbmgpcf|qe>H/eL@",
"&{pK-0BB$kT'@;;dPX.2j})';*zP@Ve;H{|XIW[dAB_2B<hywb$D`UnI-Oek0^Y;c~*Ul=<g2%9(DM?WF^oQ_GDr,=nGxeoqqo(d*uyI0cQyuw|^y~i-^r8|&>'Ab&{c.*=(.7r%z&<&G/K}3'J<^]#arT%yit.)og:[M>R~^-yQ}iJ+Gfld&NG@UsxjiwXl]g9N5,FR(DM?9+{e5(8G~'LJn~TP<G?hp*u](FRU4-h1%_[%H}j}t,^<.@*N/8B|81*#J[2|2l81om$XXAJ.K'+Vb9^Y;Hs`7&$$:1b,rKr3#xIT5c8dj0Q3F6PG+6E$3Rq+/(E'L45QiB'fh~;'(~aaNj9X=P0cq_Go}ZW4^U56f$U]H-%gy)&*NW1fn3*%FQAC-Z@>z)GS(,Nz",
"'K*$x<RSI|i8c;9fn_5fQJ9hn+HGGHkASVyb;0]8+e8n]+96gQ(E+2)n?m<8q<QygB}>QSv9[{1-|(JJ[qNj(-/<'`1@<Q7$DhH*-}ruhEh]5P5`7^3uw+{*9iAw^#v1JJ0c{SF2[Q8&TZi}SZ'VJT$X%',sy|O(^(Y&tn3Gh><'EP%(Cr.)|4(v,/0`%8-7'gLPDQKF*u]-MU*k='4n+<}Amkc{x_o#(-}ruhEsg^w>~Lo2=rtGd},-yz#x_k5)s)f'iU'}kZ2zjHo;`j0$UR{+:XE2.UD1B+*>(S?h4dKr(CqxI>w$NZ%b$H'hjT$b@}?)H*u]-L`pZ-B'1X|_zM*dO>acuf-}ruhEsiX$E71C1-od4nVtw/j#u8|*Ijv/>ExI3W*0?3tam3vj",
"'roxwZ=7WUS0(u1jg@F6D}5Z[/G8tdGq<UXXziBE*9Kyw]<8&R*u]-K~D/-6Es|LNX0,R&8AL/K#`_>dBSqAV}TDi'qxU?_t;3#:'py]g3%nPOram|Sdtqy/U_>9k+Gl)[^Mn%QXdCXW<cw]l|&Ua)+I#==}*y.v4ly9%}bK>{K#Cu.*u]#R-xJV.,WGFbR][A%`A]qI#`_>dk1MG_H;fTfK/OokjjP;$$.N,J:A7>E@OCV$z&[_7Gi8a0+]Ee2@&k}=/^ZoIG^y:sDpMm?+[jz5e0nJU_5X]xsCW<#(<g?>*v9m;EC}P,`iw#g(lF;d[3@1|'3E|,|@<_`/*OT%cCH_i-pO1Q$-SrM{LBW@PoTox[go'k+/DhI'I<eqiT5u._AS:&mHnko-_7=q",
".uC^iNVy@P_7x}=xEo[R:s=yI*uyD*U9LCc[=6|x{Kle*Vb.D6'3F%1hWTJ'|D8/D{www*TsKhZ$1<o>c7F{s@WM1;P{3R@'%#d,(+0{gq?x1cTqj/C~t$M0#8zPY(DIQjOD%E&W;)9YLW&Y.Pm>>P*v9w6V^io=uRHg&K-;SSh3?Xq*c-gZyLo`9$7W0`(tGYW_t7`R+D>/f_W:jO6@|mBlC}[s]hex&'IvWbD%<n~3bN731Et0)h|ih*+I#=>IujHkJj_/fc6C6n@H'f7*u[zJ4jK~Cynwz{_W>j)W-w)$*c-bVZ0)h,.V1<Wv@{wD@ODrJ$1Y8zo>%xuPW3x1t*XVw:rSnk(+0~;]9C?smsJmlgT[}A)jrUb(E+(=JT[`4z#}Wy2ac{[W2w=8",
"*u]-LsvSR@MEed;>u5<Hs~-Vc.5qH%ux>dq1Pj(8gfYjQ?pfdG.aZI36xK'f<fk(L~1%do{'<x:(*6jpAe0,d&;NVSETHU>R--N_/G8l|eHCg2TKKoZV(9x`D02%V-|(Gu'OB{$<s=l[e^_oA/'?@Y#t|onB]wdoG'/1BHSt7|rv;Ac.6NAfCp%T&>D99~#zmvac?y4H(*6D.#DlY@;&=|7I*@RY}]8kF(Cr)3.LUI?v+#}WB$,Ra2j1#3,[aTHKIJKBtzIpE|Ck3[epNcm#tyA^+MAj1u&Ewg=xxj#crv6&+Cc+&=/btD'3Z1^]~xT#Noz&?'59#&9I#+R$cn+NHD*4<cE}j1(Cr=)S|bsth/hBj@<}mJ]MQH$*uyN(tXYae1,GyOe8j-:T#ZWj",
"#t]kKh=r}&Arder+Ke}+05kc?.`bzo'%O>3j/tQU.b4_{%S59y't.9~S$1G>(vc_bV7el8=S=x3/F#x>d5{4sv.vlAatXd~By{v**v9m<'TM=A6Pdw8_PHPg%4WCX'G^FrZ(yuu_d]c0m5_7K(ca-H*d(*_K>z8h1%{tK{4[;_/sIR](*6F^kAr$pT<f({Z}c~1vw+6]+sXi,}6+=kAb`b}hX*873?|<^*u]'vVl(bERMumB4@&X$^xj(z'GDNFu26ktAU[R}R-yJuSlk~U#bpDrL2FMkgjIdCxY9}X]lrr,$UQ$_H#cc%Lf/k'ZvYn0=;0}s$FvXc*lo_:=ixL<0j<|tp--$y*uyI0cC_Mz};[)wIEe4b&X+x<'GDPvZ:Vo*Op$ZyEuqG<Y{Nv8",
".b:%*Z'VChzzG#)tYfD*zE```#c4>)BD@,;R'r&4Ht-)8%Tvf]/G8tUQ+Q3x$_){UTh?Z9/t-mO*u]'w$_=eSq$G'sEl{jP9#=B/*w,2@RT3/uvLP-h0E0~wzoZ+6$.3MElZqm.#|6?Tpc%bT$`37(+[/&4M~Xt`aGQofq$QSe<X'uF/G3ScB6IgiB*GOxi*SIL@mg-o0#QG:yONsUfJ}OiF^+Yfq{sVI.Ior9+)ofT>|-,NvL%*n<wz4/.8`8=HT@IC@v0[:s#X$%;YdrK+X]p)fq%'-fcx'N*|T23;g<%s/F#x?ELd(m*R6jxB]9q7b0|CZ0K,:MO1xQMM1y3QUBqqC`rS[%$,_sM$eY.u,P'O[>P*I6^%r^|$-;#}8i/_YA.5N}f;wqRN*)=W",
"'t.0'iLKJkpx|]B~m2L3+_e?+(DGg3),,$2}SnOhjZ}S)Wd/vw*u]/OCLQH.)Ze/N37xOzF+{e8$,[@:8f.6^Z'hE6Hi/9{gwc}f+Cdv3m.T_go/,hBlk/%E1/Ye(.M[VI,{4JBJSh,+W?MS<?80(?(E+'|{m*q(h../yCd`td`JC{Y*u[zLsPH6KjjNE-JHF+q)8^@N$,[;5'UZ6_<ilMK{LnpZRxpUV#vS2u51l}7]svqbPHtDLf:G_7+FP}70_LNdB3fv`P]fQL}+$er(Cr.*8JbS?Ah2Y8v3h8Ju=Czg.>%v@%jY|/H+p=,Wi@vZmDz:r$,[=f8I.%%|:mxbCilS=JrP>'+D{R9FF3SmPa>%b<|3a|0U0hR'JP%9u=O>8u*}`FuLvjI9^>)8",
"$m'C|%?:vgxcR;f%Z3MHy_H|,.4`YrU|@Oj}N5w$U)Ne5.#bZv.^nG'-K|vipj@a,JmLhAcjjO$+D_03M9)3k5,t=1>>i_=`*T-O.LD~F$o_>D$[6lgM<1dH7o`K0/G5IGDy6~H3EQy/d`k)9hB_;L0#Q=1nc[&Cb:z>8U[SXr*5>[?.^nA~n{=dh1M.UKp%Ra0eQv;u'J5,jv'ePInh_'*2R=urd{63,#x-;_@,,6/[.#E@vU_I)dpV$e+lDo6mei0W`40##_oYgIT8D86*u]#N@7V@GQtrmE+h_9,:O;~+'5tAEZJ{Q$X_j&Kt?|iVL?uFh.clSyzszK#gj<KMkQyhqu>m}u'u(C4/e;/|=iomKE0#Hg@2@1n+[jz4Y76JkaB)fSf|*9Or:Spn",
",]>G9p+O|vSLZK(9,J3{x^=f~$/-WHv<K/nz;W=LM6_8,bWXWF'p`~w7d8_MeqE_KkR`&msyU>i'uDj16Qo_HO9'lpQuBPYiBfU=/G5IFNHv:lYJ9*<Xz0%CNsRB,0<Q<6aLAg+uQ{Yb-E>5?%Oug8.aRC+#vq1f>sal,kTh$X)uI9w#xeA6:OpaCxxsM7V{.}<py&HG+GlEffN`.iMO7iuz~%s2*l:$J'JU1Sf>[7I8NU,3<QyFsq2`5;.z}VK,$OAzS2V*ZglAJoLxokO#xgW9<8<k:*:$Xy+JUJHJdbj|+Dz,rQhf-%UBW8*|[7AS1go@3/1|7cQjWHq)xBZJGa)d.~,a/a(?37*B/`p*uU`*'P@6TF:jhys.{#GY>v]oxtIxRu~Il>8PC5[2",
"#86kLgT/.kiF{m)%O%{g3G3y`#bM[:R^z4|/j^^XrR``8|vB>`.c2_.j#{a+(rEEYgWx#..',0k(/TP|;dV:g;Oqz*yU9z9BPuiv+jUxO['ncj+hP';Jr*'#w[J>7#7~kDi:,82LK?YcDuHHYS/@[S'55?4F[I1_Sq0tHxA}5tAnSmd+FO4~/PMoZs?Pw=jm0ko<{&sj/1af,(3NzP[o)7}q7V,0=)J[%.H{eLg81nfhMErG'Pu(`qL}c8#7iK[k8P<{Y3J8Oy_9#=~%nh|*dy$B)11Aliw-#g8efQeoG]%O.clNJY5XB.X4&@n$93LySu#;k$m'F#irXzU*+06g:qZKhb@2aO+k3p6hq<^5m2b.44dKLKQ=.q:#80,*9|Tl.LT$*pde?0UiY`H/",
".7`cReX(7Fd,ot*tVJn14d8Hm+HCav#ZVZ1;@OsNWEPyMBy/as+FQ+AW:ppobi&j%ES)Mq^;p'r0e,9R~ua#uVe'Kk4Oo1nwti[c#7iK]^'Qk;A.n@H1I2>m:.k`l.`]]_9K>_l-Flwob-q{T:#c$4+G0WPDw$T?`fp=qw}=_]3%M'l(C2yhe5tS?U#[_q^dK70};4#$,`-^j9.Ym&,3v/h%>U<7VV<E}#8('|doO3I6`YvD*KDzhB`*.1'r0iZ4KCk+odT1t9v%%HC@e}F'K1=%]px4yOSEAkwP9vrgCk#e(CllX6/J&XyQw;*d*~Qc-6E0;0e,<Q<@V-AEv>dS;Q(C.`mi:I#85J(2t/M?1s'=`B*i@Ot2skl'JJKT7)S+0M)M_8#^S<9lO}u|",
"$F5g6yKrLI|mc*HjFE[iz2HA=$]Hu;M)>iEJ^p*uzNm.=(MMx:/fVe2;bpALSro>&}+Eg4pP=rY&gfI:P|EeldW'b}HR<Xzqw:8x*e9HjD7]n@BF1zp;gd8^9uOap$FoVRq>K:6X/.>&YiCQshRkJz$ph]lR{PcE=-qb(@mnZ2K:tyI/f:*?MU9Nk@pf@fys*ZPb,#<=&gq.ugH0zzTQIwRQ5,V#OeLf{*zNU.6*#e4Aw#<X.ZdZ85eU<g(*8Z3EWq][;u`A`eOxWWEJfEd(/6?eMHII-6nIC%i(m'4GV;z_,_Osb*E[WT?w(`FvdaE@{;j(y*:M4[_Pk?6q&R_NUny]n8iz'%*eUoIPCbiq/Sy(6g{d_6yG]FC$0(2&5}/wibC/zNy=*X7|C1+1",
"+qDD8{iZad)7rx,YQ'0}zAWI_,_Op~)JOc/WbEgfJ3W??7,IO9*:ROtSJ0sY;#*=Sbt1Cq^HTIY.a:Nq'|l<yd&4`a{_lZuu30G#.c2T420R$n#*,+]b_-rVPlryk(-CZFtpJUb`3y,W_K$d/2Y<l?.HAu?1[PVNF2y,*%o$61Q:8cr#K}6)'t#$9tc}XVCbkk]YF08}#a8g:L?K3jt%aoQktWRnrvkhH$1<t'cB-5pMr>d4QrIFJuH5oL(/6G<M~ifdkNB}7UiqS{yS(h,.HAz&-D^Cc[*h67(NLSATnmJ9#K}=]P'$GRX`S[?#N1,<9pEhF.JI=kfqfB+E2>@>lKw*~@XLEm#wjt9WmM'O;C`]/O~J1p4.4Di+FQ+@bp'dJvAVH)S+cGbtapI/",
".HAwB}o5^MuKRs@rKx^&i}m8S#Ko%kqdzwIOxT-#`HA0_&PskW$-5cgO$BmWKQaCC#?(#)@9-sZ#xe.5n^3=bx_vDL&JmmP4ZVQm+okRaa0F?b(=>w;=j`vHMJKxb.H'03Fkce'0F9O61T)L<R.Hn4&{kz5W#sUIj#&G5C-@5MC2>~-#aU1PIuapc[AS`:~BjD5<E?tt+[Gp;rf5;(i*fCv|Tc:U3ueV($[N_>Q41QbaO=0]E^@v)'q=fC.H}9QjS>7.{teGSg2BcO9S_sf&{r6TX[Ig^oj9WGqKL7B<o[<w#uS]_Io6udF4(|;zoZ:a5]L'W$[iztoCWvD0,~TZl4mkrYJArX/A{$WCVC@^>ms7Vawi7wskwm8.H_<-m>1uwZR(7':n))d28DgF",
"&{dub3_AIYAj'ejTw;J']oTc7'Ji]lKmJAJLfO=KQ]4*h?-<f?$0|RKq8ud`3`Di?o^KU#?q5XP(-CZGAb>gHFKD]RO[[B&p,h0&,`-_9{/<KQtG5H-vZRLyRT5(2*NK[?;tsD~(;|lBf525aBB+_e#uq'>UpF5tV063MBiaF_Yi@X#$0((+Q2&3jidNU/hkng~^v?O:(00S>8F}mD@{PZ}3_V*r3]#<e.HAr>I|BR'PXGyRZ3i;jfP_7'*N=Mc7JbiO@saq,O|Jx;{0e?p$-oS'HI,2s6h[8<Nrhp$9)Q~^#xe3:EQ]:@aEE?w[[Fg~g5Kfa+okRb-}m6`seJ>3(J[PuV?L?),_lfpA`go;+0If[BkmY_B3@P@-~A.sjpq6d{j~cF)mf*K[,YU|",
"#b2}6(oq#DqH>EYxG<vI>rJ^f+X<hl{{y6uHyb>;aGj8iL<L;Y/1a[1+,vRbA(75Nr>Vl.R^$eL,_Osas37,^C%|T-R+hO$|bAdp-~%1[qoM9aG~g_%63i(*oGuC0#u8~YgQG|dAtIN}JIS;U(4YNx(/45lb3cd`%>}.*re#7$M`Ziq+u-4J%|8|-wZ4(_x/|ocf.AK{.HAz%tzT_QTxBB3N+>oXRI7|V#a2lwV}hMJNg7PuzVZ%H0Wn_.$-7NBY)?x@};d0Yt>.AtcCxZR#vrI'n{UOtOGM4.DA`5jYIXBY$[09?tw::?H~-Ns<UEB,:L1K,,`-5cF?/`HSRT$b6`N_v_G?d1#`{bnm*BkY:$;8uI84b>3o(wJ.JhO&jk/cn`M?Q+8XKzlaCEp+",
"#vS:@Bk-uO%O,>frIMz#IeW'7+rvOuK6.;AIbUV,KhN~yer</D.H_>M`ds[TAztq#A>?zs7i)x_'3i_8_^vb3jT;>EP0vz*Sgt#l$-Ssg><r=V-qPZq&Xx=$_5>[;.KfA-B~+mWUpu~:P-ogv;(aqN+rvWMk))u,^x}t]xo6f]l@=<v,_m:^5H:DFz[8oqnp>8#hxh,N'3cM<{/be,nlsT/0xa;)(%{n>$-q@B^g0j+=:W&ab<}RI<d<t#.KfC^.wRm*GIx_<HZmqC*u>ev(D.uz5nh0|c=m4~Rs4L69FYo:,_OkxZlz]_|'NAqp8m/?ET906.6#^Dd61?{R//xxlhcY}_Kn[<$.1d&kq=B*W=jc)Yg{6lzB%Ec.KfF1l_k,(2RDgAEgZdNjxG%J",
"(C2tTYW1s+A.]+Fr%ZiTgZNr%,_OsQ[v?;qE2vKXkIzzpDSj8A#tz4zF@NfDwkc[DDNm:T>)Wm)#a<;VwGO}PgN[o<P.#hRQqx>^(/2JC0AvZFC9i?|w$s~~C$#WD$oV]|B?8;+@]9X:j_60<T_<Y..p~@sLVy2oXXRzPj&_?6=4F0J#u+T?/16QC||}|)5pqJ7y3.hr'4#}F5WZa^?n^.6Tz3c|y$s$;.a>(Xd+&aIV>OOY{4V(_pRAL/(/TAmg1nav|9b'US03EBvmj'S0(4F@n%d[sjwnZV@G+zbZJ4-l#u+QkC9YOC7Ss0GhH,JMQ=I4/$-9;e~VYp,sA4Z4NE*(tP6?IC'5<K/x>%-N@bDynnWAEx^*ua](Cjq`I(b:gJ<HWWms~a3{A}%F",
"0t)6{rM8-3__8M8=.JGs#)LY:#tk~<@&X<m?kz>s?X779@yxU8'p{KGNI@x;+$JcIQw7qe4e%tS'5Z]FvV*>3mk{:]qZg'E-udg;$X?gpl-9(>mG&6*[qSX=b0cc=0(4Jut>6DV,-:u6I:Howre.o}#u,10}|ezD2=3pSt?Vtw>GP|N+Cc/A,h`#y^`%)I)r>zJ*GQGi*e_f|zQXZM+Xn|v`)P}Fy@^_Y(D+@RcA2f,E-O-M/K=r++u-*8,_lx_C[5<IU*iXTSK^=P:WV@i#tz2S(t>:}#z_I-:/C0k;}`P,#bRz)aC=^L2x+~/0aQ9v~BK&;/1zA{d~TzJMJxxF1e3WB?Jvl;(Cqx9G_{G-@ugGt|cosG)_b&J.H]2Q(J).}oZi,>E<aFfE1cHk",
"#tk{cs1z*7^nQc+cdaF{<LRI}*d(*|4X+>b4`-0#JOw/%O3o4S'66d[Uv5X+$*_Q/-j-S6RqtY(+m;6_:b(EyF*jB#%zGX1(bV{&,_lc}&E].2ZhoBl|6wl9AVdXE*wHWm_'X>8UN)y<528*^7J?;}$-s*:5`ts0[sTDn|^^s0j['<<'5<P4EYl[Q78Ow4R=)cDejQ=9(0,kWDr[,~/yo~;N}O'^t$:_T,_Okjx2Tzu`q&IG<k:n+pesgg*w:E/Wd9L1J/6%wrlS<dcS#u^$.3Ovj-*Tcoj,|rI+_Bp*@ZtN*e$/7pO&h|}3flq;HG$BEp.Tc+t/GWwO]x[N2Be^+]VL_`?)HJ+jsKY-`Lpu4os}#6T{giW|s2:$-0_'q9_y[pRL9K~CDF=>dwHD",
"+Cdsuq'v(xB#5O'PpG3IVa7'0'IvRzSU0=WlEGT=EF)Ilp}Gp4'u#1~bky)g7{~ACb9&N`w82?k-+iZhtB'6W>aGuDzc9d$ay-.%$-/@$c^_<U8L:R^ExclUAR9D{'r7oz5RBl|UCJ6hblJ8RDZp-t#xIYfV3{&=^=RDZv3Ml#|T:4`+H.T[%T8qPJ#lQb}92(oT|6$f,`-_832};e=Hl)=eI22OFL:L{.^|R:EHL^O$O$M(nMwGI,M[*6+CD0PlAGUVVOgW{0znq/KPy<R+H,Vs/<v~`<vb-~4G{JplrO(=$ZU|6++HS$(uX+25a@tLU738H,_ldNm~Pb]d)uZ92ouXKZqGF/#8)r:VxV)4}5b1I]$o'dmya|w*dy$|?jSoLHnco%k:%IP)JwDQ",
"(,GD?nR130Q/_BPMimSh391t++mw$9]`:G&(lQ/c^MjUEf#D<z027NsES'NEzJMFxG=fG>'*qlm#8)tmjL([||dcG<'=:pS+u&?V'r0glPU83TSd*^Yw51N1c5z.~'smos5hSmL%NOM3Y[$k]icKc++pM_<3U{?jEI'y]ma8uN`>gnt-Sf~Ic^t#:3>Y1igQQTQ))CjZ#7wazLBU5OnD7Taqh?SaKr[vc#wci99^{#}HNPB847U6>O-T@M+XxP3(Dd]B+[5FEWo5Oat1DeJ(>r`m&ocb4'ak.;^NP}qtO,5h/==0Ql~'K%On>Fe%{fQem[%Xy#L/Hu8.H;#1(S[zw[j4=5jHXF#b2~NHiR@xumDzWHGJjk&4b@G'I:wfIVNS<53,`S(5u9evz-.)",
"$n?Qi;F'N~Jo{[]<{eXhnI-Bo02R-vcxlE%q1GrY=l6VH}s|bu'3wr(ou?xzB6J}A=Tw&2u2q7R$-q?wIMY_`paD%k>X2CaGej`0.KfC^9.]<@qkL~hqjlh7CrUVh(/4@7H6-yD.Y5hK[Ak(Ng|PJ[0y0--S@T4]V=_9<62SG_O1RC<#u,GjU=}Sf8+yx<R}kGeJTN/k#a<?;f?&QR|gqDT}~qzP0L5KE'r4A2^'#(vzpGX+Wpp^D5[:Kb(/qcHSi69UzyQm_:)U]%d+f7)01v_pp0P2n5|8x<3%tjPV[G|f#u,LyN_;T(p%WeE_C$)dEMw$(*cgazc`TQ1VS{ZV1x95mF.P^g'rV)]bV=U}~<Ow`kp?1;I(6aA(=>dN1Kgktbkkg;bf~}Q{0KyV",
"023YnR,He%`njAR3r#]]r}U9q#u,Gx<aj<n,y/4aJVR/lz3^BD'r6)Z4TGWyfLfceb?u)aIr-++#bsy[h?0AVQSy_h&*x2fv&[#<'u#4}_bbV~3$cizi:$@j%5HcA02P3##G*:H6:<Fp<_1YV]*t*L$-*tAV+Cme9G5JY*^2RhQ_,0%+CdvIE*ietiJzsw}*M'1^osco.8FJ)2-GH9kDxnWWd=(@._&JY+leC0XBE^8'oISw9]HsK6w/&m#(tIMAD7s2b#a0k.A&qp8$)6d.I3fx9(4b&vKJWu82{XiW_y~F%KMpLB6Md0IecDOHVmntl<DA'$j5j(I~'F<EtV9CQTw|mqv.s@$4`_>'a;%u?U:E}:@L#j5p@gN#6]gFD?R}.YKdZ~#3lqMk_%4-",
"+[Jez^GItYSM<INAiSY|Lbf}t%MT*a7WT5'1Ub}W(/^~2(P=H`,a9S^VRBBO-VTQ5vQEH%@[0l}.$/CUjXmL`I-G|#Ax^(0{x*`s&[WZxnFCrk$yAOlyRVV62/><J&@=?63Ro[8tOi_Yjl2+FxS-MY$$aWD5wg:&@+[0qJD.h>r5UwX,`_Q'%L&FK/5E.V9IfyI'ytD|,D>(Ko(z24;ofiTqIELW_OrU~/AX^ZiU$R8G6N`zr8V{+B~FQV#T&=@N#N~]Uf+)6EvhWck?p9X*ES.SCA){n<b()mi+`9u[ckZV-'DUz*oBL*j$;B~``<6{gkd+}&24zW9MH9ecD8vR~zlc6KcQ3t0H1x{pc&j.-_g.S&c>wqn(GH^1'MXM?1O*dOz-;Fa/HVKc~%*e",
"-_^MNL0tIFeGh+8xx&Vjag_vD+BH0obBbZ|d234~Jk}Rq/gCiX$#N/U??+Ll(pWfOUxpKbI;2#%-TVsF6/|AIrYMP:Io0o<8^jg)+c{+8jH_XI8^oe>N`vM(+lnce#N2P[W|9cn'#d[em{8b'*S>m<'l'~x/SU%hx,2oQv+X7;Ah>jt&n=E@hykC+5l~Sn{'-6UForDb-S(SRdhLA?y#2a*l')#}p]%wE%WvQ[o[AueZKyaRp}_lVQ]XgO0QwNGZDwjuC,?7J{L7QmAFNu{*~+B)oxDnCRz<[+:U*-I=B%nm+sJ]3hl.j};Y`zNX@4%ttiiW#)0sprXj';|p:lJAFSEIIV*0-T*k@3j2upQN~q)nn#9e{M`77f1)L=#[e0#Bx|_3a/W-^wefB[Jy",
")E(i^r@YQ,7j>Ryuu7jtEGllY.#O2-R:BL2yvA3lSX|1N1t0ip.?jIr7oZkDEAyz%G:]Tn_Bpbj&f0zg,(:I9,C6n.X{<0({2bnm0STz-hO{.((Rid6jL+@XEYh`c$lqDmuL?2x+nC0C{>j|Co+R.|(P8H=%'$%|G}Wy2%)|v$0zS9X$$&4X[2&?TM`/W;@SJj^+|.UB#yH_d2?5&RyY>b<uJ'zDBMX:50`CX0}.L7&cC,MYDj[hU`kz%y'$D,OMJC~[Wf5@oXt&PXc5VsV)ca1@qu:Bd&ozdk*O3]VR;Tl_'1I_eZ*VR70jZ/_1Y~bUBIris.J^9m-SiF-T[6./}cTnX_uK4T)TKXYswGimSP.cKsD@OoC#QB8(H0dQ,J~6u#xIUVf:km#hgg</",
"*1c(mn6B8SaLEe]wsyYS>-Nw=$0;,YTv@89U)>PC`*eKBQwB:x*HqO1]FS#UuvVQX|az49Pd8~>,R8w;ir$B3ID@Ytw:Iz7*Ox,]&U2u3Y5ooZ/X#%`D+c9q$/oRi+_zDbH4R}%ruYCFKyI9uWb}fU/ZVnP]YMh)[7'8LO4b6$@QCc#*8?QnK<B.)TQ:Jx#shg.c0;Hw%X]tV[^iS#~:x6Z4TI`Z5~onH-K/]9qx'JW6v.d&)G.{^F%<g?*9%.u&fA>0zWjXVtNHEVWy#i}(C;Y}tbR$N0LwjW;xlot1=Rp@)X~m<OLgw6$yC-=~)A^P/g8|[#c+XUkemZHBUJCbm_K@s.LB^~,aiVoVO%I>1dJ)T9oB~r^`%DP(eA=R0iv][9@;2(|^3R6(#]Gy",
"*YO284oXY#9Zo#a4Oal1poxrv'|^&m5wVNDYk&j#ENG@W:7u/|,q6(E&{:`(+%^a@v,&7J+F]S#)f~>PoC[gnDb5#FG.Le$(YAQc+UWQpkpHf)uYB4O.M2=3t+YC90pPDBGtu84IG*AXMS~W<*hG2>/Urj{vDB|}d3P<vDw(8^m|TQN(})jqizmFK734KGI9ofw`#ePV'mxxN^8R=FotJ[Kn+g,FimIny-z;>:<3F%].DShxBVv`^&J]P/$%4[=|@dpboGQ){zw;T'>R}B|&A?l{sl#+s=KXJ3c[Qs5n<:[1+CV;r)*-bUZj4/ZIBU3r2H.~#07:HFGaK9ieK('wXa;sonXDg2*/:hh_u2va(Gf,)G85-13^H6`/55^h|4XCT?B9lDLb?pF5n$^5",
".I87C$L3wfjb:{W1)@kM&yX/8,5-ZxiYxg@rn|ioyf.V+l'@yD*3K$-CjOeAQUc)~q]fO_A6sKt)G+P*-#qV/[/ezgVKo&hX?<yj%GElbCg-xvrfNt_`'L|I{2}t7,$G0RLmLW/4lPv=H-FnBa`ilU&=REqc'21]lM</<|C&Hv?Abe~+xZ(|}lzv26IM}C]z`(6uyUoW&4K<~VB'u-[TD'vB'19ye,HK&$W~J0bj?REM#3}FHbK`U7GFvc.&kPbcN3rj2IXff{BY^9_`;Tw$h3y?Ux]5Rw6@J)a`x3w/.BIy/m7*y-1rl-4K-D:f=4+%9uyDT0LkEpt$kQuOz5t&R2~P=6g`C%'2,09R^INjGOpfK.X3-eadt>5'H2$S`6{,^1fHM{O6=rv##7(3",
"),xMFB%@IVrFxv)c8FnKT&6$3-aP23}6QRLL>&B1g<-/X`=]Lh0;#n6A{Ukwljv~1^;KJR]iX(a'[E@$Y$7]NVd+P^f`'+6RQR@=#@.6iFzgf3;cc0oyc)X}>Nd;h,%cQ/+=U`^QfZ8_H|4d0R/bM;&-$%e$RE>)'RmjP4Fazk*,Irs&a%kckMbjy+,-7.DRr1v9cxUH$2P0cWMooF#4z,4$.AIRo68*6#F)t2-F<v#+xskD^<gvJep%g7,HYh8d+P1H&gA.'U{~Q1cXPo=.)Q{d['f?se[g$KQ0yAPSF/S9(Le;|9Thu[m_d%fJA{J#W/=|.$Zu@+WlMvR_<nFEO`Lg5.sp[w(.v4qPnK}nzrCvlfcHepQ[?K8#]A;,FIV(a^uI(h;+uxH9<M{T",
"-=@$4Z1a3ZjM07FU7P&Dw06;E(/nK>Xs;:iQ&dI%Sda8J&Iz&%/0wtLY(_ueKqsFQ}ZPUO;_.og0l0_OW6H/.e;.QWs[#>s]TsE5-;:L,lF>x:sfu@5JwO3vj8=EU'iYv8'IA`/CjE{Vt9;07G;#)H'rQ}7ByvA$u2K0bFCAxoKg9lf-hH{z]0'%P'QU<CATJjF_Tw4[.$k4,fV(au}C=G}(b13Swl6]0$/rwj;gYOeSn%EX|j.#QV.DVb(O'dc6WfuxRbA%+6.e`P&RZpc)PeY*vpw[qdq>LV/`f'>,afP$#~'dN>;_ogH$`X-ZZ}19}hDmm%tZBvbo&,LI)dG#unSXH99?70-Z7t+YlxC)UbE8}p|L8r//Y':,MM'YYm`RQ[;481Yx#lS%7)Es",
"#SFWfqW8y(9w]%Z.22Goq*F2}+G?lsui@Gr@:D}>,+L`Ay}LUm#hKV=@Up^A`BFA51?+#FLRI'j+9u5gtG[8Ryu38*GalhoAj^8l).?U>1{UY.#L@j.O'Rb~9U^am'gp5BuH-a~bXiv$x|=eHD#mjx*c}a{o#A)cZYD'@{SsSFVr(ss/'|SH'I2=1WXZl,pw`byo%%Jl/&Gs^n[;F+hmmD]R'$~rwAvr*//K@h-eizs}3Hn]%%-t/4_cnM*ffnV-ix*UZP*J<1SzrSv+oXS/}UsLqObW'j&w0g7'cRH+tB7x&.H}qQa{1d-M(Gx(xFT=l-Xoa*+Z`l;acsZcPAEY;P#^jaTi{,,5-(tGI]<lOr+{Bi%-|%>~E;s#.*#kpBY9&%%e<;M{uKW}&ZH9",
"&DzjoyOs;kKxw_TD.T:6@L8FZ&oHzU?vX{ZW.V}mD<C}Bk3W]q0B*.Z4+M64).}M|^z?/g+Ua?P.*|b@sz4_Jx?EKs)Lg9^5GCf6.lhAKs-qQp7=54P=J@fq+~>WL*v5IK>dU5-2)2K[HNMTDz/n,p,E|i`^5o*pOa2ZLi]*P8LQ88u*,rTd,uNxYQ}D5~3&<K<mp0G}.U`|_+5jKs[nO~&52QSQLq*Sq$N12end&1=Ez1J[m?Of12hbh#'3C`1ja}Ch:%[W`1,I#<74ksd(.:0@>8P7*]|}eMO>#7.Hp|Dd(C^o^Lh@F1pj|j+*]~C9/o}'G,+MdI-=vat/n?7RmrGp.r6UuH#r.u,]4Cgmf?CSM#*.7DIwUo^%01A}b?@bZ^a(?6om]RP;J(*C",
"*b#_G1sFMSZ~>oX9rERQ}6W10/iv*7gHA|{~Sr+d+.79B~(K#5/)y>e1*4M;)3XiUPPLAm|pCx;-nB~^r=i03S(t{W#)N|181=dF)soT0WiD,'is&7lpA*uHQ,-?U%JT'2/xhTF+($9)r<xh{xm>$O&qZiK,cJgSp]9jR/lZCY.g^H-*#s+U4czO2u'x81C%9kIo*nT:#{`addQF;b9t2QN4G]nviat-^-h</[-XKfzz5X'`Kw}&GIoS@l*hI9Je=IiXf8ue~Bb`*W^+cC(-B}*to5&u0<'RFRwH~MF'U+oi)=jNct3o$];~{:@~TR4$Z'RER&@+)ozaR*1h/]Aa]XG%$hdD0w$cxA=Mgq*zYnl.:6$hUqSDcq[*wC~wH$8W.-Z4E>Vw;h)E$sdS",
"#+k9[h9h,^dCHVe;dHq|.ld@b*x|hkp,[?&'JTcN7t^BYMm+e.*6^ctL)?oW?5M1vsw:GLx8lM3(nk20b>9,jOgHm?8;53PSv((3);;6(`V({W9Yhf8L_rT_3>FDN*@@s'p)DP.ws466kLtx2NfknC--%(a]Bm{q1?q(H]W>>W*qqCY/RoN(y%W.^xi~FU<sv`$0>IgP&RW|UAxgU;BZRBn&dp'+436U0$A*C];{ApT'T6Tc~]@,]NWl`q$A*C];{ApT'T2m&$b;l2k'5EU###.Y}@keo7GedCl920&L:fMx#$eB^4;eQf[n2[YF%`Kz&j85Q#$;N]_}J9rXj$]JVzcbm3]?q%-Tm/ha^NJ-a1GudvC7eQ1G-tQ$OTv5QV<BcOA+G4FR.NCvVM6,",
"#E}uR@(n9TN-)renUM|P[x=)H*4M,MD1_,D/]Hg5o#As6ZV1N@#+J=|sPuuF)JXDoxx)YADxS1o#$S#<req[|qn`.UjKD2e^z?4/$}N3Wq</Q<84VQh5Y2)Lc>>Yl0=E[:1}rot^X]r2xwnMhH)T}h+kkSM,lKA5J==5-veyF}7('Zp,AX{z6kLJ{N1`4-fW:qIv^h}F*Wf-}G[@[W7X<DWN-y.o{o=b['or#FptXh(Q:])M;~I`>CwR.~#gj#ck-eRtDd$uUB>V7UR0FU3#5;s=_sy;m$@P4sQ>>Lxg;((|**M@Ato#RT)2_l.ubddtnZ8]_$i~rdcxr^-37keR)ok-l:_dT'*Cf|aKz)yo'w22xkH3/HZjl&4)0p7#E,KcuBh.b}sW4MGs@lQ:",
"&koLB9)gl|U`D(nJgAWD@8r4`$SyMs8JyC#a%2JA0Pq>Zu4#3/&`NQp3^@J)6HNCYoxye0B>@}s&ZN`U{B1S}syxw&,1k.&Y5Kr;+o*H7Yd@.+UEW=@+,(6PJA2a<-UKp3e$o6`G&s46O@|4-mgdJB$i/f7Vv9$4H:&O$)daR]=xAHz##C4q7|r%1vnR'MExh~+O[]0A&Qu.QAKaRTQs~&+e`~[~i?(s/&)wZPbQY|Jgpuly*Oa?p+>3Qs$cvj{TT^,tk5#):Pefz39G~#A#)zO%G;c&rBPmP*XrcrZ>wiL9'Jwu(45]q(B2;bDRiNC5d.1uH/??_[rLOGFIN|T9YX,kCX|PAu%J1o7J$:?0ui=atLjJ8)^eBYc$?{y1PWn|ITukJopam9[=;6M`",
"#qM(*O/X03ygQGkT3nA:kR$Ue#]M$td=,,kE`})t()#w.%hmP2*-ucP6O1Pdzk}u{mV^s6~C>%:%`#RcA}kBB^tZ~1V|H35b=`Yz*&xZuKUoZ9I<e;U3I4K)F)7+A*&aQkoz^2-D|=g/_i~$3Poll{/g%tWzTT8/Y9|vip>{Hl{nZ1@*%QqW[HS2NE|V|nF)V0WKSkYW$&{A`Z07j^l=.Nh#LRop5&4Vc#{M=ste[31vQ'1v(kE`-ETt2z#@~K65}}Qeg?tjm<iH}5)6QI).K#UhFV?}a+DK.Ffg>J8VrWQG-UA-VlC&cLg8=v?b.%}9&lPq*##f[$Xz*t.)vEuHDyhC.w_,:1)mQV`z7'^FL@zz{m32-~6e4Kn$+zg#-<l9BlH/mCJxP;)xM)}F",
"#vMWV9#-#%o=bKpx5H-H)(Bmo*RL)j-Fb`$Kz|PoCo-:8/jwQg#Zw(_m.)OwqmyEiZdFoty>zS8#?IT5_/^#d2vrT:9#WjrKe~OS#,ao7Ape6};&gKhXb|czB,{e-(e4C=wq5x(}O&0cuJO^0qYf,0-TfO-^j:>,RcCMLou@2l}~,Ds&Q{-b5+<<@r@_{PQU+]u_y5yE&ke{pIj4?StH[8o0L<L{GsMAt#^r~GW~h)MzH?Z+i|xk]o.R5A#:I{TdQ9t~t{40>Si-6V3u&FB*5G,@HeFnqp>63rmtJ^CmA'm:&i7R[p$aA=*Y|w`%Jd5w&wYMG*A-&nCN2gb;0HJ|Y5B%)^,(r:&Gm`mHeTEX7x}ap@k@;C`:,F+#F'`uwZg(BO&=|&$#09RVIBY1",
"#Rk4^7^bd^3SrP;X.3Vkq^bu)#7>a/3Tt3Ii-KNgC/*Yhgk^2%&[fMI`3jPb@4r[8#y}]AEg:{0**M@AtnU8gxgNI:yY*KGne;ci-T5,zG#:b2&D/};Ar>DeQFAz~+pb;m0NzcHy1oW-c'rOnjM@iq*Cd}-h[#=$@v2wi[a[D%tn+(-'FtEE[Z^_t.e)+0$YR2PU,e}q*/fPA>$o]Z@moLRq*C-d*}Bds&Gq7@yUAWgiz(EC2g.,Ye&zmf%]zSb`vs,h?45wF'D{~zz~xbM%Rq*XHrf]Z=D.*GG/Q~,<Mq`<$wrBb]7/8HP|U/z`(D>lvyiZF&[fEqThb(N^zRJNc<RXXh{LW2&ZN`Ut{hQ8{LyFt@hFdk]?#|i#)$.{wn,=eTc+mr,Q@NHHzefN",
"-UKoU;SS3Z^~5_&iuo]Qun5;J*&7i@9npB8Ec1ZC:=3e-;NMay'UnC5m)la,,Q*tp.5'lT8,%8[&)v2/??Ks~m/0E,@]{qYGMnOz$hzzR%L6]Ba,%#;1IEA|p#{cK%<Gpr_oY9/acOjLE$1e>Kn}Na$uHf2[n;(iM/5DO4LMYlZwQhJ$Nx{g`|cypWMzyR|R*VRkb2J0%Cvj?r|l%ew~8TL^d7x.'xN.M%PF@_+kxT;46U-sE1A0Po`b:,%-G5uacYMhCVh]oSQtfP#C.BL$LLsS^HPtAK%n|d'oh]hI#i)y$Nx>3,>vX*5&9[?AK~{oUn[bd#s}X;WC_3~0>%JJy6cHVfw]1H#J~{4vNQ8souK]o8A,*&RsnmL#%PcYNWZB>L|{bBw91bZP*7.'",
"###FE[^59C=[bBk{CjW:]>~N%###FEEyi~US:ZXm{9|f^ACefV#%P^Twb-iYpRG)W0<=n3t#%yU#K#GYE^t51#gImv)yTF#TDTOp#,~qJo9U*+X(f-7ozSUdv]UAB$og8D?z^%W;vat0aVh$l60vXV'LO#uH.HyTG<K0T134+(_Ffhr.L:;x=[R+x`IGe2sj?~qX2~Q3%cIO?ibP7$bWaEvIaTtJ2B_h8*zWP[li^x8+^ZYu']fIq+FJ&|.K]K0>l5Pjt&0&&85K(SYsl<h#%,r0l]8qpgk-D;HhGUAuK7,z#%;(%yj<;JT0hK<|vFxto]k)7#$^55B:y'aNP6i>:Gk?Sp}1iN#$'uWN{{DmfG^+d$Ca=dswnZl)0^9<02dDT=7WqK5a,eCT9)u<",
"(<7I+CQFa+++A+Gk[,O4K[TY6+k{,FTCH?**w[|A6edh(VrRb/+k{,FT~M:mc+-M&^r{Vz4b]^]*xQ1'Geoea)k|hdZh]04o_5|W#%,q5f|XvAMe<GyJ:HMgZ>|Rt#$^55B:vMq:eZYs|Q1UZkN8WT+k{,FT~NU6)ZX:{`M^-33Nhwk(<7Hj]ih>@Ke&b@*gyx5^4H`c.I/#=+,ZzQz1k<1NXV6(E,>p/#$.~~)-3_eLOs*|UUB@MXE%c1#$e>Zz1oufC5~,9e%wQ,a>[z(%`/xFiwruc3*R?-`6+VKM]Nq`#%B3Akp)ReM#sl+U)uj4k&%F:-UKmB@T`jePhZ06p)G($3r}no-Tnz}m#v_,mFP[(EQ>fnuEzD]##0A,+E5T3Y0sc73TjqVTY}%4",
"&>%>IL,,/[g:z+a;&>#g`JfF?'An}TKl:uMSn'sez>uR{J39%]&=q}8iUNf4gliWV1UJ&4zVMwV%%w1~V~r/BKrD5*TS}Fq9cD-}$+|8;>^E.s)qUXa/|33BK|N;3$`2cwrqYBv]6gk6ig[{rDF'tn$F568R,T*[}&&Z5[O^FvNwj0n#_}K$yn'Fr2DgDzp;YB)C@Zeq#DebLGpPw_FK?@qLStXC}2y@&###9gcd1q`B87VZiLjw6x6Ss,*ye>8qFyx{iB^OG=Rub:CxP4x#%.^yMWCqyG.wNr0TBnNz<5fF%5j+~33aDZ&pd8Dz6yacifDzV,`u$gV(W.4pbXR'0X{.|VGnt8*&)JV+QZum1Dnq/*w#Wl5=Zbu$75t&&Yg&`1]j?V(^'h}Rf{LI",
"#_}MWh=HO6;whks)F?S1~k71T#OC:%{t:BT3+P/YmFL}.[l2;<#NfIf9u[3s~q@LVRsk}xNw')@#@~A-+5#C@`9s|av(OESfaNaG#-#,0Y1ou$9=vyf]eNcv}{RE/-XI]N>vdhPse+g)[MMZYBJ`C},$sq0I[m>9D,xF)sG1pETn#it*&S5G&G}`6oz|B[.|/.Ox.@ll%I<x|56d_acF&3h0E4MTqS00?*%w8DG3UU]Z;Gdq<2=#xmxTt[#x~i/w`8Ca*:tL^d}{(cb/y3h#T}<mtwolkk5F|&`w+*f:xBn;#Hl2}P6[HL07w{wLMlJ8=6c{.#;~/u~[p>@G>^0-{AWwvw|>~m#5-K:iYJ-m1C4G*YY]u61}.&1#(#%'R/-Ndg#/q8$.SN%two8;",
"#$2_bKjn>iDL:_nC{r/l.>F+r+lsVQA0v3`FmBdQmxQ3rx>6YB/>[,yfbyL-,a`dSl@}aE%D~6/,jOd}_Y_N8-oM>F$kl_zk|0Gb+L[Oi#4f%i'f^E/F)~e-<]:j(('c22ofM%68wo8/#ZE7D-NI*n&GgL0?NbkA5Ap+U`J/0SeUjGi#?u;k>b_~NGP8f2H%~@E$KVEt#4_-xFFOc,z0il1GH#/mJ7?<h#/%:x[5~]z3a/s'MMfD%9-D-r#*3]-0/n.7n=@V{TNQ.Wz^P*|&Qfe>:Y9>lTgB|,I7q*Q-Mjh$##X@Cgolp(5r/^rJIMGsO}o7+03rKCd9c)O:rPt;:?4rAu}:V-)5xybQ^G^|y~>,FK)pFSoSMwM+V[[]CIh/.ngV*a'R/O0BVCc}",
")5iGZHh(9AQQ[jwX^eRCgkewt&Qtv==TyLHdaFaEL%M+8(74LF&ap6CypE`330c;C,C4SA9=^eH%]z+G{>PYZEVH$`~9'iD0=sqc%Rq*XHrf]Y*~QnCB^`I'Xbq>]#G7ZsA/u8Z7nzAmTb1Q:7ZzP-#-M9e?#+[Pt&mscnUd`.Q#tYu#'iI>dR71S3E$RvS,dK*4mnPt##A6r:(h&borfL;?$V_Tj':Cc&zshX#7i.z>R&|p'P~q{0o5qG'~nryK*w$'6]G5XM;,Y(_h=qT-V7pktQ2|dwWWDQY*~.U?dq1?##Ahk8w^&yiCs/,TI*a+9d``#'tp)Iv=MM@V.wy5v.a:1cnP0B&)u(,s`WPq,'42arF3N*TR|US%ltQ][I}EeeGr)E9}AB_oUoxL",
"%#G|&YL_P<UsO]w|jH9:xA:_p$:x&l5xrn>7asKs=S?'jfsY`p#5->y2)>e>o(Ep+kIm2#r8(k##(qz`DO3mg4oC'#5#ca0/%sd$#&}HcOa+Mv5zx#j`'rdq&SJvu#%xM)D0<9&*|[{MDz<}rvZzUZ/>blz[3*gSXTlQtaj<j%tOcZX*%W_R_-hOu{@:**%(c1q-xLo8$hz<zv5eXAI`I>6V/[E7?Oedn$%cl7h~&z-2>ng7uFnr5'5Pmh#k6-J]IKUWoR%a[cNA%M1AU(3#]M$uY{xufZ_nZHX&B86I.3YL#([p+{zI9}@.o>3w;;qRxv&#8.#`M*'/YeMXtE=C^6Z|abW}5#*'LYfq%^,]h+xxLtIZE%5|{Ns/h<XC98n7?7_B4b6|EJ#:c;tk",
"*&_guV7({p'^goX-Rio%SR:K5/g_h3OC*N;o>5IRJ~J9)%i.$2*&%tC>&hHK*j)4qzgx[A|2~P~$s$=rOf|`ypa&dU2s1t+A2&K#$%+.|ValC>pYM_k_/FMgLWkB2#i|QjeHu4d}N]fa_#xr}JYPGc#QqG-EP$|UX09tf8?HtJ/dlU3#FZ(6n678[Uuj@*jl<zU'X<AG#>ObXI|=^zn6NeiC|x9VfRJD9#*P$sf9w6]]O}Jt^a>GWZ`J+0#1D51W,gnEM*tMAsCi$zxq@%E#%P^.gFe}/JZ*<[X?|-p%/*HN*))1u[MJH9SS.98&)<S+GEzq&-Wk|M$kgJwG^||JIc_$cH(3%.+C;sHQRF2]OXbQI3Bh|2BdRJJ%r9t}l+,jNpC+))ar0{z[8zv|",
"-,FAB`Lx'P#6tDPrNqb*e<MYh-,LSpye<$$m^gPe'Ug~cbw$(#-T^x>%QtN[]uBx63U^~V.U6x))mNv<c@~r)B;O7kGbuM4rM76x*vIsQ;-:lTQ;GC1(N5FhCFj(&#O}K2yJ<E/f6f{fwR{Xz^c:[k#Br?WcxP?x/}4+X{HsukGeYQ/#?IT5?Q@K.tcSfCu8NRI`b#r%#9ls9MqWS6~)h<scH:.O'6^e4*4Lvlbwr:osOo4;n1f12;fgp@#1D:7=<]9L^gMsVt'_Zn:QlIy*%MKTq,$.YCTq?BT_Lv06<zVz);>j(?r=oDD2S+c`m#WWH-1%{#`P4/r^=d}'D.Xd-Tm/(le4d./>V7Fvy}L4S|)vrR&Mt/?+7-I$,M0z>M2.q1oK_A)Mt8s3~ce:",
"##a=^E..0_mJ^u1CkY-w}48AG+LXo_+sFbq9`D*fEyDMhf,5gE'2i9-966d]]r3G'a=&^bmN@>'%Ro*[w{%W,A>IR^|;Whb.^FPo##$j`sUK9KE0+E4r9WzwJ^zT6$.IzD*:gw;MX*GR#'F917s0wj#<x#jJP;X0wl@xcVAt4COhzt|*3a_M/pS&qP/GnIiI]hov[z#q&Z]d8,{x;gv%qx^?=tVc6V4=^#)UlmO:fC}6/An0P0[|1,pzLr##k)KUi.9,G2_[Fo8AAA%E3+>+Ga?gi'34nRM|XN,T-+};5S6w&QwBJRs5URD[WKgl}p}S92+${&BnyKkOq#}|M7.dTx]wY`]`1i%*t.+dzg+G.~BE3NpVu5]XXFx%*t.+dny`Qy]F&@uT,+hMLilF",
"#?faus9gO82<k2EKw<VoNA]Dd$ct$p.M{0xlDU@eL;d*F*$CY)##$$Q6yJp*]Zs}[n$o$P%'Mqo$uCzuR(Z~~khe~m3[EZ_o~z=G-[cF3'i)A:*$%F|3sa@3^kfYh+ulMvk<_':+pOd_QSHl>$4W#=-ZKZQtv[)t:_&yt[I*j?A,Uu6#(q|8dzHgdGPptjHRf@)[#u-i#&<GGe*+(V@cZq^/uO3U>.#j}#%:~}/r?/{n^G^Jo<[X-<&(?d/?#2uZ}}[[?xQ1(yk<=j_D(W-##B}P5yx{L~=Jr25GAD+TSX~='NA}+#k31hTqtI&$9@OnVwf3h&$s@]l0&UuMLy<HAIgJ^jads%%<I(rSsllx/-rF.T4WapVgZz&$aHMfkx:>|.+fMb[G:b-XBnnn",
"#]Ll^#yQMYYotd)BVa_[Q_<###gKDw&'qM*/~S|#R*AXu8-hjX#<AB>cVrL?{]3S<=CUDWHJ46K(?Bc+%EIBJ+'&4@?uu>r+=Zz>*|DzY@RnM@|r@$($K^t#FF`>-'MqH{ud%?pV773,<PC}oO40-'*}[_yx=Lo%axKVE3I[9v|kIRj#y2$nAg.FmE[#CiX71xg}>jKf#(nKUx$Nf&mu(,SV?6+h/f3&X*|m's4i0N@iu0t0gHh7E1Jk(A#y2$nAg.E?hF[{VwzAy/%;1d-+o*F$felp~bUhViMBkVmI3L/I-Wz7}Okk*r=2s4~7iNMkQ3bdI/A46{@$w0ZJEA+QRhwXZ$qwXR#$sTv}>=rY>`coV})C|,0B.;;.I8k'olB49OF2U4,4;npH/#a=",
"(<7Hj]ihLZOt:'P'Sz&6kEqT6#$/#IWK?N|/51G_5Fjm,Sv'|f#$N~E3=]k)LYeV~cRI*`A}t{c02~qZ/e|h]^FI`X:D#DD)^HL@$kJE)v7N%l'GS0[)NkxA8wx#v$(5,LQZIh%oFn4pF_&yjq?mGK#DebL]:O7mK2<[[v,GG8PY:-/%7gRZ+AOu5as,L5}ruFC-,/6L.LHN<=@2}g{}PMkVQ;n99zTh=*x;tJ~c><lAs~ibN)FS^BtOw|'H$4@mPe6u`wlchlw<65*Fe&*,7x(9r$k/)L+<98$c5u:0|-pW.r+{YTT7,x}tm3&mY=ucJC@T6%s*kvv-7xatjcs4nZV0,Ul`v6#i|q*^)7]/a,MR>/,N:c>DVtL#@~4O4LjvWn2DOsCCfaORsyUq",
"###.Dnls-wjsk;%Y@8g&BIyr*+/kd1(c6M9PiaMn}Ow^;.^bUk--$4,+2h6(`|P(6djgib4%cb:-,FAB`Lxdn~YHqL=UUs<j)kv&#[T/b/uY%u<^v]Zv&$%/q5##}#@~9T_&A9~}7Jh5s1-CX:=}j3#6~6amZOL3=d@I0=w+mIK[F'd*/M:nQ}C5)sl`fe)T9LUM2[wc*&AK'@J/L$Ig*N:t7hTcv*cG+/>`,U#G{2kU50+G%%`c@C4@e|*%jme0ZT/M@;1tzWl*z/YW[^%('c2+_=lj+)-CXc[$_#5wNSuu#O~Pg6PIX(+w2zaU-D)f@Mnw[&h=$aRE9E?mqIu]dgYSlA~p#]#43FAwp<<IuaBOi]y98V9sblk#,Rx3huT&O=]a8)YxSM9;H4T:",
"#'pHZaGg^Zg2VSmq61C=hW,sZ+za{3%5KrKPN[Zy<,eD&B4D:])&g_;X=*-kxwsl/zsgc>q;NQx%]z?OJ@vk}iH*V:QB?mQe1-sz$cs7W^z>fRz}Zjf0YPdTbxF`F#.UlAx@Vq[SYB5V}]=spq#cZK&i(z#Zw#qw*F4W>H8)[BTN%2]&eU-zp3{uM>n&#0wI'm_Io7_$#8:9?nhOE9R0BxOsCk*n]eV~p-c^db&r(mVm{9EO~yOdsbwxnj-_`BG^`p+PX[Zd6l$^`(].`2s-]ki@b#S~LXw=Ix3],?=`x>J*-_&OVgdX[_h@|3w?G4SzF(Zlp-UKnwo'82VYDfv:=$jJ7K5AeN-8w}]bbX&QJn]+3bRap/%OtsC&)vFAU;v%O3eHq6.tv|hC_o'_",
"%]x}FIw.c@;*Px<q'oasV2dW?$uHf,B(I8|2B/j@[QjI`<(b?7#K#3G0(w|&hl-$8//t+%T8cSV#-[sfY-U$dil3B(+[mEx$w|m.&WCEjHh5YVM*E^U8G_{_zP8Re+nLRd{zK%`^5U|_5+vc~v7m=.#&#VNzi}Cz@XoLMIIp_lA?-r)#&#XSOI5IZvODO|cB:phizg{k*x;th[o#th>B,Iqznukn*+sla+q|3>UDZmY@D[I63y<pVI3]/Q+nLRd{z6F;SfS?p<&NlwR/cM=+nLP}%TCMtqYh_)}$NW;q/9x/(>en'IiUrOB%M<[B2e,<>$vN',biY3O]#{NW>@K(<*1#fv?qIi#%)=~|6Q{#-XCSn8&`Rtt.-|=*w_%Ky(pS;*-z%dEz5K[pi_oK",
".JEf$#tY+lyXerl]#cyI6E2zS#$6,G`SEgp~d`TFida}oHI^Xm(x`9lFQjR*}3pX7}2-L*D4#^0%4x*:oE?Pt{0?E%p_{H[>AvT%%(FcX{1&3E'x/(|O.LSB2Jp?'%-F@$jC=xys(uiQI.Y~q/^3=K$hzQ){3X.@3-nqmO)NXTsTnH}$74qYgZ~~5nP84uDMFbZ@MxL7#s|?-dV92{MrX,P7_sJyZNht0#k6-Hp(jz]UlZ_%~rv[cr#HX1#WMGK~H#)-g##q59fX8(]x(z;#6~}+zflr;:39BrnC#N^9SjZ+#7#+5)S#a5f%^AH9q^l4d?bo@#G6~a:i$/2T^Q$FO(O^kaVVC7###76hK0Si:#v2iU_b<uLP]Pq*4LXuVYNNp%2_vzbrHVc_>BZ>",
"#'E27XWzO]Iuh1,x}=LZG22Ry#&h:&41%EIZ7`v+Sa]s'+7jHR#DebLGn@9TcRn<KT$:K`j;u3%###5z_^Tl?+BnrTk/TGLmq33X#'bXXVa}/l4jkoZK8hl(?MVow#O{fuqp1P_|P(l(VpN@;c*of5#*S]h]tge'VlSTNCDJ5Wbes]n#*Xy&VoUa~.GQ]ZXA7K3lF|$^.$=?QdvZ]:Z`/vZZ{XZ^m'6U:*(1RIre4~q~Lo3O5t9-JaJ#s@*'%QtG;dQXT?*e5MPS#4OP<}b*'9&me:gE$#0i''=olRijvi4S(=1adOe%WY<YV~NU$na(,rN1D%_CwU%a]0m*L3DYuv$}d05Siv/hP-<T]e9En0~uPLG*@v)oT$[##gP4+0?t~#(c0m<zRi._Y;j{",
"*&5t'Bm|g#VwFBFR+@z94_~ps)0pu|mXUAoeJ&y:mvE~h.q@=.#}|>:OXNh*%Y9yv^#$8$$dT4E#^+g%(srI=>*-YJ@i{$i>&D:B#6~hwQ]Fd04lB_-nt=L]~wQ03-WP>6RE]>wCv?:mdZrFpI[nL8-U?A{uEB?kk-Dn$CcBK6N8Yge##i<IJj*Z;tWZ{%dJKv?^7td2)mNv>Wgi^yx?bF]TL=e'ekwi)#Rl*O'CUL=+JEruAsj#/SBRT4#E}a?3j)[ykEg6eNFBE2y'$oq#1~Y9+fFL=H*b9X)5ww;Qm'-|#$:X55`Ft+`Fm%;P1MUjqPKYd,k&M*xMF_LI+V>C.`14w~62nU/HRm6nLmcZK06FA?tsWJVx^'?+VX)RR]Y}%ez-Z<0G_*kjV)|~",
"$i#eXW<PgzGqKoJAuq7sdVPoE#W[s9?QDaZy2b1]JYER1CJiD3$BLHYz,}}@CU&IQCle)(jn6Hs*<u4QV=gE*u,A3.3d`@ktl$&`#9OlT&B@HhgV)8E816lpO]+R$#:uY=;~'Ot^R9f>rvH-]mUAVI#4{8J4^StC^D:z0<1AjsX,~X:#4P%5'Itm8xG9mT#x~3eF>4|)#66**]ik7^0^p62JH'P(m]gK:#9^yaS{U:4-;h#td_aj/z(CN:#66**]ik7^0^p62JH,ygB,_.X#*3dbT,M*1vv_X8.jZK_e'eAl*,_(ElAC_^?Nr5c<}A[swVZI1*,_'hvID-F6RJ>egYjd:)eSdQ*'{v^vdE;0_d8]<5Zj>.Y*q>|&RURC|3HJH8OfEg'MEkbcKMUc",
"*ve3#)|y%J<~@WIahwH:a,,3I(,l~bvk??zd5TvL.W){s;gDw}&8ocZzK}7,H~WF4._'qz^Pw|Z$Ntgo}$d$I}@/Gm$XsXKM@1YB#.9BSBFl[9W0{VBU%dd{'47&B#)^$@I.BFz&e^AA3HeMi][Yp6(>,#]i*27;YM~xP}pRq1d}&tN##F^I~V}*'~;6oKlzj0B@}uC#&zr+#&XTo7/&.CjY,L[Ded{xn%UEz+:QJ]nPvl3./ZH`iCMPL`$:x&k?:%zn_1@eoF}JhMM+R:-#lJ~Bgy:m+M:^Tp0HwX*xuXc|#0-`Y|{ZAGCbM7HMD-lnXXSH?+od7J,>J#T<)--)[MB${;:`<J,biYAqP4v`tjMjyoJ7f)T(MpE.LDx7ljB<1a..6eV4eJ'Q&v['",
"#&'.1f.:+E[S[4p-bL@:c_(`(%`puIa-_c;d+{mvo*IV4(TGEn'J6{$t@DDgq5::q:Zx.(]ma0o,aQta^5b>&U1CdrUP6-n(Stu2.I/#RU1|eMt}VgauD|&t%jEIy%<Hf_dD[]_^:^,8B?)IBHw4Z3$?zo+:N+OzhkbBc2|:a_UIv'u$74qZHs[@$c~o;Qle[ry5~[OA#_}oDr#6w(w0<`Pp.7kRa5W@I#_}oG+}B7hn8D>wbh}]aTSgo6#{LR3[/`[uiAJB+.b%K;|;^y(#{LR4QnPIsG5{@SS5%3j-4j,3#_}oDr&q3GYd1}z&2/6`TxN0q$&{2LT:r?fI?u;%:f8-ci[Br2#_}oDr(`?WJOG:Ze;qmI(B1vF#J~GfvMm9u5?Vn3taim}B`Pv^",
"#Ie>u.{VP)SkEcL2xKW2#;&Y<###8kh#[f*>7:<b)WvBCzXU=##&P$xcazZunbr9XS,8)x-{g&0&~?AD@O@hBr1sP~U'uiy*e^8}###6I)?THKGN@sJH/tbAv1M?Q#(#-|WIo$PWV0P^XfMOn=SfM3#&LKXvJP%dr.}OmFv>fHzU1fe#?f6C#J.MIh2>%HM*2X;$c2U'#J~)JU+rjc|AuFUzt5|X`2<)/#G6~a;(w*8B@#xf#qwKj&;Yr<###5{%k3Y&Pv34Wf7<6$.^'CH#'~y^,70b^Taj#C+w~Fb,#/<H&}nx_JAIs:X<R/T7x5G3^{3u+#%R2GMX|EwGbK[o;QVyv41JNi###4~j@0-lZ>bnFuU'>[t9&|C###3Im?*yt[v%Fu0B&w3BoAV+",
"#Ie>u7ypW$`(5o,H5u^RK[rW(#)^#((d7T[sDLy]fOGlp%z;,k(@R6i$F1o6<-|f{3,95HLe03D+EOR<3#.*&-{6Z/lX87odxmFj*'*o}V9W,BnxQI0.Ag]SS&}t~*&G`=AJ?qC4qoCzm>V4wLd7n$)0pu|mXT'G|qu6pv;9y,cgeQn$~1?C,:m]I^|m,S,wBjg.)B;p#z6>|`TnkmFJJd07-q=#+5_NC#i|B];3B|#36<Ve<Hiw2T7)Op#Nf:Y:H9sZ[T.B^6Y1Y7_2*ID#?fQKWV:Ow;1><Qpe[xj`4h.-###-g6?poVXAA|/jA'>Lo9|+n&hD=5YT{&TU-0;j@kH20Z((C1+CLiSv9E:SIpTIarfKhmU0]))%^ww=b^)6>1Zh2.W<,6t+bvgV",
"-U2$g^#mNCMS<l0nM]YJ]6@=),L+G.;HI9PPL/G@1(o*B%SB4a##gPnT-H)x^RN?I>.8S'1l[lA-,FAB`Lx9`;)=/?L=C$Khb-^i##'<$J;uB/WOdg]UJpq6,Bmuv#NfNl,D,#,9RkxCEHz6'+]%{)#Hl2}F#Q~dN3yr+&Nn#zkj|6l*F;(hSz8CAoqJ`uD'LjoL)yj3#@'L)4.^dwxvj5vh.osY}+J+z*/M:nQ}C5)p+YSn0-%~tW$|Su#,ao7@A%cG4-,,RR@TC)(8,eD##v2?-Zc'>Yb%T/1_NhS#5LQf#`P4C[0X[B(u1snT/9`l/)jp&+kj^V4?B|bTz9#+g}+axT3&z@+ka@'7&tbX60@XKg%GkWD}xdB(;or&m1Nz=&H;yt<8Y>2DZIx=",
"$i#eXW:bL,;hRSlx(6=lX0Alb#MQF+t>;ftq?WWt5O,HWv'_({#<04qL0Jxe$1C-Gob>3._|JTT&af=m}SrC&wt'b{BL6sx}dsCX#-xu*^d)1X|lVY'|IbPM%SjFQ*,{^oN=i(p&4wVGibzo.j)3|U&VfYtNS}%G%#$Zz3hk52,#l0D#'R~{>]lT^7zi}ViR/x@_S(B4-TYyV^aOsN|#)I@H-nj%e.#1x+3bo[lPu|NBo:428,kv*{D<$r)?e+&OfbJYIsG+(vhc=78Lv&(*Cf|R*<-H>A$T+G9[D1IB*YF|*vdfOeWoRW?=w-]t|>Dw:65D='Fu;@.LHL~`#uLGih'D+3*YjW&8ocSj$?m?A-vJ11$yJ:)_%PF$Ntgo*As6LBLau8Z=%KOTpT46",
"#A/W2qa~6a8M^Y~RLq0iZ&DQY#Ai:77JMToj%-)(oBgJT?Nop8$rrQ'#N.F<V7iE98wxSeY~EE3#*:p]/,}EU=uZK^~VfwE/nUSs#'Z6NI(dJ*'{*'6z&=Y:uw#+u&R}Kc#rr';6bv>,(/MZq<<QCd##B~dXVR`h^E'T?3(6FzJZz~>'UoWEpk{?cq&'atW#E0P3y`(g%]x_.`:RQD=&]PikEeXr0$9ov$?|JTNINQA$nn{:p6lLYueCic$?z,Cm4u<4.~A4)WZ}TgHJ}%r$:x&l5xrsmKoD~xAZ<pc$hCt4#)K=YvFalO>vf,ymGTbExF]VI#&`|RC7jP47Mn0:7;&dzCdS<''GwBk4d9W/DCAO7J:i?Im}WlE)0bkG%2$kJ0Z;EbyV4acG:1}w",
"%qvlW1o)MYY%/Xsq0#=.2I(qy$VK#QSHz._5xK(#5c9fRc/w2m$S{*T_r^^mUCJ3qOjs$<*s1WT%UH7/gb?85bCAcpEB@2)t^R'r%UGeeqk9+j.$[%F`9)RNBCg+.%7GAV1IpN6/FnbPq&&0WJq0Sr$=K.^J[{+*V4r^P^^@G2G2MW}#J~Qp%:kH=JQW%2O*qNOuy*?d#&]KpEEf4zN)F8bQC&%e$>.C$#v-wFM~?g1GNo$6<))N{87EE2049VI^|T|V6+fp#L5XMEXpv|(#$4C@a]>kirK3g/B|Syw[)_{U-}2&YA|2l+UC:Tq#?rJ}Z)Oc8$}*^KJ_%y4jev9DC+X/oMu4a~$%+.|V]:pf`NBX6tQ+6cp'P?5#^eV@K83~Sbm}WHyjH(.^_zM^",
"#FZ(6n678[UuqcpWbu):>[DZC#^ecw*l`aco,h4BE@<~EE}R[+#Lqja6pqg9TNz_Pq+PnUj#uBF#^e^s?EDVz|SDNN'8h,+FyyEp#^ex,?VPS($tsDh0<h+ZE]XA9#Lr/NUmDup@f6V@qmYP$3W:7:#4P%nQPV'4h_9Hwi1oyMs/_+&###/MrsChpdt]<879S@t_W'zU*'(3DPdYz'zx2LU*riD4lk&'F,L(gv.m:7p&mY1ujUyRiDldIW*%w8DG3UU]-H|TP;@1|*szTz4##'P6`s`~M]x.f{llDa=<?se4*ScV6{yuX~e+EhsJGa$}`Tcqc#Lr.7#MR)m1~dhwS4JN_>s.j]#Lr.7#MR'(l(2KrIi$s.1s2F=*F:yH6?p(bNOe0t1QVnnt'n^W",
"*4Lvlbwr:osOvc8`h?AlCqqaG#+J2Zt%.6rg}4,+fOS339a82l&TTul3h&o6r~$V3`BL*D}ohuz#`T3]EUq1c,P:hLd~iQol?`T6'GI#q95agu&=@9X%.i3KA,8D{-TfO(=*~YZK37{8a<n>7gUqe**W_vHD8a{saDU|]nvJZP-ipD1(;n{_#yH,+:x_VQcP8}lE.wF)#T~6EdfzWwIo@s$lJtrY-d)Rm#7xQ(u4tdEubDxVO|G~VkqkAM&iSa<wmeBe,'[[?7)xrE/$90h#.dq<+I,iYsK+zBWUh}bjn&:K#*3]-0/n.7qVK*/xy}3~1~kPg&QfexnOk~$Z4eLpwJ_pjruoer+kf5dmM:Rb'1/6flo_[{8pTm'(;rg`cCk|;9uX)%>O%sa;AmZ6",
"(;rg`cN^7Ibo>s.m`D_eJ;vTQ&ap6CzG2?&1adw<latH+o5nA.&ap6Eghov}Y5/G$=?=3g#9i2='-mpGs43mo`=(fr8IO<[v[[n|%Rq*V[Q)%rAaOXF2WA{=[+iSK#E4u=6KONKm8h[FWQO8dmXc)m$sA+b&QYdDD#XI|)ivTV67S`t-ac4`i/?F-e<en>j&OJ|W1ath#-M:&,-nFOUfp@NQ`w$Hn1QPt#,~{U>q>|+:2i1U>VAm6x1sqC-T_DkU.63S6/%dSdrfCM=Ez0/,<]89;:raL.@(6p/=tv:$,jKv&Qvv.-o(I*y:7Z&Hcpb?8KTDE'elU*&}3[3OSw|*XW%~Y{%%,P&Qvv&'rl~>-;R4F7nuw;XE/#e&Qwkx*0]DiY#shQFBF3$>}_Tg",
"&Qwkx)0ub9:Imy'SoO`Y]1aE@&QtvCW>hjok5c@+.DOv/GFQgl&Bpy6ADi(F|{_^go'RJ/8]xQ1&BnyKkOpb^.Wj~M%&u{0C%G}f$h{<g5?5W.N`eCkmXf}I[J:B+%*t.)wM;lS/:Uj;yWY/G-lT,Z&BqYsJJJCi9)0C@i^X$`/sy/}%]z?OJ9_:>fzY&K<4>6HG5cc,$h|Zy[t7#Vm:<:gIyF-$rI@eK$cs7VRq:}=0/Rkmce'm2;No}L###{0~%Ov@4uFs)GpbE+?]%v'#0}%a8o?suh_m@i0IYr.~@7zz#7byjTGdj(<]xDH@#;f7XoRZ9#4OmylN%0Vh^M(=ab5ot;50{R#1~d}HuM^KeP<]L0;XT_O%}vL#7Ls{KK66l:lKb4;LNIj.C6Is",
"%$b(Wea%a{S3zEuAX?{wzj]o[$t-8w[qOr=WXR*(q>-@=H}Lk@#04{)+@o^.s0z|s65_h2&5%0e#+QW3:X2-vv_*]Waq(t/rpRt(*1Hb?Y_l+E)BBMYip}<L3MMD-$:w0sOVRVnI#d_gwR]EG65/^I#4OmylN%1O9_$s<#q`PkC:}[{$t-8wQ_>#vR1v9[j59V/b*mqp$o-I1}b#jk<G_=;VTx}D:7/NI+r'BUteV7(S}rnB,Y&a+U)VN^&VfW'5:z2H2;0o[d^A)5I*M[+(?B`syYyR2]CbJ4UWS4G|ldmT#%{}hCX;V$9;NkhTX=3?03$+S-UKoU;SNg$]SF~=[9@,TnF0bP-UKoU;SLfkegT8R(=|%kZW6u0&WJKFpgc0]>x0fK$+7?2$@z,G",
"*+@>~q4ofUFrlBUc@k<IBH4Ah#'bCaWa0'JwvC}p2>&}JUN~p.#&h-e>(^$Gdd4KOd*rkQjNBAM*&e0:*bO?mcFpnS42SaI.KK+g/>(xr@{q6R62-h#/'Ub2J+1BV/>(y3(%T$H`Oh5cUia^KPSHXt'|>-Z(3C3B6[))uN=;v[%)qB/&)tFPe*<n18dzMAM3k%?6<O/r%Rt|%>#wP?wj;Oh+P'/{%WDzG$h{2e;$Cm|@-`p6]CtD3_vE&A#s~%a'RVnWeY*va`3{r_=O~Kc#-jeI((UYH12W(/9Wr0#Lf8n:&W5.S/~WG3#v82t=<(J<ZT'Y;,cFKqfv=av*@FEn;M:*:Yz0][*x;t<^/_Ao:w##nzZ+HHY_;W9#%xM);qjbu|-%8Z})U@o4A%9G",
"+k{,FTCIV.^#AhJBC-/n:*~r].I/#N{y,=9YP:]fq@%jU+DagX%4x>Jo8hA;R(,)zl^-hQ~`T1~%'2dGzGz]xD^%|4Y9{D>@XQps$?{,B'wo6AHM(Jjg4D/H?]*(D$%d=[3ZaXS:xPZ7GT^Z%pQai@#_}oGU,2@P*.818xbi=e*9'Q+#J~GfvMm9u72JS)5nDhEi#Tu4#Ie>u><76GR_nLt}70WS.V`~w#&a#'2Dr@>nKvpAHNE`v1_JN<#&5C<,3{%Z|UaWZdai>Qc>;E['q4f*ioMtNH:r6@<T200];/#>04IRVN<D$Wo6Fu<d&Lg~sH]E'&{]y25v#uBk(P2|&jx@2Qnk4v*%~A0PVuXhQN<M9b_P/9}|qZX.r+{Wgol>NgN0'{1Q.<=uI'Y8",
"$|~Dc)@^*9NFws2.0mvj~eHUy#s|<]RLbJ(hU{De]9(pkWLIG%#h+I?i;2BHt0gX6[>wH4@%5bY#N,J<*gkx@<|HVl<P1X4<'s|N#@~'sH`}xaFZZ1zyHv3WsC#*3#:fu#^:zT}~4/ln>&j2x,~@T(#%_eG)OmEk+]UuFzxttT[[%5/.s`}#{f1JRy:wjja=+x,8%2J[/R}bi/I:f~7+3.X.=*=J-o|nM&R_491`2lWRdjlBCw&<pwK5>N-T`ditW?8GfBNz~(|O(5PHCiV)DQylsO|nRzg|+~Ut<kv1H3c,#Wkx.UvSo_zxf^JjvUx~-7Yy=#E}a?bas%xQP/CpXde_mjA+LJ*Ft{Dcm`O'jTTd_?IBuYi'c;e#_&2]=_K9TV=6oeJy=~.UG9LO",
"#Z=PAJZk@Y>E~8LEn094Q1$M3$A31k8QDU.0sUw/46R60J4Q:|$F2[+$%8X=S2V/;~KrIf%Z,v~$Syh4nb&5,>lXQ%<}iWU_}bU[)0SL~^^FVLz>lp9Q)3$k<6i]c-,FA7u>x<sbtD.q8hPVLoL$>0-,O6@V[`u4/*=(U8RfX<Kf$m1-,RhLTyj2IqQc7eZj$VJWh;<t.5gcF8MX6,BDxj?^q;rp$qq:o#$@mKAC4,J46B-$NPEX*tx5S:.5xXkiShjTT2ec~yeGozD:?pY-U2$?1r^v;_0J')gNcsU4}DZt#`I+.15T?rh{hYRgy+A|@g`:Y-,FA?)gXpO{b8ar9ZcB4rvgvZ)XPITeu8uhLp2oG#{]+5t*>#U#UwP:hF<6GajT9]Kb4y#qZ|u~",
"#SfOWfKPhw_-51};(/&9rr&.'#NfNky%];/V,T%@q5Pv,Ivf]F*>L]s;ja9`^^{G_CvXQr{Wj#|#6'b6p)t]5:<Cf,7eOdT/^,sP#1D:7BF3O?6][eWbr>_ee%8KG#$9gsg07C(?hG5av@_+4oB?xC(?IbLKcuG;>x2-7~l.hfc]N91/>Z`T99jv]4YJ,J&Z}$oyB/9s*%l/`:h+44lCFo@Hqt=Qk5?N.(;u[|r_nW{7/eHcrgN@Y,Dczq('c21&DlWw{npO3rR&Kb+~l8[#>Q?z@zH</}vUpR)+;5?C4l-4%H{ZBE(UYBQ#45.O3v0=*B5:3('c21&DlS<OYh][=Bp(^+T0wQ##$~z5u}t0<o|wtG`mdmwj}.=&m._Ovl<>bA2Mumt`b2se?I}g",
"&af?)QC{-(5Jch4pC.TKb3u#~-_4ni/tY]}$45@Pv}W$'Px@%9-_4l8h^eqLa3*F_2(fyarmntH&Y7zup{J0=]Vc~}kfsFSdRCml#*P9cO+kC<if?Io3jCX(o>l;l#/%Ci(Q~B,rbBE|}O/:VgDEV>#*3]-2c+93e]c;l-1tfr<Vp$S##gSRK/{9CVoUDp6Z0&oNuJ]V*vh=%0JBciumE>~z}m1G?.'p+)^bme1+;-$$HgHnovUWBHvP-k(Tm=BTPnJAa|Be~q+dy%RM&7`%]wJ$v*9/?y^<TP?YV*+t,t-W#t#W~Rf[6Mq&lQoyVZW+ROZ7Y&j[plw:ipL?mC*<rgiPJLYp`g-^^x+)y<k,-,fmz<m)[QK=5Zm#)^$@E=xe7gp4]iztiH0L|)b0",
"(?B`t'n&~^zRBYt`zjhDFx[*?#&Xn(*q'./:xWrm<+P[Z(53Tx*vz;LgGxcB9%Zxs^$K}|sAeVG'IAw7/5$Azrn34(uyU29^-K?J*(0VrJ734Nn6]'zlwR+[$Fmf?*9`R2RPk[Mue4|x**Y7oVQ|~&'<pwatcG'.&/K=_1wOW}$h`c}%PF@^5-*x|#1vz8*1hT_FYU:v$:x&ki+Kqm^Bl;(}aV=B[R{lJ#ny>Ve7XYc?F3b-7$cq)JKVm,%cIMI_$Rp%vmS#6g]6@Bd7Ak5#'S2-[HKC6Grv5{>jdUXFC^c)*)pEM*]B[z2{RGlNm?Z[$<HgB#A^F_:Scv]SS'[SCGg)?I,jFJ$#pL_uHmd(Wy'bHu)~gAZn.>Q#A^]<$6e8ptYW6tBa_n##k6cW",
"#HNz~s%(D_FxBd;SBf4l$]>Sk#&h.Q@pvtu#H8cbud5PQ,zEC]#'OUq}`d=`KZW/*{AT+]BJ^gg#zOmD2MEimkad0m*~Kr?gmYEJ$#wW_<~[IpExk}2A)7I(eUDq;#Dg(KuYy9_?MspO#f|'(;o%Q=#ny>VM(hJ&]`1DTT5AXOQl5y:###KL]sA:8Oft-:g86;g7[KT{#6CyA>.<biZ:x+pQK2^CZS_u7#6}i^$,MDrN_tUy4DBVgZB>*1%cW_4urOKRRrK8|:A#`v:i4/<#,p>aR.8O#B,Z.e>/ySBz8tKL#?p~u)5`r_7^reD{$%bsFnA/'&Vq/01/Z=~:)lR@l'7W}UAGi5&Vq,[5s9}lx{Ha6e8MuuTf)*,%a|yakHigc9-t_DS(qb$'K|kk",
"#)+?@=X`Ld2mI:J:E0Vhx=Nv<#&h.4Z,5(U&}15~mos&hHkDfW%`>4g[9>L%_#oZeCy1GQaK+s3#&8w}EtsA~u8P>Nki6sKY5/ix#%['I#_Lg?B;9OWmyAd(2u-c5)3EnSW^AO5`.{8VXzVY>%#qW1'J6xn#d]4u-*KT2}Dpaul,^@{#&U@bW0C@g)(=eF.qL?7(IpJ],b{>]}uzkA_HY~S_l{Gw8L$d;,biY3O[s)[}Hsj`G<[|4S+.qy*xug;U'r}{q#ZO7@QG/j(5nMS'J>&7X(4iC_$3t:F3?)Hp:+@$#%xM);q`Dcyby8Q#ua@7&EK^K#$^55D3-?5htadwK;1QlBjWt.+k{,r[|HcR]>2'aTLu&v'NFtT-T?g90xrw=MT=AWZH.q3Y|%:n",
"%^q`~kC-(%PlW3{WDfxlTol,&%_2.JmZ8U$K%lHMdxbpC6_%Ob)1;~(ezw)r%c^(v24j*s9,U@a#%0GtX~%|#'||0CvM[+K8X.I|.L3-M%tiYp>J';l4()I7Prv/},`u%ba3_VPj(r)(>.{ZQN#AS/#$.~~)J>/.QZqj2~?RGN1JZ#I.I/#RU=iN}0uK+s1}Ol-WsUa*%4xgp>Ga25,]w.{,]%+9de]DS$QJP7oC&~.<~cHT(Kv06CSfW]$74qX[Q{1GV1cV_g0)~dpxe9p#{LR4(}*<uV:sOAGHRs[OkTZ1#_|oJ5)uSX6|Ew_J_33bHe{mb#mdI[BZrDPMl8]6$o*9jy]xyf$=JGt{`(070<X-t|gbd_?@S,)$8M2_V:|Ph7WygHh*sn3ZsK..",
"$?{~4;-^}qO$g_yHh<LuO&lmc%*uu`NPFMN-'Ol3p6zY%1w7kC$o3AwS_Tfc?x3:*l(1J*IFCtY$|yYL0AlX~A,yj#d7`W%hD9'Q$|yE?=Y)'?O.?pdzQNsY`s}dD%J2;X+-s/s`heP2s$e5q<og(|%4y/7mUrk|.fq6D]Lg@)ynt;>$hyG0PnPz@c$]{tELMRduwO73#s}:#mVCe<#Ip?P3#x7,Lsz*C#_}e;g0lslF)&GGba9M1l09vK#[7%t`K6aok.G@zZoe:#Z8KMC#HM}X'5*,lh1m^_XaTs8.{lic#*P/][H_Z${T$]K}3u(K')ZoY#&ht4E[{rUVK5c)[Uzpg}Twp6#7#0:9a5NOGc+~r9%I0jd|3t/$QK,f&y-/Cy%,FFq-O}sCd8<c",
"$^xy2jF9;0}IrXsAq_rj{)MNA$cyA9:-n3a)0K)gA~>H{<9ou2$%cl5gAzU8u>SCPHo^z.K)TcK#[6D<zWKwQpp{gkuhbXH-v=1b#7#09]IewSc`l3'C228IEFL>L###8NiWg/U&6U)7Pu]`(XE84@$C%0D0zN;Beicq{Xy4y?9a$_~#*P0uQc]LYTS]Uj$M@p'HkbPp*:*$&YN)UX5kYe;<9J%Q>[lD.#&/'yZ,AJ|?)J=2p*_e_x-Fzn$=J.]e&'e@7{45D{ASR6G_hsK*:G$xAO5K>qn4gNp90S5vz4`3#_}tBvQ1A7u6A^AoNhV2U'4$j#u7]D`[*-S)r`&;>8If*di,Sl#_|6w3n-86*9(o`(qZ-jmo.')#*5Vz18Il1_pK%~/ULo~-UaTz",
"#HMof.(.jM5{V(>9>bwcbV,oI#Q7{+|=),R;M2f2Ww@*jup*E~#[74|#P{ko#4$jH``=0s(U/kd$`4+2p~2,)(3X&f+9aeH_7L9J$~2D?|$=9@hkSr:X&zA4U,:g0$Mc%pv*NhyU;+p0wt~5tf0Cc0$Z49Tl5yBAco^Aya>q8M2){TQ%>w&v%z<kQI+nH|dpTa>OMgR&$`4?Ei67D9iT:q8PCdop'qjkO$P4-sI-v*E}FJ:tBBN-I,Wg{m#_}Z5*vi=*dba>q4RYxw_5Dq8';SO]r-&=@R[F$[Bc)C:rHrH_%Rulr}xK&n1s=u//dqon~=rE)'Pq2mtIicd}-P</b'`jX2/?i+%r;60(MSh-|Q3(OKjV2F]Z`}n)0c-w/nr>*(S^n<|OK^%ms;`c",
"#KRY&XS}FQg#[n'AoDN>0w@M>+BXcWo0u}?N_9A^Qt*gG:xdS}(1mQ7O{~S%L2Prr]*>cEH^r7N(1mQ7<&;uIbid2/HAUP9'#TUb$|ydOsAJMrc*?23JmZT,hv3=j$5ycL5>Dh)[;$(ZtO{j^27#BC%)^gJ)~+X4KHg9dJDP/1+NY>X%)^gJ)~+Z%[.%5~n#W~<C$n=x#?fG@@zPt/ruKxAb/ox|Z]zNv%`W&xEIRtd0W*gZw1-Y3XU`r+--YO=EU[DVJ+Ns8c/gdLd8da[03gD=Y92*$Y'z;yz+Iy)vKM;=)0{UY6hoDIU4LV=:7|']kuvI<+kr3-@Gm-Wx:pLYzuSKJ@8rn-#we'mXu9E?-q{%2mEGXadR&n,#L8I@An0)0y?ypiszm&;0'4*O",
"#=8hgjH&Xg.bg/jR*g-1>*=KY&]&_8>:]5@$(hc{A(IgRlkv^q#u0zBCh=U9*r_Epo/E@4bV?:i0[<8cCD*=XWXojTa4p=47~I]%%Hv4~0bYy#qKL7s3S4.^pvxSL*fPB)odR,0$1*q1RpGx<)/wQo#N,_OPR`nl]KsEpQ7A|}:Joh8#0-ssZ^+%AD[>Y'G]hErZ2LUz/qtg71;RWO3pW=D2bi#F@Qh>5+ue#GPj-oaMCkDx0^Zz04Ijbr'Zg}=&74j:>.?]smJ2]oL;Zng*9j+0CUCL:U'iRQ=#4jruP#7L-_C(-._-e9FdWZKi=so/CNm@4*,_'i.pbFSvJ[Oa?<2.>l9b_c#%WP5r0YXt):YUk2.0#`.6<GA#tBL<d({bmkrbs-m192RAr}nJ",
"+3]ex9xDBrtS)SJfj[p^xy1z`&QwktO]KPkamqB(ymHH@>hV>c%RrHd_wo4}%;)r{1,50c^uC3~#`-PIJ-6aifVwv&uGH[<};4,W&Zs1H_E~.NfWIr|m)xUM,$g-J+oMui{f2NC,G]nu,5eCf*I?8E/?*=ANv'H6<j$_-+.1%]BscKH,7rx5a9D1@5)d[v{S4f%4#}<^&)wZM,)bZ$+H#@]hM*4I:{hzX%#H*,WOXye>OysKu5anT:`c3t#.sS'AJ@wQIn-3]od-dZAhuCP$n:4H[U?1N}u2K7RC`O@EYtM?*(kJ0e&{/K9_~4.T8%#v-wd}]#v4}^lB<u7'BUW#[O}Yml/{?a.5HP7B*P)O_s6|(dH)S#}-6e<$K4KFDx'2EO|Wz)tp2p6uj23>",
"#J~Qp%71T]<Z{,W`D`VT~Ey(z.Mp0?aa(/$;de?o4^#=xai61b.sBa@(mn6.4C#LU|7*2Xj/k>k*&)J^<;@kL.o'<]4GG#wPo4n'#z6>}#.Yc}s~*P8PRwXa0I%mN#@~A-T$Z5Nb@UsAXys,ap1heZ-XJTDT=7j*R.[sgm<QJA?(9H%$A*D>Bp#Y6=UQ}R|LBa>d)AdC##dpL=#kIsRJp)e7+>l5.LrC('oy,S=H'u6N3,i:}&+gj/'7E7$Nw,P;-.~e4+TPy`dVu,PrhPE#E}bW3xi:u3MS71=?x[noBH[0*;%#-FAX[<AB=YK7d#^Q&w(~b#1DM0GXzu1<+k*0P[q;=O2p^Y#0-_`>~gCqnn`ng&-nH;[_8q9*&UrpK8MteGF=:D4qDHxowNv9",
"$i]VdQUIV>.Lkv7)^'`L%R3}B*%m%TEUWoy-cIa`NrP$I,&x_1&Q{-b4j<D&9w_*=[$d|Cu~/=k*L5&:kY_zNrq3:uZ*Jb2upVWY*K,8vaDnAB@o(D%dYFxZmat^j#8U@gh:ovun6jc5;s[N-tTd%y&YF1fCrI@*malE;c>Jq&gT7<`-TC?xwmcaf(IPXf*b@8Lh>:iC*WcLo#Ec0jh3(^?.n_K)12@3l%bw'WFvz&{#e|iU4;mJ(-s@[[$csKj1=+9W6*)A+^iHpjK,L=i-h$[8%)CCz_iLZG0`.u^lUdsW&ZNd`C%,.k9$yR8/GUaQBTCL[/CL?>l#Ll%E,i^`5U<[kV0rM](;YU]REzItmFn8m>K,eF*pyG_&ar67%.~W|3g|'G&i}W6wPhU#",
"%<H),&=Mro:;$xSLSSJg40N34#J~{9Fn7s,0jTmhzhH1/CyIxY&WCCt,p.&w#'MF~3w&0LS|_Y&'JL@1)^fLkBsI~:.|[V@Nlwl?/??_[rLOGPrI9B>,0V{a%6$QH%;2*(3)<e+q:G<2Kxz4:zsmBL#f7y<6tXGnxeWpR=}M#?W*IYp,:ft5>)FDAIO(/aIiO:SJz3(o#M+ZJ2y90K_,Y%pX@WM~W|O]N03r$w#+GRx%(k)gS=zw,Td2i(&zjj/L>$rs,WUnKx-3(s-7%^T$A4SsI=AQH}:hI>5C_s_ikz:B#T}Q%9^c1]nb}7W42ooC/E/,&#FZUbI>:Q1Jhhu[;[hR&%`r={#5-A/_Y+v`/$U(S<=sQA+yG*A04f{0pZfCKZKVjxTF]*a25ZDm",
"##f[$X?'3C4=GS)wnfhCv4`*P$E(1dU:nBh<gqM)Um6-k{=hRi#E'616@p5y{[PVvZDGP#QSNXA#,(2)++$2Au+<vbt#2^mF6T~j(PD|HhO49sa&ODU~V;CdpcC8d0=RP+`Do>Vx}6Ih=d_W,Kj+lA(EtIOGmwfDtEnW3k{7i&dDTFa#U$|hLeh>GYr'][*(axY;U0{[#3rw^(U]km~ns*L/U28e`wD&n#/{]::RPqKHXH=MU$}Chg]:;/*.p%vA@}zpz0Itke,_0FxxG9+04a]>O[5B(ve_,f.7S&=T{&Ca('nOJTehGOM,e0NZ+TT}EOxC{$+}p[@-[ohQdYw%t6J$-ZCj(C#/%E&1?pB$<534F)Ulho{Qi~.&WX[c[T,8qjhV|$+r%|B0PAz/",
"$mdHMk8^,[4XP>cC1<gQXOqf8&T0ypA0N^,$Klpc7uY-=a[^|L%~Dl=tSitP<=`=}@&i$/O7L[C$cvj{TT^,u,s0tXq.I{e-BKMb#zw{bSs~5H'p<DLpS+Tz8}f5v#'ez51md~&hy>m%'ba-+^6X.m-URvhxKQNORz=26{(jEq@[tFw'ov`_+',|dTde)G,x{jOjIrSM$P3u^yb[X6i]HRVGoOn{Ax/V~#qM(*&@tEY8.qhQA/=[#?Ow$f#qM208FJ0B,o_>,$^ENO8*}RF#38b*d/0uSh&}p|OYz|-;:](*(f0HVW$z]i=<R?0:nI~?idFHf##ud$<%mdgt~pm,r<g]<fqMHS#}|'PU[EWR*>&<:kWRj_>(6wK#_}>GEO3P~^Iv5Dd@e8${=CfX",
"#9O{&c[E`r2-`h}WibdcWc2b9&S6do[jB`xyt2MNcAHwBKmf+~0[Fu?i6Duu;;au>8dg_jH>|Rk)mZK_RNfFk]x`1g0@9FNQ-lP/#Q8):^TP_Rn]r{C<8t;$[Z{QD*<;R+c1l.u:&0#mfnD%Gf;:pW#,b#]m:@%xi4BcVN1]5NY>0O[(e6.RcH)1mp3,KMll%~8fuCSY/>aJ_I0hKw$}Q5Hap9yhrk;.p)X`RrbJ3Vn$YFXMd1.<6@j<iF-q1-9Q[6iaTX+pHBcNM7YQ&%,#0XNL--{,+WJQTT)y<w0PJ*0<-U-VV'R&JY|?b)S=nB*8PW7$='jm<Sf|9BK=Membaw2'T0UGfV#=9<d<fx|bU^R',4qPk&4]:>s#/%H41@v/$hszd4&/F=%AM_j*",
"+o*H7]:Y9D0WUpdPX@1Bk/=-f'opB'K'W8cdF^:P3Ef~-K8G~{&krKt4>-%:X#3GIB1+#/,jEvb$S{9[EQoyDeeHA1I0DNYHHq84#4OXO+qTQf{zGu.n=ZWG,XU*k#2]<Q0dW]UYmuhhNNdwQnnp(@+pH4M%I,Yq2*@~ahsK&S@ACK(/>x-4JQ`lIxvNn;646L1TJj58)0cWUf(5Djag.SZIrw)*x8gV<)=,a1Lw8q&o8~;up''JbZ'0Vt$U4Gv[P,RP{|;rE5FVZBt-:p=#_}j@h#Xe5IcFL'''M|:LF<&@+F2e,8i[yr4fN+Hl]b.a:$8;#,:D)g?_3g(}JSz1.Ih`2J=wcj&RG,hmY=%.<'b=cnj'oznjmlA%I(TcM5m@`,~3u.Ukmy5_i+Ct",
"#ZZ2{bb~CME^m.3(kFe))k*]w#894A0l80SDBCx:M:<gRh)&Ep&]&_8W]-8wzwNgYN-$%J$Lfc_)1B4$`U_bSa?hGN;^+zuUmmoJ/gIH_PJ^oSM[r`a~)d~d-lipN#_~teFjPSL2J$w)'rgwJ;rO.(*Y#20y7:AbUZh2Gf_{c<AAfHK*9LslnVd-TB*<Q*>aUTpMm_dY#0-]/hO=Q?wMt+dyr|0FE66TA(@hXaXx21u+(+u}m1{*D5^U2U*&DSx8Qj7]@lb2Ig5v/:}Cw':+$]?POUV7Odyv)x(u851}/D-C(EsSm6pWNGF4(U6p|u039h)E2&fv'>IceEPrQj2sQt`sX2mg(*#MO1NrGlY49@WB2%rQ%wAdvzv&`y{S=+KJ@,)c:|_ajsk2}`z$",
"&[HgD7[3M|dT]V=:^Ha&oWRHp#%mqrjvM3.]ZY-U,D8v73Q[1W-T}4Q~LS'uAHfr1Yl?P]XHbh9,y``PH7W*z@#b7Ork42G$j{Zf'7mRlT]$D}2o>DhdQyD{{}.Vp$?ytB[)&#ivf`jY(JGc|k(k,?&`NRkI99)zl1(t|0n8P$d#<A9(?Pt%)%BYdr,bp-j@y`xh[PUq&TcbyesB[8bA/(HWaVA%}$:iQ#t]sCTCB1?.g:,KT;N'0}wr3s%<H)',0{z9nKTb&CxmI]X-U,y$LLsW7|B-]KLv1OW_e.tjA7h/#O}bqbqPEPXpV'QbArWpFYiwI$og:u6.32@V*1VS;Ra~jDL>d>)3qR-N4LMC=5:WPhJOTbr]N9f'Hxb5n(~`3Zv({g_Y-_PW1Ggv",
"#v4}A)YW)vzhi8bFi&[*{]o$.+l`(NFSbq/$inq4%Z|<9Y1X%`$jQ'Nq[K|aZ@^(7j.E<Vf+&wB$jQ(I}`ZX7GJjgm2NPmm;VeoS%]}5SLU9;gg$2(jds{TG%}?Jy%HxA^P(]70=sV$n:@yme,VHlo%L]4Y/2p}:ug7MNOG#/c(`>/d$MbcTjC[%f$oImW5h($5f&U5}$#5xFX0{`(oIyi1Y.-tkSDgd_#]MC32&_1v_`R]$h6W-<hUdq*###>mVy_(R>42=0dL8peMK-GU+mUjhaFU7P|699XTm((5H^$BV#u5I4]NUykxMOVwYTxNS1R4_O,`|-6)h'f,9I^qEi^=mi_EK|=#t&9~bV~gQ{A'P2<J3nfx]?fx#k7mKp|<%vogr*yQr7i>Onej5",
"#A[;Qw|[Qd2Oip:zdce;(D2{z###21w&XBl)wJYI((S8<Hsn*/-~>*,*N0j[|qS[KYRLy@M|<<d*vfQhh96Ftb{tgFqvn|.{))AI#7&DL#lGz[wWl)Qc@rI0mc&KM*GQi1cn{FCsy=j:PwQ#ej}3Yt*6A7UN~W=->1lI[XkH?|24D8&*Np;Mj3LE?{xZkL'YL[kU?crz,7c2WZxLPr{mY<QUMCUO>3G-9(Eu?9iWy6<es<H69/H=Das?~V##%KF`vp]gUx#nvN%grB6[(l%#4mDTW6BmpS{MFIWi/A58RCtY&[HgD7[3M|dT]VUnm2?(8Vqvr(=.-?xp2}s+jEs5%rakE,.IB,(@qN6E{'z%Fi:kNM~?WP~wru_$h}(B+t^3R.Lnm?mt5mw01prM",
"#HN{[>Pj&)m0b3>egVg,9C&gG+p^OK1<J)xT0Om|b_0JF]$9nu-Wkx?^PbCii(32F5+y1D*[>{3#%,o?0T%L>g<wy~rN3G[=#K_8-EPr,g.(wwO$BEE%hXI@l'wZV$kKY0))0R(`aB@oS?CE+ng?2C#x}IwILw&?>1yw[sozP'UNLJ'$tg+gUfJ&^~x9PvnCiW(ALE$C#&8vV9u;.>Dra0*>XhK-CI0XV/??_[rLJ:2*<;e`5TXPl=g%l&&>GfI3N2DnC@fA762v[0[o]q&&?+h7qw?|c=>,2zCYsvY)>9Lt$P3pZ'sI|kMJ|c:|GM9rMe<48#]M$u19G_xAdXTj3wy|iF*4m.#,YxvcHF#2mU31$DJyhfy/af3#%%iKv?za={;f5=?4vQN9bGQV",
"##ud2];'|EA$qqk:a-1Iz9Y0q##,k/yvEacZ5wkpgI}(yIz1Nl#lMn}VYhVq?pE*9M]@gSo)odO#RNUd6Qf/Gc<o;Vdlg=m4(hnR#3rB7n0QtV5TUCS03FMzY6nyf&g}_MM&RXsWfKtwrAX$2L3NA?'3@i^>OW>WI}HDGh:<,36MBeD-,FA4@3g}=v6JWw=$4}q=gpI&%HuhU}O3y2OO+N)&WE5G*+%9W*ML:_1D|$smI+bEr)^0D]4?W+#;'Rr]0qy:T$I1k9AF?Cd7OtU*3o`ZK-Kd~0kCjBj%doFc^Eyo#)sNK6jPCiCLB60j[U%~EHoEq#`Q*:Th6GrkR|VgN3e&7M>2oF+LXo_+sG}<8PI5(gQ>9]6n?TK$Cnq'>B^HmyXPen=O1^J-n5a^",
"#16<rG~g?N&7zij]K|,I6p%Pj*(v0Z3'pSva&Nq[:dF6Qjjv=X#umIO.7,/H&>5i8nYGn`px7c()cc}?+WGqJFS]}BANwx.&K0CB&QwktOXn)j90Lx[B-D{#^BR;>&Bp'OVChGyy?#6qqHNHsJ%%Xt##$(-KE%}mYGmJ-f6rGSpy=h[#0nmu~=>kmapdir0,RIeOJ_v^-]NB'=&C;g*9ZWLimMm@;X)09&XRx_o/YRgpvOCZHxA`GI1,M1$l0:]F`YU8*O/l*(?<&mR<}+]*va3,hYnIphW8n+:XNP@Vm3E}%4yCFv;lheR9>CFP]VNmchk^t#T~5)A<A_sCR+`c`f9|3rh7w>#y2'_t;(jDl>)+(|9zS|`9?qz&Sl~U}>;i9my<<U8Hg2vVyKS9",
"(,k`f%wVt)1F(dKoI#0`a]?^x$.MskR1$khcH'.I(`0DR]VEFL#V8>97YZ?T$`~')bbCUrh3zFT#)V9w[V#|zCgXaOyV/=:e9FtB%_GMhqrI-+<mVb(>`S=lk|l]s*N[ca]cdx._WD/@k.vQfSx2{B%+&A2Bq~_c4#{5V-$E0p(*:JY#z6D&-~m*`m41gl:DS'Y,-N{m#N-)C$^'FzII$pdpG}|Jmeeqa#?faXW~,FLDz)c|{.GWb:K}i@&[f:NX0Nv}w3A&SJ+mXCZB7,/+C2-ILUYz{f*v-5OUf*~$`ls?.^MLaql{#Y0wb#>ZpDa@y1qti#}{'VqF<?td{@~B=(|IzK()X3#@'Or}7/A;E%vg7A{wJ(dj?n{#0gLK9(2n)vRY#AuaN=<cs'58",
"#%WQ_(&Fy+?Nqkw2@Mxs_}l#S+kk+%%{,&vOwXvP_Dc>*h86]L)cd5kLBNmL&q/(&{B@/96K2MS#bS*Bo^bcMU%wiRQ>U@6f`A]R*2;})3[eXh>)jQ.E+|&xHN@R5#%mx3-V)q|s`,F{N<U~.KITPq*{gvLr-A;'wGC$g'`Zv{`D6M='~l_#C(l`CV_^UT+H=PRQum@e$Xu}PGcnQ:Me+h'h[X&x:m*0?-^,;Q>Q,1QtJ-H4zRcNy[v^^^$n+zJ,`Ea6[7'RbFlu~prm+]?+l&2mC*?228,#kBVV#>,gs,AR&.v8#46_OBE+(&b]zbOj&=6#6$D|<3J#IkdbS=EvyIL8.$o/PS#5-cK?*js`/@3p%Gwo#4S|1fJ,biXritWzg1GlJZ%JXj4/N?TH",
"$i~pzusg|*.L3T.hZK4l7zgAY$pJ6dqg{c[@'Hl0k51Vo-yoa>#T}:A0Q=b*`XX~+(pj7x[}'>l#&@$x)mQ2iI6bHmjlCew}T5>v,aS^7yjr3.-u17>s~]1*Zou&n/g.i^%_8=SQ(0XUB:eTv<_+QE%l5lg4QG{+]k)LT7_2u-Y*2,H#p68?nQ.1mE]{6T+7G`]QL?d)#I,Q(VweF)YMz4dvLT&^nCVO.-_Q):au~OZi+iXGO$LZle[tvw*:lKfSh8[Z90k#0oj}Z%YFHwT#Kal}WZBb<&~lbXTLdO'sn{d_,`K0Ea^0}2I}D%Cz~)FNLs<&>#t;X:71n='Wdw7(/.#^w/+i^g#;~=lg/tnJS&KublAIR@y%A4l*35p>Unx[o:dqwet38+Pb<FI?",
"(Z<7?3YwpyzxU#}~/muiW^&ww,#j$5|QgZk:Cx-TNNKKV,h;LF&Q{-l|9>1LaieJ|i^TmM7K2p-$mwW.APLM-3(q(7T*Ujcz6szz&jkB1;;oKD-$UUghS*hauQ?TF&Z@@,Klc^Y'amDrOXIkv>7Btk-Tv'+|bI%.,e?*5(isgM>_lW@*vhQ2#[&AJ?bL`Ul<ENan^-s-*WfVNsADe{bBI/iy%k1N*%7a`'7mRh(MZ%wZ`pbN'quO3Hv3{m&kpV4(dt2A+=p+`t'R;qM=US%'jm<?}Wz*QXBr#KHTt7`b.y/[$h|2Uz)|><u`kJ0k,/c/%O&Xg#@.NSbQ]rbg]%0'|Z3nge0~KV-[qWgIbV|VC3iL$(Brg#qvHK/#%{~E[PTWgiK~xdWIzxtJ=)VZ",
"'opB'K-$1:NYX{&=:~a}9X-*,%-H5j(CT=)_dHz0m+Y@O_z/d_#0.6OCj|DH6H`cF]zT6YD(}Fn*{kZnPG$[op=5yeGtJyDg#)&7.K5BBdF}Mc6/Bk#P9>'-c_AS%,`;1e1'3jtYy?@,oRJYF=S.=t$BM>Ic;0EeB;H;0@*~pS/6mpY#O}HaG].<Y]P$>S|ligkOfPo(#Iec9:KI#n-AK$;(h`v#Q[6U[#)YR1bF9fR/sonKKU'|av/]p])26:[{A7pb3tzzBR4tAf_+epk*NTYB6sYxr`b]O(QgD[B]30IG&zn?LN-M(Q}bXBiRb5vlch$7#$1WGpRFY%Eow|#04Bfc+D/#q6#YC$tTKq%b)%w1H|RO;O9RR-;#A[,Dm?r3B#l:0q:g2<M,A|dC",
"#:g#+h>8~?0`1JKGda:]?'Ceu-W2,@l`rhU0?^)KXlzK>`9h+z,84$l#a3^L}03(CX];3>xz0MP/RGEr2{m4y*s@t|_B-D.8wg5T$+{prfWr0*Y'c~;(zj]$Ax=Ja#=U-AQ+nG*97WgAb{bpp`i7f|#-?3QeGlW;m;E?*>h}I6;aO@w*'_BJ'=u&+1],@c)hmrLFG[/s*0y[[IDT.GG/[E/7h5jfAf]#b/*Q{{n8Djdu@m~V;7D@>M;zOS*/m1/Wpxut_kjI&GupVVP,yG+(;sqFi&k1U/l}@vKk>C-Opb4f'Zg+@e03U.xlSz)e.I,a@MtHb##$jw]AhA2gIb@gWb3t(Xy_WT$hx)GD$T$'?T4pn+:/%nCSF`@#2?#v1$3U&rk`gT-@R[)`v^gk",
"&W`bznH/a*1pL|/1>X]jcPr0`*&=%KYM10PX't<TkaL]s`o'%:(Eqi@}r3UuO&K#cC'p|5oG+nR&[rXWv90W#1>J~:ySZpxb3R1c$Xs}d29HNf*CTBHIFRek`Ou@,#7>8BRi*4<;5[7$b&M{uv:@.g$n+zJ,`Ea6U_vZ|Yl&Qw$df^M#%{}hCXk#M'nMc~59LN(b>s[H&SS)J960tV7*o`'&6}^%]&lOf+C_RA@qfIPZM1(yp+^+t@>vp|&zshX#F;FzU$1H-d]OGjmzR}R%lwG>Tb_F]Qh^VF2wdGjcm2pX$:y0gM0)e0}4lVZX%%8:Hq'qU#+grb2dQ2j:mwx@I|;O$mcF,M&U=#oW)tJ(CvWg^zq)nAH%4']#$e>x_]RNE~2_grt6.~]P*Twz",
"&ftjF,HGwqjP[(Pr+a8Iy7q^L$uIf)91.x+O[%q0_]`I??Zwm;#_}oDr*NS*_AHLNz;=+p~cPJC#*P<[[b{$IOV'vh[y|4D9DXNO,b3<=rp>AuCR1eN1>pe-JD-3,##ud2]v0oi&txXQ4`L0C9uX8i$'X1|+gE0&jFscbrktJ4&5]@4#9P)0O[vKzhqwlyp%gVP#C}#]-Uj+WK^.t4=s_Fbm_g<CFMS@S$,IYBZ=Ov&dU,@C;(H;=ZmPdE(xT}B},yhNf;@-g%=v5C4FiAG*O@H:yw?>0*Q<,#U/r>u;{`;-*5dWa])DQ%mlpYlSnj2Nqhy#m#%3{t<{h|^0xv40$=f-sPSGhu$,M1%NID)n^O-&]>[):}|OD/i(nffAxGNPlWLpOBl%u$]G'|Fn",
"#MNo21OvR<`%A/xW?Y?36M&4`*2XELiC$wn1vG&UiaQH6F26MT*(XdIpgnnb&OC:_WMsi'RRQ~H#tYT<eT_]TY:#:XI#-.^20kTy(,iu)^[|0F9kN#Bwgs<2f[C'@%>sOYwzpj^vGh+M0u)KIb|F;O#39%$^e;3){^pLaxnJ@8>;yXF+p^OK1<J)caB?j:F}/d:&GuUy*(&yh@~g:cI3w[NT3NGO%>4Q^*MiT^'UMPxL|B+`F;Obf#4/$u%vt4}d4)UIDL|m_YR/Q9a$~k*$aHMfk{t9~7JV'-GKI16<`{8L#0g}g2Z<5rvK%wdPqn?BpR'tG-Yg]cFPB:],CjiRKdB?bg9fwv&SS-Se,:o(0RV}(nz|vw`+K=2&kr-SB<AW`-.YjDUpJdJKys@}",
"$.M_Vdb.^g2eTmJh8FGX4mE4F#G7P.Bw|fpFrcnmK8su,YH@/e*P'H44`3-Kun>D-aZZmH<-NH~#u5HO#sJX'Xju_b+;9<oFLq]n+kug%g'[xv<^S~[|Va1ttEY4r#~Xd_n@qGm4/7#=Elr~#IjfI3#KZn3z$4o%&y^3gD)(>'#I`)1#&x(~GP1l#WB|-nrQCGd7WU&m,8-n9={qsd<Jn1q,GIsQ)c;BG,`K0Ea^10,}Bmbxh0s6%%@DUp*X)HHi'7.|x79C*h+Yy+]CHU~#:->22/G,@=t|6(P::]*zW>FX#$sWqOAW}&/$CBTY$G^PA{#aR/{O#RV`E$aGkJzu=Qf'9v>u>F&Qz7wp@:0aa0m+)o9}rd,=^i,#U=Pm/AcidXxqG`uoGqA@pUhQ",
"#5-h&(VoKQ$(7b_unu5M[n9u/&]&gKa)LTP2WWYP'i0MJj8Mu'-T`g(>H/}_T2(v92ulVf?f:x~)0o~aN=/5A$;1Xk~F'*XN~rUr$ryHvD,f,@avryj^1&trtzX)J$t-9Tyt[u2>#^){afz:]B#SOB$mN+YVt,*faDD44M`SqK:fDBC)Y9%u;t5,S'{PN5MHbQL-MO98%9x^Rm~}r;-ooJm~z,1H9%i?L$LKT<f0+KQ=JPn.Ge{?kto2pJ$:xdCA&a:9MMSz+`{0WU>0%4S#4OPt(vW|3i(nR[QdW~.EM]-j$0y%.$ou/G[K-EENTgs/Tsb~V#(#,2^0>zuIyQf#W0J'm0I'2C$on@~6J]>bfk7-l?3?$ojw}Iv$lI1rkM/NlFLH2O7L/cN{i0Fv",
"(<>P/gp</No-K]ge]&8^:GnH{&TAjCpX=n2Ue=m5^Ri}]hp>Og#vMkXKPu5RM)IS57/>/1ap)oj#;~,0bqy=[LK_{sQ~S0|4{h;L#'Dz%DX7f5:mMno?Y]l'W=4%;*'01sIc1cQ8%vG5+|E.jHJe,+$iZBMXU/m:cI:Lq&Pz0,,R3&5%*y#N9G|Q}zetmnD6<$8?t_*S#WNkgvNhm{2A~,niDe$r{1b*l#7[D%JmY0TZSqReufzX.0_bF]#&1n+s{X73%Z=&(x^iO?4DVBl'G|]^th0,h:n7')[+EOzzf8NM-Te0cNOc0R's?'/KY:W6fd~Mw&z{]I;#m@9R,7zL/cF#ms9'V6$3i>B=rPdq=@Wk,A<>g-^Z~eG#?f~];xh'k*$8[fjA.-U%]J'[",
"*0dm@o14q-?-3DlSE(GnFg~`F*%MKrK-_0cN'S_a/lz?XD`HtE#`ChRaFcC8hg.&c.]^:4}#cH[,jX0RORD;Fe:$RwMx/)Eg~Se;&QwVNG[K'Gtk^70mx_.3n)Q+N%4{l<A&+VL%=]nn~{nqc>h^w3&l&6AdmZNL3nwdiEs{fO[?7Y:&]C;p0wMfomHx<B@jmpvk}b14*(v0Z3'r}<m7&p`&F`dy]sG8Y+$iR_7dg}k#be;lvrbCJO+eRS(,k#3d2MUCPB,c]p{remL=e1b$:v;+-<6bMA:[vS'Dv+hwp#b_&^/@U#k0w}Mv=:WtB3X[2Hrb}$n^azfYi,&jH/`I.HH:>y3+ns$l0:]F`YU7iv7iyqe#2)rB+FB,A`41Z|00$g}a*Ufj2kEWwGP3",
"$ry>f{lb68;HY;CJC0:<@)Ngr#J~{9Fn7q;A[:gJqJD<^]{@k4+tcui0}J7[V'i3g>|cHY#6b0A*y'zVl^Tt8|vxZb@nfD*uy0KF#uW.n4olj^Om#T`_)ds1^lQAe'2s(q/R#_B>wH3~<y5~^z0MWk$<4N&ay.)i<o3^[a$e#=G@E/w#]M$tdF2[j$0]0nrf_/.oa0>Y*,7&qC~3Q[MybT{Rb7#4>n]QB*O'l]X_g+h63{nd=VkP_Q8j{8.IRT.QddpY[bt3Jb6TSm(J>1($#6piBy;Jgyv70&VVxMpq./3|#<ZxKQ=T'anXVtHM^|c`sG*HD(QMMT*;Ye^2=ZaYBPh|m)v.?5%5B#TxY9S[Kc`TUAVJgkhzru%#s~caWE~q-=N%QC1D>?4}j8C:",
"#DIEqP@1QeHD$C~gDqxu[9g%J#([qC8-}3lqPEDN%$N/i]$TxY#-l*R~s@)a]dagl*Esd;d|-yc,#h8TbclizM.pmy29(R757E-.+VZ=&$UmX1(HtnaQJLE#UJrnt&zr?UXDtuw9w_<c<Ua@ZR(K}^$D{##?hkZ[k[dEsn:mn;bqns2&_7sO7C49`*A2uPwV0S8LgHP=&XwFC(&2@YMlLT+XO[F20`cy+,a+^c)R(I~5F*8ywf(z19<.<d'KtK7dS^I|@Q[r0]>23wCzs/1#=:%xz9Mo]lsJ#/_e7_6n6ZPn#,Kq>'2m+p@k}EvK$8i7Tbm@M&VP-8Ar7|gTB'hcX*xMY~%y?L(<,gCO6Wq{/)W-&}4D2=Kg`#w&1E@8$s`;qoJDR+NRzIAN$QEA",
"#O~lq5Pui)^XnSfNFCczEDlZx#(?7jE9kxlTE14_V0EMi6-L^j/@2mXm>#Kk8,Shec1O_a;G#2(.I/#Yk[<P-{G=~J:%p&J#y]D5%PG@Pai:@>;CR;(Z0$D%VT0A`#bNc5/H1/2%SOh]i;amtacs_O###4d_dH(z9$1o$tkZ1TS|h__###;%,TQ`{(o3V;~'n7sSli{&#N2@G9d}u9nnIi$XM%<B#::IM%^n1;,(K5~td)*3ZV#aro#sI/*vx:pS$[=@08ZibKyGo5seu&;$iTUsn=8Um[aknkQT.Z1q;ooi#L8I@V=B-S0_;k?QUPchyAQUt#tYZEd;s+Nu7Gow`@'cr2vS(,#B8{5HBrXOS?5Sh,4n2fOS(X}###0<4f1D=|>avyZ#`8C{w&T,",
"*&fq}2>#%]jaqxLTluojK%269&*8E<yE*.RIIO{5V+h%M{w14B(dq9}|~6H:5lX6ss9xApG*1`O'FpZO9W>wTQH@VPYxs_QCc^Up$^y<X1I;HR.=lVn~4|3^jhErV*?F^D;nLkJGocv5NWQ_jQxfb?#-?=ZZm(bjhQiAk`RW;`Uq0ud*&@]4OlqwV6z_v]0ho_T>sD`K#)9RkkJL6SWn={>&ysjD(/Z0:*(<1k;qz/?h/i$Ys_/.@DnqPP*'mW1wG*vH@hX(#g{I{09)]y++ufA;H*?T%E#rg:Vpcq[H^ZWa)cd5S/-JG+4;4OhQxqAF^%GlI&3l{|VIO}ef]4'Y`w<ujtGz|U%4wm9.=0{;_F2YiTvViu)y{XV#n|/l'^&zjbyuL23LT*ul&^53",
"&_T;seHhaT'_#jyJ@G3>gsbwM&VfWChb&Xkj4=VAP?,T[DXA2o&SZ56TC22&dC;tOs/JF}AHn)g##mf+9N'gfcC;*3fKMH{2p}Ro*/cZDv]KWU}:AIj-H=iCKyQAj%qvC?cY/D)[vS~m`y7cg@-47H%*u#j#N5-r9.|S:xdF`w=d*m<$Xs}d)1,$z'A|E7qXsV'PU3P1#77)s~k1Eh+~11pgS>6hO&93O$n$wA#fWh~3h}kM#rneNSzQZp/@VE81@NV$Gz9FdsB|Nk:oyCr/>Z_~)WF5RX?i3<[^mhA#k7;1)0}?I~^m<OQj54qB|<@X2%QMG(*8/[tsG}ak[E5G_r{0mK]MBE$hz[8M54Olc-0*M5Z@@>k:oU}#i|v)mJIOy9p,.P]$>'zu1s**",
"-[T'&KRX|W{}|n;8v(gi-;F2;#&U?uwo=Q,(kfk&gvW7&T?`L+&RrdAziy2~|-l<)/>m8xR_+6N$pJ6dqq'=og@ZP@ZO[:$J-:(9#bNwGE-vAT638`[G6gnm)R*CI#G7P.BxJ*y`ESBj>P#*fQo)Z?%`(rx=i9`ZR]h+|e'pYZh|sH.'Gcif6G@`<6s?9U'2%G{QJqe/+kb6n,G~iE[V9`p%hNc|f_wrV%*uNe;z0m1%5XNDlmtK#TnCP+#RN<N,6V=UYZGYzCC^I;hXim0#5-A/]&:5cDxuP--SZd&[YMpi0]OFK.BFZgkB)/w%[3TagDcBi(y2pCON3_COw]'8*ps%{^*NL[&z}G`qt60(709ic5=NQd5`$wu#O}F.Og69AolMz8e>_;%caD>1",
"#-?=ZZm(bjhQt]fbTXpnc3h&o*1H>48DXdZ72,/ns}{8o|j*2_+kj^V4]GGyis4Xd5;^X'-3#?J%4wm9-VozTc|O/hA>;yob;KVJ*<X#)G4sja{lcTA4[QP&DV|Ij#(10>mGSBFE:K@SWQrj-4P4,y-U5UibXWh16-vd*j*wt[GEJKp'Ftnk+n55MtJY=qY]nl%()zx4&BnyH4y#jtuyg9(<W]>l'}?;^#BFRz=ZDdL?st)$<j,*v=,Gdp$oB`+?{?|8E6CA[fnHn^VcAt6&S~eh<5S/_^k<`.5H|C4#=J20'UobVXy<@YK%a0P@L=.6D'%Ad$mzv:~D;j5N5oLqn>.]K$x@QF#@|ogrn;:=9:Ok;L;spnMr72P/Cb[rQ&E[kA(DH7{84,Uh)C*W",
"/@$ZdcC'TIC&P:H)UY-I4Kl<2&g5X:G$Zso%x?NbmQ,H^=-T~:%$^pp~ri0&6-m.CYNSa;|]56(#vNV:CV7}EL7CB1Qz4J#tLuxJ#;~,1/cC3ldEo0,X;#lzhf@bT#+gmkMe4R|?p}LW.+FRpL|ZEF*O'l]X_dQE=5bE&yeJ?>dcUjo/g_gU(/hT,`X{kgK=7?}|;]uT##+'`$[WxHwYxv9EkEArJch8##u6y8zI{DS^bWliK8u})eL*m5#MO>,?F?z|wd:d=Ac]B-mn/^R#9P)0OZ~tD$=c72_A}=js1.j>*+*v]'$k^)_bmJR(uyTcL?;j3,$-Uy/o1}nsiQD.OIZ')1D).3-,O5xd0[zfyb<A8RY_GZa,2p9*Ri3]~dG9h`Yk-zahf;`{Z]f}",
"#@Ck1ooIZvv8TnqnzU_GUB(7a*'%S)EquAy0.2d&|,3n4]9Nj`/HRm6nLpw{rULsINnB^-rZW%y*Mkin.pwB_X[)K4XbY1__fKQS#i|/_C<F1cd]ujYLGu%t>zGrM&h=%y.ouxQ,s^4.-*Io&dw2-#&Z$*8;XK,F<`gk{7kUI2L34|W*(v0Z3'hcY7xb=,d_{kAO=2~R(>545$n^tL-a)M$THt(9P'r_.):lW6@d'LswK?V_jq-su:BubX&Bp'OVCg-O~N,3lSLV$3+P>2r#vJsxw2%(nL04N|/6mou{VfJl$tn0gB&61'z`=M>h8$2CelOUJ&ZNcGTcLFtOISX^<H:hjlMy:{&Y)a.L$F4X4<Fmh-k+wi)U'g?$kD>K=sT:|){a;:yk`%XRc-pS",
",`jUv&p/RcH?]wF7K.Vq96#[t%yE2r2e,V*~ahGMvm#bk_|Ue/$uHp;=`iT-p0QA`j%]~q[6QS$$LJ,+{)mg]+WstkRg$J}rI]B4#/P2KdB8kY(`a$UnTB}_Wk>)d#'32fX*QKhu1SI3#S0rA+z3@S*x?J{Ijj3LBB=:@N;39g8o@_E#ufA{.EArn=^Ld(o]U~rG?~,j03&G[%gj}%EAx&M?ikny,@t[~&?,b|yD5Z@[a{|TJndWOCqY3S$+|GGrJqyL9^FwEU&yRo$r:}`#V7qt-pm3PgiqL]g4(n?J*6]f$nl|QK9C}JhMKTr~{;T]Ffr9'049Ul3u>u4O}&R}JMH~vh_s(.#KrabXp5m|Q3b1@dJB+j<niN{+kr3Q7dxx}MC;M7oWk_#q/8*0",
"#i|_FP/AzE#`I<zO(+Zd]Qv&w#I,F{L,$VX=Ipo7K<FP)&j0B$-Um^0mg;?d-Te(?v~I0cs([cE(e7v[N4ra;e+Efj=l^j#ZH*;<,7V2,s&FW3qwV%$S>L&b[/9tT$+|Q_UTe>4QAEf#I<nxn,pJMq#DIG,j6QlJBb|4~}<2O3AM^Q6*/jNn+z[O?KENEEH]'bI'KOUV(<Gnu.ZknRGjT[+RJVp}C(iC?&g:w~OU+M{t25C@=BZ9;++(A_$iWbc8.(nNO['H+i/,**V.9zo+$_+#Gr+B[e8t>^<lV<@b4'b7$?x,Z640>m'TQ@QbxO>z0ss&N*8oowrZ&.,(o2S$zW$WUC}Ra]#,Rv=/xt]]_Ih+[[{W({$7>D`)2G}o44)@_X]vz?m*MaemQq:A",
"):ibFPh%Tftcr6]e>B@_r|)}J%byy$79;VU'Q/Qc4Bht[]];=,#bNFaf,c98,'JDfd5'Kxk14Aa#*%T_6F*$h3lL$)lRZY{7$'=V*&sBKnK`b1UBBcwe*OO&+j(44'FoOw$+MbH5<5kc_M4:b}*r(&$?|_khRX*jtHQ9N@1pAc`%-Ru###X*i2F2<@<7M{J%)Z_]XshS(@.g#g9$cm,YVUcGVUTAzUnQ8.Jfax5Yf4Cg3>Ej00~yX5&9Ss(Zyb;&df8/s8t`S@C}'.5c^2_$.MneFDYEoknU~>t:aFs.^P{y#E}zSv6df.zfb{Jmfir-Z@VR,(@R6i.Y;>W1I4QJ-kwVtn~h|)$ANmi&N,rJ+7Wl1b,6@y.fr;w*N[ca]cdx9(u.c}{z{|5CD$tz",
"##+K[XWMP|*O&%]1j:=+Smo*7$.KvI}1#(1h`owhk.5cQ<MHtR#]M{iBh,4C(VV|k<qY#xwQ{su#QqSdX;+azIE]C~BK>,p}oG/e#6D$;g];D,dj]P}BNqSaj[*}3#%>`.yhGF*DNTSy7`c34G4smp#&KR}}Eeh#H[?zR(]{?&<9][7.6-LXB34OP5bk/*Cb@YuHHc>v.^MLarJ~dD'-F$N`9lDMk)S(##o<1PmVRQdP$s^hHv.X[Eh?/t*F:}4j&'ghV.wTV_uI8`'H;`=#-?=ZZmQrN|>:#xt|1W3G,aWS/HwA@{F:hB[JfSceD1df08tgC$@K]]h82z*5.q4&OQC<ZHI9le$i].wcF~qjdB{Nq7fKTL4m%LM-,UJ)mgCu;@Hd~^U)WYWQ;C&&",
"('c22ome{Z9u6%0QgdGX|F)wp&n76E2)R^zLq+;QI5jX/Z[i4+-eYRpaz~X0?GsAjt9p;Jq2XOC&Vf]HY,R##)KM<=PG)o8nSYya0BIadQoA5fBrS>fKen^^UZ-xu'Ku,nRNly%Slt+-%:&w6sZtL;#MUJ.6(]~dM=C}AlCG-9,|VY1#f67Zj2JWM:DKT&15)r_%ro'##,Kq>'2r;n%[mpn'EPvL}?1bl#'iI>dRv'gH,VWTeZO~}gIy*x+k[uW(umRKfgfmw3l)>N%[tf2,~TqRr:=S&cw&rduwLHM%C%@k%7J#1(t#kUAjoLXm}6W*z;SZy$pI6oWk`cvrN2`F0EM@@_SS%[#*PY=IWC9w'|@E5V]fR}e8V5]*y^:o-)Hf'9_XBM&k#`R?n9pN",
"#u3_SqvBF[,=OD33nUezL%|kx&z|g`a{T.6}3a`x,lH4ak6HSA%4xvzF@;Al:1^{x0Ra+;|jS#x$K5ZI@_)R/JH:0'u3z@7'I0<Z#J~GgC=H/e?U#%<=b3W~Xs@=?+nN;@$?N%<G&Vww^2vS'/~n]0*':nV|kkZtBKC|Ub.VEX~WSST%vqZyuETEFJ4qGCfkvI#p6nKH#i}+kr/bNK6{$]y;,v0h#O[t}#>NvtdPo{bSzZtCsv?l`L'l@g&S/Zfe(z@l<^}fASPjfC~[uU10GEgmhtZ@i8m^KKSo#sPW[,L@$$iaZ#?z7fibtknz<k#^XS:hq*Ri1.L,N2aC*SJ-4Fq)'x>JhO*Bo9YJBep&vnO?Yb;d(isYJgS*6^X1zl~ATF+4Cv8FnE?J54.@",
"#1DAlgC(*>Dd?IRSyxlB6U0wU#,ax(VE/0}zs^92cF|w~;-,CM-j#[/@i|9I%fUdpr>NpfrC@'^$}K(mU,;?HMTgZUiZs2~_4si/*bl%#S;=nz6fxa@wE/.1-aR?2&[zCU[qNYKIltk<+4K=$*,xan#i{ejTqOp'G,q=GXc@K}spk+(#8UFI4]=J2e1>=qyU^>o[9.A{&`#xQXl}LxkL)i2Zc{tx:Gh6L&Zz.R/D;(v@yBqbD7E,%PJ:^M*'{v^y:a|3h|%*CMd%',r=ag808KTaw,Y{B1dG?TSnwVYHR@*?(OlU|%XjOE4s`;F<a~Qv@a*QQ#}~Y`dvr):}IjJyd-jVuh)^{?%$wUr>nKSg2pPFp?ocWC,M8Pt+qWm_jOW`Fgtb,t|T1mPq+S`Y",
"/>EC]|48<sxEe3O^WyDTwnHkq0[Ot/t:S:6J=uwm?[)er[7AI-%tEKCx<m{ud_<S@1Bq}u]BulC#1Dmf>YfNKL9l?v]UsEQ-skAL#'HSTf>aJ^V=`RZDb_({n5cq='H&#*s2fPacKT,Y`|+m.WL,J;%8`irB)/,biA=L+WcO<09PN0'#a8&XdJt/4QwYS`U.8HDE--X1#?f)$]w}:e.niH{uf''~v6A1=#9P=@na&cJa`>FW5ZDf+1nBN&*+NN&39j'^(g%Oz=X[i$9-b*G,aX|&`>@+,e_=1'F./H|M5.24%^0h)D<T5{AJ+$V}qW;9V*]Z[(U:H%aB:%pxv6PE]8tXvx8b6n#Xf'|pBh&e6`x<UOTsY:0&QOD#6~Seen{47dXMEkunjuts_gJd",
"###.K`ZtjLH9%T@:Lr5u;{E_^&XwC4QH)f^/tWjx&SK9=/@?,_)11?o5A0&nw:I:~DwNeg_ucLr&R$K_7y61JH>bPT*Cx9oPbjz@#PwYW9%f@$ZO++#.BYg6e3cwp#7xFAU=Ed)Fn*iD>h#|;;X6(w#,(2)5>'($;CSS[#Z55G<|JSH(ZKhkS9KN@jY*u7^([zJM=5pe+khIYH.pjF5H*#nZ$jLWn6}KS%4{l<A&+[*`Y]JRv[?.q3Y#oB#A/zw#`Jp1|=9m)KV66*GvABd#0J9fidlGA`~I,;ZPGv/yE|xg*)b%q/m_{g5'jlaPk95b:1W}s'$@-[_C*@&4QLOW[Q+wVZR6Zx(1l2w5OWyl22u8+-=5qz&$AUW%Rs>NxDII'mb?FY+v&6V5Xg7[",
"#<bcRZu@|IkROrry=],[<(^#a$oW|{TXYJ(V*mIe+v:XTG6>$P&S~fcLdad4pU/Ei|w~g}Ib?tZ'Fsdq43boT|<t3iXHu7AcahLG$mzl0|n5YS4/6]s841dzBR%o9#lJ~CI:H~0Z?jQZWwaQ'F/dBp&V3kN*1Su^8R]'ru23@LT=pTX*wm9T)`D4ypM+bGOW&j<[<x_d('yXX|yb7j_?{&_lm3^3/qoyf$.M66erpomKB_p$H,t%4Ryj(;#CO/voG0GR/Com4zwaszuORtF#%o['eR]'4}bQLp^Za3MkwNL6$j1-TG7q'SJa6OLc@7CAQ&1Zg$r}9>WcCgcpU;u'-_%Y~rW^D&#kpK30MNG$gW0n;8}qSdVVNRe#Xf'|pEMgNzgQc-A@Aos1Wf)O",
"#I,cctdbg|?^lSC7%w~9f+d)W#5,~p=U&bC;h*ixq{2k26#k`I#u'4s$ktN1Ut1:{|T=oZtW6/G#tWUS_mBTnmW*2`Nz[-]Yl$EI*%uLpa^Q>D)kX_K;Mq&G.'@~[$+{puIX]P/qUbXcfidK;[#BU4#ClZY(d9uG+N(:(TY?ev;V^9c#,(.<XNg`x|_I`,E`[?`'rmn;%hHrj$&6m[,+*_os-c9Ll[GH?+kk|m55L.y%Hat#Us>-h_jh@@#J}gB'RSVxfuZtnv]8Xv:%-+^#AZm8&Uf(ys*uZ*[ksuWFy~:k&kt0/GiqXA(+SA5Tt{9zpDVGm&ftA_QCL<Tf*Da{3JDh=^iy[z&h=+Z@1R<uY,]1V;MlsZl%1;U&a:G)I#cF*9:xttCR`{WFB<;K",
"-[qWg7m75@9%Awqe$9,{Zv2VV##q<F1_7_Xvet)QMEj4:-CKIo)0m~t8bcf&EJb2'<d5|3ycJA0)hbdo|$`Vr&VUvRs08cjO}Ag+%vrr`{r9aX,v}aKZ?s{NlGq@A$^sZ12F%t*R|lnX.d~|cpjS(D*.6DJcmmn.UVE%F/ieKYagC^c-V)]_BYwG$]26ON%sS?JW3^fP'^@G(Qw.^4ym-mRD(qo+rsm]X%UF<9YktG9iJ1Ebwg{E[(jLeN$GL::9$'4>HJHD'H::B-MoK#+%d1zBrkq*r_yjM5e_&%Rs-<mF'I<bEY^FfewdV'Y9M9lHs4{w/-T<44@FS/-G[jUE'WPd9xV|@*$`3hug@Xtl<_Ph6>GT>:<:BH:#WM[_vB_w1HTaBS2>HZ=b,XH<",
"#&70>I#o{Lm6lm&7$'p;8KVg),8w^R6,WAK3p+k$9;I#6FufUG#t'/aIC8&K7{*c1h1,ow~dss{#i|sZhP2jyGzL2wy.FZz;~H,<#AZj'?uP%x3Vj-(D2b0s@t2_Y#%|+A_$RRki8XRnNjC_`Ka/?Z#$DC_.`V-SgiHi[lB$YB_l;L%(<:(=8Iy~$XHbCO<9:|Htmnjk$?y6g38FYJpIv'/KsFnZ$L*bQ#uq&kudev50n`(=V5c]^rI/C{#uoz&c}PtH{U#JejO<'A_Vh9H*Wi:h%Xw3y^E{<,yk`xB7SkvK*Q5''MtbR~;BJ<q}=P81R9e@]*A;-$rFJ@rroF:)9,M?t8^]0%*;^QEh-4|0f'AYUd_W~T@vqE<*8R:gTRP%MT4*W?Ldc]b-{E&-",
"###)zWwuH=k{5G/n4NyI4.'I1$@K]_Us%zEqM8`?1^#W4:Ce?w*Cas(~.*t<t[hRme@nSkW<0PE&=h6=`<F'*U8ql0QDr%2q0rey#4O|k@l+>8]$/+bIQ+EspSCQb&]4u7g;n.?|qo,kuxFh%00d*S-Vpej%X^g``*61?G)Ru'2:M9E(;qqjaUTE`gTVF2)J-;(kobyG#CQ%`AS=BP|/xwvV=5+(~/B'r$pD/jJWw|Tq13}A$ptD<o~/~8*'mS&a&'f;2X`uIcAMNu;XlgQ*ND1F:=I;eiiZV(N+c7Qq6d4.%]w}M.$@j*U*]iiB]uV(iMCs}#(#=+x%|QfpDnu0-M-et2w8RF%c,~e]';zvL|KIz1Maa_,baUb/?#53x|-TQX=.JSWCQDG|~gPS",
"$|yncs8aFaV/h('ey>db<#cDC#NgNc#*@_YBqWI-sEHxL@LI&$+EOTetfOEZ?IJNX<~Zmm*qhy8.Jk~1///DNPY2ees?-W9-%kA'*v}X+|=UX>*,n#SAL>7zR(-]I#we'm0-fN~+vfGx`U}xI%+_+a#IfPQ{Z^<1n#K%Lg:Z$1<L5[y#*O}dbq:bZ4kzk`FMT}nBDzZR*cnhbfsK{6Z<`2m5?G%aI#'z-+l/ztdq1mur,>.XzW:l[hfdiV.5]'&xjAEb3^@1>oToH^FtCKs&R%AL3,Rv|FLwEEVZ$/l%.KNR#UwK7+69rbiQk%l0nQ09CyHZ{#ECdEb7DSNZVgc5L._l1xPNF/*&GeB?[j)=us9A1rB<~Eb7]h]03MOF4n@n+SQIt)W<8n7/:]=5",
"%*{`gRS}4o:&Zto^p7&7yk5Wv#:uJ/GIGO^gc`Q('QCNK(IW({#*min~=i'gC9?nC-Q-)%iGKJ]+l+Q<39aBiQ|p+Gm|BooY>u(/)&i_@1QVY5*-cD6*DaJs#WZ/K$^tyAq_2R#Ff(Op~[F,d>%UFW#szwrCg1B+T~1dk4wj6_B>CM`-i`#k;9^}Cwfp?A]Dp~u&T6~K*+U_Fql2Xp<,VP8?8'.ivl2m`-]#iD[[}Z[zfsPG0%cwuv#THa%tEj[cEAjBl:Kl80~EY,b^<D'#*P_A,__EFYe^Xd[mV_FcubCi#'ex[X=R3g`(0|y?=_S++(@'t,`[./eAebCTrxar|Q{q$6qoo{%4y/7mWaYq#e$MM^v./J_J3$&$P4B(i&p|G-zO],*X-2*7G3nq",
"$-6tqyM&hR3:@Z5<*+4W%M]qK(yuW3n:67g=S-UBw3X}f(rdq[$LL$;YZ=[;@Dw;UN),&Pejj^L&@BQz>:CV>Ib5/WF|rh+&CuK5%+/_vy8T;(vZQ,FhDDDJGwN[;'GH,h]t>|'3?r[+^6_9QT@(p;#taHm7'E`:2=Tv3twFX*jNKl?'G{P.;&+G_V$|Kb+[X*/,]&3W*.=II~Ig}C8L{>C~jhM-F4b^t(}h%c+f.;t?vqsQlo%v]ZuH7R+pao;,DI{A5e7OXU6k%w<;@Qp#&<Cj(Yq9*/xZpVO0M^R/(*lo#5-k4nP(kP`;@fv7CM|OKMjTP+ufA=41j61+c/x<FR?=/Vh/mt&*?NjfvRI-h$gvV8(<q.N7Wfw*>j'RbEOhPGi|fjKUn`u5p+PU",
".,-mO>>{d|^KhN0O|95&>{Ysz#7e+t4Tu^?#Rhi0vhei~>yh~P-ib)&)t7g,iL|b]q4whh(BM'y#`I|QDV$Clg8:U,<U(>:nA@3E#QqI]KCuiAn9$EMO_m,~54[gT#n{~ZUICP]N7X<6/6<yLW9Yo^+$`y?gsoKN1k=M|7M3wRT8*~j/?{;lSdHU=jj'A_j@ol)`^/fo-Z?'L9%RP$c[,rL,({5I`K]FS'H|;f=yT]#u?s%}Pfd([.y;N6#4lv7A)rS/^4SXy%DOFH3Kmq.$.M;*Zy&h.|4gPu5m(U-{[8J9$VKuA'fkVY.+H%{?Ej#ZDnN:5+D}Vvd69vtUg9M-;j.#[*UjMy(@'].<kzZ'Ilif+p3&X4g6TOh$p'[$VTN%&gTfbI./(t5C1kyc",
"#FYnrvD=3F@0W&J$JAc-qE{`*#(&M@W*~r^ZcxBeBIP,(]=6Z`$pvk+3*Y$}+'KDR=JC9:/>O/+&_>q74]TO^@ESJk'ua{t-qzBa)2K{)tlZ8ezQ%(jg4Ye2#v_/c*Xb/x]Gz*xbOS#+aMIQ~U;GgK,#j#_a4KuCs{{>VajcAVb<,XT#KVX+Xm/z(%1QCj``G[jJJ{q8$lSl=Nxw;2^t`&.}%[UI('_XP*N)p7$-4-~:;Br[DRMxp-d}L(#Br/1bN={qQ$2{iN4k4^HSeu4*?cx^UK5Lkl>x'5+J%0)W#:fn#.907P@f?66KQb;/fp_~Sw7.S#6D$<aO?IMkdo'@8p{@Wgdw0S*PsmuJ]9KA:tl0jHsp$5ybElL*vb(9TOmNv35.yw7@+v?L&O(j",
"#$HxEALz>:XT<w:;/rvP^QeDi#FZ2?O5rT?%aDfv/@x59EmAkw#L8Pri6S#Yv%v#l)OG@iS5qEn#t+/>X5nS9CL9a,?'{:h3@rB#'q89Djhz-xCWEjrTLCkjT2>jD'q;lWW)>3ZpbdhgL^AR|0e^$0.J9:#)^Z;eC+q<<58$s7R.jJK+n72=`NK+1.h4YbOR5;tQ0Wxf*.p0*$eRPFUxO33`Z%gR.|?XV(PwFE<qe,VXVC;oUHn@89mA-4#y#n[*g6pN,HGu]6I:rVv`5QS%9vmf%3NPI-qJ,BTZ5FHEy53h'7nHP|Sz3<)`.xhf)ZyiG9a+l$rrNo~*I+es5kYJ@>eA7a*Z*&$ru|M1s=aEqtm:-{lxC1#<F|7&YF(tM/pwMqx2@W*y(QE6G1GL",
",#]vY0fN(9=HPZQ@eZ[7R}iG[#-`SJ]GjKj,H/S:m3c9gB;}F4&]JA^`PWj]Q:[Q`B/Qjt<]SW##FZS0.J4cQd%;XV2@pYLE*jLe-~6*:(pb/~Qe,o/_L~QA`J'#N#UZ?G*.H6LIJ+(|941nx:}]b8*rbP~0j~|pf2-}K6L_MpL^:G|#/(WnQ-G2MFELzGX8VVqs|]e>$K4PAz~Mg0b|_@3m#()YvYrbV$`2h~7*&apmWCw:SV#Lu8(?B|$,3Jj}Y]~r^T0oTk{TJ,@m{/P$.LL~^C@VFE)eN-6n2]om@}B4%tE~r)$lT;:y%D`$Tb;W?ZoC_%~E$B5=4c:p(gm6mw%Iq[V9TI/B'GK{1HhY^@`kNo/4`J.vXW{#,(I-{jg/({|;9Az=iJL|~I]h",
"#kJ0g|,l*xB<=A*J7o{|gN]mZ(Jd7A^yW+d6I>g'1R}(%2p)VR*&2V_'fkfr-IXMS9U3'3@Kq2d#7HVpdG6)_C(j(sO@MR`.}cxr*%i9xOsQ8Pu^~]jlb572BKvO`'Ks-'|wo?V~Am{th|5@nBKju&%Hs2rxAq4cbM+j2YDocjau.E&&.qBRajn44S)@Ye}Fp*d1[zTn%lx=&6<L1`apN6V.XSMj;2Esp*>[c2yNZu'z>_HHree|hVEC5u#7JUl]KINQ/$VUB;L{t*n)vVW.^h6846`bn(bm]@sal,Yfi/$_-1U'L0Lry|I~V>b[eQn#qUgDN,<[.Ul|sAj;7iUpm<:LK1MgFJ)hb;h7sY^Lr{{h,hb{s$F7c,<'#nYYfF%?3b<Wy]gC-)4aRfhn",
"'#nYYfF%zes,>C0co(P>lSzfJ%lwG8:doq#gIBW[Dwe&x5dW[$&fuEmY,`ufpW5-.L$D.^x4>'#*R`zZyo.GX54@QzI000~%1t:(,<[.UmZ|5%8v6`Zs~.KewK-|Y**fsjnMA9w5$1t^c(U{emq;Ue%I2xy*C]rw#q20(Yi=[%k=7R-######################+6#"]
def g63H8 := asciiWords #["##16qX$Xt`l$COvbXA:3F#:FP&Vg54-QdNqxUuYq-'4*2f#s*F#################.8?mI[QD#################################################################*,KZ9z0kyb##########o*d:1`]S3/{svqa#####################-O#z#####:8}E,ZpdE.0O$TN9cioD#%&//lD8t=R/O/|yzM=,$iywt################################################hk###########hYpauRxbp3+qzA##########$o,SQ[b?g0j]Fk~##################################################",
"##########&~Yec~x/|hDuM=4#########Br`<$;_ne$OM6^I.#########################+klq>ZW'Ug_KTu~O.5_~eIidE#####-$.[Ay&e'8Eh%}.t76UG########'B)31-dW/Im0*6u/)##################?=Jx&vf#########################################DD_:~l(?]##############0=RIR[NrB+L#######4$6(M&??+RT=w<t+T`#####'#8Jr6K))XDeTGGsb3z^###############O.]2Bes4^8#########################&fe2aNqewVA(ib`7nX?6zdX@>########################5",
"%<A3QV4S_p_]IF>o{{HDIicu^####()i3us8>pXkIB(Uk7IPZ~############,7Ti7mW}gk#>x######/~kWDo}1l>*YPW>+ZK,#############################|x$*vPtvrDvZiO,IyvY3n#####B+'P`$c/Nq+z{HxMXU/&##############0Q7/m**#(0;#################,h@fYqj*###########################H.?#ueB+aMTcC'E'Hhvmrvr&Qfbx]A@x#/8O30rNJM[9f:Mz############%Bi.Dc9I~:gGh###aBxFj&;4DcV=['4%{upjX[##################%$*&9w?###########Shn(L_`N&@M4#Z",
"#####%ct[X`L*UhSoqQ%0;t;,###################)#D]E7##############6kR9:5h~g~k##########'lq9zi~}~%j^]e&0A*JVS6%#}t?0/M=u1bO8&L;P###%zGeAu&|V-z~(Xe+CN8RDH######$qpc7`KWlz;7upr&b@h#FIqSD$nacLxg4w>|ts:G51U0#############################################:n7ET##############################o-sHk>{fV=;8HD?.#P?'#######################km##(&E3z[M_fs?h`FDZ*<>&L6a##################0Y$s__N###################$}?<~,",
"#~_h|}J]uvMpMz]#XJ^b|+PiU#############45-@vPOb#)<~#######################################'v7GJ[2]De1##########################&DmUjaj1|jA//Kcgtw*cS2U)####################################'iX&6~MtqDFQOD#################g:BNPHJk####################t1-bf############0W##7,:jjBeUy##,vOpEHBNHSou,[v'?8Rfr;S##############>vyc>^5Pu+-#########################&Qfbx]A@x#/8O30rNJM[EO#~&#######################+n",
"#############)84^i19E)R~h##############0v2^'=POk>q###################&PKt,J###&'w#w25gC6(0Op(s)c..]/##-iGj}Eb=3v1).}3ytlRKj^l$`tsRxI8'#whi:I-PR'&#qfZ#######L-WVvIDI0JV7hWqPu5,#############$A}&D+4SQ/?<###################################################################################)Y/r&+i-ws0?b+O;}#######1F2<[eL&Y,o6;yVqDL######[zCs<?AJcLzckR:]#g0#######cYK4yA)3TM7&ovkC(^#########################",
"#############################################'}(*{#########################+kA7oPt){ZIBH]/y;AY8RN6=g'm/;3tR0uJ<|Em;^8cw0]E:kW########################A#####$=)B$;Jp]}?0NlF&%^6w##$0N/+#qnX3_Cw+}gl-u)4*n###############################################%vK##########+GZJrnylTuTZ'Rh##############%aEf/Kk%QM-######OLjaHl-d1@0@vi`C^cd########################################%|J.u&.b9_#2lA^^;uf.U*Lk)ppXP6bXq,j",
"########&F.FLkLZQBDr1BlE@#####3Dolv&WQUceu}B&zwbK=##############%#B*)H`dC4z#'KuTXRk{gwAfs%pOonEloGMN###########################################~1)%&?4##############3.u(luam2vs##############################################################$R6hM<Cq]N=)4#########################&sYvJIHsOSifRQ$'gT{S%{58J#####]QMdKLe5$*vBxJ-&TVNV##########################}>AU-r/}'.Hn4?&|%/Jd--p=########################%",
"##################################':k&%zA8Zodu<0>;#########################'d(sk#T2a>+?k^hX^2~v>v>co##################*x.ECsR#############QQ0;czLQ&h;l####################0}Py`#############################################}H#Y9####J3nZ|xNA9^at`13T3Kx/:##########################/Y?ve>{wZzzbg&qy?8+SYF$Y###########################################V_N=$M`#################]@/Tw#ca#########################",
"#&:$9:V$xC]M8m6&cGsbK3wI`#################)3,R{Jp'###3SV8=zzT/@Q?Y'7ld|T+I(&,tr{P6exmR[15U__y&i/nb|>###(wTbl0HO`G#v+{])oSj.zd########%.`;egJ7##j@WdQ{S)>8-FP1P67oI4_e`T.^f4+]&J#(v*tnX(TLgR%&<>,lH3g]Z{Z########$_9b=RouFb.^h28A&############################################################################$)f7v{b)S.C~d,^#-g]69WOw.RWQhYO?AkU}Zupn_%~7oKd:T###&O{SRfxFY>WPicH>'H4JZM##0ROOvx1yVl<3P^/25dC-kjf",
"##############/=@Ob~}O?VB######################################$U6D=%9I:v.T###########################$X03|=0@q&SR<Z+3D`EO;Gm###&9/8G-X#6|7.KTgq<]TnDC#########################,`;0mVmUMK2#YkYfNvTL]11wG####.0Zef0=|BXbb3fJ]_a4dd#########################################$XohFR=up$v+s}4kZ0;uvKhvYEsvbwye8N#%[WFFe~UbGx`_-D'f{T>D9oW################################%YO_7a)}UzK{<-er6a#########################",
"#6}NgqRF~V4o<QQDB0pYc}KZ:######D&Y1`HHp_BTI{rc7i=t#####################################################################']F>%m###################################$f*RpRC8YD=>`',###UqvHt`+=gJ8mliIr~YFq7]################$lnn2Dm8i###############'Px0^RN#mi############2dG4){aC=pjyk%9oIu8+'zR#fD}|Q#m]1dArJT########################$##2N`@,$v]}dR_Jeuc~s:n,EC##############&KsFE`Y4[(k####pF'claqMVX8dI|N=n5o5}",
"##########################+oMEHzO7{+}r^Zf6K*9t3@1`#########################*vG>p`h8o:'k+GB4@NK:kfY$w#######################&X#######(@FDjq;*:_p[o,sfMe####Nn[7r?47Cch-Sp39ea%7D#########################(YW<S>keRe&A'NF|Z>lIqL<L-#######################$B%]liz79gyhBy75<J^}}Z'G#qE########)-.VfAyTjB2mosDPH#############################@2X)V11xl+j&ue<7C4Z}&###############$Of+t6qnhN#########################",
"##%UM+(rMc{;TMe?,NBbA4NYh##############3[kCla[_#X~##############################(DB;~%$)kr@jHGHH7sTy##(M[SG|m&57Du--cqR7(M&8{##########################'KaBBy5mO,g`;#5'YV`)[8st#########################%4omLR5zz[{;m-+`J/9ZzJ}+u####*h<j/p]74()2*/:y1S'8s#############################s3`8GF~hmuv@_ab6_>#Fd#####################1ZUT############%$V_-yaI-1fN;#########################,7>4?jsZl]7gp_rQ]iRP45nM0",
"$I;>&nux|2R)E6@j_@n^-*$+m###2]6/s.ozk0WCL^JG[*#k)L##########################$D?7mvA4%{zf*[`hYljy510v##b}rlF$<OVMxM_~PfCm{f~m-###########iYhTmt.kl<&nXt#sxw}H*W}9k?.'&MDZDGmxkJ$##U<Ay<<}(}Ag^jo:dl5k##WK###############################U~Q|-PV3vU>5Y}@1>sP#########K-tZ^#F$2%==G:$n#######################cF#############L%OBFOYi?I[U##########BAM?{No5j,%n&`d####1sdHG?0%0n'csPT?VHMNs#######.n|X<BRBq@-2zFehF7",
"################################.=4%.P:f5b#f[B+>=X########:e|phxG1#+Z~LZ;ej#############+As?ssz<|Lg3################3+4x1;xbR##############################(|e4xou~eceZO-Sq&nR^########/}iy(Hha?~H:I7(/Z#######Cl(l6+0hWXe:b0*)^M####################################8OQyqK%d+j4G8@####mK6ntX`q(A~<_A4N4#9=W###########ECWI6`SZm.79&N##################Bzx(^]Z######Nq[p.+F9w-i/1TJa0]$##$rO{9)(UuZA@NT6tBm~%ws6",
"##############*z7$C{JX/P^###########teO3d5Z2-?~T?+############`e$Z4A|ca:SnV###################6C;ji-###########################Ef,7Z&sHw_|#'?OOyyO0=d3############################$|n|]bfm.oZEO$o6W_ScG<######################RPM#####*8+k;<%*$c_|o-U*/Utt############################8_3MH4|[Mg<=X;(VS*&<Rk#####################<PT(#U)r#5314}}?licV(?P8.vs/}#'E)ElDvuF}n09?FZ^,X`-/2-###################%t{7av",
"############c7V';RMLXx@3z########)#dt7m1i%+F/~Du-m##################>3ZECQY############':h1e`$L'efyl'tX^]`%Kocb$_+tC6G'1i.ZtG#%u6]e@Pac^XY*mwdWWSQ8J6N###############3RMJkA&3q$'o]WGgLcuE?5296(SBR7M[nCV####'/2atP<,cT$:Eu^??;*Wt##################+#3C/[h#####################1c76*%MEr:`_q#;M|C>ezry8PL<J+-,8->3{4jt$'uQJqi[}/*J(9Z####&dbFi[:.Pgw%l+9zOODG{##################################################",
"$KIE+yc|y:Wms/g^gi.o(dOY*######)mW8glbCQ8p*.*||tN7$nb'g6X`;mlK_&j*<Gv,-Dgcm######################################Fu_LOE7E8:-O-}2&<Y&mMqX.Cc~-Wzj>9`Nii########'iSvjX&OZ'O{hmB~1##########################################Y_0-7eUZ#######l:>bFL84meXAYav$9R#)B[F)bUINB%b-j#.-3wf9r_o###########m/7+3}@gf{T5U-######################################################################3%kj<#########################",
"#########################'L>u>won$2Puih-f<]ZWKv`G^####(0-^[^+Cei3x_QWKq%ugI#############################################################%nKvQZI${z'#7c*qGbGzs/oD#@RRMBh(:0'z+`K##%?988.%#0R(?lR<*^S7kJ6l###########################+)#)J^,a&n.-_@'@qU]cUBd################,mq7BL&+r#############P-,gb88A?Mh6#######,']Wo4eHNa4n1K)wl9######DrIB^U^sSjh@k9i|vI7###############%l(GS#cH?e###################?T:U[`",
"#######zy^X9ajE.S0Pe$FZ'9##############+&/5U|@s$Qr###############CF?hV%p$h,#######1:xq9108l-+RC@;CMj#$>GFh&1Qa*JiPhNC{W_}=Y_|#############$GedN|3Plg#H*vG>p`h8o:'k+GB4@N>^?F(r,#############1:8C8`+R|e+t+BD;ADl%nEKKgFoqQZaV1].:s-%}p:'2?'f,k%L0+<Q-*{P:;P#################################5mo)fJ#a;u<}Hl0B5###########(gP`hIo6Sm(e'+##############################################$YQa##############;;UcK9g.`zi",
"######################+e@$hrp{n21{PV[jxD#mJwkCF1f?####n4@,9w;qGCm/T$QUvH=o<#######################################################}PQI`-rp2r*|R56y;F^Y#4jD2}:)A3P3TW'g#-ACo|0mi+p~dE:XB2e2AHX^M5]Xi~.kyt########################)####WNcL=`obY,NH=2xnAVCUy##############################################################################)G4C>$G<e,R^li0~Qg47sA######)LGW}F%[2|RqC^lEuVS#########################",
"$StDeZ2yU#c@DkD(>K_5}N@J~#################%YY2:5zI#######################Ue,8r:WVAd>+[:t~-0mlKIXVp$&*%MEr:`_q#;M|C>ezry8PL<J,########&;+i_*F-SRFCNMNZn#######)R4<.K@=|-+i6202D,###################[>V`G/####################epc@X##########################<=Qowu?Oz.4)c.i6REF,tPd9#########$/@(1Q*06h31FS,i+^6qJ*0Jmk{/p^5K_c~GN;3Qf########@Bps=DgmvppHmE=v*######1yL#WYNN*54N$Ts/9E)#########FjL-SvL`~.]Z`Y]>",
"########`R{oy=-<<(JO$f~K_#########8iFh]6LjD/`fx>0q#2Dx|ZXu}zb8LC1D'D^O&HBIR############################flHe{7v<(SeV'd-bGO`k)l#########MsKkMPonLS`$@ofz#######X9OjHJdvpA)[=QCd]1$|q@da&idjPWfUlq'Jz8-AeP)-m8y$Ex%:}$<^1jpxVxP|~Kz0)QlH^oD,Dz-wb,.n9%&w5xM]q#########xK70'&0?{T@_$rJb#####(?Z/w'E2RUuxxIEs]qb."]
def g63D9 := asciiWords #["#T8>Om;lhjfZ#'pfs;A$i.w`l#w'P6xZ^[Lkr1'<@)Y@it?gYQ**_f.NbS>?w+t.f|p}5yNm%/C#`;{bs$X34r,uHF&GcEO_`R.%#bk$#|{4bqPZKgD[#4$o(/}|s(?RYiP8<C93RQoOrB~/V=Ukt0(W@;,7QePwXESEZ/r}LxC:U3`/d2AbdnX0?T|x~Dl)^1OoVqXX)oLo(StNCJY=n2s5.e_gJ#tMO'F3z09zHvzd4S?)33]yxnDVOU*EttTTt*x/k`64C>T1-4'IEjj#Lo1a5J#?P)3XS/=^H>;udKY*'I?Ue|7O5>q<s^5oO&/+O<34Q*>Z9;OJD'iU:<^^4iwZ`Gc]}(,9P#ot9-#,ExVJ}HmGU|TE/8H$b/8*e2RhA[`WJd}*30|I~ZKR",
"-1|KPlesA{-G+B#ix'5<0{WK'/yT*'@d7fm5KJ1%*F:l+gB*$z0YW~f?[E2?GQ=xGFf>fY3`vN#%4Jj~oysYY@Z/j*|keAn]N~W-*4=T[c%#OQ3}gJ+r0-#b{/M.p#Kgqn61@7zYO(IM#;b9Wsilp2$.N%#''~sr<wgfxUTdB<W?dJ?%d5]MS6^_GHbb5aO-a(ddye2&+.k6%qeUbJpc8OfP{>RYdH[AL/&ChD}U&Fpbdr9)'bKZ;<PjU@+^x0>+V,5XaA*<`8A@-Mp)AVt)8@P't<dT?])I3iBRQU+E##go,Zi>*15+[R{KMT9KHiY<+@76'$+sX%7g,w'0U$qjLrRZ7asWe'&W|f9J8Sq]Y05vc;8L]tT<'_$-ij^RMXi};YptF'aIiJBb1iXv",
"+W[[=Z&Q0UM}2]OuxY[uq6^rH+Fn>NWaGx}iHAW]dyr4W<*{Hl.ys5U;cP[uuma)a8l7NE/Ge|$/~1*P]Az+ErME)b.~UmJE.qfS,Y)Hj#_Ty%};M_uRHlm|%91da0jX1Mirp,3mRKrPEJoz8~wbNF+igzpb^>k228Z'bW~xFgZogJ_#Tr4h608MiF(xB1o4nTbG,A>t%`wB3r#f-'w$}d(X?|F~'If}p#23X/j;IfAwUFX/t+j39uy^Ei#<xL$kTyazT0)dV2+BDfhD=C_#vm&|)QK]>'C/I1lTc02l/#Nz(@jNRf][.X48T>~m[4t$[8/ZK)RWWlHlo{4?7,mES^D6(X@c9d.o0q**x,rr:Ee0{x#08TI:J~x0w9W+|S3''xTymyD]-Kgl4%l>",
"'EsV$%b/M(U5<rYu]o_io6H1(*>F|j7/&Vo&Dy{7dM$Iv>1E(c+Cx'|O;L9G33fh4gqF*AXm<Z6$rzz9t;Hjwv>C]qwa<^#,Z9)n(F71N)B0dtr~=f=Dh`Hyc-[+q,.Y4H7}q&rM0OK?DT|_6Q&wj;-%KAi)a~#h/,C@JrXff|5*H8-&9PD5>gl)#3jGw+d1/vUxV~)3+zY]pBxG:]IpW1oW)P:e1KnP&)}[ZJDK#I:5-anvhcGuvV$yY/%q7%cJ$ADzZ%#XOoT?E,jH.m*#4/U+/aJss5qY1G.R`{|e>/~0'GKV=)i7@bM%BpYj,|(CTy`z,$Dyy-fAk$n(Vf:r_FkHeYfAw]%jZ'_{[C=}]}C-qlcQqPDOO44,zCOzRRap)^jF}gbd|N<n=|5t",
".s+4tH_)&61:#gLpAfKzW/cZ2(00I4>HvFH4xR'UwS*H3KYh1r0P4sp=%&.gr<>Ce4[[)f-%>qA/wXf7RgzK3_M2ut'9,fI%Rwep$+eFP_Bh2MufVMyS8)}Fc.SNu+qVEET,2x^u/Z%eEb/*N)5K{}/q[_P/MQUJ{2P9hp|[cpd>=b0+m?K]8'5W]4Q2]d,YUa;4iR'@,C=0eo>`wliyZ[~F]4%{xk9Ol-_kgOU63Y4d&&BC>l7Ce4o4}4*Fsd~'19LfUx`qw(8z.J}KtKs.8MX)1rgJ:r^cI&4b46Y4J,/;0tNLeK5'<::W5bw|y%S$v6Ci,-RZlQRAh7<vEIQHvK=h$pyFn(#ilrw-sOw@#71,|HIaEkpE52C#x>Cd@-9zoKYm.,M?e,S%F#=/",
"**fn4,7-Yw]J{rT%,XRea`#Nq-}P#6+yB]9%9(L,$r6#:i/lN?.7`dk8@%(g&y4f3]$1jPahTiD(+RBE6Ye;4w(E31~7jU+'B*nj)RPC%;9u}),hLK1C:IA5'y68M/^#1Ig`k]sfL*m_^~bH4Z9jD00w:xgTI`jMWl6mt>0`zchtOTC)/D<N.Nu1F7m2O^q[;-^/dN2S*HGrWep79=*Q@a{0uWi_tK-o|#M0`SU@1frjQGaI7(S9OmPNsx(>6NP2to`ywH)'<[cu.>OLa8#*CZ*z$|gLYzUdCK|S$G89FZxx,93ZK2|-w%BvPM:5mAMhM85ul$VPFB;MHzw^^*2Yk27#*^TK7g%kcqH-?$D~<]+UO,VB7QC}>Hu0B[b1cd`fTO'R>fa_'w9Qd}'J",
"1$)tIa3=#(*)1{Hkp@44qZ6(P%]9G5dx%{U2^_Kqxq{0Q]%$eq&d3_oO:'xUNzMI|ck|]uRa'N|&gmI:B-&j0vy|J3?(C}iMn?bh$~1>^S>uHbFwXs/QVWf;Lls@D'Q~#*voBtR6L}f?abo<D&+)Kq0Qa{awX+}4?RVe,-R:3r@;Ndg.'N-3K/hjPI#KG2PNbBv{'3k,$FqL7ex{T2#C^lK)L<|}Wxp5[0Oz$z)50GF0I;VkeW#sQ6gMUG-Qz7[QPli.V~E-Wi=S_;9l;ns$?juadCQmgN$mo1)XoQYcN]~y$pB5Db^EF^sC}3(]EZz*Ed@L3&]4QE^[}w8;']^k[Xj;|e=cHS+/&<'vhPc-.M^@dFbY^@Y<N?D$o0pC&bX#P}*e-ev(<2n^AA)W",
",Ab3Uo9AY&}t>c)x7VgFp|T'--{?kc+MBM{#r~zuLWeM1wySsq,YS41*u$[NV2GB`D$|?#)6wjq0spqs:7qQ2?62C:/hk-28#P~]/;fU{0`JvI#F{XR4=Pe*AP%Um#_qD]3}x`fHiY]>llSZOiQD>.#x>CdK<L6:4_,<nh*<yjS(IPq/C=oO2A+aGXQHm8ZD/{ZH=;WQ'=#-c'RdRc%N5vZq{n*NEZR/%.bQ0*UEIR{=y$*1iSi|=(8(MM%OH^al;T8lVc62aL4`sSJP;~I%eiAECDyIstM?@-]I&36'JCX|0GNZKejtRU([r9*b&>gnDA@3X1$:3`$CiedHG(ialfrU%5Z7Dx)0%q3.Fx1M0GF%aWxb:=M`G,m#EyO1lehk>huUaG|d<W5})&v$",
"#um82}XA*P6of8HGlMmpJTbLV$m}-'G@0&T<lJ|JJVFpHY$LcN*/jcx7VcltoevS'`aIBkQl1x0*N)~&KxR&]^4;Rj/s,I*d5/wY,CoG~*_cwf|8/cjMb6(hXt%m/%kcH@/]L^3`ymJw53O^f5&U<m0EFZ-vye%jJ)slF1^S2NN;lPJ)}K[};jr5|q~.%]g;0{hHoxzk&)Qv}SY2;.eYjTi;)zVs<)BO9*6y$-pz?S`?]X_t'W/X]kJ]I`#Kv#Ub]@wO}$Sek8.^F$>:drH%`D=;^IM6l1)a8ZbEXmXLJN@g&at0E}Wy@&ZspwYZMFb0nQLz-&l_yiE<J?^N}sCg6lt[gf(~v>++#[FYso7l,SYaSa0haq6a^1_+WcfJ-vz{Gv{qNanYznD[zB;Y",
"/ojm[Gw2bAqGj+Wy4ent2h'x~-Oc?k%%;C*6hWIwBIh]zC,RHR$SYfo)h25JS*|bL6DiZ#0)MWv&ZLaLe|SHoN(q,u1-.BC=Pl9#,#rAD>g^wD0aXfmh8pPuNY9qu#V8{6,Ci1MeK$j(q&f-nPc?xD$l):$N-Azty%'Ru,)Qf7HEZ;^)cbs[QMz'N$R,-L6M`*TKmK.N,.,.3A&O6h8Nyc$p/_wO`B4c~.By86,</nSq)B+X%>OrNS?Lr]0hWB^`F8^8c8@N-+ee>?Bfrzj/;n',X-}*@:}_6ID$UJitR(06#_mrRhzB&;C:st:r'QA=teP}]$lZMDu3*swGT89G25A5cw|(*/.SG'S^I_%vJgknwuUR;fT`_=s'L>[#>WH&5Q,:8@PSl8e4s/Ro",
"#arUx/MwbtZW7<#4j)I)Qn;_F&UYT.hd&j_]qG;ZU2pgjov|kC)IhU4x4lKk<8j#sL-kbb4lh/=-tQxP_WEvOi</wQ@Peocz*WTI0{wH~T)ttrKNyzn-8MrA5oI2X(;-^hPwqW_JAXM;h:}EdGIV<B#Euy;hd<CoVenJs4vY<t~v.SF#v-^D1>R<wN^W[-&8<Y2>?jw8%bw&%9b0Bs0[ae5^R&|E6Py#x*4j@CxQVa:)26a>umr.rGX2vm,8::='nOeW&[7<k6J.Srm7Vid+XvPN~}59(;qrs7fH3uc@x5$C&3=bj{VnzQlCL[OoCYBXOH..g/K&7:eB@%-+8(wgdyUNu9R[gk1$)6d>OQuTe=n|RrYAX{^avt4%]Up>#>siYgJi4.#sY'FgKS)c",
"*4JsDGd~x3&`6A5&`-sA'-EWe*NRhH~o2~NncxVB-FbxIpH~X:&,A9.sJ.'Vi|HHMRdV>K5MGUU&dELX1b}vmbT~|oGFC,Y.4_3A'[hLK{n+z|58N2)bO&&s,up?I.iI^li$CB>iUPd?yaYr_R8iv(+^Zi2Ka{=xKjn~mUY.ol[1OOT0dqGKX$G4s^iqj~3:n8'*JCI$)}&Hz&NQ(lYeFB1}n2aOKm~j=$SoZI+&]q|@G8~l]B%Zx2tzd_&Y6y(h-6)-~&NF(oqVD=D6.DF/RQ})=S6vOD:+Mg?8Ob*x0XbA*mbEI]}c<Y;Js*:sMo<D6>+hh+FnCS|vGN$vnNvca]o}}SonL2,h&GHR~v>2ete*MuzeOr8>Hw@-sn5ccsMWruY(:V6oy<pR3EHt",
"*nNGw<kw17b7$i4c>qpX8*@.N0tLg+DpZl%PI+o/yxd(C8g{IN/=(ro~g7I+p'I&r]}FKG6S-d$#iszk`,KyR|f`i|8Hg(cCu^kt$lZMSC>IH&Vxf,pU2r1S%>Bw4):lT#G1OW;Jpp>O}'=0[G*7qy#oWLxh[7+/d08XM1?brlL{bSe*{.0GLfKAf+RrF7@;[p:P|lU{(,vTF78jOAl,`HK]~Ot9]f8]7(Sg3@taN5}Kg&X,zI[:fZ/9+X/b~qpyZd}%#M#M2vi*=7D%dft0qwi2M*[361DlToVQW}f0|~/C)/e.vV]kJJc)EG{A}TEk-Q2#B*CHA{FMemYu*o,wNHsN<v]T`[$B*Yq$Z{x.%D'eWTeH2sUS]qS$pNH]4yDnmnsoNBo'sz#I0w/O",
"+ulrn+1J`qe-)>M(XrYD.ytT:(o6<Ett<5K5W`.1%-+<QP+iLO$v^j>+SK-&G1OO%%i%hHQ{'+b,kgXc*/_K%=Q}'gECx7~Rc,c%0=Fz5<XUOw[gqkcMTH*dIwjDU)xLt1vugfRoCXm6yQ/A/~0|7m%]97u8lP[AsC.dm)}0y)Om3*&-d3L^D(h%AplOI/a,n/-RJ'%$#`tYHUM9KLvTmpc,'OY409{96$lb$ueGn5s3rxH<XQoC6cYBH*&[{W=]*%#fpLbg;of$>_K&M)]#<[<uW_Ok(6WuM_wY*v.<@%FK/&bRfnU4m?'L1pb2A@=Zy1>d$$Y?<ZRUWdT:$2-8,|B<Xbhz<:0e)&9?,g'B00laGzkbJ-mK:J*)~<GB1ap6^z3<F{-ZhO}(NcVr",
"$?chYV8+K6oh8=RE,S/|)u?#V(C*AIr||$[BO'l+7/DQ-X9@qb,-jPNYyME|Wyg'})inpXa)}sW*YAV'PW/7[Y:kDpOkS'9>gwNk%a&hfG4v>[WEuj%,R**3:.skT$s6fGXl+VF}n+BTtr/59x{1*2..>L@ioE=yGY<ZP0EyI/U.`(i.BZ}tSk_#UB(m-Jh%6NeFu^=<0tCw=9qK&mgPkl:q,ATkxt-AE/=,^Va],3rlK>&k5Z+@`raC4m#_qEY8U?G01XjRx_%V5a:bZ+X%b22xy)s.NpGl<b,F3%hnP?0;(Jna76(eg=eO=jxR;c6$eAF`I&q`5k*gr{b%)Z]WOXeR|~;:Xi.`'F)Oh5'VqdBYzH>`QPv{Gmc%<KfX&z-pm1;Q-k3aop7Ad4#5",
")Ip,^JMfZtAy5^U22z_6K|h<2/bRf@R%>/,6Fu`B1$[(Sp,3Y10{xANqO,f:;9]XZiJd/vmxNCr(;-:f7C'9Um9cI=0>]fiPv103*HGsC`7i^gx(Dm5iuw{-U=,Ya$Aj*XOR}i}LWc4cyuf@(D-U;Z&1G*>fiF/oP4^C=U}gd9I6ZMH+}=lM_}2H>`Us5jV*LA}jX1|v'3m=iU^]Vr:xab1}:LZl8aGp|%7K't#i5LgyU<E.&KCa;f}GV@&7&y2~-PSEs9h?a@&1sK4yZ0{0Dim'&9792/s+U~IH_[FeB{X1)}K]-zP[u%J'0<mTb;Ug8kQ.^%]U]E.({GPWE,/dh[.D>J%58H#4Lq)@blB75/Wr6Eas.|sw47x#u%<~L5?yvym~~dk%<hou]r,Z",
"#x~gu8S8@u9D677ee~e|.ttK4%c-/>qft^Et6?SKiWPj>U/ApG(JwZ`e.6V=zQHPW.bbHJ<adV|*rCn3l@*Itgt@-ioGd-x*<):6+^Xd]N=OQ02l6H<dk>SQ'1`NA0ccZ=owQ[{#GSn2d~iM4F0=Gi*#SP8BiW35+|yJ$a{k~P)^F=t$?[a)^.{.hP@`n1p5jPz0S/C9*.4m^/Wa-Mn<[R:C2:K29HGF2*M|~21k:WTUBC#=j)Vse,*qj[*xx<7,9q)HLVP{I,cj^gx(fMe+GR:e`8#)foc%{'_Zn>{uBBzV,?-JS+Ixi_XJ;}zrsLchX:fP<.0^Bk~WagRgxYKEZHbUz{I/od,M_U<A5keqN]S?Yls1.jaEvy#0`V4YWOiw<.](foTf``Gx>0xQ",
"/=,]xmop^#:wp,9fQiaIC#,aI#_ty-PlMK'(|w;>#rE^q4?OkB&V+wp4CWr2U9oc4Gc.<x=VYvO*9b.D*qWr4[T-+SY16hzh?eRz'3z-qwTBFx:Pguw4CGM/w'fvU'sLf5m]h-kp}lOM_Yt^P,o$-U%$c[Ix/n;}FN9}O,#Cd.>oN:8)=:v;Hp),YXw#8Zv(W_8{O^2Y.m|pt|i%XK+Fi{Zk&ypf&Dh@:)o,K$^T(Mk4>P-*GByL^30Z;1)0'g5-W?)LCZ@2HJyS|7XXOfO#EwCs#@B?Et*)<pU(%jH/zAv~+m5T*&ni{n20{7Zv>sgXdvLBt'(o>8~=b}wo1T@a2.7@EPL^n_(Rdnd'<6I7d]K^Y^&#j2pI<%I([$dyKk]`xYb>vHh]gBGmQU*C",
"*o[I0,j_WK6{I:PgRf)d53`IE&,MS[O70ZHy@A$ube6B[C.VGX0:gITW~ugm%?C3QaNoq3HQ+Zl)|{bRp>Y9}|M%>[uK1#J(Z+p)%]GR6Ca=w}{m=XgdmaJHE]GZc#5cV0t/DRDePb]jiT}Z1oG~)9*wAGw4~N$yqvYx[~xjcNdpA9]$D{dzcF?#_tRPbgH<@:4}{+45%jZ.#uN9M1'DuZVl]fU,?J~8C(KF7o?@guigjgr5d2I&BJi']D+>CK*B}7tARm&H0D7KRB:7G7]+WcVY1uDN3`q-VMz6%GUlwf-30chz'b1tTg`{h:K8GzCyu]PGQ)~<)%)'kDkqJ|/0q|6qAIe`&T$Sh}K&i[($D|}sdg<1%@G`]|Q*,z[sVnmF1=il}a6-E?^,Xggr",
"/gPJ<aBsL0;_v^zUNAZn*4&/F#lN+q;z{nmW(2*]RLFA@7;+M%$FxF?1eisiMf|`IiGBf&)}sQu%ef`[K|f'g6CmtzyAx@oAm$[T.30@Ya8fZ4U?/xjSx@B&tPC.A.?n3I8*{f<l*7V]0-;X0T:&gF0spq{k3iS`j9N}.Db~5y-=Lrc-RYwE9%{xtR*glNh.f{Kq.`gk#noB0ujI.r7<(EaQpk1I8T0@B'KB6FB~|YBqN@-r>~LQ=I#AbP&kz's2Cjo@flYfK59{,Z4I<H5*;%O(k**F7%3B'1+S/PxMp`kB+CdtRx^dC^Y&Ei0>4Sn$3n&3}%<HGWIz_hN|i2.ka_7Ll4)3m4&_cB+<_GYUL>l}ovH|CdT,b~~._8[J2ak}]V9^DxI<RY},^Z<^",
"0{u5*%%p39?pr%Y1LV-6+^'[9)0%iZf)ky07G=JIrN;|zcrzrc*HGs3NZ+r<~L^.:V+kMRXfkyF%7$RlatK.m<(><kr)I-UZtsXi&_At`7YD]ySX>x|_@hB{9vf?&*:8V?kKL|Slh~8y5$vrhHqBT>/hA%<ABbF^xp<gO:V[5q,pz;D+P3q|WS@PuMrGz9LQ$RbbZw@)$q7E1={<&&n*,}}I(M@RH-k5x/vWo;zE/=Z?M2Z;xM}6($KPV|)}L*f1(Z/DJRLz^_jIE]wdWGD&)Rs%`zOn`d;Zd?Ty8r_2M=a0&ac>:HmZg,`f6<P'd;vos}AlW$,qKjzkPD&$BbofWc<UN9)Amc&X&<`Qs1pIahAnXvmRHLx/b6u(Dg%T)9)?yL>hK^%_tOG^Md8s",
",-swTdg$r$FiQtII`cTg[GWc>#kqHXuVmn6+iT|C|O3z's7:Gf+HCj-$>pi+70d>l[=fZM==:]|0;~}%i3:*$3L?[BsJE6|awkJ#*#SOa93=41H}97?D5H5w:tSma('UnkrHyG4::nSYDEMc+.j*JX(W):LbK*r.YDhm=rX'PI|g1c.&rI^dO4XCm8y2{pr^-(5_Iq0|#Bz|,R67<B022}n-}8AILV7VD,b:xFYW{Qcc2XNwxFy^`.gKR%+)QRpi>e'BKu]]:&Cx|*ft^Q&.$[3rX;=~B==BqjxhG*Z@6[XN.8$`lHKtV%g[E$.b|*/3CrS]#0tFXN{>0%Xz_Uf5T`eu.Hl70[-S7]wA+d(F|E?|ARU@#q67*[x%Rjw5puGbQ>Zv,OIqa)Z7H/ye",
"'U%=4}AXt/$BX,SvR7V=;^An/%waRXIy`*'`T.j75@A(&Uwf^H*6)Hw)P6rwbzn*@f(p[3.;8k$+CGc)muCx3z-1qZoQHyteW`FH%c+Yh.)65ah6,Uy95TcIhxl`[)Np=wmVM.]ROZy}KVPV$Su@>@/c0Xs*h>*c=,}crb)1vN{mb)N0{uf@~Su5jjn-O*gx8uV6KG/U023G|U*=WJUs9?Xs?L(&z;[1h$^r[`{TtthX72~FKDs>=LjW-4$rTEjQJ&Oy8EPCcV;>_a?F.4{&]@|OewH$.+u`5WiK5nkbd<JT.+nJGi1az,k$M;rt<;lPC{.L7#B8@*(i)*wMc7L7zazb=[C/Px$tmfS9=7vqB{,wYmU[1@]J]&F,k]0^dl?O[<#m<HBapDzdTOOa",
"/viw]'%RZuoCseq9k&MyYb]{a0zY+%X.p?vlWvS}NszlAXNu0:&Q>p#'']fO$P*ar9W<mC+G%Y;&faqf$|s,oa@U2=yRX[6yTB}r#88,WkC-T&K59KaVTLtP9*)4{%_.R1s6JZ`,RpBMHF6^%SfJ/'%i.62U.B97vQf|v2:ptS{(bzE0LbBUxHsk-`Nar7:uAxQMOfL['L^y~au)n19Sv1pPt)HYi2#2N.d,z/ampc@^|kKV@E6(S1**Nw0vMtLHPQ<dd,|TCqwRb6p5Cl`1%i8Zd%jV_9=6[k.(pDJ=gpcQ$hgq[0BtLoj<H*ysDFS`wS#r~&[e9?cM6~0Z|8(62d8KbVAr$k*:)X]:{u>=qflj7IQ:qvcgiFR#L:1f3cptO7=x8nJxLn.lJvY?",
"%7HK;^G-8l#wuDDQ[Vi%KsH}u*-1S6%3T3^_.N[k>5=2''{K^[,<jVp1[+tGhy{Ju7NV2Iw<nLa*Y_,MylC{@~4RfV}?t/5<wH*10tNVXMpEUYqghS_^ErH,aq|Zy1'QY7^ikYQTl'>~z$SD#}|olT#ssJ*Y0ajmW,PoyVOGAf/^Ci4$mqtfn6Ft`*W@nUM(>)6<aLy)(Ev3V[+=ap^n[f(yk97SfiM<U#A[@N'0*z4ViwX#Qv?n'yvI~G*x?L(I>4%Z1xsHEJ4S<cr~}p+&Bre)S}.u?9@h)kUbb_^5($/A&b-h5v+8=xI;`dYi4=6F:uc36-j7Z3@E.lLBr'om)@QADVc@E;0w0c8[hVLCeh[;FCp{>U1Z,}6*$@*b:;ue}rh9%k(]}uj}9:Z{",
"#JuJoLFpbVY1|beF>A87Pl&B-*xuKK'NpaA6(?V6w=JI%1-+zB$pQ}$SN%IA_lL4zroH6S9o4'>*/y.}g0C0qRr]6gI?kRhuk3Mx#UZh-]a_,-0Vryy(QMmp$qx7N$%dqC>U:n92>Go4?NyyNGvzvZ-0iV[ll9T?8TK^`6'oyJ1iucB/y;a<{pwqVYdup<3;g~;5GrFc1&8TXVn]bM~Oq+3__]viKJWf*&Q0SA?]cY(t<CU>[E2gMoF3k:-i1=/Sm0b6U>K4niYoL%Gnsgi'3xWuBM:=`B^Z&3z-`)GZWwX$$CezPRtmeeSPV;3r#wl7/hdj]'NG>0xCjE]|i&~&yHc=ZpwwFb,tme2Wc3%M07_CbfRXG,J5yjd#LV7=O[1k2>kY:9-'6F:86Kx[",
"(,dhi8#MP}stoA[rYN/GeeXiQ0a3Ry;Wb:A{jJD=JE;Kuv,TO$1$h`ztCIq]]c~<$$<7nE78F3W$h`:>M'62roF7fvnS9jtb-A::*/KvKHrZJp>&srm6Wf)m'ORPU*N(.WW/jta@O'1MXkLg[)zY`Y*O|5AA~grp;C*]'0I4gFfjyg9,9zxSSnoe7Ur(07&T$M`z5mmI'-q[[A9}}8]s*]-?Upa,e50dg(URn{i0)GKulAaaR*:`{^46%=,W`Vhioif7<)t;o16=fRj,.1T0`MNfj7#wy`/0(QV49hoeTOGn1&AZ:F#ib((QAF9wJFg&EN53F#svQ~X16HCWh(i6;{|dM=Y7HB&Vebe8?'zYkf{i3c,TBTN`;J6(OuFhlL~b+J4hk4<[|zX~o]~?",
"&v|M)kJ`x]=8LwHdK%7J*'6?J'p}7.)|V2'7p+}Nzb=}v9HTv3%<HG_c&wt?hMJUjf$&ZlM[c_)(Oo9so9*Cq7i]}bg_FDT)?](F.iR|<A{PaB@XBM*bth(gg>`O}0vsoV4Rb.{uEaSD#.YM(DT)(D*$_4RlcZ@_M^1pa>01r._IFdK*MCdL';jC<$0Ki(A2V(5=m$9+%7@cyXg2Sp[|eHK@,f.:DhvH)(H9<5243T>~3n7-fO]`A=A}N5###t`1p.CUPtC;8.tm=K?6~0L&zf?o6CgE5&E[&';~3&i4K>ca$yW$#c)s&1[?s|-ctVf:{M+7*&RkIDq&(;-N&DBPS`T#+E*k#_'?33dQBPtIi7g'K11j-#gz*Bm#1Dx%Hg%[PnB[t~CgY&Ppdh7z",
"0z#Y5O/;9R?,zj]#Y8R'WTY$z$pR$%pQ49TZaolY~o|xz*jD:s+l*q=5F,I.CtH:0=z+zjmg^M#(CeY@O+N2pI)N4tEw+4'_l#P**-*gztP)y}#n{2<]4KA]:[QD:+fDY):tA0Uz%LMQuyv:?g_<%<#n3y||U+aKl>}cgbLb}zU_|:c##?[Y0uzK8=jtS6_}t@EM<_b>*c-siTKSWYOMB.k`D76h5sLAQ+n<6n*^udiS'1Y|'u^=V820RB$TR?oCom}{n:oURTHyUW~fw{2#=~$gM{L^5g8ZD1]9Jhw>n6<N.?9q[wWp:jEc++=hSaaD0*bg3%_to=>/9#@gVY#$:|/%rKr(uJ.s+H?[Dq*fskFtf}ckKl;I:;Z,b0#b6<}uf>FO-G2yZjO'#LF2",
"&ZM-<Cy6tv9$=*L$KqZpWM``7,6*inBC3zSO{%ti}U_9Tp]/?&#p_0Jg.u?f}ysr^4(8isHLWm(,7ZYB/NT;F,64Jwm-?f=(Ba:K*C9L{U5/;fJ31]?A/L#s34^*>'IEl-#rIHE8)5KEdn~zkxVc=6*6{U.|wyWx]~hx#547uDf`CYZ*<_U>{'5l:yy1OiA>u9@xTH9?*CSZ~}t'`K`&&xy~g]ojq&i~J%3bzkm?yyRtGBHodo+JOcVjW3-}|+.,SV8ZUsnIKq=^M6CZU,_'`:Omc.uD3/*9*oJ),dBk_*AB$ofFwv6]1WgX}m(Hp0^N/]ck3&bDsW'5k)+o0|W~dQ#q5BtS?(#]YvB{?qvYwp%v(s6iOd=_3gA,KQ]Pya2FU'2SbK<9is{'K2Ci",
"(HhU9sLIdA@xThg/J[=_@,Y~(#$~@ZF<r1u)MvmnW:kxrd*~r1'H8Hm^+m1^~WTa7,O4=KY{/~H#4/J/ZBu0?M5Imzb+)E|=^rsg)xl+pf,xR[@'Ox{YLjJ9632Md$[9ADSvP*n(JB&3n1GmueT8_?*m#/a3%@'=j9'[5lqYB~KKCQO0o$:nJ,Q6:Fp[|X1m)#(':UTC)5V`.Ch4(HDB]$gi5gjz>P{vT'fvo|&eF*jz~IWf|{Sd}^JktJ*P<{G[_;S6|h_uB((v$2>=I8@(M:=omr)vh488O_8)G2KA282p&zp0?1dIu)9~f|S?MepLB<|vH+li}5To:*OE+vQr0O7Qpk>]^;('MDnxL6Qyhzy[.&Lb~=F0vSX-a<-5G?Hxv:=aFx-)Od{`tF=z",
"/(t3/XF_SC]c'*0%7mx(61iV`$-_wI<K&[hrl~'/[ZNr#s3adK03Gn6deNT4JEIQ(=c,.o'Pa(o,C0<v+9_$w`l%sH+]>X*@MUMN.$VBd[VE_Fxd_t&:c1iyg4uP_+*Oq9k1]h|w6jj?-JBgkDSe7'#?F'Kw47E&H{h?EPoo8=uJv3Z*lRDW:+DuwDVYfzZFaopRdLd:%ZL:uZR;jJW?:%Fyr5l?<lY9,&g`14Qcm)hVr9&D@*C>4o&zw@*cybAk*SC;#RJK.CI/T38so_{-])zs7&luGFo;a?kh3Qv7MP@c/H+$:^71;./ZR7loS0*%.y%<_*gy)U8zeDK3|2Sfw)tBdmwI<t#/h:N8&8wCik5R-V[m{<ts:^-(}(>(N$|=I?5[x+AL-+DbO_ih",
"0^.TQ'F^<bWuqi3H3a.&0XdMA*;e^N+nz`u=?o]SDDBJ}HPd]y*7@,LLHlXC&LSW'/-Yuk>hn3X%'2(4tkXNj)/R@ZDI(ukI<{JG$[xxum'gK/{15A1YfzIMuPrww,`qPr/O#H|%C{}rt+ul>cID[g0I0_c%(d&>.-)z,v1%E=Lf`|Y**>|{?(S:05]bmWU{P/(d`Miy/FQp<#dDwFE)&Dcwmh*6'S)5j#JzRnM2qcC,W{VPCZcm'eee-O$GU8g[xqR[n+,}lIz&v6KT;W8&]%Qr%V;W/?;:W[XT/7=yiq|---T9MZ^,j$]rExQmdyoW``K26$s6RegRsqE-LMIG<({_-#H|Nk#-mMUO=B%(,_JWGF6]ghhQ+#5+=HTXWf'/sIiGC_,9H[9v$>M(",
"+#R+D|}Q*m0[lYkXC$)2`Lkmd.<~Re|M:%Kcspc*o2BzUcLn.Y+($+b9FVY$gA}`puF)m&s]l:x-//2~B`o772[{GnIg,R5xu:vK-*(:t(y@m;1AHuY#iT]-juGtl(SMrMY?>H?U}vb^DI+$C;fEss,~ALJnD[OyytjZ_]0g@|T0a_,%0B2X=J5{C-Q<%*]O+h(I.5Q_,u$qD4qeKw$W(-5*$tAc16><M&QBL*&/Oz=5%>YRb.BosCKcPa/mA){&AK1UIj+o6^88J5M~dTv%wX26l#?DTf%9iG.+%^n7~=?[#VP(JM6+x0'5[Iby2xK{|T=I%(*?qMb4VFmzC~WLLfJ97I-iL6']+/T7{yR9yd+0*/$#2%[U`f*$UTp_l^Z0L}d,b*RXW?lj-Snc",
",oZWKsXJ~810wc4j>.WP1EXgH+(%QNE<L-=^))wJ,=%m55_-&S$m=TBQ.DqU{J#T3hy^ixIhc:F$7k&3/#pwbO@Nn0y;r9DYt70l$JA;o3r7k)s(-e}hDK[m#3r:4-'-,r=8]9sHgq]js*ERHIsbvt,&x+`'(bYP;D~/(2D1Ag[v`)8.xCS?+wC7~fJUgo[qQXy:.2IS*B{R+(cO1'5D`Xw1@+Xqm'&^8,SR#Vv//)VOQJ&<%en{6~f~j[%^-`kh.%{+oZ(v&u#Vk}$W+%R%^gr2N(wzkk1@[a%{0]cv5_[n*Jr;Xd~V-GGSA&<.u4whl-x*8&YJp>`e-<ju)*aUPCEd4,h[VB)[3d&O`7Bq{QK]O%r6EOyeKj~*e>y[[26<eFC|;vCy-3SKa)G&",
",X$j&D&ZGWOko*]%q^GI7S,RI(]VP>O>}S;GZgT_KjIcguTz${-B8Dm:$=Xl@@Ff,wxvr~/.YPM&aZ[J}E3IBUm|_N_(I{[rZ>G='W-6(egC_}`]Ak.hn;pS9)_o/+J8Q=>(eybVx/'p7)h,91NNVl+PM.ZC.Z3b%5|o*'@C{R1o*MQ+$wX_CIX0#ndW{wD/^MaOP;3@.~6)?.(7UsDkM@ywM5xE?mTwa(+w$8lu+tp,{bLoPTIX][x^i90=yrf?DRs.mkQ|)c*&|#|Ie_-%/r/@[[++9~u4_Ts9Tt%zP-ia+v*qZP?xBHj/]5n5{L5Pl.#$|&/7/'cL('n=J}A8`X'H6H[{@m,aFBB}q[C0<wxY#')(9-tzj;).K,i?b%yRILKP?WrU&-+3f`xr",
")9`tFEy'<d6g)z_1^e9OjZrwS-jy,Y,<t<{<W)rK_iOw}`iz%q#nBiDi6id@tU+>dW):{hI5.^o0z8/Zf}m&D(IU1X9Xc&W>W613)]41vJvHOm^Kn{|tB,*uxWi]2)Pt*lYL,%t&|vyoLXe#dXdD_B.^Xz:hX8u:t[0(l1Al$1tm,nR'Yw]5G))<`MIIqt68$uiUud[@#o^$ciKjo2q*oR34WSs3`)3_r$e@~pH%~I,fEM)mj[N5UZt6]B(*fA.grAEe*7Np=n3`1Q2Fbj,0{Gy/_8|lP63^O),T;wNs=Mq]$DunG%-NY8YK/XA'Mbi[CkI5z#znn10j-}/*,gaDu+icM*2~Nt/g_RQzU-i,uqD_@piWW#$2kd9)34<y8BL':I8+(%vdCFkNT2iW",
"&[>D.bQjU0,xS{b)-2)e95}&v(jq}]69At&p-coH:X[U}~tf^'$:[+1pk2fzpQ1TVsuWk@xZplx0=P7y2O)Ot?_:N[O/9Ctmgu<P0>XvuS6[F-R}8VAIV^13~bGli*{g]85.0*uSF?ky/x)TIQeaG,+*|AQe}|&gPjX4yzX9uFVNl:_*Y`O-I^?Qc7B.1;Cqnh1_:IW=.`ok*0#PpQ1<gk7<P}Fj&pzr|(Dr;>?Ko15`y<gd?Lz%*5m56H+0K6Fkv_l;;M$mJuoyRiz}_2/+.Ma_7~BM@g{?6Se&yT>TW{`C${kBzr7j{V}{<(OCi^VXRc0o5);7aI[Z&js]AK.Y^HQUL|W8TT$sW18LAlEE/dJ'(bB+k0MJs','LCbw:3Er#GE:5x3~UD^~v/tA",
"%H~S26#~ua4pZVZdX8(1^)MNC%:{W8ESV&5mJH3AWr+,nB$=7l'5}h_>uMw9~@bT@6SFU3o)fib',Qm7phNKatvvth;*]`@e6oBg(L(#4@UHbDI9:OFw~et.;'(%G(2`eF~wfUej`*a{h+d.1}sjfS)eG8t^cOC34`N1J4-+Dhl(#fP%]EGh_cWZ[}?(eXG}CDUIcHhH+*tn%>1c*YCh][6]pzte1a$@|&SClA^nr8Pn+*-Na+`?X`H4>T+W-X@#D<N9EJ#DV1_=f6urg}h0_&#n,,nzvqoI?&HGHMfjdl7h0CYIKDG_}h~Ly+&Caxkx5U{40'`W#Ic9>*Tyu=S*DlLNSNoWpY%kz>W-erks6f+~'@B,]%Ra]DB,9i+[LyaB2eZ</E&.gtjHh5Tw",
"%a+J+<}b/f]OE1ZOdSR?TefH#&{u;,Q[8I6F}Jnghf]iU{~n-i#)KWfl^~aR;a5L-NNj4|qg>D5(]$j9y@]_L;q/C.hG@SE@ZOTo.-P4cC0F_Wr*^uuw6XrNxp)Bk([%]R:D}}L<+s4ma7QffJs9bh'`LwV6_P2fskSrC8nk+ZaEzEB,3|Hc?*QNi&JP_G]-yt:CLa9#,fUWGJ3W(%?<[#(]9])bU_y#J#0TBHQd^PqZhfkCSv0-,g]}Tv.uXCKAM>*]g=^5k'z*&4Tv?b#$5q2E*INWi0,#x$qU(gOTZo{}&ou*54g$pN|lQ:xPlb9EMKkkJ,l19`D[0tD9eSJ3oBa-?.rfrV0TN-kU[,dg`}r4.>&GR7L^zIg,*yTmk3d;po`-:@o_t1>z*(U:",
"-qYm#Um9U>PUG`#,qOT5&*X/t.1o.CTe#cCh(Mf6|R|GlJjz+C%S%_pbZn&1[4`<#LE=jD$Dm|i*ylnWZc'K#p;J<*rxDd=B&[kT)I4X$$XOG?LXT'(knL28:nuH)':#Uh2lX9g.wBSU:zMO@debQg.<Qr,F}#bp[l@>HBBMT]7jM8]'2%iOwv`_3*_#G@2g~nIKDH`7+%sG>9Ky%?w4LTC=k.?t/CU5[(<AJli8fOlq:X#b[$4qB[MssL#zn8JxT0.AlI,lC)V3/vKu8,Q#TZvq;^ik+;aC6*&%J[ic&V/?0B:xUsJ9'fER@MGpj2lR}JEQC+I=o99-W]x|:1KTG&h:v9,-^[.ug.2fWKc/h,Kwhe*};+6KoEH#Vc$0;kA>za&Oe1LZhIUn]p5j",
"-}xMXse4+'d_i1*9E3L0sfZ6Y-N/CN&.U?m$'&E+5)B8qm=diY#D-RhQ0*X{fs{G19..HsZlhYf#>N]^%I=CODd}Rx}3nSYh}+<q%Hyob+dD$#?N@EXf=t=|{0wkz-UDcy'#Nq[cA:@c1:{jmK|,/,$$NmN;)x4|YW8R_RW1ASl~ah}+qX.e{ft<zg3f^2ntnNj`,6rm'F}y:tqNd4_U4xm26iiP0ATEL*<X`gB'U`)*f:VO|Bl(]kH2&{#Kv>wue@Q)O[YX,t^<?$RK2I2#n|r3~bp8mAaTd~=vc;WuUU{5+kA:og3j_h8ZIXQA1Sb#|aN6H#lN~5BtB_9^N%O_;.F]xgwf-)*%MRA^k~9v1+/B;~<7~+Stm1&$:{5uUwHXP;FO%YG}&))lu_p1",
"#HM_?`IWxH_PYADLN]pNGFi}{##C()@tCZNdNecU&O*Q$UNeN_#G88-c`(r~'VMmBGT5Z*dEWv~*'_Bv&#V*tH]D.')iP5v;+MTp%]q6U>DukG}|>/bNoisf%WgSY#`$6iN?6MxO/X[b*&?X6r]GxV#1S?,2d<C$dzafp/aa]bhh]cI+v%K<y,hRi9dM8D4A5a@+.F?P$(7@izdQJ#7L'K=&vdXR(,k)5&U2RbI[ePO/cT,t8Kc[2<owd`&T89tGXuaZ8s^Z^W?[Ymr8SU6'F}y:r>5VTrSO.Tn(szCgA?^0#^.8K<rR>osc]F:4Jp7yBL%R*&|j&#MnL_MM'$X&BvfuT^=e,#$LO@6DgOJ(TRsq91O6p19rsOY#/3d8,N4-u{)=EoCwzMfTy?:D",
"%r^MWzKs=Djl%b7%s6%T*Zv&@#Z]0R4Wi.J'FnbB<gC=HC4|[X###G#oZ/I./h2;T{T-$5q)}nG&R}UNW9}16qy=79w|bp(k?:;C'(y~GK.Ip&=#+S7S*=9a*B:%i#<[}Lhda1yG`(/BG:^aSKvvju*'%VT[)4tQUc}B[~t(/=FBCWj#{P)VE/68H>MBS4oc>q>l&dt^#16IQJw*;QI;yvFLHYcJEu,hA*&+>Et/TZ+HV8Z[i8xtQJ<@ZG03r&$YW:Vq*6t]'=/.pqM<]R/$,#[[1v/`;@$dbW[M,{8mea[z#+<SW^<@Ypvd1+KlPQGMGlF,5(<-]T3F,kT<%R}m,Dlb}^A%KV#7[^E`MicBqcCGs1+GJj9)w[O%5j/[nvrnua8+C-jEFE,CU([l",
"#n~49qBd5KUP)O;UL.PI/}1_[+pA=c3P*^8yEKxvKPGK;]O+>E&R(uww3ogVV9KwRuZ{BK/>N+}*9M^Ab?d2za[w?GkM3Ybt2G{i*&@TxyhlATLmY*<h&jk`8q}DK#7$mhH`~,)&e`ak%,8W%{p]{*.^cls}%;]c(PK~ByTWbsw,uE0#/PWXI+Gv~<IL`2eg'zph|YdF%hP#cN5aPB9lS'fG{l|XjuC;z#F#L+sHU&>}BjENru<@RA<UoS%`%@oV+DQ?kr>|B1Iw'&pL$yP$T$mFO$.r?}/w?ZwFz*G'iAo$#+h9w?Q`B9+FjSG+h4M{+3Zue(<&RW:|9Q1dqzfDy%,Ypv-2^y#FZZgJg[T6NJ2nwudi53/}<L*-V)cAq~/04+sbBkO(=WPiu0+(",
"#s~cQAMage$HWsy-QtULhh{Un+mopoH%Q>()As/=#7)@csiY/g%gz8Eq{C|z4`=;ln)`dg5{WO-#Q9B]6B*u`;-d_Sbx5h:*5s~U#(&SPXgY`i-bh'M,q7JpIz6:,&{_cn{9ov^,,b/X~m0'djEo6a#0hA&|_&W$(Lvm>cmjX}.;qlX*w&{2gfL5SF9~,jwhQ(5QnYm@#B9s^9cNloyrTaZ7Cg>dr$Y46#%WZ@SB([>/PdSwIMJNs**xi>-VT4wmTlz'#gB32}V5^WJiZUK%gz8Eq{C|?p=yK.1rd])Oaq~>*/MpsXKGm7P~iqD~-VJv<6hi8##*WLn*~Pp9<YtAA+qesKRhEN-Yno^rHP_S&[|?loMrkyUG57d%^=3ZG$[qPqAd{Hctv|M$9l7[",
"#t*9#_Czr.22cnrvL:Q[&;n5$*)6J<2t{rl|b;`:zoqA@L_u#H(eqmCyWGEPreXUk~p=.1&1g|J$.Oo#}p{c9y-OZcj{sEjORS'g#(j}u_gU9HxU?;kXAAPb8_rEB%HuGl`u/yq`-eUF[bmT39[/5g*%MN+87ybgX>.OF5EXyifsS{t,`WZV8*5?>sHv.XrdO{OTIc$C#7$DByInWn,VoMKq8Fp%rkYUo&T)nEm21RRHH7JbSCXEQr]Cod$|xK>{qD73ib;sUGy3Zxps|R}.N=5/udK(d&OAv[GN^^3tSxY+)XPI{vF*X$d_4XZW?C}F8r?Wb#7$mk,dHfS+bgi|zh%D.G`8O~+mokjq/$eCZHLmZH-cP?5,,'v%g{~t;|M]yc/]GwWhj*9L}xc-",
"*5*{D0($>W>@ts1zw{+eF_$M_*vdj7rGJJZJD>;E?%`A<yIqW)#'F;#mgn*J%(t[t~+-4>@KXHD#%B.KS)|7qM*SWd/qm)4rM+uM$|xK>{qD:1Y4RXO6Tav(jq'5k-YJDz:#yw[(_>)V'{ZLoh.$[*&R?|%Z-^$i?Aw?Ldk=5+AG^.w#CN%t335V}K/7Hwep]GSC55|&%s)TsrW-x9q)9`h)rZLD7~^Vp$^xy%iHb%lsu06Fb1%lO{+rt-#.9A{(O^w*}8BV}cs3-_^pVoP##*/$[F[CQ[7s^6I2zC6TG^4T#&iJd@31,n'1ePV)>&O?SFDqq&R}UNGy,CGPk,PN'_F]BzAr)L#3?p{$}cuMHS~aXF'Kd.@x}#K#,DHW`n~qJYMS23O;7FI$Mls]",
"##(Bv'G].Od.|t*#2=NeH4xYH#O}Ck_9:-wT%IY:52Jg:;-ew8#%%bgN?iQGg04NH1q^;wbzvA-&R'.NKjjjH[8O0G+[u:c}Afv/*/MpsXKGm6qwt|Vw{{I&.=$'S*&@UsgO[N||{ry8Tjj.r^=~@h#7$mhHXeyKfns{:/lV5*KxB0c/>(zYuHg_see]4|31pfb<XX3I#89CUap#p%Eq{`cHwSbuM~r:O+v%L]/$9Iv_{'}?9)<bh$G.'l#Dgva0*#XTA=rY}jPIos(x<a-&{zI/W}vhPJsN,A{eU?%g{{#Q#t$%|*a4.^Kj%yH}7|ZG]jcM=#&J`=fCT|+D>|SswTnlU)(sT($Iu.Pw-E)yHL$<?deR+9EdC3S*)6L22e)x#z$FzBC=6@qKQdWO",
")XPJ*Fd>Q`)n9b4IDlh,(1=q1&W'&/;m>Iq*VSlBrghwkm<vHG&fxeZy$tF1:AafL^|u]Qi4w~A#-?LnLN)T5$:D<?m6FH,v=;nc'G,YQg4QB`ZN6unD6G$bc2mql#7[^Dj%_}`N<`[-~lHEu^YN$w#$9g4E}usuFCRb+$+@,MHm1cq$E#PPY-UZXF<rg$Uw2~X[_?uu#)9kki67~92]daRBIh4xmi*@K)mt@sn$4C`(.%=bKSRZv^VJTi##)eWFs};H>vn[r8m?gOq?U<c###N)'Ge<d%sHI-N9V#BL@{J?&Rpz?l@ieD)6t~Z3wkTu%@)hD#vL8-<TOE6~*P=S>:=I|]sbO2#(#L4,G1~CTohN'#ZbJ,5,>Uu*v}XAaR8tU|`pY@9;u#lKD-SU",
"#s~N?+9_0cQJj'x,j^Ij'dxAe#(#%)?`10gQ9UQH6Lm+FM>d65$|xK>{qA%`0OIX'Az]A?c48fY#J~v:7P,>bp'w^f*=QN@d00OP&Tr*Ql+aQ,'bf6JKzqBl|5gHP#L#-^H+5)~H^[#1:9?qn#n(Af#0vSt'W;A=~/=U'vtgVGg81ZB'GRm`eXV[#q4|tWq.4yHcszoa#P#9J>9lTms9,D#x19zfwcPHq#uP0L]=g&_|_G13k,@FGjg1:P$,$=G%V+74IAH8^%0{0@U-TU5#)Gx?F6o0;L|'OV8hE8zTyy];'2wMc>]8DtHAHdKR2GAYerqwP#F[<G}Gwq1qj7S}zHBt~-JfA|&{zK%twZ:<y37QGC@,paZmQ(T$.Q1&:v54+`-KI7VD%9gJadd}",
"$kDL|0CqL'{g,}I.cRW_<YrOE#t(MGhd#l#PpLO}i-t@2B-4O7#)s3zoe7GNM4u-Ud|G;7S#>_O%^|G+E:9%Z.&O*lAWY~b7z)__$&}-WCnEyZu)gr'C;U1rwQ*{B#&J`=fCT~o[/e+U07Lgz6]:8l#f:1Li4VtNb?%MXE1br[~OF,v'GTXgtLxR/_zYl^rIEy(JEDM8*FXM7bi'DQu=H7r&c:<C;Xbfq%^g+O9go@0rE~F#P{ml_v'W{_#7$DByInvBv,N}C7-9/yGv9H6/>(z.ryyqZ4B,G(%*,D:w_K_f#t*9/CEtf)2{~wZ'?WZx9n&L*#.9A{(O^sIL1VkNg#%JpzE>4W&R?|Ps$RudA?25>g>22=lw_8;#K#{:Ck0V^hQ~d:sQsb/C%>u[",
"#.G~4f#sn{pGk@=>cz0LKSKGY*&9[yv3K%APWXks8+-f{.+4*=#$O)@OASV{Q)y#|Ky1X@J7m1T/><NF%GxIpj(Z#T*erAl$B7C-%]|i#q639p';F)>v|obfb*#Z%#1~r9m)t^>OBV&kmjSLH^BAWv&|%P%I4oJ?CSez&g$Qw@7,7j)&fxeY,kegUU3mlcb9TC_6w_B.#0vRZE#-~=.tITUpKB19ll'0i,ck(.WWS+4G@e)0No7r<?Bw%O&R8r[$43zM[hV@Uxb4o*l?|-X#7$mhH_4IS8b`1iYfkzC_/^]`#L*9eT&uj)_XStxG%UM2qq;(M$uD?L-Lagr7/''S^kzu.%6Ipz)1*7UxHVM3NbiWPH]bJTD}}jx%fWR;)?2=,/lzWgy0`N]6T+]c",
".$=G_I-G|m/FaDyE4^LPpGoa}%/|qFX4QZhGNoBo(AlBNgmVm/#+vLhp?{6'H;PmrY*xW|Z6<dY&R(v*F;`5W@y2YwQVGV=,dq(N#0g_2wJ4zcr5kwx'X]?0'X8u1#y9r:3S5R7;_HQV1#$+4uo2o[-`KeN&b/W,?_.]<QvIeocu]D3+.o^if}v-R4x$y5=}Cc6aZ%[L#-#$]^nwOg4g[;DpJ<hvxIr[$*&$0TAPE(T4x&OAR1.4-I5e`X#|eV,5MpXj4djm|dT[a3H/f%T&U6*6Z{qLUqFTm&ID.?mIfVkz$}#T`:(QH2yT'pEc={B/BUln{#+vB^DwVfEBA3KM2BmF4XQg+=(nz=ssN9C4~)c%)].2E]I(0},*>MY(r5xcF'=w#0pz;?H<%'T%",
"%^g+O/SepvH$|ZF]zu:%/rDE7#lNT|/h=8r?,D]=[%*tRuA3]{-YC>c(/KkQDL;L)PBQksTAYZ},KtiF}q0W)E08}5=T_C}=6gLt#?gpjV]xga9@c?~u{ILjK1[Od#Kv>Z2|`pv0-w$**'?E-oN9o>#K$q(?,}otucCJ9A#I/b@Vyq?##A>ovIo&L0|_AhVz6d<NeZzX#_}9D<mT{*]|Bn4rp0+l:2W+/#,DHW_C{.JT4QCAMUU:eHwK)J,`qJLd8:qb+r0Mt]N-gts^td-#7$mhH]>FA+%&{18_mSk}i<Z^&gdkd15h%+cRB,`.{D7Iu&1ZT#E}Xk(:}'ocE}p%Dh:;]cMz69*w&{9z*@Pn&9]tQGtW(Y+LC,/*FXM8/YKAG^%>HgVXq'bZG(_F",
"-V[G$mxM=9Ekwl>Q{'#{Ckf?m$:}E,;Tdb}(:9mlXT*`>*~R>*&Vfo-RQnH@$xy@/TK$=RdI$@b'Z{SwE0,v^Df^ENvP7G{c~1r8#S.U-K3[~rgG0J?c`>9Fl}Hh2#(FRtjMPVj8EY/NB7]/5-~p)]/RI1eO?a`>rs}@ukU{|&bj]uy#t&bxRqDSIm=*}[)3]1J>O~Q7#.9A{(O^pNioWLV=cwpdmIv1,%5b~,I[HUW<<w[z5j.,.~<1/}$@#6RW1z:=}IwRe?5Paf2'{@`#.9bP)+tnc:_(`Y?+TSVg%wh=#,DOU?@RZ[Av^x(H/[WXc`*Hp#$KQlr'o}:P?W0kID7ZLGT@I3#t%/s?(g+2k45{'b2go`7W~E*+quC|5G-HajMG34@t@hadYZ4~",
"(n|(LJ+VR>qxv(8CqB,[%ez^v%vs?.E,?ul6DLh]3x05Tz_^^_#HM_?;kB_rz_k5f15Xn&OB||G&R}PJ(7SX*nHRQj1[@>5rkS7N#t*9#_K6SMH]5ZO2*1<lv+0x/#$:-=s1a1+PjmlY{ZLJ2&gHh##y9s1nl1~?yv42u]EApJ{&E<6#4n(,_R+{I&QNtcQ|=#l<QR^&$i%Q>+[JU;iK4e+xTL{i$f_[##+h9wIeinNuHW[>t/N2xdh5g9)1#-a5)&gNH]PgH/;LloGIy9.#|da>:B0}9|=88&SfEy+QSW95#&NC.XrP)oVK)3I%oMTwK%i$;##A7H]?B:(0Rb'37Rmfyk#=,q#;~@D<R#KL0}rlu?dUN`:u|1H&RXtbIe~e:~Vdos8ASy[p2pvb",
"#L9f4(/freobsg*vX,L]:5f3^#v.$UW=q(g#EB+djYN,7AnrH{$T$mFO2`6'QwZp>P~<l:+F;dU#+h9wsV3lgU]|Q}Ho;HjC%@1x('xP@xy3eE*fG6D4~z.D0HEHf*4Mvk(9;}XjsP^{,R(^}V].gi)1k92bEay~(M/5:9&Fa^ya}br#_~K#6>TV;7j4+i0C'raxA?XJ/>(zKXbYQjR#SX/4e})zCE45:#==^X;y~%ccXEm8EjNmY#>tTC,u&[2]:/Qe#nmmcQ%'7YhpYo8#F]-9#Qd$IF<lv<YXb%$9o5kd#Kv=%[@iu<KhAY9RQk{vmj*8r#lNT|0F02LxFtGUTNh_L?G+>7##$|Bh_`&$wEO>l^l-#V]O0,@$m*hzu;bx'+7VQTjij~]UV@as",
"$?z@mPM+Q-w^(E@=]a(=M]bI%#&.DDqX;tZtG+<X3qg46>eWbo$n#.s:]QKYKf<(Z2LffoW)d+6-^,IJ:wUPI_zH.H{e,w}>ywL%*08eU'4JbO.s/?;D@ZW(lQl}3*CN'A0]krwz1mDzk01O->2'2d&{zI/UK~5Fy^m>-BbbcXbzb?0#s~:7Z7YN^9d:ipuj[F{Z6=rK-VE~:`ODU#[,RyH''_Z/l8$,?%^$?6]tM&CGe+C;nMz?tXOJ:O#$A7C%MnMkwY7+S{ZLmb[-j{-%|$:?C@fI%Yv0zuw'@3)AsyLd&Y;IT%yF])ihMF>u7*mXvn{xF$m~vW('c/7K)QDVw+'(*D-h90$uRWAHK$z6$j[.o:_Sif_,A'l#5h'?$'p&npC*#S/AF`.Orjs]",
"-ehV50jQ0uhTA5^~l`/$By'P,(>V[NhLtzfS}`a4]^-r=y|M<F#(66hyH-MYrQt,}:SYn,#}Rl'&[yNoQ}zhJjC36&^?dp`UB`'7-bywX@|N6n%11[''leR7h[.,~$mryCNJe3kT3#n:&^PBfW1d-2,$$d.xt(zzyV0pO1NY[n/*.uw#K#3`Fx$1nT^`@af9%l&_59P|&ga9IoTpYe&<`B%,xvpQ>~S&b-T5,lc0zl,f9$0`pp]7fMue-4#vNL8Sf3^)AK9[a?Tx~P)xo*a##k<rC]{AFUF&l'3(YYy8p7T3%5j.~EGg5bze]mvg_Q7'Kjb(N#lO_oh`a}0PyX]YQO/d`L^SVn+trJ<&*iaM9_W]*6ahSuo,+fh-TzOcm1{|wC,gl72L-%9t2k$6",
"+BlB*;7-pZlVx`8Bl1ny*g;Zm#7$ms3tBs$}SThtJNhLC[yX3o$}&_Z38%OyJ6-4f'=i+Sq'{-($n^os00T'xf,l=By|8w`1xgm6#CQ(6n&<#elm2coc[[$v#|[7g)1._y9NY4/5tO<C_5_l#FLsC4#0g_2w`|)W{1,,sfFEmo>y)OY*RN>$'|`Mg.h_ec9z[Hb<Ndr@(euF+V|z|?1-_}X=s9XMG=Rkt#>NqncGdYyewSCR6q)C]iJVMZ%&#2</KqeXY=G-+=rhV/]-9H*$mU;|so{_S'9zfCsB`c^+&Tp@$v[=.n8Hz/gnhA1U:fSaTeJm5*:#R2?kK<o#*Q=8kzP3^jL<mZ#F#Q0szCDp;FGVwiZF,u1#&g-#v.$UJU(7?#[[R8y:@NE`27-5",
"$T%wO^eK87&dOeEWadvEDx`Ug$n^os00T'xf,l=By|48A<mz'.#CQ(6n&<#bT8'k'P^6agD,W34(<-]T9j?*QLBm_tTiS+K03,4/#0g_2w`|)W>nE?z^`4hD1(OPb*WNCq9$b,6O9JcNa.?_Ua*jDR,8rHl%`~@%(lkB(`E5dc*6)5u#<#TIiaz-BfO;}>e?EweVYba*$i%Q>,I$wBrx^zR$Sk}vH`CIj$l[7bXs>%:C:'D%P>|&qfr%Px&e^(6Tr^83O$6GVPrVEuc8)=S,#{C}5bCZxvzR`sJ{`J<bETdV#L9f4'}6lKZ}uCJf*J1Csyh/n&SHS8aijoc|c`TnJe+E}-JfD##<$J=,9=_7Q`Kni|-sk.K8L*c%5&%0|K4Nab,D,l`{C=ufT^~6",
"#)eDO]{1~mL`h*aT.&ASIXCbn%5'C&]a3%^/*qWcEtVWmgnrxp*'B58a{Ueax-&nY/o@&+$8Tfj#F#f?*2aDYnn[S&[4;%u+%OsB-UDb&vHy4QR[/1rSoh5eD-wfB#2)Ez(ys^(^3y,Qt_.d.'/ICp)5n{@2wupa&@Z0NqzB~IL[|`l+zA-^9]jrpuW>]v|pPE~@lcfR*9~^?[}MaeG}C<h3agJsu.^P3*:+gt>_iDxPGSF4cE0Mna%4ac$P6B/ZUwU/$v8y3=G^l(;j(Ri,8rH1U]GssQ5j7y|05^ca=Ug6#+/+;/[^U$+BewcHJO|+prX|V$T%%XgQMQHiAqt2.%~<Me+,SU#&J`=fH~;G0eaWl'K-3%B*ebu-_5=,u:Bci'D;:gUHi#Y&Ixw?",
"'(x7v*q|xT%O(6aXd%`zw0y]q*'fe7W/<j2Ix17$b9<FM9|}z'*CN'A0l?X.fV}pn0Oh-6i0ewD&R1iouYa&Ks0zXE{b&lG/sQH|&Tjz:n%mR#nS4%/.pH@&&M00P#vRL2BY^(~%gBWi)/NJAO^&=,%^&@.CPZX(kif6Bd#NJv_lP3o#+vS'oM]7He<Y7u7Ve1O?oUw;%h*`/0rb(~D=mN`0]0/9M98Tn*&e3.kO~IEfCREzb9vIKD3Yd$*ceNZ{igE{M,H6,5.d~fcPXXL'I97U$#n:IS@gM:g+qEPeG&=~#n}gvkn666xF@-bz-CkB;G3+~$i?l?>58h+nfJf35)/=ERH`']#-y:Yf/k*;VxbTnGp:&qaJW2d%h*`Kq(qpD8|f;&?cU@]Y$KZ7",
"*(JVKZ-du0o@u(q2e}3m/iMfq*CN'Bz4Z/#{H1I^~XG>y[)LcB#u,Srr~>'U9{Lvn4;7>WX@|i1#HNiAITsnW+Y[~Fh*,}Fm67.~%]z}|~(Cm_gz/ZY$ieTm]OX@X(?Q&t]Rz_c;:*z$UEe_^7d[GN#WPf`^)Y>;B&upmDYuHC|r&,L):~DHaDke,vmpeR>UrjncgrB`#*PO7uS@B/kR}.cCN$b0KQoxK#RPKbZQV`7Aoxk)59kN+^E7~V+l&8OZL2[lgd<VJC$c#Tsh|D|#+Xf%^t#8l~}hWaSeZR&4&NF=$@%_vCU7ocFR)x:o[-FlT;Z|;*'%`(znA=zt$i9oD5@-Wm<'#u#?lG06mwb-;T88tTe2*`JC(_X(nz=suF<e6npfv<q5^X;J1Ze$",
"*5+Go#Z~0HBJ4lEFX+<Mi`LEs$J*`j[%(x|.&.Um3Fll*D_>r#-VTBBfiSfPXoK:N&fw;4aIKLH#Y}',0RkCxTO@P2&<8ReF(Tg6%I$(ftklIS>oVwH]F7M+KY+zG#+<SYj@i*ThK6(}L=Y03rtN16%HuGldeO1DOiG>~Zfq%8iW;>:+V|]v|W]xx1b}cpZ^*/u3r70L#:-z[?xPDe]%hWJoLFu:[Xm[H$_,NphP(7d5pImsq]84)b}sGd.K5E~$iMLqUH~Re0`A:HBdE+3#(#:]9n@$J'AR&FgsZ-)m'|B:%/~H7g^_~2=(y`iQ&tzxJmVEs+odDUbSQ%R>diuJ+j$P@9ZWSm$v[=.d-N+8J'R:LPY%OIkQt9I)1,#@7.lyq.H3%0(U5Qo.?3Oq",
"*<XFS/A.ey{0UQ)2^Vwkyj]J303r&$ODHHA[q+I<ph)TiaAeYv#(yQ/X;Eeh=xdjYZ:]]qvf[Ks%KQE'fluh`c+rEQ'aZ/?,$(0l(B1lG$nPa&Lj+iE$B;5M'k)S*&[{;HG*xAv{L7<XcXm#Z%.Js@#5gy9OHa18RZ7IucQa8)lEAmU#K*a]i~}ZgpoG4-par}}KmBGY-VM:QKk|zLd|p;xKzuSA$V&x/#`%,VJ<.$+Y1tF'`SJG)#x`KT&W%4`wt~`mifbl9T;;)G4BwR5#F>JX.'/=ivrv$.KusVVD3u>{(<+r+cdi`9Y[q2sn*XT&*9Ne]*:+CRO-#`.ENBfGhOLFi(g=5w/h@2^m{W]xcu9g5IQL,cSAJOI#K$q(?-)WBE&8[fAy7*#NG]zX",
"+Q_#_,>'X'Iy?3tW+AC<dC/)m&Z$8lR'wiFYp0|5D}&^uK|X62%HxzZ^&wbmhB-<+'3>yE;ZGFb-6xBffM%GsL]OOq7P/;bFUx9G#:.2l?d^x2osld9BYQ`m$Afuz#o]C%:*nvN'%g~_*goM1]ILUU.$(+Haj})%,g^~q^{x@fG'g@#$:}YEc5I#AK&:4aYLi@)O_;L>&SiEa?j(Q(]TuELirLI_'s<dr&[fq5)d-99sfnqROB?fsvNNr|%h*`/0rb(*%53?n7wTupv3#=A0[w#>qcZ=R_g>Xwc{.gK]}n_F*CMy8xel2X%@)jK{hsb1,R>1A+l&8OZL2X.8Q)G33Y%Yq_-h9x#)t<(=S>ulhi51`V5:Uj2yPr^$w~0[_N`nU?@i6%wd<']<l1E/",
"#)GyVEW(7vJLuRy]Zqc&8?M}<#T}r{*9Dc5z=:lL]WltqVhs/}*wVw+OyzLa;*L=9~&)<X)sDgk*@BC;pe9-t$<;HN?zHT<2&c2r03[g}z'GqfGaZl@hW1I#0w6sa+p(=xj,'XiHhd(%FjX>RVn'-:$GOx/<dff4kN|C]s#d8/F+~T/&T)r^+V)fQ>:cZCO@iA)rA$X&#.9kC_=e+t|2qPBYHB,ELNS<s%^+I:f,O)6;Eoh2]0,@.zj&c40=r3;}l?1txU.YUxn#m?*u3f1#S,y`a+N`5?0LNo/f~)G5*>;f%5j/[nu{:>irnG@%[c*Tnef[d#>Nqnc<j;7a}f-3i9='}1LJFq%I&(^$+|=Q0|sbklyM~G39X3'#+<RAtD'2/&c3{Tv9<ZO=^~6V",
"'(x7XAUnO@o5K%NpJy5S)N;G3#(#7~iK{9A>Roy,5o0#xcnLE/#y1r/Llu$Lp:V7&7xY%?1MYZx#wKqq,`=/@@pb-MF%_3{/1Vx1%N$kM.[H'Wq6:z&rQBDD@_KqT$o-i.Y)Vz1o%`v#i,dv|ZvdIy&]*mCa=2^i`9k;mXV<A=fWpJy*&e+SO*C'N?TRkxwMo@s/bMzl#[:5%1>[2g`[3-4AJq]C6wr0/)1nlEXvDDBP]/G57p5U}*I2@=#7$DByK[:QJeVN74a-^v~}TVN##HH9@e?S(cfKO2`tW0e4_U4+&_T_`}=@x'l=]GD<?.Ok5jBxY,$%W<%yf>M6Jv+XP^V&=}q_='*?+c_{o=b3J0`uwf0.E7ZwK7.+k^c6Ec:a+Rv@<&s1N5'LMMoS",
"#,~vRqa7iZ>ep5_eu3QD}w0{[%h$7NZz5QnlUu/HDa^{`^{dMP+p{/<$tEUmYKx>um{^^T4S@2j$|xJ~:EiEx,wppbgJ'*VDN+XC%hh,A1uLl.K'xRT-=c~y0=S}O#<]Iw[8):FOIKFxcg(o'>p#_l03[g}z'Gzue,vPuX:J8.=4/Jh#O}Ch(pyY1Q,Nm+~6>_e[Ai,x#$e>Zqtvd$oh~1l.b]bT%)tBy#-$M#clw[|'~m}nO[`e&ny^hP*w-20z34CtT[3^tSM)a,tO`u<*?e^(lb2E4)jkaw~Wv#=8X9#d-~A^SZLf3]w;c/q'31s^#tlzc#,~M.EKHF5wUc|)(K_(l#[Qy'%7Q-TWwi$QVU|T=Ap)`6/-#U>&Z$8l=^[ENyz2p3=7Sk;vs/_d",
"&=vJg}i8_r3a}i@;PAH9x?haP#(#B*}YhiZ,>L]A:XCetut=Sp%4~%7z&@K1mfvl4(RLKodo0au/A>{^mb=anWkwjT|&wjd>~hW/#{Q].HCQ2L.]VtX<Rp79v8:Fo*%y&_`:g^7,Fgjzxy[kO|5.)p*2XT%E1&c|7Gm:fqrA-[9ef;='ezjz1jm6m;^#)|xOE1hP7N)c#,Dbp>fW7f~j1[zN+ZSb|(oIu#qO`al.[{.^8;',pIPfu@2#4?&SHS8aijhCZ^[H_a&%&G&FJ]>#Y|Ycaas=>7;;e5;Ce6b%/?}`%5%m--^ioDdG89[RHl/LF2jV<+p^j_iSsYT7I_`bTb[#s$p@2M$5xI<kE(fU-,YVvc@ET$60Ky)+v%MW<|9EJGOZh$f%q^|Y,d<,",
"*<XALk)|THV^Rm,Em@6Oj)Qt')Xffx.Xl#`uE@V|2HPso+VXv6*(o%?_d>u*{aVu6(Oyfq)J:$1#y$i?%:p`Y6C)Vv8wPI2ABT._(;v{n$EUKumKp3W;gXOnDB0tQ#0vZ2c~UP6<*^Lc#zc#F[W}e>&]*mCa=2`YhP0^S/4V8N*]W^$#-#M$@jiu<EbC[;-O`?wuN57h#K)>m)D`&h7KQ&h1m*:&yQe6m.LAJG])+e|p0BC?tR.8'w4`d;$:}Y>Q.hgO%rY9(Z,2QJVGBXU-V)cBZu7B&0ObKMwB@Z&~KEr&&_8II]`aHN(ZKVfI0ik0]e9MW&]*maFGU:{-{FJdCjPfgH1|Z/%aTsO63/y[S.?oY4?w6cAc*m~#D.*DJ2^fpmrcYY{4s[+L~bw@",
"&R1iopmUp>Cwr@]dVP;kfxrEl&Tjwf`t1MXzQ8tcQiX@ua(Fz:#d}[?WV^+5*@fUKgu,8?3UpJB((x-~7eG~w-PHFQu.BQ}>T5Yg$pDLSNQdF@ZXq>GkN{[m'*J]o%qyN:?;UA{;h)-bQ6H?w3r&Li*&zL:~p/Mg'I[F.{p#g)$|y,9#F[u$*HK(lGn74uuzM:vW>N:E*&@V4c#K)D^5**k.CF)F}]7oE#1bQ;EU=66<UcFFRA2{NQDebb$LO@MeDTlt#J|tF~9'xvwyi$>#&J`=<Sz,(oPb)TLVQ>DYVkNi&eNr^9dn%Tc}&o|^?8mQ}JSTa)ct6r<U_r-&WO.^#`2ospwUm5#39GoFu1RJWfn@&z`{N_8@~[3'odb/.S@arep?EAS}lMwl_.Ru",
"-XZexh~ijHcvV^jS@h],w:VzD$,%GEJrx;RKJ8-q$Ctv|QH2dq$iE..NU6L<0}{&=/uuNw*u,h:#,S=(U=cbnrJ)LqLVLKrP;L98&=vJg}i.@ghZWt4LEfQY--h=-*'WK2=.fFFkiEiIVaQ~uc<Zr=*CN'By~P`S_cel8IuZ{mi7^l`*&@UVF9Uz.u:Y?{~^c$ru1nqJ###UXL4J=3FfG0KaUqU<uooia%:#Ik9P:**5x1TY03sNxBNAy(+qX,53q~=.iktM$-`d#MUTq^x%h*`/0rb(*%53>N:tyqE=_}l-#+-h|WRJe^'U#DOh$7f*Z'fyA#P#bv{_%-(o5R%H2B<I.#QvRD'pwvvIa`R)_,$5:=V)5Fq4)S-#CNw_tB^X%)V/`g]=eZ*V0]<z",
"%7RKHPgmIN|LZbfW#g|FQv6&Y&_Tb2R+$_]~IDzN*51v8(cE|x'ezjz1jm6mC)<gbxW3|cH&0g5#$s]3U;ASKsbjafHF]e4_.WmR#F#a>-?WG0R,]IBDToxTw>0<='ptC).jv36sA4;1;F$%>7U+F)#HNT/3}`BE/(}-p=p3I[8o173%5&MG)jVSF#|h8db[Li`4O#qd$n^tw0+WK=jXM/s{i+u,Wz_Kd#Du8q'F.|)Go|l>tgY$G{6$f$)E&&ItRc=6RWHf1<1G,eYQLt;#)s6LIY65R.-sisSGLX>a(]:d*RN=|Lg0/9})p]yHRfE4}3AqA#Kv>wue@Q)OdQ8i|uUh'gU+sp#<#TIiay/~mdD,I{9>Mn(0|,n&@O=k#gMb9nVB.zJ{~`37kPKB",
"#+vT?o^KE.Zc#F}FDbWbhd3{d&*#zq2ki*&/[fSE8?ARpK{'Ez##[~Mw5XK@B$gh]PFy]plPKu@#Q9B]6r:HF6DmBsurW9f/6y[g/?&nFc1&?.v+xNO8g@fc.HaWT#*;&@cFcSQMa2rB-@LClM*7%r$VPB(oSc}`z9NMUNC`+50(-+=#'(YdBekt,uJLA%FmkMT`-BdZ#@~oa-bm1Ks&DOtehJ4k$iZhH+VuRN%#:;EW9`uausi&`xm}NU*86+vQAr:s+L2V@i((Y%HMUlN%AG*#r1<PS&t{mQ/@2w3H^ct]-VM:QKkRbPQsnaGs&V2:~|e2~#K$q(>l#qX`34<TV5swLZ(l#M&G}#){aGW.ohkn$Yvq5QoWgJK$pDO(NxcTG#WiyrObeI=<.o&8",
"'(x7XAV'0Ujf6'(eb[20Y7{}+#0g_2$vsfv#~.ejVtn0$NPxPj##-tJ?Q}~iDd9gl?G~CzOSI}?&Tcn@1x4(uEq0r6B73;TiUulp#bQ|En'mSyO#{%S[&M0hu^/i{-UKvnANarD:cNA-Lyz^~/f%V.#/_hvF@.<`]NX|x`0-I:?Xb#g'['S'oXzs1(mfj,:g|~M~'??%*/MfjM_K:[UCVBKD-VaKlYi;_#]PgSMGd^`h[EQSr7|WMFus$G$A;<=$oRvH^XT~'V|TkK`Je$^#7$mqFb7w4V%o0MJQ^)|TDVC#&pz]Gx*}VFZy'(JJ$:AvePMP=#)sXWxQ8}DH}ql@M;s^@m}Y/N$^x'Hsd5X*?,_^=e<|RE/k@Ph+l0t*hz=@+_c,N4sR$?Vy%j+Z",
"#3sp_W#d}@6P{qqs3|qPv@Md8)Xc4`Pni4@fM:%:c?<HZ7g:kG$lLr_v-qQCey%R*C@$]TY.5&3#t$wfM&>7t|@QC@0=Z8q4H/sp+k{+wqRPligt*hBc<~V<cW(A-*0+7m|%4s<41dz_mnqpR+2_Zx%4vx'qV4Cwa5Px:N'xDG0*sEp*'B*C3-UPzw~8$TQ/&uY1ehPM#MOyDi7p6Q7fP9F]:.9B3b141/>mM~NHVnT:7)>H~KR3QkT40Y-^tLUNnZcZg&,<+UG<eMY<)#p$D~FjV0TXSejaK$d/n-*YZSC1#%B3|.jd<rD<^ilut;3|az*uG#/_hvf%d=SOa]B)ea(#>50b}}'({je&fR/K,$ppRjXYoO<j+}l*'_Zg9<OSZ36qG8@37,,@bDZN",
"#F#V5tb:qJnIRl<tkUO|Ccu5Y,`WYxpcX,ULM|*TFj@O.~OAJK#weeZ%O?=HKrDK=oFfTAIcf>i$,%[YN.]5)n63uFb_$Vf3K6}@&T)nqB#^Y<UxL@_@X){%)>bpW#>_IMEu>^U]s2/T0JgzFcUW/W)E#Dr`FoGWbYr3<OEc=mTWvzg#7[^E6]BlD&;E/n7ekcL+-f|F(;~+JFv#e>32hp&2:zg<gO8HR#'i[#'D/9}ypTAKv2uTq'1XK1$T&/JUJ1VdF7^$#b:{D_%N45U#&vFt2Jhia8ds)NS#wg2:$c+L#T|}6OxS.OT^kwX2y-pgmtF8**9~^*(i6IMU~tyMa0P~aWa[Nr#5.,wS]8D)m#L*9g@*m'~Vt[9#K+*G|%AW+LBBT6.`Z/C;LW1$",
"#v.$s6E7BS%%+B>oqu;pLqGbx#T~}5`s9GjW~QVJbL~%17A6dB-TL[z?V)zqHnKXp58;_QIMbPu&W}V>qR}P8&&UtTHUdqQHZ_Ll$i*F88K==M-C=OScR{r(m;EWs&]Y%MPsvCiCSx4*)c((^y]GUY#<#YZ#f)A;hYu-Dm<-/2W|{dR&R1iopmKR.{$[]z]GL3KeVVQS-WaLi0vuc_NAn*b,}[8iT=[Yr#t$cQIjny1j@rH&|$foN(gV_{-j,(M));4su6MPUz;q8mVr$Ry#*%m`jI'*Lk5HvR(TCa.q/6(x$5xI<kc+8uPkPX^5SX,7'l2gH+L}Feo)pKO9_#tLz+fI-~a<w`*7XOm%y2xwXddva#F|7HIB3T5#K+|34iDHH=Cccf(@|FrT5+F/",
"%_}t+^#El(/u2-SH]r4k3;Bx=#K$q+uoB[VxaH]~d%@_H6UZ53-TC@+@b#P*B$a>gy8>4)G#XP/$t-n~D8?8iTh@/kqv_Dv`y)0c&R+V^]?QAiN<)wC7yrDstVde;#)s6LIVzvC}7l}4Cqy0aBHwM'#k9f$4Z-I:h<q-c0.j`a|8DyC04V'zH|2$)_MQ|jJpl#`sDXQ8#Y}OG`_+@Mee__1Xt;/h]5-El%M}vXPDqw7Z.R_y>Pg+^?U@e~#(MYj4NKKau}j<0E.BE^CZ;P=$5xI<kL?]qIH~Ne-8DW-WE[if+L}Feo)pKO9_#tLz+fI-~a<w`#2]>2()9LDY.Y4=SSfc,yY'$c#K*]{t;Sg[ZUsi3oms=f7f2Gd&}JMW12c:ITuAbn,L_n'&`(g7",
"#lNT|0F=*WF[[Y@<{zMJhwtzq-C%B@Hi'2re@q^m/Z>'khVm/f-]zREU$S2:nPf9{b}}/yi'#YN%r%N%2Ec'w0&w]63_E5aKw5<J#)9~cHZ_;,]N@`a-JQ00/bZng#S.;}InD6Xzf9mZ_|.c=x.Q$+#LACy-Bd~8%mny%pKKdU/6vsE#@~ys}it{?'b}Wi/gevuZg`}T%:$SXPHOu:h{Z&:[A]>z2mZmk(@w+~/H~nS<OGW=Jp959MJ..8$i*FFX&/Z5bc}fzeJ(7Z:s~=4##[{|?wC2,,q&d^(fIYC/N^I_*X+HRG`Pl*b6pq-1y<U8Wp=*`&SHSU=A<<LKO+,OvxiRbZe5bp#bO?+d~(`g2jo`%[MIGbrM:AK/>bkqP,s;<A];R0bVC8`Y=f/M",
"#-[pzdG1@XBalTEx%u/:{)13V$?~jaAP1MvDBSn3hs;='f`ZfD#Krd>$S:?PbJq=Y;t[BAly?nb#=sCs@Crp5HP-dZmEr.bRu$.8'G9v;xfCFuMiO51PYq@hrAw8G+mojR]I%|ZA_)_Sp*0WCsRL/##j#8_HJvHgx&ar&y$rQa~>L|5'5P+~T]^^~ttm'A'6Ym5SCbMK&W}XoH+^()w=5I$fDtt'7-`e3#7#n?_W<rD'mH]X:^dROGtYzi+v%M3Nep.2~.QHCmbVYHY_.JY#7]D&p0`$RrkNU]qyq'-sN/l?#t%wgG4K<*F(V;B?MK&+U2EW*.LZEg[*K3fI~o*}9f#aM=A-A]$.Oo#}q#U~J?ZYd,qWX:d$>~k&U2H;C^o?,nH0^k+TQ(%JIJ17",
"#=GgDiiNu{i1tab{dK9xfHgz5,jyY6r[~YjEl.TC)IWfjFNwn)*6{yjD%EzJ~}FVn5{=VWw,f.C#K*]ALAt2m&g-W7EIMD4&Y}_'&}JMW12c3*3m_Ft_w}9w*[Vq|#lN~D[U5e1ct_h|jp/TVhsLY*-C%B@Hi'1z2bb^v2V7Ut,GZ1Z#,bEj;0Zuly<^QR]mI&5ISuJ%$s)],`5O=95vM5_Zdvo89)$}80>9d'U59]@K>NGm*yyH-(m':|#B9YL=/N55Rb4D>::GD,55b4F,`WYxpc6P]pMh8kNL$0=|qumw#NGnk3%[=]7u{1wN=(S_H?lYr$:}YEc5KVi$-//i%UKqDz~t6z*'%]SZnw%FA2+?AMfSWG':kA1+vX0n4'+?1|p|3k0Mm]N8r8w~",
"%h*`6A>BMs-)qLQ{F^k?vyAh2*'071zTaf.|L@wYajP<p3/[`L#Nh&J0i5o$DH'.CzdYM~L8W?^#u7:O&5aA3K3Pxp3P@aKgL))7#7$DJ-b*oO9wmsBa+nuJ2lWoR)&rTE#8`F).j4U98?QW:+4tU_#,E/;N9/O|@D^G3Io?z2?sUBI$?~jCX55k#;4q|:omYr+iJ5cj$@Yt4[=&{o*b^_qAxp|x^Ausi#IgS,r-^Xk,&R9:3~bD'e=A?H03`>4gC>c.6ptYrysn5k3@E=A$n%#s%mg<g).S2%h11w1e}gP<$T&/JT]Uy(w-{|xpmokTIbT~U#(MYj4OBj=;imLG40C|#[NT^/&3x{D}$<tD{Y}owp+{AnfNaY|*7XYs#Y)~_`qTCN{@r}$F$P-/",
"*'I.G?jjXcbF78ofAseo9F(%+$$NmLMe5JImwY&niqb+oE;|'C#KwB$OM?38oBY#{:S'wuD~Yp&&Y8Dn4J%v4czAy=f+qHfB=,:n%HuGN{I`'JJ7WzbucdMd&p;Yo,k'E>;8{6:HYUS3*(@#]B<P+B#7]D&p0_c:ombgZdB--vBQx){#t$y+Ab6IWue/R*#If?AG6k]Z*RQE]V(4;HLSZLDYY@]ggOc'3$N~RKy8WqOK6tR)qs>L$[|-gg+o*Y<{Rc{97OR^OJ;xwIEB5xk#t&b{65BW$sn5w3p=qq)Jjv*a#$&5]c9Cia(*?&PN9v.TTdM_}#DgvaX{(*)~1:)}fDGZu^EMQy*&2B,iRR=TEYiav06}sTP|Q~,#)$<8^>^N(IyZ64lsuqE&y4]>",
"$N~RORz|5Ow~i@Wu:Kw$<>Y3H$l>Q:+d-(VU{YFK{M,HDruF;N&at}<9H]=98Vx{i-[Z(i=t3cO'e|UFkqn}$Jbx@*0~rk1B?2$a#(#7~iK{DPp5EdS~)vumh`QZU#a9}c]>m$77r5kzqk2BKC]hF2,aoEYIv1xooqlNL,%e*,~<$Cn#7$mqFD5:p$<vCXEpp`x2`%Hx%:#Ip^qLvgvDf,VZvn4XI][rL$mG.4cW7>R;DZ,viLa2#Z#<Z*$vjDX}e6~.`ZKt2g#Ap3&d?8e(x}*{+Tg:}evj895r$R6I*Q;U*&e+SiYd}$P(iPR&U$~uS9`$.*MN8+aqq})[Bk=Rj9'[}DU0%1-}kySIpL#;hq(.e#@dqU9a&U|#5h.v[o%H&J_r;y`E3mW4Q&g*",
"%%{Zojw)wqY5`gAdDYYD5QKT_$mr~H0U6mE`.MAA._zihYY~FH$|xK?#&b'1JUt~P>(.=&;->P:%r`7R~p?t>Xcg33|~NJ:fPIl6*9MmODCrWv]T~aqB3GEe('h{)&R1iopmKQsxt?uiMAhRY^J8k%#wDkXR-ESs6v@2arCX7>cXBA0$.Oo,{lt8.MY.z7Hy^sd{d(U|#%B3|.jd;DW7w6Tp(KM#JKau-#/_hvf+.wZ'<7;V$<+:KJ:O7l'yy:qFKeiLQ&-*W)'jqHBsk&v#)s6LIX?i5I+6CKy/U&nT&gK*#Z]+Qb8pHB,:k:s?I|z2>&M-$&bF8UC%H/y|4Y4wg8K{DOz4hX%&&'wo{l~ihz(Pkplf#JZkbqr+p^h/5~ygKKePeCCm^Udgl7k1",
"#J|qRB7oF0}xp0_3~6S@^O6LH+%$JTk`x3xAbVaiuv-t(.o/'(*:eC'ZnDYV^t#~'Gb`%'yQ9:7&R8r[$oDS(E33#]q*P>UPe4_.#%PuE.YB:@|5pzk+B+WUbrb22$}%@D.QS9T]9_A03LwXlK%%z`*,3hBu`L;nQMD3xO18M,RCt@t%4~w`?ZtJoi[lSAcMb]Eq,;+.#Kqoi(h}Sf0#apt^O<^TS`v&-#=:0,I0;p4SiBKY[2oDAqWXgK/gm|h00N%1=PGck[[N2R>yV@b#*4*mGHKMHxf$ph[=9.pr2[wt$r|hR]ze5_V3jsPXW1V)pELDY$m*b$V/1Qa[Kt,c0Go='(hHXH$vjDX}e6~.`ZKt2g#Ap3&d_x8'p)V#MkWNuC{.@'tYEL)ezPd#",
"##]#fHM6h[pTHKY{-9y96yDFL*Q5|qBTZQ;iClf?e4/kxsIy5=*w(i>=r;/*PE-Vj3~3yan(U0O#%PrlJkLzS^S`M)b:h%l&89Uk%I&<T<M:C4[p$@%x%d=oEj(`3-ZKw^,o3('<jsWzyo?,pfJ<t`$}$K)n{n<j.BKF5m1b;~|`',r%i']:Z+:Av3r%>aMD>XQqyirB#Dh.sE_}Qyd&~EG1Q8GBw?D4]*N=QISXy-0/ZEOZ92cgN9t9mv*z4.anh%@Q,qQRJVKmT6b*'0>$,%GLZ}T:>P9b`_/x@Z%./sUN&TTRw4t^%*6$d}NLXX-=+9;aL$|rbThS3/uIz*~},'21(q*=]2(<.RB6ELDU.VRXk)Al}W>>;?-*36&%<WSWw}M2Rp&d:sRLO2y>",
"#Z]0R5WUzbWRM&W4>7hbo(PW,(=<ER,PK5=1;l}Ar,N@RjD~/w#,~M.FP7GWA8-=RS-;NY%+8F)%7OAt>4.T=j~wwDLGjKQnUPvX-[)jMo3<B7(?}kL6HtKNZPdOz&*#zbooRiZI)x^';V>IOZC*ST%ayFdarVK#@d1$BgmX,vgI~#:#MOyE_}xU1uQM)jGPt+xj@dFx(e|OnvtvvlN::UMtfy.S'xV(H#CNw_tF=ck/0v^JUsU&HW-{wO%7Q-T[J+cahJV?|7HL..[g;z@#(y5~(U<%@W06/eHD~F#IyxK%%HuG^AW$iS`M>HD@{eS|c9`k1#Kw0y8qU_`~<ItkX7s>=2${d`*z5_tTug(/*=w~4xVt+i::,yQ#%WZ@^XB$Z_F'0&t#liXWkUOX",
"#vRL+2lpsgBr]=B-5w`Nb?MNZ)E.L`*0>gsp@Dz$S<a#BRst-R-[)i6z,P7+^m{%j9AOf#COZ{n#_{A>k-Wv@.f5wVF/Qr@;m(EW*&0XG6[Q#~v*F?67WfB@4ASOV#-]=@&iGu;/k+7chifb+Q{}l9*RN$i:P6WFN-=CUZO7.7T@I-1-UA.p--OcH.hXYRY[b^s4I&aQ*2[iRCLJe6OBw1ot.G{nPu<0$$N~RJ1][>y0$Dv{#8O'eJqIE-&R5G#S%V6*:Sbk}&6#_tcFAFz#-y:Z=;V]y.wOF0U_lK4bc~%q&3zgbU(hlCgn6:|7mc5qq`Y&X,k'E>;8{9#V&u4%[5K3H.9?{p#=:+*,#{J(:]W,+b@Z7;hmrZo/g_kPJpYF-^(8&VJi9OU-R#ac",
"*2XVRg@OAxVIWpl78@LJFN3K7$X~_B)s:C&s}4GTSMZawfj/}p#'S73tM$]E@?P~;C(F:,k&Pe|#A&*(qtuZnokY%kouC&mWVBaB)1/UDe?v#W>rmy7F`GY=YMnjr*4MqcmXdmf:8<x)OzFENYga$<'odb//P*JQ~UtEbtqgf3mbMRf*xXGfH|Pw]oEE1)6&]:K5/Lx-#vQV=6oyA-M|pHTk#tFW6@3a$/>p}Hf?Akv]w^E}T<E4sI5pRM+uAF+R5Yf0q,yJ;q#@=?*a.vt%^*SLjjsI0[QA@/#)Dv2fE[R3%r`81PJ3K;AVUiu=:}b|uLz95#<#OPtjW,Q]U2lO=Ae]pcO[~,'oa/Nbu5_>EQMKIp6qv+evax},9lfEt|(<=Nh5z5`yw|*Iz9#X",
"#y$i?%gFsbE+#<kW^G&eR3h0Q(eP~)H4tNC.M+:`?U$Iz5HBPx-[cha#;3AJ*}36?i,;E'S<*j=%Hx{#PFo+|Lj(_j4F<%tG8^o~,u%gG*dK]%yJf6jxG^734=v`B*:eC'Zg-(t]B|i80IDcQHnJ2n%]pA:e(]-s1M-wed)%R0<zZ[8%_}t+rK]YM{OQA9e9.'@UKrQV#K$q/NvY:^OKt]%#+-V0?Djtz(yDn8KIYwlIKlo|wb@vNxCmGr#+Jk6QHf*JK[{J?4*%hTXad{K#t&b{65En/(8$ti>[D$QWx7QW+v%M3Nep.3?oAph*k;^NsRZ<4#8sC'~qj}+l&8VL]XLlC[zgzA$76gWcEoEml^U/P,.n;JDx$jh(=8rk7mW'Qc9>N?sp%B#i,ERQ",
"-dQ_O-#*ahN`P&`rzZ],7^kTE$,%GLZ}cKX>bLH[:44-#ci5OY((SXPgY1Yq9k(>v72WRB)=UWQ&ZO*N]7F=U3t9n(-5@2m]6$LG&3w4sXU0A>VOOGzM-pzmA95uU-7#Ljqro6r/)AReD's}pD.B#n*;|<qL>zX8,.k1S~3%]l=OT0*#K,q|;'8@PYc&8X*I]-U;|?>f04sQdFV>j6uau^ix<5,zsg@}T#<$J7e;HAjnL()xVl9_XZosXZ&iSCd*OfkP||_[j|JACb]A+{4$s3<:yZacPE2|h~dR1(C{OpML%r%MdI+'#QQI+=)gYPwHo:K){-Ws55OM8[^('&u}78iwpYRKv;#G9`AR6nfb'^%J*93'q$,QS_o#$KPq~we`'D1CzmMrdc^6}wif",
"#'~pc.(1J|65o0@'2axdmss[Q%KPx1D(ki|oScJK|^&},v44PK+pAANgA]}cl&&aW8>3/Y_|kdK#T|}8<A|EFBQr~A=>y%J(eTAL)D}ZD>N|?)WiWsKogFy4vOS<?#-]=@&iGu;/c:K+}@`@1}m2Q_*RN$i:P6WFN-=CUWkmjt_wKb7(en<b&LWCo/XP;b_rd<_lU?H~#>NqncGb~9F`Yp=`Md@Fw1S2W$m~vj$.6jqYlisT:?d7j#Mb#n+nLYp9$0^g?6UvbayS[P*y5k.&at}<9ADhV6Wa.r;A+y-<L#Bt'G,YoN6HuG;wC*2wG>%+Z4VV(*'3}^;Ao'B_@l~2jt(n'`X>f)#Q9B]6`0yqdBj=$|6A4J.8n?0%5q9}WiT$,W`t-/up3diW:B}Q",
".&1~aW]S>f:mkJed&mrMDg-G($@%t*m+Zq65nxC}v>@DipP5nh*(.5bt4R21^?#qjY~$&eb3>|R#_{kn*s9yC1?hTgSM1Ner)Kn/(x}*e^SN6o49Yg_0G<4Apg}@p#(#B,jwjH0(Mvh*wo(RR`QyaJ#P[{kD8P,yG9L<*N>/.Ruu35A#u7:O+?7S/?PZ51^4L[1~yf@W&af9FkXhpdzY&oLaZSPc#5Mr2$@%t*ljU.bB%}Z=c;B02A3pjk+mopo]Iv-Esd$`HWJs>[=}|rX#>UgSpW:P<KHtnVSE#dtL1P5-)1/UDe?v$zL}lm8&E$^ZH'FyL*<XKW9F5Gj+~mD&U&b_[,^mWq#K*3B~2dSy2nfah}&bPm@c+Ja)2eW%Oj{RN+e~]%t+7uwGCGO>",
"#{OH.&(Cl`<EY]B=wnMaWhD@A/>726Jmu.SVdH+M-e{ehDYpSV$t-bDMN<>^D0^IVsR?I'[_lTm&pz]O1kjK?a>Poo'Q~`Y/5P`{*&+E@]fxhLC#3KTppI+)dU+Oz*MN.&1%$6aHp)D^(:q9dIT5rQ/gm|h5:xf6Ik#S}n$TnPew5c9*(dIhD5[-%BP=Q^c#q9)k4D;W#{O4$iN1K4]N$fb0dIoUH@p&O/>bkqLw3upou);kt^EecHed(;#,E*8O>$yfIouPex3D?n8VJKZ%4~wnd&5^<?_#*M,[;<bl>/}a-#$}4;x+#m6)*/LzA*UINX5FV#`[dzG*@JRG]xtoX8g]ft@Oze-V[M_Bk&{Rp`bo4YbaMX{5QKB#P#Ciz~5Vyk*vp*Na9fT=myJ?",
"$}%TY~@7wTnV<$#_w's,jk;Yh#(j}v6hLO$4kT0}}e$AFKi0w:#HQs?.@NjALyNux$wH9+pB[^&(<.R_w6H]>;39V7vlf`WJSDY{*&e5_#|lDj-^3GviK,o_+BGo(#P]>$K+A(]'LWz2NV.Ff2PM/6/?&nFed?IyibUz5>/3XJ1p0nN-WaLKb/PRwv:_U7=9QQO_1Ke$$N~*+'N$J3N/1+6R{og=^rv't#'(b;u~e0RDua1h3X+_}}eyTa#A#<+PIOzNkc;jyIUq^15)BkG)mzVq||Izo-`6zcY`T({LG<>z*4Mqdd;TZcu+OcjZtQ$}%*.dm'G+bn9u(@1x<M&id;1g}1wb3$.KdZ+oKKb9||%NkHs%kl$WKbw$.Oo#}q'J*3~7-@b8my`A&RG,",
"#%B3|.k)P@{jAfAN?NeR4ejZZ#-y:Z=;V]y.]-]%N+:|*DLcGO'(x7nu02zpQ?Vo[M&>hUQ'Nnc##]$DrpB|xNf,Ri}N}lEFz4v0#G9`AR6mj#HIQrMgkTm(v3r8D*N=QISXy-03D?=pDwO?>gw,'G-WaIwaiX`+$v]b~5f+:Kx]*[[#~#Oyk|_&vFIW-3bX'1lsmf2N$i=yyf1{~YLZi-[},6,NAzSne&]'.7hjp_~>6&<Jtd_AO]'<)I'(x7nu02zpM^ElJHJH+]$_CzK0>8n{<v[BJeEidpHO`Ro4iVG,#A#eRL%0{H:N%|a?orPHFo^H>&R8ssswU;W5f@/|6XQ:pEetB1&}55hAL+Z'Hv07&UJG.dTKDEi$$NmLN&=g6-`:asSnBcHitw;]",
"%r&lQ|h-dC@bQ/FZ`VnK_@6;j#)eDP*h'05eXR/L':,m35erKu#J|qS6)iQpwx_g}BvKy/ZT+Q,*b{YtN<?gsEe6YrSkR<A0F5R7*<XAN.aNk('F=%;q?ui_go[c8$hvH*IL#SPJ4g9<a2K-[j{9xW*P21PkRpP-4V54v`z.W47|R{r$.P'&)aEh-caj3,tp,wG]eeMB-UKyAjn?M{ND3&W)F|ZVsh>|j$uDQ0Nk(>@q]/cu~h20E&7_bH(xzHwhYc,]4`&9WMu3VMGLc`:#(#L4U;i+[I0|Orkw=KW+1&)|#U]%]v<=edXW~v]BB-Yw#bsj,#$KQOA7_0H6(Mo>8BeuH:J._&&aS3XyI5CFcK9K-S{K0@A/2m+$6#|ruC48=H+rSTf4N+95(ki]",
"(>HP::4#Ey%3yeNn-<~yE):cN*4[V+r4te4]tyPJ*s=ggE]U2>'G,YoN6HuGNM+b|8QvFD*y@6.*'{h/|#B$JBkmp:mu,3W&2j+^#Nh&J1*;TgQQMQ<#gyw=8%C%8#$DGK>.*ynnK5D,'=+D`%:b3W#HMsS%;Ve[azFB}j|L;8K#FZs%#Pr+s7[_(=W`%CCFLNP]Dr'Y-ZKw^,p~;QY'Hvursg&b?K@fP$i*F88K#PE{ozy1zvffc1Ep|w,k&P5yp+d':2a&=YzyZ}Y>AOm#Dh3rUNM^.ADg'?l,{g1VORJZ(ecW@Q7JYo|qjf<e$L2$7w:/u#K#{:Ck7$_{DqeY-m-sA|]BK3-b#PddJ~XJ_=])FuNrj@aO|.E+uAF)ee.[h7ci?~Y2W6.{x7?2",
"'({k%cf`UYP=v~pRF%2G+(PJ+#(#7~iK{H,q[~DJFNOA1EomTc#Z]0R5WUzbU`UVh2f'oIYCu-q*P<q;onJ:6Q;~ndT+[-E{D/h&#y#siH<msSGm5geeJJ'=1*B0=+o*Y<{Rc{97OR^N#A+g)s$%t^%gz8Eq{/Ap5$J.%iwblFyxs#E#,DgtHdF9omN}n6LEXa*&,5)C$1[$Dm{34K?+$^Zy^y;TNo)0?,9lfEK+8M^>6|tF5|y`4#[%Tj#y$i?%gFs7YjA5oXROLhmm1XN-UKt=A-7Xhb3-ts-b-]tUa`W/#_{uvs3SP,vb<KNA@qe1=6/3t*w.'@Fvdg]|)OO0{v_>%0O&q`*:eW4$Yhn(I2'vQ[X7K&H-*`@*&@TxoU0.$`Sq[al;o)j>W)pE",
"#(#=17U7{'DrJ4?7x+`tDXh{~$}&JGy#j8w]~gg[LYJTXm}x0N$mG.4cW7>R;DZ,uAtFs14K9)5#>S^Ns|^:A[az:Cv?1fX`^aL`,$)/B~^(yOS/&QInH*|M8zytE#2]>2()9LDY.Y4=SSfc/^{V#~#K(H{R'Bbb9*Nk`tHWyT4*,BA.$^FHROzbn$w_=JsZ4N=Gy#g8%%yp'd-*kfU$W;%iJc4SmS+3=$mr~H0U6mE`.MAA._ygn:pxx#%h)jA2}Vb$'#oY'Q>:bx{|?OL*)6Gh<vuQ[{QBh2+v--2q4te4*RN$i:P1H40,'M^X+GUqu;]Gr#uP0LYjH>bX0n]-Kb5s$b&:Rh#lOJa/QyKpJd'mWHx,'S2^J#{/?#2|{NLp{Dj3d4f5uo6Jv;J'",
"$uDRH:Y.J:{bJmc8cp37kUVrS+.jB5nKB0x5)>(.'gjj080.g=#2])z%@eCR63^fEk+H&F+0@Cz&SOY2^uVHyxawOrCI%l:@,r.B#bR4`7;}nXebT:PB(t[42chJ4#%mo}kzd'BTN5/f-_]np7dh{Q#^fVA<4g7JsOC}=<J;A;a)u>p*&0W/6IxFDq+'iJ}K2uH8F8vP#=sM{T~3d:{|W@P&mN,OF_FVi#u(}%Q})vOOzL,_R({jts'#ep#bO?+d~(`g2jkyyc/M|b'HE(S&V:w-(w>[z|n3`drg(a-s-$3%%4vx'px(wrwGe#/h69.m?&IY[#Kqoi(h}Sf0#aZSh1o@WQgy>$#=sCs@Crp5HP)zla$^n9{jp~$-UA0+rBTne5An]'IH;hy4l{.Y",
"#,~vS*/}R0TA]ApV-'hqtLBFp%PP~TnNj8-L(V`ZXEbM>^yHz2$n^tw0(qv33|enS]*j98yPBF&#6~DiV@P&sG;[{2TLgEd^4O[h-7#M$C~&`znO2)$*`WxkdS>9:#7]D&p0`$RrkNU]qyq&f.I?{.&R?}ww%D_e.B*OIXbe9kq,QTJ#(C&&Uwykx2f3JZ]Pqd$L-F^R&Vyrju;QF-oFPR9gP'4s]#Y'?#0vEz`uG6VCx(|u@fHGG/GNg^&R+Vl{^3l=fz*+xeE%mza$vJ]#.9Ay;68G>?jbtpSiwq&z>V8b#K)=c|s;R,J~QHW#vkl6<-9|=.#}$6QRHAn6n5FDwYs'IG}2^:#~#Oyk|_&vFIW-3bX'.uX8+V{+n05J5X6-31j^=ouD,>43RRim",
"#6~Dh`ewqvr#']x;sJrRpj-EE,a/9MxcpDypZBS'l@?4Pvqck2#?gupx'Z^K#<<kK#^-6B5n(3i-UA/MKEl$WmDNzcODq`%q{q7l-htOcAzwETBBJ]nb8.X`)4Z4X$i&Fk>Z8+Zo-73'f|QCsWHbQp#)eDO]~l;/na=rK:U>O3AIFVM'({je&+Fdh~BA]gk9C;X'j8&]#)s,CmtKt:;dAF5{HThIR^[RI#K)?$jixazZrrg`gflc1h54Q5*P<p_2mSZ@n91{Kd<O4|cXzfJ#~#yEqT&7Lb.G@Cv(?`Qmg`zh&TFQi/hZqM~&hBe-hHijAA|)V#t(MeMfA$h#HXD7xRE8U*ql6u*&e9,6rYq~O(,7eTA]Qk-:8z-#G9`@2Wb7cUuZutoD)u&<=sY)",
",`fmh~FjC1pEu(1KFd1lC/{AV*(`sTYKT.Ns*qaaCic<297<M$#t%D0fGU1lp)f.Or/V?`%)eN3&>'+DUM/[ZnKk)%<9IH<<PL5]&ZO*NqUI2adi$]{lDNkb+5L.M(P%#9%~-O)FeO+O.8.7CGvS`4#*PO7uVz=,~DkD6pB57;t<iLR#[9NEjPv'pKj)xX{vB+qYT,FI*'L``<Qg|n/^kuA.me|g&HxXd#Y}OG`#}2cx}YVPmW+th8Oay;%c#ylP0Qcv<XqTQ;Lc|lCw^y,$q>XFT@.X?N`,C(-p5txwu*Qo#t*9NgSGN&l=#u`Mka>6eaR+9-@wXR|kk]:OfBsAI~2<8a;B^(#4PZ|UqmUu%:r<C8+1QiI*f#($e3@Ns3r36g+'0GhuLrPQ3Glx",
"*'L``<Qg|n/d)7$as@8lb?E-T#Y}OIJjNt`U:UF4bqbyLJ(F^]&TMj6-KYK&OxNU$il;)^Sz?Sk+quTE6+r@}^YJUAhRb+U.m:8G$5xI<k[R:kEid.Ii,5&_TU2By+%$JTpj^|i_agmq<'5`arg^^S#2#Mp~iLWIr,nnvQ]1CCfB7/)(;~,cDSbDe/?ov4,zvH;aJ%_A*y6=*w<h+hM1PuX(Z|$$,~BNA#vRa=Ggfw*9^:ASm-B9L<}k4u(xwhLR(S72i7|(7&m%FE+oXo[&Z$8lR'wphwa@:9>bCmpLWVIj#t&b{65E7xP&'C?v>c7]b7f?c+l2_L3&dO#a<r6<++y#6h|}Iu*=61jpgCd:bAP~&`n2%?{K@T9##/#PKisSlfwgRz`tmbD.ur4P",
"#v.$s>&Pz*e^?<]-_H)a=~s(i#Y|Y`*^PyaW#e2D/OxX/7-=00%C~`]u3'`9xC>{)r4S;V<o-@_#,(c+V2gAZo3%GKcF1c*2L-5A'2wMEWtWdd}J*55'O`bHav'@c*%MTGqDGY/1&od:`d:C2X*rLM#Q9B]6r:H@~v/B,zV-F{)M#3B#uH|H^[8vFox*R.#)u0o5P]:N#HNiAIWR`>9F*jn20s_i#>cT?%]|iT=~aU>bY.8V9`pYowGT-$$o-bnd1n)~NY^%`z><Z=/fvV>$^x'Abl,;_tzF;5rV|1,I7g@]*'A|9Wv`nw1a)rKg~.)PFMjza#K#Bi/Oi6L)QvRLQL`CixccL$%^g+lm6#0qeG<pQ_$B9Wn>gvn&_qX)z.Bt(??B9/p)K^Pg^(Kx",
"$8OfX,kMS5zlF]~N&+FCJ'tq#/>p~aY|i;YwHYehhglES.Wu.##-#$]}Gc^}m5n-rkB4gPO1gJf%r)$<iw*ic%K]0i~f&0cZi6f;*'B'p1.[]lX;y_)*Ks'k/;t*&#I-ryx$fl2.Bhz>_gvkZ>Vw`i,`fmK`F8UzLy?vZ7b-76DgtMA+n06c~>-xO5x=;5Vu-Ot4>4Kq#lOJa/Q~Z@_>4+h2AZg@LXL'I&[zD`:Z|M}Kd|8.I_~M:G/eB4#(y9j[E${Qye13J|.U6&Iz*k3$^w1ShPMKQ.LjYQ~$Q@/^v2oD)1,t{qI3DcdyVB2LRI?Dp/0'F#,DgsR/T.U*8-k[ZLh}vUAL}u*MN8/;c,t~k^uW}ohPp_h|ayq&R?}w|.Yu-fbOIQtyIR:PK_Gc",
"05mna%i~t1^digDHRZi7H*>LD$8O(}G&]Jiw)+nzc&Yg*%A7/J&SK~TO8:UCj`O2*@6h9hlTKVt&]}ZwgTY`Yu(=3JerzR7+A,L6%^+IAvT0M2MS5c;hG04n8<}/,0=q>3_i2WzSF&$0jTmf93G{=**Ne2(<MF6XbF'Z2)*Yb(6FQ,$-U:&'o8}_l``[&C_U?,c`*UG{'#y#?s4{/G<|$|qGAkAPYWbn*$aOW|pc5'1lla,grxM}9x:{Tm&U2H;C^o?,nKR3&GQ{5O.:Uh;#1([BKN>$}5&sb5<jtQo=A+U''P|>JqVQl<3B94+yho29aAsG7*&|8Wb+oN:HwaW|?7;a$Ohi,_#o[.eSeBx5)lVj}?e|^W|uCkY&SAIQFzc,MHSDle[`Vs-b}za%",
"#A#1pbL{<%KF0l3~{'^?^|G@[%I&<`+is=PQeL.#qtx05V6[;1#*%h[jPevxB;^&)`M_p<oo>IU%HuGN{IUE1zjZX%o:bP#})~?R/?2A=LYqPoPmp_qxe7B>X8GFw#P])n^QQrZ/d8a.HBK+NnW{R*#LL#w~bLASyJxLCL&to6JJu~o.$^HyRya-+^(8SrB~:6ZA@[I6$LO@MeDV+Q<QTq.|,$ql|FhF9&SK~TO8O4hpJ%uj>Nk~BG`D:M&]'.8+H1#DB6GH,#[LB|}<tc;&=w@Ty*{XwF.2TaDaEMJMMzft#81~(b}yA><CB$#9dC]{bSIp7*@|)Snz>HB|RWLrKL_&_<_W,]$28utL?4;(TF$06P).7Qj3Yku*y=C|ez}FSK]JEqwp];)f5YQ5",
"$.Rd[+^ak~0jd[8g#:vcT;Vj?-X:i(k~cwO[1`E[3J:eG)l6K@#:jA;M6J}*]#%0qZ{#KhNs|@q,k&P=.;sE}~UN5^;:>5nbB{uo#?guqDfQN(ilHFNd4Ab%Op`_b(;~,(k=71vQfLMfTVf&xtl)l|*(`sTQl1qPyM1A8j+btMt0cNB#y#sk5^Oi~S-onZqWKOp%WKC,#%%gk~Am_BuUn&(&AR@r1G=zB$rs(<nIRu:6<*11si*ws,@o`a'2{$`^x;:,PtVN?WBR0M5P}8(%ayTE2oeMZ_3.G17fIX)ca(Uo#D.>Uj)h{`M+y>|L?O5Jkorht.I~2NDUMA)iN^1kC9675-G:[B#%Q&$E)Wn?T'q`0>xE]&rSpou$r~S3x^]t'a}}tNnR+%6mTmrD",
"(?&:82q[j|p,T>4Up'6V>e,y;#=9rq<YV]eED8^slQn%?x'yzm&]&ELN%}Byr)[$h;o7N/Vtb~c+oMx><:&J:uBU+BRf6:Fs<Vg%#F[p%C;rI9u=CXF=8<>p%rW|f*&@Txyi%##?o9kk|4fN0sjt(1.$K]EH8:fGibicSbSuUObpq=0#j#Lu8ukK_:kDo>@MR29og^=v*'%`(znABUEk}#<aX$-+_'oXd(H,5)~kFcv?[{q]OZmR['L1(D'G*n~$B75'W~n=iSS$Z='$'b[*'{h0*6ueIU@YL#xJ.vOKyh7`*MN8/;c.Pj[C8Z8nM_pvOd[r?%^g-EKNUWP}sKP)AZpF[_^|Wq/C728:`Y.j+d7LA*%AW[Um*'i$VQa)><,#Z{*`*)S7akP'JX;'",
"#'bK;z^IPFXhU'I.x(gQ~v]]d#-$qFSnC3f46^6V+?j-Z@sxZM+%$JFNv@-tnr*q`:lk>YK|TL?#<[d<8vo9q2>3ni?^5^<3'd[q)XS}YtRV)<k:`>1_f&_kV_uBd&}55-tz_+TruP'?(Paa*5M:-Q$&}-Y13'TV2e[.OGRx.|Fq:[,%`QqWz-K:k'Ew,+DcAF~#&U+m(B#^[GNOVV`)J;fAAp}%upT4C&R(v*IL`boBapBusAQ,==7y%]#5-teg@vL`+ju/J>}'~`Joqqd%]p@yu>wO~<IjG*~S6ttPRk@..#`W%hzj$@`5N*kF,9{~**)$;$LOis4SIV&B7QMLn1?Ql*A2pu+nLYp9$0^g?6U[T6;mVvV3dY;#T|}2tramkF`}4pfqCMY[kNc#",
"-j+5G~8nX5i0DDkM%+g:I,$Hz#?.8a+l(O1Kg12N88^iR5|F=%/g_j8C%*a2|ad3I+F#{aU-I.|#%PuYTVR>t#[h)Cg(>zol4s?O%KQE'ea~J:ko.y?^{UM%HzG,m-YCJ(=L|}&XSOmn*lFOKs~&E>+%$J7uY4d^FbzXRRdLr<=If7c*?eR|.Ze?pYQ@d6BiE&4Y#'ii#u(}%Q})vOOz.-NuUP26r:HmL$&}-Y070339CR>>7P{Ir+I6J2#'S73JW|czpW]r6oB*&}2cXF@%4vx'px(wcG8u9iI:VGu4^$#,(=5;kPxF|w#r'*@Dy/QQg[w]=*CMy8%x)9@@z~n~GgW-q9rGa_-UA0+rBTne5An]&z@LOcjQN:/#MQdsbtaCvByX@j7IOMs[-mC-",
"&YMpIHl,UF#/:IKTQ'[g7tX_@#*%m`jKi[UH|hhRU4bROfOl3P$}%?j;+oM.t??~]x<^-tX>(9;*'4_r%UkUKes'MW)n3TZTB_l*#U[^25g6#'t3?-p8ZTD@egXr*%^g,J>kfkPa/:z(#_tRiIkrc<#7#w~'lp1kB.*&#gJH]lnNSd7&Q~$vZa/a%<gu0F_fQ9hZ62KW$pDQXO9Zs#{~bB^Fv:>'DXlP2'2wMS{%iD]'j'`Hr]x;{A}'V:*0e<<ja6(cW1*EWHxZUk-YR#f&R1iopm>r-]rDIF*Rq<(q;[X`#%P}OZ2eix'IN:9Z.ivsKNw^f$@%_{g?E<.Tw#h'~x=6zN{~w_&UO(FgKI%8JBq.yp%&[|v#0hQ#-$wcS^$cd:c$_3;a@8>6(B*N",
"*/x=G,D]e0o2S0RfA`wFlBAhZ#3sB5}r}5^~1Wt2i|l48~zz*,&R8r[%0=;d5K23kFTb02)7P%4#):~g;ka]DtQwNnn#K)0LofEJ$kNnq<+NZvx9-YwGIcM[hd/~,+qX,53o;IeT?E4U`Hg##m1ZdV&f|;yLAh[cT%ECF{7Ux6PDbm(#3sB5}r}5^~1Wt2E-@&C(<uLL(dedS.)u^X%9I^w_gmL)%j@5k#N+EY[6x,.UzCC|0CdnG2$kfM$N}qm]LG}~[S`^$K'N{(%$_Wl&X/[9bmktrfRV]g+)~-]wQS(J&zx}l+8G7T#u2&~,LXZ6vtG=P*'{r9*p]OE>.Ax`&-a[>mS}:O*WN9iw%ViUa58Y{koRif>7z8u#$Gz$fWM&f#[Hs~Yj]z>6#1L;",
"#,~vR]t4nJ{D676#tTN~;X-'q&G{tp4MP30y$gzU3_BS?aBsR/(B#^[GNOVV`)L0Mi<HtX^DDBK%HxzZ^&wbmfyv2/1Y2mMMYj#g.T*A18eDy@M0o=Sly/R`s-$4@*?+mi*W^W;,Art;Y5x`tVUw:'*&@Txyj11qLFD'A+z=y;n?,@i*Q72PXQWVX<z.~_nH[,tZ7}B-$1%$n0XOv~CcDTlv<},_S;*@R-UKt=A-7Zce=zBY,zR}6ypDTc$v[=.d-MxG_j|a1j/vFGMEp9:'[+|/h`hKh2Y/1g'vCWfP0)ei#)9~cHZ4i08Qk{]j(<PN7TClN#U#wyI>$Z39AZh'&0&E;/z1h6'p{MIt]m#npR5Yih_sz|m+>QI#Y}'(U2DPfun;#STvUR2qt;hF",
"-UKvnANaoYkk>g/$+B0.-0I2<#WNVX;/B43:FzLARi}58m'sK5)1,#UgS6+[u*91^,r:{{X<6cy*:e]8WAf@QAbblK/V;P%sjZ8i,`fmK`F8UzFI27mUsv]&hpSX?$lIA&<VF{r5;$,.d[w_v{ll}R$3OKQ*m.zhwctsl/DrS=4Z3{>*'%`(pZ7o[?}_UkIpxr;zbQD;*:*|/stD^R:'}Dc.d&lcF%t>x(Y{m|`*H5ql1s6~G2sW9WnF~~#,DgsR-f$5NeT1Zd8<sbE'q_V*MN8/;c,t~k^uW}ohPp_h|ayq-UDbC]1Xy%85PWYh.wPCUA?K&#%P|uS,IbREiL>/s[@%bS(xTe%9~+7RAlW9fR+I,D76oE{E|an-WzLQjw7?#^ckb8-ylz[U/3NL",
"#@(<yMbWtRM{Ku:j$oME05C2)):~DHc='`yZBu-sez~9|OC$#<#5-~p_^'akx71yN$b?wY?qV6h$;Z5;ryA@:>S(m=;Z3[N:&kG_-VIbfBp1I{M|&n.@_.@xlk_&~#gODozMwnnq>5<GpztR{]<`aH&Qty**KK:2WaBpi8rdUgbPX*5#1(Sh*m/N'[LjDf'1X=V,Lv$]'G)'>})Pd~Fh>9kDO/d>*aPIW#-]=@&iGu;/a5=5P^4_hz7cJ8#U[X7*-WP*7-VC?}V|1qW`/tw#$@pZ2PmJKBB9E`pvl?wx&Nwu#)YbAe)cA<yb+0>$rOsiTtX0m$w~0[^Rft=*<crs1=tWOJs5g>**[g.`/UE^o*%s[uw8V7ehC2R&g'9zQL:{';8T~7b4J;~XpNX9",
",k(:]$g*[o.O+_WKp9/_D3xj|#7]I)Yic_i%,)wk}3Btyh7*'|,`fmKZ;jgodQN'u8Uh,BASv*|#)WH<XKY*kb~E#a2e~Ma<Rs)I$w~0[]9LH8G~ALjm*Qk-/ZtF_$nm&b}gnB0hhct(*Ck(7gw0_;$Iu.W8ul5d0>Y;YT1ga*^kz7f,#{Cv*C^[M81LFXvKt#H1qMg%#7]I)YtX/W7I<oiY*I<q0DQ.N'G2kYJ((jUHv`beQv>)0=JhV~#%PzK&7pz;7tklT4IO2^H?R3)$w~0[_N`nk4~'L0bcZ<n`a5Z?$nm&c@D7Yu=wv>BB>?W~&yY~^#-$g=H|pp1,083${Q.JQVJoUa*b{YOZwa;=cc3jW9JA4kbk-G,*9M|]0VY}Xg*mWX6M,Ld',}p.",
"*vdj8#1f3h.#G58V/}PpJyy(.#wVQMH$k.RIv'FVb_Y@M5YG=*$1%$n17[C'+<X*&xu#TM_OrG5-UKvnANarLs1p/lD^{{:nu]gs$v>^#JIw,$|]&_TE(~A_eP-=M*36?7%cM?Rm~>VZulb9a-._#>*vdiYHw;#.`srIz3L?bg0i|d~*(`sTYKT.O4b,{Q/Vc&m72{h*$Y#+P~ipEn6n+G];[m@fpgS8>-YCJ(=IBFE}?;~-w4D6dM:vIp$i&p%IqLe%#ga]F~du}4`LGg)*yaiLLb?{@?Hx*Kuk^g60m^[+#MPTrS.*%be'{$4JCui'+Hu5f*N6H$(3kkN[}@V^&J.6{G@V90$lLqe)Q=kdO~&dD^H?dCv@pW&$3OKTapP>EV{Qfl|H/F%kD4Gz",
"$k~+Z4)Rhva<}7peAsiwu>mC]#0.EFYG9>r4s>:5]T)Xa58?)D%^(i$5mgw5221#pH]jlVcfljG'H*NAR%i1&RP1LONoU/=j+v$3#L:#C7%&el?Igue$G2`t'yuIA03`>4gBqD`8Lma+Wwml(OB,*I#x_}j]W^E#DnM,a7?ymZh#i#5$LP64O:fyJ(cxyUTq}GsES(a0+n05J5X6-31lUa],|?'XP]0t6$}$uDxgr'.ckBEk%wxmeA#:Sj*/x=G,D]_4F`$9vV/Eu8j>Wdc*0e7>PHdOOM938f^Y}WE2%,V}#K(rK3=09#QOS9fmD'I**V@dm.Ky}$o0Q|E%#pY#EFl+4DP9%z$,$QWP$[xPBbW?KXs<x@RI658&TFQi/jJ0?w_Sh5OF8/){2u)H",
"#0Jl&[:h/RH.C6g*~Z{{;OgB:'yy:xX1Rh)OI/]UmioFncjt>b##]$Jmz2DI01nZ'?;JgWd0.0T*N*p@@yQFW@2Pr_07S[@IYZkn*N=QIXcy]U{(ldvZ>;fqjQ^pZ&f+r.*|&l&MCf9/ZoNW:0Y3*N%&#ZWZ:v}[i@k6DGY7eeLX(f`-WzHf70y0#bIP.gNppg1.#Jq9##%a)KTc]^,SU}w^wN9hSj*rl+/%K?O1in@:de/[NLV~6xfuve#=9rnx;^4#zhSA]iJGfJ+)QgY*w(i>=qmm[Q~@=y/l|'=Je(ly/An4cS_xe_VO?UqF9=zeQi)~l$GP0JO=EVm/xy)]#+b(@&M*p{$l>Q:@0/07bm:&nz.fHL_Ue%O#<[_2)<A.N~LAQ>xQd*B[41hw",
"+%%>Zk?b8=a?+ch77KtMb.Us`#8:4@hy+|2Y%#*-@FZ@vx;8Ps$e3@OikN]w@*8[[ahD`sT|17]#v.$s>&Q#X~I$z@NQ|%-RP3et#K$q/Nh7+5_E=rek5BZVCUy)#%5&bw(n5CH<$kP<r$V{pyp#+}&WQaoq(|;oRM>khv,?kNDJEUz&3w4sZLupwl~K.:xabJ]R(2~t*&e5#L%(:rphfyn88Nt5H~2rf#G9`@2WbU1o9='f&H$PPR2q2K#$==G:|uZd]*64rWR#<ZErTJe#Y~0pToIWC]`>[>zVjVWzGZ;O-V)dXxv8CP8B?`Z2_b,Ry_8F.#1(fL8XC8dE`PF#pT]U<3`4Qg'[+|E;J5]m}5La@,6RqCOnY):#0g_1.0kG:^VD<mt43ah~GG~$",
"#f:,WNx2H]bp.h4o,1Q}K[mS%.LAJe$4lTx|Vx/5??@nsq*~nb$:}E,;Te|b}>k;~{3+8LN~d#P/>p}Hj-pAs/ltG-:g(B~R/k-K&ZO*N]4`Bkz.Rn%@j'7ACs&O#$s)],`5O=96evMu`t%-$9_d.'-@~cW#um)|0y>|/17pAhCTZd<#D.4M~t>@vgQW_0A{o-^LbQwl,`fmKU2ai9#?p=0-]-KTgaoO'.L:J0)f/&L;,39_RikQ;lekdO#vOVX'Y(K>T?'A@,$(U1';w(o&@P]Ahn=;T#gU[@k0{J?1Fx&V&_FD97$#>OQ<>o[dAZ}3}`aXA&g*'8-{WPgPC$9n2:f5iA&mWR*'P=AIIo2jeK)B40qcmon4kpM#F[p$L]anG_{,za5Pz|u~4W:6",
"-V[G$mxM@wNx<8<OcAMzD$`WG%7QUZV6B-m7]=BU$:;O<5h/O&&XwdJ%f71d0GW_Y>dY9s[C{kh$?~jCYN9xrrqq9X*L89m#OnF]+l1i_8B0:nBVK1~y0;42.c9;%#:.2l?0r-,5cexhK`>^<;bAKT$(96Ojw%u~|lM?UI<>6@Rp&>r.L=yV:5.O?>2.;MbTz5oORBcW$:}E59P]7qXg(/w^4Q4c:u[{9$l>RQ%wu{cHr]s-(R)APpHr:F#21Dw<Y)M*rj;foMM)N;*}(UO'[+|E;J+@S9h)}n9H2U#E|P*9*'{h0*Cp6}e,fNeojQ^hxzk9+*MN8/;c.Pj[X9So%e3,elb(XF)1rA^9Q}]*pD{>~OYI*7#VO/l#7$DJ-b+N2]P<HfUBu1P5EXOY",
"%W~x0%LOyBA$Pt*y>w:<nd~]8$p'mHJ;2Nol<B&4xLa=Cu3d@B$,(f0H[9'&~iPt(?O}T>`CI^o0Qvs]@Ubtp,bS/Be]Jun`zDW]#BsNk@E?H81Jd,zs-l=Wu=>5-(;~,cDSv~<7O.QH+CQEKJ;&Q:#HMsSN(Jg8->YP,']k<6)TW6=%7Q-RnhQ<Tl@X@^UsOq_HFyVc(@.jATjX/VExMEUSkzeERln_=#COg9D#t;h+-3a4=H&UDC#I+O&{%sYLubYafhn3qwEm&#Y2]i1*/MpsXKH.X^^i>$$S~L_M0z5,*_{{=*rF@jgGf4-Nv5Xp~4ug|$j4f&l->%y-?'Knb1H%_l^*{:#<$J=,GnOSb~`CWY'4(nLTeX$%-P+u.BP^p*J#L^|n8WTnTtbq",
"#'S8K,<*xh+*7g_$3RmHF,*hr#S,G@}l]ZyL;|eU^e,RO>)i<i'G-O]Hvc@'hQ7-Jr<7(w<zq#m#,D]k>$%yW5eaS$K/.l<*ELHT#F#[9UAn{PyesVDjIU971suwt+k~b<n/nV-:Y#=T%g($b'l#WW+pOE0ailXGUVzLEM%4@Ypnv@q$,%[_qf2oQb](%ZM@($NV}{Pd$iH[oTv,=/IU)xbAsM@-N$EY|#+vN#;ZiQM-1ZbZl-eaYK<OK?$^xy/]@:16Z`fJf/xS[|wv/__*w-3tz{~Ak*T0;*BGX%SK>7Cc*4Mqdd;TZcu+P2dP-dakcm?;M#s|O:^ipba174]CQR(D7Z8SEB'I978_Hluo(wxh=&3zY~;4X'l#MR1<1HP/#n|FbJdhZs5nv$Ey",
"%W~x0$P]ML1K3zt%{OJvB7ID4$pRT#@1|}mZlqt0C[=wh`lJ{E%^(i$5mgw5221#pFYfP~x9PZF$#89oMUKCV't#t4=7]aCB=dGx$(96H0CN:0JI%zo{zsi7xcr.b/hvTu{k*i@sIMR[tqBy~MJP0@#P$MW4]@++cooxg4OOx;%d$6J%I&<nMwAa~2G'vug6}T&ozDNv*,_B>_@^bD=7}3~G?>y/wD4Jo#-$;CyKO:9X9?ZlB)Tahl1^yK,uJ0_z)=oj3mV&+M;~6C/GA@H#F[FXfsAmc9n)kK{715i3t|j[/gftvyoQu^*8/YP>/OeOJf}iW#'~pcDHp<heIDY98QX}Pj'55/%9~+7RAlWD5]0*`Ze>Zq+ZD6o#(11YZ|$F`%xTlJNx(>Psz#CR",
"#-$'1crSX6AU`+qMa^I4Nmm4D*'mb+Z/>0.K?4__frl?B&A,$6#D.>TssN'GTagq)#Y=L7frUfI,`qJSw3i7uayr+?hJ)n3VZM%q#HN+gK$de1pce6.z6y;4~O-gL$i?et.#R#}cuh=t>J38U|&Ojr&]'.8+H1#DB;c/f4REMn_&=]T%^*S[/_59f]Hhw.6~[&7v2?Cp,a0/;vWu[2laaFZq$c@s8}IIE*@|BekTz9DyTXC=nICx2~}znb#s|OErl{u{y.Bme@Zzk:a?-xI-VIbfBp1I}hV3?kT9[^$bR9BN#<$J7e=[lMgx#^7hGc0W8qNix'5I6l~,}N8|q:cBXI1jD:oS=J$pDQX0`p<46xV,0(AO+BfvW]F'G-OdR{1O##8q?X6owX[$vd&3",
"#(#L4U9z]&+Z=IX)v/Z[(-d4~$c{ea9BB3:w1;NNf<T4%P+QZT-VI`5D~:T_|D=oi>&Dbs}+8zK#P$MW4]B``Z|^YGNu7gG[UP]?%b~2&8[QC.2z{W$cA>qc7$}/o#*3{K[,#RJC+x<Eip+3aZo`9S%HuG^AW$iaR)'kPBCu9?2~eqE+v&B;m.c[xPJb'ZEiT6_$5p0p#9PapKA]98@;L*z1~6>7^/hRp$J6tcsemRNYUmW34&6|>u~%|`.#&cy:o%4fem5&:|b3o1UHz0?#d~z<LvjuPw|&R<o(%;$fDAX3/>72Sf;q$S_+k#p{9>]xp~BUM#-[pzDf7aswPM*V*J$IshQFjH&3yr<JS`0_N]tJn|E~'i{vFJe*'_P^g%UVR.?zc8UzF<$Nr0z/",
"*?+SWVy@'z#TwpE=otlDY(647,`W[4d.&x>&i4iJ_K[$fgWrEo*P9@<o.1ivo*OOKrKOP?vkJU|$:}E,<%1rX-1K.&#o@.7[B^{g(;|AH?O,.HApi~E9`V'I-S'[(#/PG1'{_@(6w6wYiOL<-63%]=&{%sK*gyMcLI1j2MPWnv3>:m9#2[vhh^O<M3P*=1MdCjX7=gX2*_{{=*nk{XA$Xlh)2quu-.awX&|P0&'#sql[6setvFF$jEgx6/#,~M/f)4XDD+@NYzBVV;6H?oM$w~0[^Rd>:MJ=B$2p~4<a*`:P&TFQi/hZqM~*'<aQaKnTc5.M@*8pL30/kd]%DHRU^/4_<1pE8w):~D:@/s*KEMPemp]vOeP7tRB*4MgZ/GH2bW/GhEBNM|pzO`>,",
")XS}KKkSz0+8oQ#`SAus^4$/v*(]?)@T3);v+5Z'/Yu;_v=B@;$:~Nz+X7>}e&B%P6_LP-PA*3[/>72SBl9P4)Eu[qgX%prjsZ{^#.H'7oRlu-$r&j~M.jA3GO2w,%^*SLh7Db7z+bo>7yNfB3C;3>#.9Ay;68G=`F$@F}$w-+h^O;$%]wItGz[B?n-%}jtprr0Cnem}-W@MD~eLK*]r%|;|Ikw]G'^%4$.R&~XE[2i%m/(HKXt'^+NFET*(.5bj,i)@'p9wbIrJ^9Q(t@d#6~Dhj=wgc;U<p5EXs/IpG{XE-j&jIMl&R4b*vN2kpA+rRVj==*B67]o>Yt4?S6s&;ju#_zrbL</g_j8C%~>;2r(gmndA^<Ap(L.#%Pu@45N*54xpQZMy`j(&Boqv",
"$}%T=8TTq''`Eu/x;a/Evxv*^&X=o)hq+X$qA$B5(_M>C&|42o$i*F85tkS:24?l)/_R^4a_}1E##[|f,&4>0tX^C4OXr;~hHprZ*MMzpt:Rx=2`f_t]b;,ex@0%z(g7:T';jr)J^.dEI]&>ry-iW*#t$cQIjny1f['QeJ;Su7ngOKc#%%gk~A>WM='l'$GTE_Q4Ld2<#0vHR0~|tm.mi'_~}>~lNgx20#$2wb7VcllEK%rA,)g+jQ@qPA#K(I5+7_opG#LK(Ho/WJVCx?c*(yg>)?czep@S;zX[vvIR9AvQ$N}qvZ9c/ib[Q9#S/^;*Jer<H#(MW9r<Ke(Ny-?#tq`Xk:'=7[%4vx'px(wcBD{,N7U;5&]}hLF$k@eGD)}(*G|mC%kMyz:}gaOq",
"#K#b'0F)xX3m+-.IHGXD;n|B-&SL*.c7w|iL]A*}HFIDu|&Gj-#7$ms3VB0O%77}JixOc#.-YKt%KOY=L~]5<v%xr,*r25HG'yP4#*3{KF_}pD$i#oqq.OrN}=+ok%^*S[-+cO})=3&9ZYx+Pg3`Tm##[|_/GNmX[zMyp]3_O:7VD3%*RN$icPCc1eP%=G(W5@YHSC2$)1k7vlHg7RAC^$hz1%vdIi%xA#P#Wc)%5rk7+EAJ;Gdw{yDc7O$i:Zh|qf]oYCS09(710WSCj2,#0v?_-o$VA.u7+@On4Ys2reu*('xPH*4$7t6o03Xq;4KT:q80S*4Mqdd-$9yLxI2Cvk$VCt_1V+*N=QISXy-0$dB;ACLm+CPK7#K#HN}P)LQcx:2ra9cI3=v{#il#",
"$i%<yObT&+LT3+Wp9>Wb0zEFN#(j}v6hL1]gVD+,oNjeV5;?_=$5xIFiI$uJZFlfd?/*`U}J>}H##s+%z4-]C,B<x|r5v|3vH7sY*@|)T;]6S+&:&D>m2bd7a_K}W-U6NpjyUw#>fupY0B;crFE_u##7$DJ-b*o$A'|@j:?h~G1aB9-'3e<}GU@P:Ro2#u`>6i8vLIU{&]}Zx*$EOQM>6aC'T_Vi*}e>i('xPVLADCaW<;qL-Qhf@WI{R3*6Af)9S^'_:]U8N|&E@z/10))&R8r[&I2Xp>FH~DttsZ7CaPp;#yz/Ss_/9bnZrWp:Ouy23}l?4$:}E/rX+Aw^VnM-<EJxofI<KL&W'*rqtW@JR/RmRN4K0iV`H7_%{zOAltb<DqV>,&<{hB1ayA&R",
"##[|W0nF:*WUzwa/?,]YGw8`h#P]$f'LZ*1dLhwr}Woj#pK#Lc)1k7vlHg7RAC^$g'Uk8$08zu%#`%,X7]k[;hT32V(%Fqnuo+My*&e9HYAIGctldiBg?N^YA%1G,#;D~TGw^{DasFx$:>1*~]D)wc(d}eA-:f:B91|J&nl[^~Yw`dO#.sooBycHWU>wHJG+4v-3Z9Fi$@$U3<hHvh,:nmx'R=4sbBmV+-VPl/tBGm]95J]a0e1,`Ikn0k#i}v?Gp<}|FWK5Ccx1-#NHo#W*'%`(zmIjNAo/x%Oj}1XTuNvQ&a:n^X||7WqC[Ud;]?dcltf%G'Z{T8+t~65yq.6VWJ:'@kqbT+#,DboH'B$pGG0c>^rEodx+f7b*RN)j74l0}pRPbIk`E`(^-z9u",
")1k92lY$5OEDLJ=QX38]dZyiE#>NqncB7lQ)FEF^m}@69AnnK+%UNp3`p:6iyJ9*}#CECZ[2.`T-Y55|a&fFzN<Q(N.z#1bNAX`h#J|qT,|T}@%@{KZ=I<w6`+&l}*b{YOW+o5%rf1FdRV&tskuLj*#8sH*ivjkeYz,{(Fmup02xyzn,`fmKZ;jhg6V-q&H8p;ZA|/Ve'INZ,a[HGZBdNu*xoMG<i^p@W$:}E/rX0ODoOjy4bWqajeY'JV-Ui@M90@zna'VM0<Vlyvi?ITd#=?*xHZ#JG~Q8nDRa?znT1evv)1+-Czi[2xcXQ7nOy-S^W>)_8#7#I],c1THWD%'|%CRYsj]z[_(;~,cA}]tpXO}[]=bw;QB5][x.tvz/wX_rCzQ6S~pKCquEVs1V",
"#t$cMpcJG8MW)9PEoJyfaN%2b/>bkqEw)VP=(XjZP4-=0poL.4*/MV_N~W|n*h:<&h,ChP@HFg>'oz$nXT(G$bq%-VX>?N=j;uXl##]#,Z'9(xzldu%~%C./J5)ar#F#Q0szCc'+/#I}3A%lK/8vZ[03`>4gCi$XRsR_FTE8P_FltIE#,bWK^'LO72wFAymw8-76m,l%$T%w8?6-bRDW0wbL*A]W>Ix1@-Vqu[GGLG]A$)S<KQAUX_?i4{&e]z,S8=vxuo&YPJ11y:ioQyU'p*KmFV/[A_acIOK*y.3kH89}#*PO6,+FUl1d,S9$*Ys9oDMP+*ceDUt6KZjnPkJ_#,ph?Bds4{,9$[xsTYIfDN3?nWmfTe6r9Or#Y|Ycaas=9=ULmln?2@i5-7q:",
"'[#?;#p=U%ZV^tR|pmf=E^z_m&ZO.:GBR_MvX3ZQ5Nu4ju?i1h&R($<NiztTF2Fw9$X_h3}RP:H#(#L6lFXL_we8)%9KxVlKA@.R#Nh&Gvt3eW#uQMbIXgG7;6)y_-UA/MUYl~xR`%_OQAd7z@W->I#'Hb>(wMKZMR{WYLn'-:2%mds$VPB,IW*[8=+7f<tt9G7PjSa3$mU=8imX>5J:d/=(Jc0]xev[]$v[=-mCEXg~M9F}MGM#b/a(S_);&lG)|{[OY|6#-A?B/*XFN|W#-]=@&b/dtI@A]1?y;v``hY/I$15`yvJ;6U-uL*I|Ofmr4J*o$#v.%n,*t1r_:?eJLIeKUm}v=}#{O]B)lXC[C;w<D$Bj#K|Nm|u#%%gk~ARu%<z9F;S0vi`um.C>",
"$rs(<nIRu:6<*1.*v;,au%,_j'Z{T)h=WD+Oex=)@[MfF..5ok*'{h0%65CkV<#W64deCqW0vDR*Q6I;2TpVW=R_hCN;;c{6pL.w.#8IOzTS}kRz4`Z(/z$YU)l~r#gODozMwnX{^@Rx7w*N3uX~ww(O{aC(mBsdXTcZ=k$dyp}+?*Q$pDO(NxcM*vKGr-rSKOmF.)-H$s)],^x8H/g0oGI:6uP^9PL3='H;B2c3#e&#1sV5uB6bBD&y(%#F[p$L]anG_%_faOYmGweFJ1A#uEI5{Q~8[+N^mj&[{^<R}v%p#%PzDh+{_u9WZnoyH|>g}3:At%APCJn]nua8<rp3K(oeyjoAVD-X,_*Gil]Y>Z1fi$b2IY&yBkH%Hv<Y~`=AWbtzyS?7FVq{pQ3B",
"04$;iz`OYe25~ePM[:vhSN#xf#G9yRxcPKz0i?:X^h)`Ij|_,O*N=QIXcy]U|QIi6~}Gx%dA^$i/B'N+oC9>AlMjyq=.+a[p-@pL+ni{Hips%rgnl??xzomM|buzv$|xK0Y}%.D~io3~Y:c<Mj_$z1##[|Y%up(ogU68d76nDRcvW%7#U#ck6UL{x8EVLkcu;YP.)[3Z&|P0%}us=dX()JcppYky1EC^N#T~}2*0|CdK14[8@U?]:4fwgE)wlM:JRyxZEm:O}*.?0e4dbsu#*|,brQKP=C_w}R[~_}0rDHSl$s'qPiTcK[F0?S?V%EBC@J1gK*'Zp^L+V+NWdIDK{xs@^1#zM>#GsO[tRc<hCC%bOOzK0o4s/VA,`W[4psy[k7`^92^grtAB1B-N",
"*(]@Abx*Vcr*e-'FcJ087pxIx#t$:)Db}|F+lI~wiYZ-RkK1v1#$e>ZquM5nsVf#NAlp$(`mKm0#1(fLl]t:drgbu~LA1j~/bfGb('xPeoNoh23@JER1Ba|p$GrrW#,DgsR,$X<>:csefi}g0BBzL,#U#cg3aGK,:2@9f+b7I13CO_Y,8rI,mR56m|[1j53A=rxga#>P#Y|Y[OZ/Y%JSO|)S=;]on5/]I&=}iCwrD^5%s;#Icae92;g@M1$o-i.NrMMuHjP%{7An`@RKj58%^*S[-+cO})=3%WXv%aXn/<1P#)s6LIV~o//'uRi9dP/VI`u-T#o#/8zt$&tVfJ_Oy:WcZc5:_^&|P0&'#sn07tGdgAuo~7zwN>a#'~pcVA~rL^E{~55{cSTRu89@",
"$}%ipm3hNg%#@}`?e:15mc`1M#(k&ztq/|B@i~lypz2]pc9Q#u$5xI<k]I~*>v4{61WjZ8}L%N;*w-3O~auC{Z0#`S:yzd?*zet_#:-zYRORe<>[`C4c*B0C[Z`mP(dedS.V){KamX%/Mw${A;WOKf06.:q9td@;Q7~=/5Q%Jx?3C_1$,%[_qtV=FiW#8wrhj-#em#m_-Vqu[GI;cN:SFnUz^>03o0,*e#-$qFSnCoO+j]{vmh`e=B?~}H*&,/h{h11_w>;zP=wsd=OtmKe#8sH*ivj0'O?5mmvn'YK#klj4$;1mk+k^`Z,OZbHfB[]@D?U>o#Lp]0Do&If@+gPmF9tI>m8S#3$:}nRTF9?8M0T)`0Yf$CV.F>c(>HP::4#Ey%3yWHCdz-3a0FQ@",
"#;D~U^F@>zI5SDVh+[cN>(jIX(<+r+fv-(QarF:i]lYRodRoKs*0e7>PHcpfUlm~rYap..JXmtn$hvG};06s>u2al]=~7NV7'{Z&06.:q%IrnhwyxP_8dp:A=oGbx$kSdCP*]jW0I8@5_hU|nTW@K~(B?w^RM(b|8GQ>b4usAbI2*$L&3zgbU(}J>O(^e8k'*6T*ZX$6*1{svxTNz9Lr_j[UP+8{QR<R8'G/97/U.#kAns=Vbvu``gYjp9.u:y6H074y+-NBO%8[ck2Wnkj$w~Y(cZ0/&+MNAez>*xGp:Xc1-^:u9W-dx._?yxQ+jcE6mN#lm&3w4sXU0BapfX}M:'axXsgS7:#w6U8S>TR2#,,Qoip0lnA;Q#v*@BMEr,lTT*MnC?x{C{cLCOEv",
"-}kySIp78sO{[Sk.LSckPxTtc-a)>)4x0H11(RbSjHCS9X>esM#t%/xcy=b^/kbSxOILIaaHInz-V)cBPa6>54h}OH/,c9QL'3|y#:h<BYTO:68WQWi*K8$s+BpFx*M}-gf6'0~Y]oKYdT'F-`iED<#+gmN/3~?@xUr-eq)KDD.7H=|#K#8b;6x<W6&8[2@(F_d03?;w*N(9Yvd+Q6a)^]~(13NMYBIh0#7y+fZDZ$N;J-TeMae(U>Dfw&$aNMn=-BDt8G}8]_i1bv[es7]#&JeAfB79TR1Vfzl]szD^auTm&afn6oNb[ymVTNbE{#aU.Ar^y&pz]O1kjK?a>Pm1<6,{4H.Zh<#$9nkq~P}mfoMB5v/az<Aj3[K*MMur0{I8^PR2fz]Hc'yN~OnJ",
"/gc?n+X6s}M,U;hR|-CU79<>;&YF=,OxL8Rp;h+9i66HtLoK{k$T%%ZR;m6)U9N_u>z4Rb`7$|{-V)cBPa6>54xoX&t2FWX}-IF5&bCSII`Ju|p?GflTG:#*vc`(z(Y{n'rJ7>H$%^LatQ?el3ME(,#*PO7Kbv-j5#}~=.#NKqwEK%N#t('`^~UKqwcS]FtlC-%fK|,9-VPl/tBGm]fd7f.H>z,n#;G8l#MR1CAbm{Wbk}6#+}#,cC&={C&R4#1Yu>Zc[[*sR^7kV63>0|2#,6sG|Ea*1_?t@gP^W+N7rM{6%|(:18P.o<{HZnJw&=k580qxx#*PO7Kbv-k^q+It)pk>lj1f:&#WPfd9:HxU&wLy}#_U)8+N-&_'q?HG$&ytK`'R_}C8EBzUjWM9",
"#,~b@]*->R2Mv}44GUFbx8?;}$i%zcWIN]%A|dH@YVt)SJ$_Q&(B?srRpLpk,:0x?|%jSA7Lz=Q$?~jY1(JuQn<48rrtC|SRa][&-szv2b#`~'~FQnzdEB'nEf-'b*ZY'zT(W:AUEQ|-t<f4E_<Ni<%5j0W'9F.CA`TYjd4v.,=.)Nk#E|B-e4{w&rEMi5G3O9gEI;-2%#R4(hVh2O;urGRE|MEVHw|G/#)G~[']-xq>Os:&q6;BvDiitG'(|`<@u[i@dxsymOi>x]|7v)y#$9n1]m{,q}JS~$27#Gby1AQk#F#fBa6(_P6PN]+##NI[CB8,i#u79708<?)4KzX_eK5>kjEijv#E|B+n]uqkP+{~BV?JYx1d8ky&R(|dfR/=fT]9jMa8`^+K,JjA",
"#f6RRXxRvUD=t`{N8gnF[1M^))1._y9NY4/5t17pwRF,l>P&uX*:eC%nEKk?mq_ic_*dg|5FIWX-~%5C9W^.GaP*_%)g1w`-r**A#lOs|Z|Bl/V6h;mO8jZ--=|'h*%jpLsF;Z6h2.#J*P4Vq(szn~&ZO.;>/BA[yCqox-7m)jAmz8}&*#zq3IoCO?T3Bih@jE;dpRwO*08f:dzky0l;as~r<_bb[;kx9#F[p%C;rgJ)5HE5m*3x%[a0c--~>+{:^X~(Gq$n1?pvZwLw)r##*o6kh{r_LtQ?r8w^qpaZ5dPR$T%%ZQlIO8`z7EdS|Aiw;OhtI$n%$nIAlKp18omH;tgGS5$t]@$SwwX/h&V2^=M-yFNZv(QN@yJ+/%Jwa<(^6Kq~><C;&isQ+&wK",
"*9MmODCrv2`RkPDs{Y':%7g(N&R<Hnn/3Q*1UBrlrj[Z38#;p|#(#8,rke8%=5GRJ@(ST?YB8Dz%&#ZN`nGWbSbuHUkD)}UE.8}:$mrz[XpMN=`]K[peO^A,Rbdwc%h#U+(^`%q?pWoC'SW)]2X+#k#*PO7Kbv-l0P)R~]ZKEsktzC4#V9qz)%++%gdxqx=S9n9xkKgH$j12p'uXv/@fni8KdpG(_it:X-[g*_VQDsnHAIo92)m[4}YeiX%#Q><X1}&dH*<RDT-j2@#YIM~(?BvC`r@'``k7,koIk6vaTtsE#J}gEaduJ'{R(c^ICo9oj6tL%)c{@vEHWf)7xk$`zz)(rw+xu,*36&%f:K/bS2okIo=k%v2nqo5#Z]0R5WW8bM3px|7=N`v]CFR:",
"%5tm4LfeJ7_Y#y/]C9eK0)Cma#,)PFLn$/5=7[lFJq>U-uNW=?$LOTV~vme$XbGg@LYuZVvhDg^#%3uVrcKrb8yZ_|:1j/6mGKPT#/_j2'sS|q,tonB+PegLj6i2c&)z[H#jM0HZG`4{Y-qFNe|DA9)El@{#y4%kK;#az8&`S9mDYRV*@AgfX%RCo8v1z?=-|lIfeA8;,`fmK]o{I>XS^q@y]I1UKkFpw*{Qo^w:$Hn2=t+0w4$aF*ehK-$.R;4n^TBdaP)G?:UyU6Q-Y'W*'%^lz[c]?&Yr}#,/Y&k^^k3@#gP5HEr6L<g{8)zl)22@}@lPv'G,Yh=jc?U,Ac*oEiHZC>'&Q3*36&%f:K,$`mN:@./C*&jxU2+#bPc?W+^@h{>7sxWt/+nqemWu",
"#$KQ2ea(9Guzc+@>^a@S6=PM}#E}7uSf0/}9,XTbUDeB,dy{}T%PP~M[ihvI9ZjQO~v6GyH+vf$(@hmYQ|(F}5U1W?rh1u_dw3V1#gPn7TlGwOP&:i8%X7}Dw[-yR+/%Jw_C|*E_8t*^d9qf8JuAFZ*D+J59I'YGJiiS9KLG@XWzuK3#$KP7Mky`{I~s-D@Q=)T:pI:X#Y|YasD.5fG%_~y]5yC3pExi#&>m0V{jkVyDT898*g7F~K%d#Y#B<nE=[teEMML:R4x=[Uj@zpY*b{YOZwa;=caSnZx1|&26.->4*5+Lo|N*lLWKT3q>,:F=%BjW{-~%5C9W^/?j=D1e2T`1;at'J+#(#8-~Ec1YGi%16+gQq6&-up3%c%eCk@f9Mgl/b&~oX}o3lo2E",
"$n^os%xS$,$GiH0D(Ym=rZ,1x#B=E..bt^pUsja0](5P3Wy@ih+l',e#39Ov3I}d0lE2q*B0f]C*36:63&Tp3B*ZDg99*ED7r*Xy#u:vbbF*HKH9DeA8y/`_X1tb8%5mb5SvnM=#D+}PK@PL2*PNpo&YF<O#7>]h;_=Xk8eFQElffJ($VPV,bmP)Rs+0_kFXNzfAa1jf-UKx)j]d2aTt*,?zE=+~ErBYm%$[LYhx0TJ>+tDp^t#|Sutw<;'yz0:PA]s$e-YI`J^zx3C+DX@#$9l;*&qkhy_r.<TN*3^2/U-N#Vsb:aZAuU[6n8m9(WuedHWuE+CxOOxFWQ[Q2[th$W}`>2..Yn#`$tE}fl1rw}qx4,?;'iBf}E:$k~+Z)rI5@$d`ZwCL3W;NZu/H",
"#<>v47IYD.EoW,=?v?C}z61d}+B~0xMSBu#d>g:w9{)W`?2:]h*9MrTE:9:htEZ/kO@ccGHB(eq*N6H$%]Q^o_emDoT<3c2/n6*R#T|}92.*p*Ux<?npexoCiqs#%'ts4:c*YRq4Y2nA:P(oM@@j0K*/MV_%~_9FRb7o>'XYVb_UP?p&pyh*%}YAl:`M7O$}5f_8Dtj2*0+V*3YK`r8:;'3Ke.;GX_ka1$hy{5sA/fZh+40iaPm)cNmOoe.u7F@(%eVp<G`Ri$B+c;R-~#v$,$z~iEc+UL<RccRaX6x8,DpT#'S9d6S7)`x_anW[jb9}<a1pb$SwwX/>qH)CVmoa8urS^Lul@T#$hyGQ=XF[ISmTItZOKS~%%`Z#Q:)8#,L<p/=TiM9FMhB')H|y",
"#$DG.bUn)zm{J1auE9Dg[?[M##MR1<1u$iOnf}AKCP$WIEGSD['F{OgOO6/[DN>mjL]Dj2<FCF}&]Q]YZY>ZlQ1ua:xW(SrV^TUd'P|>5@SEDj*dW)ay.Wz?JfGIz*7XEb-kT/a~+am{ZAqI.lKDQx03`>4gCS:3iP%uK~yCwVgNo:P#7$X]CIVS9X{|+(}Jdb0*A_]@%jO+bmK1C>MIF~Ushw>a'(3Zq*+sOX`N2h1`MObZD*ca=aHHTn%+&A9ZJ%1;^^-1UWx{7C5^(&o&S*Auik4&N*U.l/T%]|?kNp*P#A#`NAtmLaB]7fPPi3'B9Ogui&|EOHY{CtD;zT<6'UwBWk@nRd#RQA?GZ:=?vafxt_|?uLO]:h+$iAPYnE4*,JO;nbvJCj>F~|BJ",
"$s%)K6.I*z{T_xPMGC]x:rm$a%{zOAltgJ|DPy&<O=KiOdld6o*'7?z+b)ULvdr(t<1X/OH9UWz*N+<ipP`(?&=vX8:@0I)R>2s9%^g,J>kfkPoyUN`^D@)[LW%HC#9Qa^|[^TfLad`uhMA9/JGR&D%5%l|Q[ml-'8QqWp,SEb@,nzb+p{5W$$7MxveW,*l|)%nDgfTo$Ixa]SMw;^j)W-7mYZYFZ{(<z+%%?9>o+`2a_^Lim'Wyy/'xeo*9M|]0KePjSi[T3ti0j)*o}7;'G$[sc+y8589~ZN?|WtP)/#f(*+s?N%)O3g+C5^4i4P<Dc5iP8$kQxG:f]D[qp5gzQ4nmw[u8TY#'bK;[%wtSi/Dh&+aof:aE'ak$s)]3oCunxmGa*k)a<AqZJH$D",
"#,DboqsVR$:|LhXO9v<q<h}VI%9x?Eoqwkb4uG++;a#zh$ZBo<,a}W2'lmt5FkJ.g{be9JXjkG<#MPo9taD7u+}5/JHC792TCS>S'PuG}E}x3~AQXUwAkc*u1:=jk*,%`tZ}L*/>{d2a67ry,6DI_r&]&ELKN_$%9JO3MIjr9yWI7Vs*'B:k+=f+R.E9tjelxluhtW&0#Dh.r&_v_-9_AF?xU?JA.KBej*N(9=,>17_cU>6nfhr[(t*JvY-Wz>?15?Db^6eywpa3u:8u#;J$@%t,XAS@ZQ#OSAY5o`[|u]o/$j-dR0o${T69Jkl2tz3J{5<u2#1~xXyywCgS;B<#fo'CdG:`ki'2{$`^x@H92*o.cBtEJLqy^86*'B,9Y8:Z>k0e{Mx/wIv,FY4N",
"#P]$i^S[]LAS,?o72X}yNs%|?-U2x#q5W,UvZ:*>D1oGO5qMVL#*PO7kGds7cXnY>o%bxiN*QT7%]|iK?V0^gJg:=i~9//M_,A_'&XL'1y?q},}P,)BOEj9,_e5#U%gz7~#8f[Q}INIphqeLC*RYc$-`(H@kLj&`An9ga8twPm5(YUa*9M|^yilF8)L2nwO*2xB4e/(`,7f?@P7E}xDM+)lX{'>YoIj^A*(N*}Nfa-m-qb0=+_ePk8q:p_$&}-c.2zG?BQPmNj_LNuf9Ky&(O}L-@AMW@gt'6l-8MF/:h.C0-[cha#:<#u7iV@CG'uGR'@fna%*yL?=z8]JW6$fWVh0ACP`j6<#K{Xy}Om-El-WA9@I2Q/R0QK$#Dgv_BeCwU-Y`;'?hf>Q'n~rA",
"-U2xzfvUGDLmEAqbUnRlPdD4.#*49z+iNbOuM}m'/2$wT$L$#=$i%=3%5*oShINU76M/kdv#=dP#(y4ez2BByeHgTV<0OgYMouS|#CP?#{40gSi%Tgk&krC7SyGnC*0&y[_Q=5a.;,%FEhl?RBmG-9*2XIv$6Oy5in>H|GaxTiCXf-a#z:M}hfyD5d0FEobQ&diwRe])'ptC).jv8eOkPL^[RRV_5~-5z#i}vA5oy0#P^p<*UI<_DtZgP6&R1ra=,)BBys|E<iNT*z<-l6k*0+7m{yxZPT*?N8Id20oi|I7a)DvP9#<33Q'-eu.)E?H&9fRQ6#-]=@OV38NztlLXrIb-1fGCPt$67|IxS%6qh$_uG8:Ro7xcK?R#'bFpYzD=M}i9+&~2s{2Rs-fV",
"$$ON$Xv?-Mw?mp%XkNEUH?u(2*%jo~Fcq#9x=|0g=G(FP+iZ'z*9k(#p)*(iQYnd#,bT95guU';'y{x+rwpM?>2@hC~QdPG(>JaH###2nJ_b$'{hE38lX<'2QP)}m*X+HP1kKkGume:3~qM.B4O_sT.s8%:Cv_%GPCFUboX'f;3)wA=#E|B-Zn6m?qslN9WtW8}tT,'X%KQE'f{;wB;GwKb$4YfoKxei*(>:<2)ij38MF2IPxVO,e~cb{k#7#xSM`%YtZSom>3yiOtO2tyP0fPnHr>yuvVUG9}G5^Pqn_Gwv*5+GnUuLf.?TTY2gQ$-Jpso|%##-azHmai|pTn4.@R)[.6~Hv-*P9@<gN8lV-Amu_2RfTyZ[Dqp#lO6U(=w^L}_SR1cP,e75UwpQ",
"&R5HVm6n+iSa'#5`:@OS_cM#n+t*Xq{x;Zyi8z{L|g<+g,OlGQ&R($CYLTJ'GG=S_9S7:x<(sDe#%-9qXKMp~@wp.0`J'nB$ofDP#HP?yz,oU;pX[pA/&}h$PQ72S(;zU2nxGR/tyLN6*+*[-X-*+0#&Jn3g]?|jgW%W$nK&kf[1O)t$N~*'Lh_^O4WP,)${*&fs3QjJ(>t'GtF5H'o2D$E,omfu|<6rp#viMB2f,)>^,=O*eVks&u/:q4$mN6Al3G4~#M2De@?R)2L-|Er%&V6nD$sz5L6ooL>&IJ6HlYdz#P}8H[XsG.YW#0s}[</C,i7;6$N~*+'N$J3N.o.abO_m?6<Kss+o8h(c'+4JaL7FmZ**{YwlOUq%q{97c6^i%J#k=?/Q2mF&{u_=",
"#$^]C&E99TAshUxcT_rPfx~EJ+)N`6?n&HZUK>Mf^R;R5Ewbm##M80RxL}'BskM40t-A#P6OFJr$.Oo#}q'J*3~>][g+Z]6y02(@#a8e($,&e@P(v&3C0)=Q1z{b`##$a1)An?d`e*a4oOUHEO.;so#$9lvN>^3p6)C?T+#dm`5PDg0#vQ#vE5$Fo9N$hr?'UUImCNWT(=<E5OxyjDL&WRIB'vt.u&?P*#MPEQtZKKJ2L;KZueUobY-bVo'FtF@ud#7D5|LY.`u6t-acIJ`#(k#1TkSgyoR?T34AA,T6-gc,#?mQE)(~SwSsTMH-gPiAY+G;w+v&BBw36z$usD#x3rcBvk(>Mr#3:$Br(d9aMx9+kaaq|,Sq.zY&R?}Z9FOA9OYll%pvA^Fvc/4z",
"#&.G6U5UOrb(p+JjbGG%#uPlV#`$J}Pxxqg@7y2b)3/iGLE/T1'3$W2H[Yu_Io[TddeW>_7l.pw$p'rLt)K]FWW6oIJU7>|3T(@H#t*9*pCOnh8~(gD,1?W0Hh/_B--$7(hl.+@dp=9{'EAV`bM(2j#:h#,NP*Ro@0X'D1LbCT*XZ?7&.}B+jJ=8{QOLZ3x7aV=EOHWJ&}8dT&sY0@_G$d&/KSpNwzw?=#HNiAI`iz9GK#/:dlD~mH?,:d$uOpN{71vY^V/EkCj88b|$tXd+lg5EO&XI<zSYGjbZO>ngl,}V#/%dF5D-eHqpsRrV:;JOp(HMt&3yr583aW>dy6X+OF`<zkvqjK)2+`Sp,7C5<h^BQDoYaB]7W,^#9Paqky/m7_-Z~0n3x>}fb5*P",
"&.uBZ+P?|{q>Ev`9:Q6N:T+h].#&cy30p;Y:/3=iy?#Tg@HMjf#>Pq[o,?wbq^XFQ.a??'2;+AJ%I$(h_X|SzA,sm&hQ~DrLXzp{#&vH.o%s#L]g||=z'0,EH^uh;$v[@wE)(e}*ZwvhVKQb%bF0Z-'2wMEYl'M=#TPr)4C9;Rl?1C0$j5YB<X5Y$c)'<|5RE.]?9n}{*>N&Req6;lGL*4oqY_5y6Hj#5*MrHyIth#57}@W&VzcIX(0#H|-Wl-)0fF)H/6%`._-s/kNiwz<$&}AaYS=@e.t%&wHM|c+;]d>V##KzC-20s:msK]ut`<LIy>ScV#0.EF:joUw+I2},xMy?9,8j|3&=y}^1:pps]/|Tw%|q1[|,ca=,8$)p7+jgfl5eYS~O|zzu{i*s",
"*86@*{-{G>~Z1;'Mwk/H8HvFs#Z]i)mF:a$rCdz:q$C=RQ4{($#u7:O(i3/'W5>uJfo`Rh<$a~s#HNiAIZ;:S=r(rnib7RqG4}lY$i%Q>,HwsGny^j&^t-'/I*SVT-W@M(z4VJ}JKg^j1e*mr1Bo[}*/k#p);2dpl>gvb81Tm`p<0OX&=y}^1:pps]/|Tv}0lfOvXVvZ,k1/^X&Q:c+_6n1B1bKRU;nW`*<XFS/O]Q?/kik8)Ppu29s~8)$@%uT`2fWZV]=t1KtcS2UYeZI*OPf9vTXqHOJ=Av<hvHRtN2uD#@~ypGDV8:PGxNvSgFQr5b${B$x#&KH<p'3yzq53HPMO*V&<oo&U2H;C^o?,nJy^=l*PfIfn<s*&a,^BI-oXoZ|kyEJ2I#y0slfV",
"&]*mJt<Anj9FGg%n?QCPq(Z<Z#*PO7uVzZLwLVvc7F({Fp$]~f#oZb<$~arZIYNd[FGjJpoS'Lv#u7:O0GsNqL'sd(jQ7(bBNQ#,#NNua+uDS7QQ/TXNx%V1D3v>X#j#8dloz_e;6-fXt]YV#e|yAV%c$o:y#}aX`Op<Sv#X(3Uvm7I$n^q/&.1E@kKbz(;E67Enh3;t#SgW/EY>Z#&>H3sa~]ImEPS%m'e|UFkqt0)q)iyx0<ROZnGQhN*'mjk9~9ZW#g]EN7DI7yicPH2#D.>TshXt{kII<F4S-/%*xFMS%]wJdsHpo0S3C>Z4_`C>+be,5.#&cy:mu5xK|`R`7_numA#C&/#<#}roV5YGGV{aBACb=>>E'C>$r~|`WY}2H-u.aU$SF9s='qdm",
"*'%]T(^2Kldv;{DUC>mMzaO$k&]CVH7mWUpF`a|9aQLa-$Z)4v%r%N,BnH]>s$4N4em&ta@<7#.0[w$^}qW$h5X>ALM|GnCQZ`Zg#7]9xnaq(8{}qgnv<l;/k)qai#Z]_$<UHX95r(*a/O<KFt~E(t.J,uHG;_R7N'iuju62ILvQ/uT+p2zUO]9(@yvatD~?T80qM0r=#y#sentL`DSg5*G@B41|6no&D#L-p?~RjlM#$tv8XY'YJm0Bd6+r5u~WYxipV+cN:HD1PX4]0E=#-%MJ/ueQt.RA{~&)=wbfn:^c)E)Y,nV;'YNdA`|]V?O3[(rai#,Dboqv~8Nuv0(tV=XYkpw%(7#F#a>V1#;.a~lhH[sn]KEKXuQ*w:O3,+%'[XA{d&~LSb{>EA7x",
"+p2r_hh{+}&RZ?%x0;6FjP7x$$6#h`_xeGe>@~[>+)0ox(%_=Y&U2Eh/`pvx+|UJv^/'mqs)>(7#WPgjP?dyW~33dtQXGnYD+{+y*M}-geWTR5q(H}OwdO/$]IB~w*86@*{-{G?#SX[]tj>.HM@Y|:#pr<xI>qf,nam=]hpv,II&oKY'pwv;z^}epH*|wg5-b/?,#&~J#@~ywX<mJt;Z#I{WCK7o5^dB#%*~khK';_MJ#7jISSHOzOblUe$n^tw0+WY|5/_TK<c3c^5luoA#:uiPY?:J-(2LS8ANi$l{3Ut/&]*maFGU;sX3XXDK;]SIx3jAW05{y&N`L%>TK@?-yQIW[+4>sR*AX[SCI,C7-dhs)oV5gxCH4Vh$'9,@Tb>3@V?^}6Zl5*#JN0)]",
"*P9@YOi;8-mMvzpBRSvl<?D$@$$Oc3:p^qp:no{o(s|QGcE}mp$iCCPsr+*#rm=O.Y}?f]~Lm+Z*+sM(`,ea#dq%PmSO(~HX%q]f$}(s=jR<CEmA64P#K=J~cHhrj/I2M&}WkV^mnVQ1/(1[4M9tbk*:eC'ZuZq9n76p|GHc81Zu^.I03jyU]'EEPp;FR0Ll1]~%s^<v#,~M/(gqND*7dRFxST#$]un2%$LP64Q$DUr-oj_t~]za?0@Q[*$mUA$~%gBo9_=?iDQi%OHxG0p$x39=nTh<Q(CNQ(UiiY<n|XBb'({je'DXIC'=Ar>:Qu&ZNO}-j*&e+Sz%~$=g$>Tx>U,A?95*72*FXbH/I9f|'uF]bwO6n)Ze3Mr'G+bn9u/g;_Kpz',yu*14Q41&",
"/?}/[29[8~-'[sy99P-ZhfdXY#U#5Gw+:e_NoXmc'q,Ou$n4_U&,O&=bHemqrCqqEN+iKdvp0SA$n^tw0+Wi[$w`{Ph&{oG+dZ&F$?~jCYN9y0O-wPd7TpYrPa-xT)E,:Xp}K8[+lGN$g_=0tAej<t#)9tZ4I8[7FPpw&zpmK(]<RdS#HPD~(91.<XSA`UTA*Jl]z7=8*w:O3,*-IS7A~hOGH8/?3ha{1&}`kK?KZ_QeN(SAnG0+[5FY?##P$MW4]@++coqft{IFV~XJr<=%`RQh..xU+[[34Y%@b~I%@V?m$mUA$~%gBo9_=?iDJ,1xRA+jh&c/tZc#<ed;w%SlXq>|>3kDQ1&{$}^0(7_&Ak)p,_dv1Md9Q,}#.:-]_Isc<h&+h?>l0nOo#IkE",
"*WN*`enQxTM8OB7V7lsCs&s,1#LACy#1szk/UNtUU7U=rEZ4;]-`/-leL,I-+s~?q}|iJu({+La#y#sentL`DSg5*G@B41|6nnqK*'%]T(^2M]eL=s=L:`[xW~.IG$tgE'pZbY?A`A,/zwV8p?D<.X&=y}^1:ppsdVYET'IK1y=d`Z3'Gzx<i3QUe*csVA/**WSL=G:L*;Akz%[(v+O~jp.edIa:hdxo@&]$0h9?K59M(2f(W9xlX/PyaP,9$ZC_V^=6H9F|[@lH(]Tr?j<#<#}roV4N*#/W%G)#6z.R~=z]'<|N%`wS:R#oK07/;uO]{e^eA+odDUWD%I%JjmdAQi]b-wGz:Z$vxXbFWN-uFboFIq^)bZ/#l|3&*#zj$v+'NM%1q*vZ2_9$9qK:",
"+%`(`iYyt;3tKtZ(''Zhz-Jre#=:0-?gu>#S>_@x&0;~W|Eid3*N=R(+>:Q}JZx%$oEFa@k]aH@*P9@<dz8>)ME7YA2I7,P$JB'j#j#8c#N;iD[#T6;f0l29$V}qs&,TDG@Rq{fpAd#CrKkq({e$GU(@w%c&(8/>y5V.o>m0oQKuz0b#-%N5C+G;ANCfiPEQr?}c({JW'p&vMXb`uldPZ}P|'N<wi;,Yr#)s6LI[}yrT`v)ZD0'SUjJYUC#G:J}r<:>$mny4v)*]%}0`@p5'odb/0O*bEQ()s5%T2)`nlY&5.KUCNSJ)?;Eh|t,oLE77ZRIfO#MR1CAbj+0aZ*6h5^I#pA;c(<%KSXuhF#eZCtF5I'AzqKMi4<?+nLYp9'jomNnh5z}n{.mxx{l4",
"&^/rSn7:M[uqCCV(=N>rZ6lQ*&3zgbU(}J>KC1^lajmIJS_EVv,k10oFR<u98+48s`#{K3Q3a>g#2]>2()9LO%>:<%m)be%{H7x2#K.3)Y{+/Q3OZnF:pi0Q#5RXb(=8r0pICrR-SP1CGU|F7+ATGs#+iI(:<[Q~vi{mJ<s9(8%,;RR$1$WL:}TY~PK1(1x%RmktdA?D&SiJe[aT)'{-c?is^d?Hf|]A?*.S9,e}eQ?~VZtm`VOJ%Mq8-A%HxzZ_@2Vw7wSsYg|;GDOF1_1*0/oXAWsgyMIi:NS_RYG,]4+&#-]=AowzI')ptDwudn[R2nI:{#U]X/PU8>2}9gQ8|Fs$&@^OMh/gm|h5:xf6,-/vchH.57JK$4x#P./BDK+e|:*`~E031NZZ^*3%",
"#y#siHwo#shYAnX)_fUmtvsRU&T)su}Sc;+vVdL`s6.q&-wMMd$rs(<0/2qwxcGMA}^-01iPizg$s)]IBi*CYdI4Y3Wk]{[?$jOC,k/E7Q.K-xt@xf0;kklZe]LGu*6{yk:kN=+a7CH.19(|Xhd9n_'odb/1+qK]_~2c_]q7PH2**wJ*xQ9uTYMV?F:_IZ-<%:GM5jvI#@~ypGDV85HUC5pFyJ4CF9VI$$kS:l_9n:kz/Ka,AraxOs@R^'&U^;70,/k[^?>9H?P/#;~O~Q{*2.<FtVEl<Bx*V2W`|<~)}q$+%h)j^u+z=gGl+GOq3Q#s/8}[q.T1KCZ1w>YkGxmA?rZ;f)&3oz*;|#_0,lQT(2PUq^*1|O=LAbN,`fmKU2ai9*mdeBvK#ji[1o$f",
"$kGyr~fdMDuJ2NmHmdQ0l_}z'#Y}OG`#}2cylwb/OMIS+I<Z(k%:#_%(pB19]M,:|7h<$keZ4>%$l>V>TN`BZ9o<*?fZ3wk7Lh[&&bCPv}|pio2#vDkoYqKRc6PZc&]+cG3pJ][+G}:@&dqg<-MaKy'JW-uP#Z$/]#cMd-ZhTbXPYsE#=:0-?gu[@jh8Foh:_Q[Po2R0#K*^5T~PS0hDw<e{>wsROtAbM(=8r0pICrR-SP1CGU|F7+ATGs#T~}5aQ>H+6CK}P2*$2Z9=i%:&TU@Sr5t{:b2'a[;jb,`j*8mP$n^tw0*a5%-Ri8mg:[?29Y0JC&_FZ~&2FC(qeH{IYI^Y{E08-e&3zgbU(}J>KC1^la};j;ws=Pf+%/*jH4;]_TI#B2<K|y.FH}9h",
"*<XFRbSB+HW4XL/Vj#:]<#7lv#z8^CS}Wc.G{jp33SXAd=jxs<#u7:O(hzJ1EB()$mc.Fjf}u@%'K}.XS4E4E(rBvlx'G|@l0gw1#y#siHwo#shYAnX)_fUmtx7T`)n+#JSBheU8PrH/f)X,(^QJKI-ZiCnMbLphkS[D4+eD_POjZVx#G;`5'9ihkV1PSM2Qms:v^sS8'[)>n'y=h+OrJ:jUAG;6jv@uw*&e+T#/+'w}Y*VV~_g2w?cN3L#Dh.r&W^kyC_|G5i6k:1J/Ji1'odb/0m-oAPSvHX)v2]`,0AVN*xQ9uTYMV?F:_IZ-<%:GM5jvI#Y}OG`_+@X196C)L:X++28kK7%ANlslDn2PK';oa1.#'}UgGDs$n^q.wtARYu>0D&/yg]+7:mBY",
"#GU>4=#uZH7N[y]ZP90:jCdSh&g&Q'`b>&Q$FC<Ai]+0@kr37I#8*wA@q03f`$x@Acr44({?D~v*;|#_0,lQT(2PUq^*1|O=LAhf*he_U;wm7%A4a33gBYPb=+C*}#LACy#1_C'-_:Uu`[1zs=qig=*4m`+<6Bw9n;#0*U|+eenTuVD$6#|vO8#xREa>fz~^PTI+yF^c(<3s~S5NP$D6=M?X+l^n<FVnM#+Jk6QHf#*JBeCJIyrFYh;ib%#6~Dn{BjSEzci,NiucV.*b&}7(x}*e^SXS-.>#]s=wmt=Xjwx2#*PO6,+FUlVXMYA(S@Hdk%M.^#G:@wK#@JL^*aq^`(_1pH6Swi#LACy#1_=U0FO1_P:t(h**I]^#HNiAIXMr046_bRD6JHVM2jg&",
"$T%9k}9yuL_3%nlvGynzA2)ll$mG.4cW7[oqp_=(7EZ'}+$Ow&$tueQDaS2c5rjKNTey}t_/zL>&3zgbU(}J>KC1^lajmIJS_EVt-`+(TmbIo0olN]0zga^IxfhLA*5e=2ocA+V:?agmHM4$R#6&K5%*~Abj@`|IJD_Lcx~NEY[sw?a(=8rk:Cq2@Uoy(bOE;n7W,dLv#'~pdw+nO){nXnbSHHz,eL;4#$N~RJ1]^t<<W9ve@Nc|@G4fNl(;v{n)Z%'QO<<;tQLU&l}QJiG&Z2N0/h(2*GX42]hy|{zRg9Ue$s)]IBi?$E'IQ~Uh0n2'*bV&].+z;V4CX>LWuDI[l'0:x`2:d7*;Akz%WI`nC8iWL{5*$L'5+[J$d#jRYE[tB3d-CU}^vHivY;S)",
"'p{KqW}t3w$A$m?&p_n;2Tf*U/Au;XI{P85$8v%i%Ln6u,G}Lm#bR4`7;}ny,54-'k;$7O`{~U3%`RQtd8waAU{/<l&6G{$E`=jb$nAKg#^ZH3MZ&8Xa0#up)/U(%*4xu1}4r@i'#GFrn{G3'X$F_o&p{RD=UKZS`0gPsGshVe@io{%-`)>5w6sXQirx:X?,ioPm~N|x*5e=2on5=.1ZM4O=]fRvtm}M<#qP()h4^6B{Qm->&`3[:Ns}ql.J,u+aRj6`(kSW_BQ;H-9A5&(/C,U+@pXF3D2H'CaWR:&QnM?R$1$WJMyj9-l9{@(/*Cz}:Jx`c-ikrR*0R~[fMM~#Yxh03lV_#6*,%`tf1oZ]nOGy?'0FP2c}<%B$^x'AcoF65{<TKm5(oi9sG]j}",
")1-jin`L-2iB>*Vvo_z6T94`X#,Dboqv}QBC]3dkewQy3@,DCK#F#a>-C6]QO0A.q3U7m^+i]},*w(i>B{nDdU93I2#RPH%#B8%E*P9@<t82FP^[J'J=;T2@4+)Ix#Y}',0pnPlg>/P]v>Wd4Sjt2q$kSdCPV=&^@:yjs,:YDVl1s'3&T)su}S$Y`r`OFeQ?=/C{3.$a$t-hbn.=Qg$9twOxUtgnQ>VY6&g&Q'`b>&Q$FC<A=[x89U],'B#)9tZ4I8KcE(~9;D-~2{uX`37*^eChKoCU/[@W.mGp=M<|$<t*/?&n**ZC4vq+_FB]IbQ9O^0fD#,,#48{Fw'Ni=H)<5f5@*ooLf$1%$u@rlKNC0%=P+jNO]6W_~D(;v{n%jZDl2TAR@swtPVQOld)",
"$u'Y#ZOe5PDm[gML^f/h_h$(m%h)j^u+z=gGl+GOq3N;,$T0KT%i(S@b+(o,{ys%6~[(H7m7$m4*;|#_0,lQT(2PUq^*1|O=LAch'G+bn9u#1[`Rm+ElacZ/DtCNI/A7v^JhhgY=Rk&_xF95)#vdtB$3Otq5.;3nA~p6Gb?}+Xi<3/C&SiJe[a5,Lo%05#y~{#bMT=lG$v[>Fd.jH<'^&Z4G$uBbbhD:a&3zgbU(}J>RjkNIQKbw2`k]=_#+-}1|B.HrE77emgP|$%=2sD-#U]m4dI`Td7fy^.8oMt[vi(~o%^u>z)E5Q'YBzSkaV@E+}$:X3.LwrFuZfz^19qBMw;r<_42/%)#vRaDXB,25T<hO8:e[{hVBTPA&W%qn>rqPnX`g]>9@9fCUgWVd",
"*)S1|zas{Dd~uWJL-XJ4Q@sgG#x#~ZP]C_8Rb{LpaHm%Upf[Fs'y|mgTa4HGOExAZaDse.m:cW|*&e+SsvqbRE'(q#pp;FSkB*6q#Gs1<&zcvr{]9jVcwA5r.Qp:Q(;~+JFv#go+Mk6PE[$rox)vVO.KG286rgZaC#9RhA)7}&+%5S7#>NqncIUkjCK:faq_j,w(fc0L$Y%+?/O={K3U.WEwl[&FFWv.l$l>V>TN`BZ9qw%4E<|oLfoACq&^Z7$@5*jD;gGNxy<JG0KW'N>$s)]IBi4be5R=y$YlLqzX,[pi+C#&|+yHS}_7A|1UV}.6ZVEEi#)9~e5u'j18V#fic52yO7tSPy#G9eDfQkk_HYg|y08:G,I_yMI$hvHCPyg#I5/:)5fk2wELjONG",
".sg;u5S])-8ZeQzZ-4jsF&pne#CNw_tZ:+s64Q'X[}kR9zEdYJ$BRRgSD^qV+`MelQArhH3b*Z9)YS]?VeiTAbJ{j@Z<wEGp26&Q$oX6LL2s-USpr:|apoaSj$EF7#-%bMTc{sc#:WfYu}5~H5%n{*'['SwkpJ^R[hrf$y><g:lqF]8*'B(jOGAGZqw?0>KpXuU6?v=T#F#[6H/q:4?/-o~b?t4,sxL+s(;~,cDSw$WW[jBuKj1XD2uV4[(>:9]Y&W^W-Z3H3,1MMs1=Ne&#T~}5aQ>H@++.#;dPG?haJ3r9'<|c=Af0XM')8k7zVHua[<:Rs-XW7k<Pn%5FGm0?sbcU3*]SAL*=6~T$_CWA2q?S){Es/-yP0Z8'y|mgTa*+_g>](=iaepHM,l'q",
"%`8tCw2985y4([dv=9Wk?_EYs#<]Iw[8)Wb.'tn@1+F_9Xl2wy#K,HA?9-/H_Ljy?<n/r>MXSxD.#&cy:mu;JG2HiDn)[8@DC=-N#<#}roV4z|QG5aM3k@{:TfLRO%&%FCc%+=CE#t~stzmz|t@hXy-X:s2Co9wb1Tcf*7+<xlrLe~z*9[v8A9@J)OmUp?&6|Z-FdBX8&g&Q.oq,^m#~B`Mf%/O`DFYJI*'4(X*%b@uy&.'tPfs$G;[_UQ#P#m$*<O5+qXYY+Y=1`sbVY:i&|EOfHD>1xuah`nsq.M~)+-X;#>Nqnc>^*(i*kSQ6Nzf>8Z.r$$BRRgSDaJXeJw}@euK#a9$1$.$nm+gJT3x$QAG;QtR.7A+nsyd#-%%&Wj2h%,eq3C)L^CthLd|e",
"'['T*1}v&$7m%:+L<j13]b(S8#-]=Aowyj=2GQ[cM2I@i=]:9H#tZr={gl}|}{t>npzu#j001T,%^u>z)E5Q'YBzSmW1W'j>sckM*5*Oc7T.7&UuL](zFq'aSiHh%#y#sk6<Pv7GlwAvBtoP<}%Q^~&SiJe[`gk~apM[86/eKgdU/(W*/[i550W{p@~xI3T8lq<I`3ei&]+cNBDG`n2/#yy&xAlkPCJ)#*'ID51zD#G?H-1kE)N#-~Yb<X#A]EbEpa3MakY.V?N-1NeEk&w+k~b<i&z%P%Nd0HR[mg94IOoz*4M,Q8b[=8s9hsN]O_t/px'Vc$3Qta-x/N/co1DO(cBtXTuEuV$l>Sk,+EJWh%8U*rn.unw`0}A&lB|##8V^%;E[_>U1Kr`)ww8T",
"'2{$`^xEU$<n|V,Q$WNm?*^RZ##[}p&mtFJS-Ox5B8N?>xH~IK*?eHwP6y)emR<%>p|W,n2t8|2.J;)*;JX2+#qVkr:o=H6VJ[:@#<#}roV4dCevHTghF*4v7DSaU%9z?eN[B/>8toK;a{O-6mX+bJ*)S1|zas{Dd~uWJL-Yz>EN0(-&el24y$<r7JJF}AgI`A85hF.3&*$pV|7x?_*U82FZgCyZrE&%f081a)=<?GmOX:1kkZbKXHb:UN*AX[SCLf[Xg(B(k$T2`s-7#{u$d4U?K$G@ZY+}ngJcRT-B^~Wz&|EP&~E=z^;Kcg^k4/thK7}V,#,c_~r@S;ls3|g()tC]*{snp9$.R;8H'&NNOGC+;5Ear;%Q<pA$iFvaXsgYxGX|[nbuqM[C$S7i",
"&X/j/%jFoB=F/(=h9qLnn)Min$?~jQ|[e@^15jJ]u@oa7~9Dvo)E*N}y'Qo2FV2f6BT4s8'o?^p#)9~e5u'S4B,8pdti[^E}tGt1*Y{-^3Vi'Nfl4n.nq%<:pi7+@+k~b<n/nRKGd5iZ.zCiyElrrY#w+v9*{Db)aBVjl>lA3&NAl:*#e$Pt*6Snt.ImT(]XLP8s4w=Y)[?['IP~U)=FAtlys#8ToWB[G$ou_]XZxvG3iX;4h]l26jm9~7#-%WL~6i0#nj16$q6+}=}y$ef'['SwkpJ^R[hrf$y><g:lqF]8*'{h0I#f6SI/J9tOpH:&pwd(x*EAwcX_~WYMKX(CW#vO:zs}kg(dedS01}PdmXT)wc%4RI:VpeH#MX)YJv$+{N%'-@*/Gs+uDF?{",
"#MR1CAbla3>EUCp{kR{_(10xI%&%o`5`d09w+he|#(LDDhg0~R*(.5b~Q0e|&)8`b0uU-IEcEIb$ws$&vZ|<]XK)P09zL*]VEL}L%r)$R?r0<Z1Xol@;sWy@o56XH#%IEhv+*Cu`gK;EP**,3_mbX)*@AqnmcMnZ:Y^=1X.;DeEuk)x#K,Hb`qtP8FW|@1uyE=iCdM'D&}55g|74X9W16W-l4%9Np@1Rb#<#}roV4l3]d*2FboKtvNLPI:%?#O^5`HSiburdzjT9ln#bz&&&V:|1QgFXAIWL%Zcl-%HyPG.B*9[v8AF%D8Ifk3G+Pv],&rQTt'e|UFlP-tP'PQ3OuiB=R9ddux*36:62~wVmeTlKc[u:8K|=A#1*Y|#Qrj<x?WBv2O@#'elUo|FE",
"%^n5puHJvs|#&hX'c+(iSR:*p&_r)>d`idOaP:H16_~U+9yYy0$6$rQOi^uTQ,]L@Yt1]LMFX6V*%[^-DGM}?~`(D~*]m(%e2B-h&^/Lv@[VUqY}R7`rC9C;Nt@Dj%Hw3987c>,lIxYn}O$c+axX/W#L/XlGT9SlqbxphY^=Mg/@6_`#2]>2()9LO%>:<%m)iH3e8D*i*d{bp;'i(/`GUJi30G'EC;#Qy%5xB/^Xhqhr4cxAEK1I=vXS2c/A;L7YbR0d(C{S4dC];X-G9;R#bR4Yp~JLazW=(f7<R@:>);AH%5&bxr2t9hx7C}z$7#H^&TrZ^-Yn~Pe~KkO1fpQD$Dl<'jUt6U#@~ebtPc(<'1Ugu4Jn0WP8ECd0Gj?3K%^?<pbavT:8&'%bTl_a",
"#<]N|324,B7U[Gxe2hqvY?}=c*N=RbG'8(P4bK+3egIO(@.zb,#+QcU[%OTRZsZM-$.A/j^NoS;$:~:x&>~]ia}/i,Cxh9N?%9zk(;v{n.dW?*Nz,&+ds?&T?drU)$po}2uc7:Ach'Im1q'%0yG`+q$^x'AcC&#[Ne4g}k*hIFRqgr+)1,#9*S-oZ?s##-@*_A'tGjEv*5+b#|Hida:D=[O<'zh]MOBte$J%7s9gn{`,txnhvWaeYlw6J0+D#W{_rWm2X7I>vr64.:LaXgD#@~ywX<mJr}2xVQu0IY{rEw6'%APW^'unSj%xiMhi<F[Cj;A02(?`:|XSs~SI^,7RbF-YY/1J2N*2<PO(zuT>mDvCo:'^B0PE?,^%r%N%2Ec'w;4tFw*snJm9_{L9",
"--%~`Y}01H^Zz;k''Dx]Dak//#2]>2()9LO%>>%Qc?hT'H#inE#o[8rckJXuv2Q)V*RdL=E9}Qf#u>@Id5KB2Q>nWwGMmH1aDv|R*y^CD/0GcLOZ:'NM8p4fXr4D]#bR4`7;}ny,54-'k;)a1,WtH1%h#kN'x4;;00'gDXIt<VFa2XU(?`:|XSs~SI^,7RbF-YT|^r6m$}Oov<IN;Lznu?E|P^-$3TH%o&g(;kU]bi'$(bnt6BF)H24yVW*'{h0KFH;_L]SJHwF4u%OD]9'*EAwcXju%BlR|+>LiVF,Ix[9u)Xc4BkUJD;`.)kjYE)V7~a2fx(>:9]Y$iH71&txeq%,XWi%Q=P#lOJa/Q~Z@_>;Y'>rEFmv'Q_p'3(ksw|C4ElMZCu3OGhR_z=po",
"$p'rLt&eb^]gFe7GC<[4`^~oe%4~wnd&5^<CCO$9_GkYUV^t%>+l/~.SGz[KY&+V@9%snvH-)LF#8sC(#$<J~cGQ@sq%zmYwC;0H$@%J{N8*hgG?HzvJd7=>5z'`U*OI[pGX2F+p:yLv(RO238O0x?#Y}OG`_+@X0j_d~]~E_D,$^?W(nr<bg-YsZ2H$/8I/cLC&GI6X$p'rLt&eb^]gFe7GC<[4`^~px#A$'xb7}0;gC]~W{_Suj6H6,g(<-]q{9V:4H2iW*D>C1BqO0H[*)6QqvWzYOt3tn$N&&wNl%*lU#F[p%CFhTdZ.hH%t=5Vtz)snV'G2lr=#;U9{C>kKW>RZ3gC}<H*PNWkKgXd(2G`:h3q2F0Mui:S#<#}roV5<A`H*gdtN=i2hji19",
"%:%^rm)O^p}^_Kdts~eI_@afa(?nCbrIPxOhVOQ,[|X4S^K]eU#>T>*pV^)L|MM}+>X}-F=Bo+6+u}u]Rcq&6UJ=g,cf,wr/a75E*B6Agpn&M:U$Xo(N&s&aH?%|d'G9u{5C#%V9P8ptTPAb27.ZQ=.%)O6.[)I|}zJ._'Ag>xSu1@]$$Oc3:b.kCjQ=HgxAJ5fP=1$C&SK~TO8/E.]?lQfZaC>jIe}Ir&YFSqN=g|.L=@7.8Xav4(>UhC%|(:Fg[B<F:P|U)xE0.Se;]Ou'JW-9nk0S?H3.r-@toyA0(-n|*?eHxpg5F-lT4l?myyeda/[O](;~,(uOs<z>+J_OR[c(GQL[Ev$lEa&1wZnuH'g)HOSn>514GHv#e#[:=Y2iNVT|Bf;eL>rBKH<q",
"*'%Z$(;e8`][3AIhSS=2?d5o@&ZlDj?M%DbKQu7cpMT7i#1NHo%4~wnd&5[K>l=w/DbL{uLhZ~%0GxT/Ul1vGb6c@,3<W@byYwxI#8:4BU/=c9X[/CiJ;G34$DTk6#K->p{s&W+M)Y5@OwBRkd7ack'H;FvrD2b,aU|:Qf=LS^H{]p6#,~M0H::lxSw*.AMs3-4rAV@*$GP0C@KxeF-6}y}y8klMdvC=8&SiJe[a?I_uE6%Sb;-$d)^S7_*.S5?o]g>9-_m[_zV9[hZ|eFO%4~wnd&5]CqIlz^q9Ux@wx%uQ*0/oXAW_.pJ)W}'JX'q[KZ8QZ#-]=AowzI')ps`{&64{$K(%X[*c+_;`0#jLoF#V%?G76k{@%V:$@w?g^tMh/,`%>t2Y<GCO]j3c",
"#%P{Y>?EjmKj(8FCQ+fF#S6(o$1$/=AZ10Q/Y(3t@KzGKM3@TM$mG.4cW7[oq{5ySj/UP4Vq{?v*8Dj^:}lfx.IvQ)P]35yTY%~$'Q,fBQBFBUdEWC-Mui,1BJ0$''JW-:i~S[c8(Q@ZqPi.t8=PZy*?eHxpg5F-lT4l?myyeda/[Qg$hvH<@Q(ET6My<Tg`4b'1}3If+D#W{_rWm2:VsH5Swts&HW-hR#@~ys~GxWlCGD</gkcX|Q+7~~&]%N;my^dOEc-VilO2AR^>FuH-YQ[]%SUk.W9uqpmU~@aM#de@#A#e`%6W[:fpJXvO`lC=+MBr2(<-]q{9V:4H2iW*D>C1BqO0H[#*PO7Kbv-l0(S8WnJn+%V<&;k#Z#seSQ/fb{<nc$D?0qhs]V:s",
"$@sjlOVWJk'f^3s]r(]UFK/VK#)to$|87*`*3w$~{ZT>5VWJ3p$T%Mq]tLfyjB3HOX2)vpE>cXc$mG.4cW7[or$Nla:p$=IX9=#1#_}/=HF~)`9$KH'?2J(~_sUYj'Q+p[eSuA[Ov3LlT/azN(CpB##$9qz%:Z-7UWQhe{c'Ac2H_kl#GsTaKLmmMa+GN''EpAM*6[iT'G6C),rf@EJLe8gGW&ZO{RtgN$lPEdX3%{#qo[wn)`S5Zfgb2O#bR4`7;}ny,5;ZB~Kl,U*(fl`(Ev_lEB/&8fOq:4f26wi&NQ)C&Vu%y:%lt>xlrzHC&Fw%V`c:B#F%a,bW5)zwj]U>FGp<Lc~}hB)1.`$Iw?gcHMBBaod{+,X#AL?#+gmN/3|yLYo1*/{lChjqy^(q",
"#V8|*<,.XZTy=JrY(wK#ek[f|/gjK-g/^Wjo;5pQFp}=znY3l3$lc7#nYue-N7z9,s*<'6M41vD$$O%_djj.D@dAb{+5&2$D]&<v-Tnx[fuib}J_(@>1%'Nue?Xvg(H:JH1`vPzJSxrDFxIEn]FOk<%h)jVgq(`>yAaY_+.%m*xMAqu#8;j>H#-y'GX&Z`,=,ZJb_6$A*:eC'ZjgA?M]F|Fq%P~ds0CEm$X~s-cNKStNh%OT#FIoHW@os'&|LY/wA2u6V9^U+GG+h#8>c*0#(#IoDN16Pw@0iIs~PD59)ZGZ%%}FW8YrMq~,]*Q;ob~iL6Kw|&Sw^Tw.yZbc&fN{(Ib&Ij`[gS&^=jpRFAVxi75n<ICiq3bQ`G*%+(-25<^psz~OROS-q?gj6.#C",
"#Kx(#4Db[#h/0d?{-S.b9`FNh#2]>1ZIy`^[RH|f9h:cH-{{qQ$J.upZO$.~k@?Y4>#3sJ/ya[r-VWsB9J;w_p$)t]o,FM3cTs['#@~yukiZN7mb,{>(*1~tRKKEc%7SAViE>:+e(5.|N0bCFoktks(?&:82pe/'7&;zB8+&(#uIZd.&a;(.GrKCcneuvg=N%b>g=i:k%+(-25<^psz~W*kKQ,ioC-+aE-#%rw,VA`'n*)=w+fM:tdW+@J*1B@mRUtXDd&-n(4~,'J@`Su9#u:vcWgsgtA$d>doJ3Co*J])9&|EOf@d95iZaPA%|xi;c~c%3q&b';];[WGPZUbk*rGeF[]V`6r$LP64Q$C;bPt=Z)<tcCrC>W-;*%jqW-[jYe|?$+fs9|q|]s2W>",
"*.6lyYLG|:FWr)SBPb0m1x9Ik#7$O-8?`TDXf1J>y(1[(_qtuK)1-k1_Lvw:mzisPj&4iAS6tk`#*PO7Kbv-m.P`ClH)BUzIaRw7#Z#seSQ+rZ8pHv[N%hZ^'eMlz/gjK-g/^Wjo;5pQQr78tc{hQ-$n^zZ'*]s}x]OTTp:Nk`oXtJD#vRL2BY^)A@z6SdBe3EkP7zsw(,xUW6vDfI=L$(VbrVW_Wc%>A+p{/<$tEUmY[gt;P'-XEn)6dQ#wg,uFp+T<#L3Q_2:5$PEZ:[`&gtluv[<@Ph4bVragI9@jNZ-~#Dh)k7ie]:lOl//*C1bRf/GY9$@#anSRR7cct9EqNX`b[vTIbX*(g|{.z,1JN>_ocjF(/@WnjBK##################.0#5Eg:"]
def g63H9 := asciiWords #["&)igeZv9SNpRANezQeW7QOrN1$?uzkkjCU?.jR0am;kAYvV:Dc*%M`49(H-8M&,jJvF#g5@%%$)**N-I+x5k9os$KJ}7Nt_E1y?W&G~TE@3mFK&@d3P&eBJi(1u14(;^0m&w'`xIO5:ghBNDzydn0^##OB2K9~Nc+)q?}f~~lk4cc9z*+h_oI{*NxgMl^gvA,gi^r:@,##/JcV)_qahv_FltVjs]O~-y?##4i`I*fA0xUdmOaY=<l^|(U9/>7?#1iGtBHz:h'n0-C8XRUTz#$tX|gAR`AYOm+{3mZy>UF5fq*6}#g&cMJ7Qz'%.cN`2waAB(@'jl8Wn}AyN.<~*W@7gIIQqNGO$,|G0f`HFuS.'B8ZP^j%`V]sE,`fx+MWB`VJWNH'is$+hIPLJC",
"&S&/x((9&&;c$^p^<Pkc_Q@Yo###KGTYYoW*j1P0=dK6xroy:v'Fk?`g1+2=LSEyN@=:?8W}5wh.#<,g$1[~]x&A>eT0.S];KkG'&_TJq3aibJ{2X~ShEV%Fux>6+*MSNH4;OBf/UOTIQk6<(nCsji#2CZtkC}Ldvx~5?Kop'k-|v9R%*oS?,$t,6(w*gQ4`L%Pwnr9%/(vw2Ya%(B2xj#`$>7cXqe+~^$@ivPnWXYJe/Bjp]j$Qp@*[/n(_VszJ`5gGk5u-?wm>3sH@@OT#`48J{$zAnQPZb}P3NC(qlh?4%uUCN&5J-C'egZ*bJ+C}|#_NE$C,;|fC@9dV||QweH~O`6Z;p0%`01#MpEH?cRI~_-#Q=L^v0Kf.QV^|Gazb;K<}hz#}Qv?]&F=>",
"#$%L{,J~sv^X~B5Zz}MNw_gWC.Z[2>=`Hgz0P*]>*0Ctyu>j$X'sqs#1>-]xt/2*vBS'c.Z.oXU$B,ThvmT6,BdQBdyh|_-f:#T2#x@&n*on1Ez2cP'on4H$7Oc]j#~%2i}g0Fnjs>jp-jN,g&+tU7(Y4Wgc-g7-;7C/2'A:|xj*;U?$U-PxT*{@>it`y$Os@_YL~UZM(>u2}?rh?5JR?#|>ovygt}d~Z.;+)lGx~EicC&$gT]U24{6)jO)];hoa5bO?fqDD2=')KeeL$E{(`nSV~loIDOmao9k[RuXn<<B&'.y2OM0k.(i(98WPH/v<`nHt%%/%~ziho9_nG6saxqER8k@'Nk##eSNTZW2dQvnR(u+Rw-I*g~F&25m)n9d6Re{Te3xI0op%[ODY",
"%VHfe5HFYyDnPbX0t&Ru0=a9k&].`t&3}|t6TDp0;UDWvnE<ax,*Bb^sv<r<-dl>SjdPv|)*&wd)Ca/L3vcjdzAz%=w&pmakwAj8##^i8muRQ2^fa#nkr-PqeHmPN(g9Z<Jte$60a$46A*^~5/215P'UYl`O}T5mjF%UlAeG1.F6^v_'Bw_/Ojb*lD]B#3$g@wqoyUq:)$Z'{|E3ds&(5GM><p2m[E9>*/k_5G$>0Cy];~Q;RLDV[[>Ie:#,pVDk$|6hMNw+vBf1b:0`i;[#z,5REM8vuOQ2ob+,G6)`SBqT#z35.h@CH/c<@^xFOt*5$wvrB-Wz&hq??u}{6oIZ[:?jFQ|B%G&d]BDYnz$n5m<(R|HwTM~1*Ys)xelez_FIpYgV15uWS.re?Sj7",
"#$-mi)+BID@QcKV~}WA,b]JSU/~qmCnJUEYn>rT:qalXK-QFG#'a5V.L)p&Z)qL&O{ZmunBk@Xm*B<'x-PyvXZ5)V;6BTpYu~gh=)mu>9x8Fz6U8(m_m7][YY4YH;0>NFx=98osQLx?=}#ZeLjy[('0s2~r/O#H6{vtnxfBahJl*-W=(TW^1>N`PZ7yR;nbmZ/)b]kdh*'@&yXLNHV]FrD`5E8f:O1vls)>YOFHBs#jisIjNDm']pU5Y;c%~}H>(Wt*cFaS8r{Ja>El;2]E(3)3r;~lzXBXT+w/?8gm3:Vt<&*+FGD[%_#b;xr@+tnb4~]434&Hx.3kg*kR,Z8-BGHLAIb8bPY%u*A$PFyt=Iv8^g,^=0#9Lhl[(U1{FHck4T~4bE|MPqdTfZpye",
"0U|3q_;6n$>?'h(Dv3R(=7=yR+4rzP1E~`GPg`vn/xM1W-(KeC.-.%UY=U80{TnR1s%~%tzT=g#&]|XMI[kwOGQ2xsC~rlDC}^n@.%O8[;H@45VRi:CMgc_NMR]an%xoWn5kua]*[^u`VWh?:-6*C]$'?siVOV0kIqjS8Z=*VTgiYX3$iy&1uVJ`|esc^GdBWLh]/RkC(Bri.,y}gl{<}1UrIopZ(Nv_N/FIl9E$ww2HV3<f:#w^bc9qy4'nA>Ps(hv=,XQiy]n_SI@Y:[M'&/*b1;'1soHfp~l)a%}WT{n7-F*M2yfi>iz79jBBz?ndmu52b/UBJ{BMbC]$6FrrDJm>TR}BE[-`6{)Te`4H.(6Cg'hd5+SlEu8$K/j~<k]j=xhrg,kL`1*JWDi7",
"##uiR1/Jk}(6c4b/C?W9xJYrp([(YxzhfU2>iA0$%k|w#ejW9x.Nq~I*u,|KiJB&l<M^14%4_g3&*=Rt$)L$^;0$CF#amDu1:Mr7*|^X&X8'.]&Lj}+KmuP,Re')a*$8moN$ev(|FAwa;K>A'$V[^}#?%rn#vYyO(T{5]XvxZ[PD_T]#$,=zu$xq+Xy%(-N2n%+V:0BV$YaZJj-rY<Dc}y>pv>HT2HuBL&X[[S7,,0~;k~$`i86KX;e]LZ$oDwUe|L7`2RR(jryJmC-a0<B$?utZyHaK5Vasd~{o7upQh=R@)i.&9Z.<[wfmc{K/n1u#W&YW,'</4)MT+^)gP8N#8';F%5=R*=,9?>=$z#nmE@;#&292a'*X[Z4*z@`(G%JQif=;T_YrE(2e(^x<",
".WP+J9RO0db]:^KDs^|0.v>2]##$j=2xFlRbe`e>D/L;96dN|F$=GW::3qy90`$fZKS0_zRl7Q:%(o4c|toGWVWqrh+}3<Wv&9XU,0>AB,&k8r^p6cLxCjm*yVqZN)^P&rx*4$]mp.3pB@{cr>b-]z##*l*tR<8N-Kp#zkc-$W%XGA@.^.M=?Ey$zc^K9$qgmVF&Qj;3$4h]9H,U-G:4TtIxm{E:vu%aN+3M[hfIu49>)&}i{xuu9SC*+Z%blFHabowH7#XX66K-2L~bo/V$~|'L4jkzRC(r^d.:0Z~x$a85%KGK`f*1g<Wk;([c]:DP,;h9|##@ABD4VUXF/0otA><h,u-f_:'4NZFF}`5gk+LX(4G{n?JbJkU#A[B|_qnkE2ZA,6+WX/&UFARc",
"$F9)4Et@&aoZ80&5>w{#Pu`><$U/$oF[&|-9)SEu#SL;V.9vVD#D>0iAwxQs:}=C<Pp&,=Z46Lr'3r2[NTxT5]Op}'{GJew31r=_.ypK8?5BfHWcXGz[s*}W.5JV:$67`OWUWQe^HMp>PCEUzk;:hf(TQlD^+6z&W8-B5X@G:d(En8##af>AC0sd%rVDI(.qJNC)>`6W%iZ`co<s?kottHZy,~jaKloeB'325:3qeo>S^z&-Y@j#a:22;s&.([_VRM]`2pTUQPLI*9zi>rY)^tqRS4pd[/;wfxWS(U~kZhfp(Xn<ko2|dvQ^`su.FFC|'P5f#-wbSy-SZGyhTYw,^`Y1cbSb&W0@g^bj{ZnvU>TkQe^]+c$d/&J'T;lTt$'Kw]J7I=VsKk>(MY?J",
".2m^V_t_e0>LzQi?.ezt;W%B)'XkX/.gNW.*e^9L|eYYp%&Ak&%pe:?~Y9@%1|uHHdZ(ELRv?on'>*gR/Iz2k]W?61L~qt'`bTrW#;5.l*v-d%D7u5EYFy/m4{x7O$/P&Y2abmo`7Mj4[_}z*tVyQ|'9sP&;1uH(R]<sl}t8vilM)VC(+pFW@j?49?Fy[';l]0n|-P=,,1TmbD^;U2khqp_l(^&#Ab9YF(_tsPkUo[~DA=I&Q7b)x}^b?X#F9C6>hKE?7+td[8y_mPUhxfZ)8;raYEH(d#e/@tu^]m;tv>%g$mfO~|N*cKV6^jpvEyb?ml3?G.M>'V~U4w[rW:Cl}A*7hiMweO%PNEzsrbQutV(>$ko|3i#Z&Hd%jKU;d*hm:rw]RZdqspw;N@]~",
"$K#d]@|q3b)ov6>wp('MHR}.#$[SnM;PYARMc2LH4`.i?Qg%d~'>Uni8v?6}<B'S@683HFD:gF&+)+J)9$kd;8JB[>PowXIKobU''AJe0GYcI6N/BB',lzeyiMGY;$+r2slz8Ssz+]F6}T+Nzx5o8#$b#4sYF,nNcg-?F%m,<Gqi=.y#$+gd&M]$xcVmM2N#C0P.H_-/#$,(k)HcLrI#`s|<*DoNUK#Y>+O3@/Z:99yhoU{:bXrQ|W`,?B$V[#*3tJ#vMdz5H>&RZhZp:Rv.Qg,t4y{-b(^_AHDxWcvThx,?'?v(>rBOquo=b-ISc~-muE/QT+)xweJx$.qF=NHMFmZ$M<azq:(w>@TY/$EC*K$Z'y^BnH1,}1`#%.z1USS<Qkj{uM](F5U/t.lC",
"$oY/kh1gcRSRkD`_){I?nrZDk%#4p(f3&Tqw[DOxfhzyzm%sB|-]y`yxB3iT`:DzL#Y^)Y_6h_C(^t?T0bnTGs&o}M_%gG|>ME=*$wzzk##)u9ey.?e3s=`4^^S^y%Tk`]?tqiFIS)A|U<pEal&v|;'v(X%[Ci3iJ)3O<E7~{ll=p8`$w13?>.'HqG%b_R@._AfqB|x>'1'0jQQ1XHv@LrdOq6{6<jG]/##W'~Z|Q5.^DnY.g}<_hhP3w<*albevcz2ZIOt5{D'7aJ[%S9t$r?N'8D[fO)a~bb%6e1K}a(0}#;~x2;'d@ZP@{QSXP,rW@J`+P##Aq4.)JT/q$2=jlAKuE7:q8,(ICZGp18YxWeVXs$$>?y+Pc`_%>)%(F(Wl)jmT8@_>5VgX^=JZ",
"#l?/_p|)cSQ+T4]HHVm-#,JRo*0mT|w|8HlV@KXFGnhw>nOo;^/GR{l?0E_:nO%?b''}Q#YNan7$&cPlU}`JtrM|FSRTTH1|G~(?##3GFq|}$Mc%.XlQx8bg{y_f-+BT&:.kd.xs7a8_X%ih&hp<4d-R3D(>M.pvQ)YvtaEV)'Saz2R(H,dd|G<k^aFZ>E;aVWrdZn'S%g-=@.tyC>uAuup3gmLt]aKP~-4|cVMqPpgxV.RLi<LtR[,x%=/I^Sydb8'enK-hBp?*Zq-I(c:$e=rl.#<0Ac{(:}q{<rJ+5OM7$]iXI#wU~&4I~Q?aph15VB+u)/.7so^kveic<z</<Uqfwd;^*r$Lzd#I?6&po1W<K-]I;9Z9.dw&P:veg[d5%*'6oQOYp'`DXK25",
"):co=JMDCPwg85,#[-q58Ljr~$19?fe9Fv,Snva/jAWg02[MmP*GoGKu[b$D?}k/T|6fq}]l{:q%a1NhyKMASS6gU.D-.A]|#JT>$os5xG$gUW&jl9Eux;jGRb4Qd0X{>G&Lzx_`P*@zH+%.QV+X-s$lZnN5f5[dHKo/^4_m1Q,u_Dl/#p1{dn&ec7O'?63G,aSVr=[^####(:7Sc(%hr)4cqSmoaTn]7"]
def g63D10 := asciiWords #[".t[.]glb'yKRy3rNzA_?jOLA[.NCvu57z>&|L*l7yife++5D4L#_o%6~({3U0qm(~<ENf?2tNL90cqN[V6(?PyZ3$h%su}%gwYR?*m'77.[M.(QaDroynR=iuaU~U$lZ,$<%&.x*neFaWJJ862H4sE-Px^2-/YOvt+>C(f1VH(,lyhO.t|+N~c0E:I]]syD*/k[.G)})$x*yvp0f}t>i^tl3^6;+81cuE#_o(LFy4&8gCd(u~**FL06}(L0:Y,<]xz{iOtC9Og&{1u]h>az*XbVj~97<-b<z]N?]?9[c~/6_&UMydH#GhD%f*Y*JMsr*uq:je/9N]2h$N5_lR%*[4GzBv+ty{{+BIuv4~YxbBQ~$M?D-e.RK?UH'VQQZ|nR1~XNwcNKN2&(H0G?u",
"%Hbs;JQ44EZX2a~(Z<SPME+^60:y|>Uw=M}.+C/G$dL}m~A]9<*&kc7a}a$`JmGJr|^E-?+/a*-&eM93R@xFYoY5B+N22(y%yy(=-R4qxHo3^t-75MRXH?7$feA?F+D_LjY;ZodwQc>S&adD4x?9h,**jDF`N-0BN~Px0hu+5Uu&VZE#s^DU,4j~i.wG|2o3ePE,z%=t0cc1qVwYo&3bJzb)6uI]hZpwZ'$%LSMtRL(wjp7=WA0Nd1KpxJ#xx91LV8*&`WlRDyd=(fCetdc1$QA6lp1:/ta'lS_BkiD^BL>G'K(=dcX#bN$e(*gx/ASR|Y#5S$n2jk]$t7A)24.21zq99`L#r^#s^?T/&+1h@]r_RR5ZYHg>gx)088#98Wd^>$55-(GtA=SvNlK)",
"'G?6dz(bSH0D/x6OHRf.k:RNM$mr,jmJ+&]`>>k6m}p6=4:Dpf1'*4}+zP>`@x*L=vHUTct3Kn~.b6R;G{`TZJIHsz>jE(()IV.d(Ev/r.[ipTM{p1Vj&};Ui{e/x#s^j5P2h*UubxoBz#bKS&d.5>0a8Qy[L9w(Rm}d+p@_EaJY1O`'Q>LJy3``=y|lbdnY[6PI7,+B$mq7(&SbVb~BZ2^~O4skvSu[b1'#?ihS(l{WO,HPWO*s;`N.BQ.Mqrq#pS}:uzx5N-0@G:+Bx8I&b%rJFh<27,cv`?NP|Hn(V'gC#sf>l:d4HP|y?tlS0mOJ&g;/[09G`T4I)9V@@'eC[e9b{p}.6H*wC@=~)^f78`k$]%6J?Wqd|m?%bjhZWAf[;uwnD.f>:)z;1mSi",
"1#Ab3g]?%T}]y)l/C/rBhXCAD$-q@TTU6QX8QlRg.E@'WC3->@+z]NwRZgxqG_aU7x->igb>ng@#s^jsSEFkF%<^y|7Z2'+H_nq[09L~BtGLb|JIF4w&Z6^USC[75-jK}>f~te7;9F#DIC:ap#~n_]&VeXtBG(SkQ=EePTeqBI^(bw81'*TTB>0O<(M}%+lEuweY,p@`+F4K_$b>9s|w8)@ih:m`;vcj8+.c3R*LaAPKn=+950Zz.;7B.q#st,Hjt/;%a|9To|ck87<r&'N0v?``vLEj'0}|)&DvGouTVM-t'){?x;h~-FPpKFJJOhVn[PuqJ&Vf#smiZVVBrs#|,VQ1eNw#XV1'*spca2crVYy8t4sjC:Kyxd`'5<JM82-PVM,6|jC}G|m]yX;]",
"*>hq=x|F9lg=#rCVW~9P}sP3T#slWS^=N}u6@GK/a?`R?04?Z@06{vA6Yd]5).uz/|BA%6:xa|O#[S`84BMc4yCLJ/Hik^HOx^n.%lk>U~`(}PL(-'P7ec1vFgT}.1'+^~;1Wnq@c9P|Z1k#{~xR>$.d,~}b^<&}Rkgj(s{y3(bJqOz%we(cQEM7,2o_K^hu-r=(emL/%]Y7kYNzWPS|W$B+`CV(Ov(n:0cqesP*dpo`:N'qj:dYjJfAV{(<MkO.vju${@vClLPux<gNl/e/:AQOSSKtR}BwMy9fed4VZ_Ei#AN%CL{eCF;otCL-i~U)^d@&}/{BWl0_)^JCD=+Wab5cS|-0','rDP9Q'-z;k)8qfb'p;I`_g)k/B6q5u3,-.KAA~>lfGBr'bhhG",
"0bsEpkjv=heq?.J{wpxy6QSbC#PPu9fHVdG)MUtxs3/7]@gHZO-OY8g~.>lthelZ;V?U9So8CYp'~uZW17XHD1::6T)(=0`0acEO-X.4K6>Td}hCiPq9qP`Lu5l+v)Rw$jJ8sC26bbekoyO}V9QiT$#HGb5i2wP/kL_w6TMv_W@CJIw+[`&7nwbbIe=i*+uu0)=)%GUQ&xNK}Fk6K0*,m8rJ]mi[Fbeh(+nBNCD~gt3'|8@jI']JqkJ.0B+^90{KS5E/A/QM9b9Uz-[@^y6,+BP)Ofg3O=NS[/09yZ6Q%.Z_$}*[k(OjvF(9Uyr-W&L/`DvYb%n7A1||~IB}wZO't/BJKvr$y1.j7m+Dsg<KA0{aMh'S1lufi>5.D)s7h#TW%~AC&=f:/i%u.u-l",
"-hDs5UIjLibRRC^/dNH{^k2r=&urG3W2O15d%0vVrGldZt*e+u+u6nV(t3>uV<ylTHUNp?3ECu0$j9X@3ipR+|Da[){fu2$]7Uwi%7[#9%4*s`u%xzgnhSs5eIsI;$$$`+4I(%-Xg0MB>F&L^NR5k8$9.d0eWTWs#19]c{'vRhFFkX+$0/P~&aI{?7/=OPQ/X,v6l)`I,S[7cQ|1*}f57)60Fh-}jsE2{,r@K?[p]$FLDi?@$3l6$)p;KO$G1U/1RlVYX0&?w+;=w[+@_ua#POT:7S?-=%Ntr?bQ>e_%FH:q,MJp&3*/&a/75r#E]*hx)>AxV'&b|7<$F+ZHmAMzzvcIr.nRMH(ky9k{=XJ4A71_ABh&SeKY2;9)>i?$q{@5#{mfV'kk`{DS@D,H",
"*%,{d0[SA(gK'EqNPt52Yvdy~(`Q&)-',i;_Fb8dh~.{h8g0s;*hz;e>f)%OmV1?/~A*6J-cr32&@o-j28c-'HNP|O2S@7M3$,AG0IGr-'*,,UH1;;js7Q*Y=9x+G0y:CdaP.qnAH)E&]ZxzQibCrE$}7c#_3u@nyLWL|~[v&F3Q6tT&R*b15c-)hTO,pZ^n|nw~HSqC##;v8qCP,pk@d1@eD#-mPa[I)/?]3bzA@4eIed3&t&I]a(NE|@*NRv:WWyoz>CEjuNzPbL2)dMn*w_119l*,G^GdWy?n|g&4t<L&(<Ln*q4Ix-%W;8uX?3K[Uy8?V&Y8QRd~Q|3fc1=Dc`GrlYi`.t#0iJ(JkXFh70lA5SfEegKP(}`#iybF2/qGHu%HN4oE]g;beW:^",
"#`'@tb4mrG%zzz2Rk%|6uSg6A#j(CFEr?z.lhraao6j8=-99eP#j'MQ<_Th0dA35sS[ct>Hl'm($iHVr1}%xk{zoIb/m`,bmr~+P%4~(cmtCw=baQ+l;w@,^RCxp?$@+_jDF[g^/3Q-:5D5B~/O]JF$,)]L'quwTcGIXDqX.8g~4KxN#~*Ff}}q#X)C>+>^_a]M5P_uh$'%Vbq(P)(y(UY2?|{nD:Vb=e&R.5~gl#eq=rbcLbD@Wx/%z<T'G=SJJZXS,;lbKM'UK|OEkuS:&*;|K`-RIgq[imUQ(Gqp#}9:@$J*wT6A&<jz-xY4^YK:AT^mGv#~*FuJS/R[@qg({muuRNvN8@b#P&cKe:{&lWe/<Ftit@&8c@~Q$i:D%|L%h~L'wGLxSy,@qs(;d",
"%r+eGj]3Z-ldv7em-&SBbs_bV&{@U'L/1wJWg.</`=%YImr29T##J07i(cjD8h[kHT?1Cr&AJ3n*)S5pC`nAk{H4EqG5{8,CwLXf$jg`7m6?[''MrUwv,70gqq^O}/?yc7WZQ'Giii2INcb,OS8M^?)1Mq-=>i2W:z=ZDRn{BhCXq8s+C7TRjN{q}j1CC{zp*t|q/`U&##Q9^BbGupCV5xKIFnG.aD6KS#&hH>&oY3t1)'DxqwdWY'FCg%-ZL8hj#qV4V@G2xw,{~6'?WGc#K&3:d6HJ{0]C,S0Iqwx}%O'a#CQXol$;y>L/)nVdy-At{6IZD#B;nr}'A==P~%;x0h>GjK<waY#<$_ydJQqG/l=yGokBHc/fbl%$StDmuK^S&wiXIzIV_sZ#U^#o",
"$@(-QBX2:E}#n;P0g?C=Jj3R}$1+%OeR&}9^^HoTs[>J;k|&9a#~*FuG|]ph,}h%6xNx)j=xPd&#U'5ph[m~|vd-gS_X?+d.._',#>Rr-v.v<E8x]b87G4wuy>bDN*37mwdfZNf_oRBZ5OFdwwCX<y$+~ReLzmw5RsqgL7_bbn5N$a[#t(N`qjO$6,3UX@Wm%BhAt|P}$6*_Uu2PQFZzFH+./#Ld}Yrd='F`]_TUi/|N)^Y,[%_1s+isr4-UiD<ZG[^x7D*[RfPyW,i1/m?*&U~nJY12~Mw^rd'b$@o:+Z-Q(<Llnfh{WM#(04we2efXbmSk)##Q>c$k~zkBzg4VcoHCc3r3]x+mo}Qbc0N=c2?,RQs86)1[1?](>,=W2@.^.hlk+{qauOb*EV_U",
"#%47wlg&4)8eFg#urba~#t&@l,aoMot3xYbrtAH^]Vv_><1.=l#<$_v,J>{-^dyoK:X:B+;}dm8#9RBeqmyoWdKoE'G%hCpR|59$#szdAXj<>]PV'Bic[?Y*o1g^i&R<PH;v.`Pf.<5|0Dom$mx6}V#&g{pRI0My~y-B/%Pmz57@:tC*/M{/+7G|MDsjsQ1u{;a1^qlZ#iybIg:uV^KNdFx~CnHqL|8f-#K&3,DuCf3pN{e$x)^8,v8V$Z#7$X]C,d8.KU_hT_J97NLbBfJ#9QLpc2kiks}ZfV},3n:S56Hi#/QU/#*9,ARM_Ffl|Lx.UfiLH#-#lSLcDm7K'T~E4TThoL:J~%*/Mq%|;{xYg`5Ols=:^7N=M1;#;},>Dh0Kl;%)8Gwqw9qP&IjH",
"#U&?f$0m}5]-Uw]J'}he)xTRL#Z'e*Ho=r7v-CelFOmTnO9+lB%4on@kUR2V%>qF9|aP~,8)XKq'GD]7%VX+zrAYOo4+>1yTv]=M%53n-)EKD6Y%z~tV(k_Sf41<)$T/OEeNrPY&e6e0tBXS9b@c17#U(T'87.3%IH{x+VksVMf2m$o#P&cKe:z}<O=49XWhAl:8XW>]#>Rr-v.v==EXs-%.fw*&,vTc|%^-7F9avh7$,6+mH<hxLg|1mc%r2nn:.zgP<I:F=jyr$ehi{g?%53oE$Q1Goi4'?cRCty|5m)^N$6,JNZR[)p,rHm~-LA_tkt<~[#`(7]qum-R*CK0Uj?.*{,]0{_&R.5~k^MT1QmmD0YHU&_oy9lG%^0iAyMuEu?}G>zflRy{Qd~y2",
"&R<PeyT8*~0.}1,%(VighZSeF#'Dl0b;$3b$d{]Bq02p<K2x;x+mo}Qbc0NH/P@~Miep5UFyge'&TTh1Xqm$e~$hRe;H]]|`a-[|#%47wBq~$<_WUQ93^jVSz8bc{,aa8NN)XA>%SBv0(>7~[Mq@yh#*OxbOadpsp1Gd4r}x@6bYECm#.:7wq*p7=u:)bu%OJW&FyawI*/N3Dx1y<99{t@'qkC=%,oce~##$AGG^+8hefoMsqcqQMiyF*v$,)]K~i9poV7)^9rsgZe#D3CT%57Cb/`n%M,mvXYOFOqrfm^4g#RT#v.l_d~ZK[jMxkACit;g=+&ahA/d{1x@^ntz-D~5,_-V-Tm*,BJ7v4i@QO/l/5m]sHy^<|6{(>:Rx.~Bd#l1Ih?1_,tBNeI.v",
"'F}+spny=9q4#va;sXxAA8Mib#t.b$RIIza6;(UIBS})rW,V/1#-#vYsmmr|(}hIS}[RPh6^0Il#(#G=9z+YqlNXm(*v{d2NO';##-%Bp.(H8ZS:UIunM`S^v(d%&+/W:&LaM{cQ)Pe|>%3b&qlYOk&H'x*]@L4N0+'{<rEMA(@JPkl#t,&o$5A8#N,UR|[XRHart1eL#F'#u_hulGFf>FZVKzn#y$[cj&]D+XC1+&<Hpq(:[J*Tz^.Hk,*)p[Oe1]pgUSLc>;3u1RC=<=?.LHn,cV(Vh&.eUG:nO|v1lvSL+m'gH}e+xE^:I/Z3-ALqokC}J'p>)`1o`YPojXrfGY`aEh^-M+%I0SoWwA>9wF=xrcl+R%k)>%n$@0-a`~b%Y+c80c+-.,9xd^q,",
"#Z&F&Ay]li9R$r-Bc.l0U$@*f#8</N@9/)gItryI1~:4+W1%k8#+hN:v}{#G(4xvWxW>a7X7$>'#&.Cl+X&_KP0G8[wKh5tL<~@V#%_qHazyS)GX.:lD)g[FpDH3O,aY0@@`A5#`TR]Hh<f3YRZ*.<&**6H3X{7^1-1]BP0>8q<dFRL$T&Z5Xn>)Aw.=Tx:8v>Zc[9nK#K(q/ob@Klj]AbD@)9MRaL)Vg#;~tAh`@7~m9JFv-`>]L*IUl/#4PzRn|w#l-G_;dG/:27^d/7(#'E$C&6]aW,F6Dknl@I&bFng3&R'2>hJI;rOkPw2]O/Rig^|=d#t+1to8-'JOly031}snI/o),:#t$'/952y.8wIu{vhXZ{0K9xr+z_f5blo'u6heiMe)X~uHl8zJ",
"-]$4yals](zR|/w:tWln_l{RJ/hvdj=kTekPy-q/uL62@S:hh7'[Ml-Z*<W7pAp-f#OB.QYy^dM$@2jL$B9Mtm#(|>mb.Ot6Be3|#t,&Q:u;5?s<h[ds8Y0mw9|LA#MRZ[u=&L.JA}3hdTU8xKJk.0*4OC=QX4-JrImg[+j91)?ZR1&&Qfmge(.dp?Fq5SuvrhsEZq.e+kA>P#]6/7dB5;^Dr;JK{1@fL#p@HXm=#e3@tVT:+5+kGw~dV`#HS5p0=,X6<d`P-JME`^5^b^5#-][siGQR5YZE?DruvK-:Lqlw/A4`w)WE%;2l3^L+[PXdpE~Hg/@H>L.:/n.1L/dgD+,.DoK.e.)Y<ZH0NIJ)33k+$F/(D@NVC2_%5913xuGJDEUW}wj8)?u9*cGa",
"#e)[Cj7E|1oJ&P]@]xqE]aWvi#CSmatZb}Ww6RD^#8c6+i)heg*5eaj_a=qns9ZEfBgny1k=Z9q&YrAtoASXEP2Emr2#0R+GUV_e+mp+X.941bsO}gBq&XecHZn4>&Ro4itu6jW;0O='LEojE`|^IN#K'-IR_dx>y<u:(LmYonS~%`(#K#RHMsA&%18E:a?^7nC~H`Uz#-$/TtQhS.FK}1=hF?z/kZ$/_##$3H]9s1J@t5MYY:ZA'moBc[.K2$s%n|z=krQ,:HW_WZP-iu]*&K;t&[Vy]b=<Q+L|zDthqqpy%590U@(d=e3l;DU14DKb$Ecv:#o&575,,F/)xXHn#.z(XoiTe?#8;w8O>j;YQka:MnJ)RYL<7)o#)9eX42*?(^G?[aJ<xDa*y$DQ",
"+mp+X.V<LxQE_.X,.n$p.%_.c*'%V:>{32me}u7;i=*_hw^hhV$iHYEyzVq{-(qkknmg2#?&2/1#f96}HQ8iJU@TIv~'/m@.<)Lu#.ttr2s6|5.pNiak>H3zp4'r^+q`'iwd4+jwj33_.g0L}@&U}[+l|Vb'M1}S0fM8eZyMW_)<%Qs&g3tDx9%oRM'p*4m-2&VqFbkx$6)j)asn?fDPz9pgSNJcZ$pA;#A&yyb;f&$=.KXt(J]A~~Xqc{#($2wV%`?LLu?oJ.v0lQ7OcE^&W}HQnPH88>.21DKA'R#H._qg*'_FSjjUf)b*rCqR)LWI_ITTQ'F`_GM|z;ctI#iI9>3-4_N-S1&s;Px:=}WVQ%WFf`dl%MS]O.{#2]%)^}?~GzP+j,k_GZ{Cw]}t",
"+o*wG[r#<*O)kfV|?3?Pykqz$*wHpvm`?=j<S:.h%[V8zy7Q%C%^>~c8E/t+-t{%+}_y|^A8lN&#/R~S}J[a|#+>O78Pa0[XY]7u%adA%B7y|k7Vz~20C{jy4]uxK)YJpiKGNafw2G(J7XL$KPPQIk%I0SoWvIf``A-#+jhpgA]Yknk#K(q/ob@KmJG>H`J>Ig1.Ju=+05cDdm|I3OBP]e7[22LIq+_VI&>6wt74A-/FvKK&8w=@{YB~g#$,.*+MKce3bjk~Lt[&1A6h{}##CSmatZb}Ww6RoLczQhWQ,q5t#(#fJvX[5}%)D]}Ow)t0d+?%_##kEdQmb#ZLSNK@bZ,$z&)^iC%+1%3sTL,JVxiq,+LY%X#BHy^%b{Pv[[HtEOU3]^[<5VqA~#;B",
"#bbRJuYV@>A>&-zCkG0l_OwR{*1B`BLa[}60jE?Xku'v7Zl[TZ#%_qHb&5(hJ&Zdz([htBf~;T_)18S7ztuGf]3StfA6bA.5:9yx#K#RS8eN}=ez@1QVI`lk>l<]W(C:kX9}Q>+mt.AE$#M-~oqruQ%_~*Kn%_N`rrC2ufKfgP)Vw::'GRs5~CT{h&@~AC9`U%)R4u^;%r2pG0GfFG`34NR~iTVHtVm|j$}.8;3bZbqC|KCNm29=6[5(L5#o'}7('A<<q7]OHw;fF}q=`FX*9Orf0y]8|6]6yYWDZmu=n--6&[gniKGHVx]}_v&~6IcFq<q$/*,%{R}{q|^wQ@=N^=))A7j1NO#vXjF^5,ZADM/lP_q'$<+;l-5(e4M@`7G=8:Oz0[[9I7xC=|a>",
"&g3tDcl~=`ieM=qBGWRTxEKvA$s+K3qGP0AEr80Ia57ygqRsk%#~'fA*vbAfCw:<$nKk?b_7kwH#7%x)Hp`7G;JNk{2b>{J]HS'L#3;GpK>p~=LZ:[}xZebkUd+C@*-YX<NnWp^~jY`jlG+QBH,3&]$nP$O4kR=q}~ycAmqmh21X7,^$juuVs5^d5J`wX{yb2[I)7CLC*NDk#Q~n3Po1fcjq{jcZId``I&*-iZ|yz5D?.i$K,if&*kH7sn$i5*$RlJ|6~[c34^]ZF[O%K=/#t,&Q:ueO,~mq++nom4V_&ns,#Z&E{07orfX5c0OzIb8|89Jdw#8;w8Oyzs9i5=0g3'id:H^x.W&[gxrWMn-}Z?ZMm>7o`uL#4*y+odRQ+786tI04%xJ:(/%85tLd",
"$jgbgb{8Lw?9&W2TABeORu:Te#K(K=}0}jw%/toM76~Y}w/)(q*=r,52/@`l#'?*%y=2nYI'c6<'Ka3AqJ(2?]mZlgUyr-R{H1GL04^>{j7B_b',(E/,WxD,^~Z)v&gI3}X4dF;bq||Ocv4z-fGVms$+~ReL{1<P18K)0D#Uq#+XYRJ#(%B'Q%S<$3RyCVwB}<$/?7%[#%PhrAbgk7c}}KmPF{-|;ML8b*'{w@rT>UA)[?5_q5>v+s]IO/'f8VhmzcX=N90@7*ria~-Uky1$'(8mG^r$Mvj'`n4(oR;yNB1-#G;KPa*<2i+wn_FZ]u]JS;stB#0/1C9^:HPAG0D$hd-G%gVd$b$k~5g-)QCdQW_MVw:U4ZG,wPw&RQf)*c2=u.&>8hK`2&<Jk}(G",
"#P&cVJ?<{nM7`=1w,J1f0Y]3/*hd@U>:-0W6_eLDf}zFbeHPM&-v@'4COG9YDruK_[E(#ypJ=((&U$Snz^*D`o<qE+/Jsb|y-6TF'[Ml-e=F'SQG0:ZSe^S|[4P_p$i6q[DCLrV%6DRrrj+1q/Z^tf$1):o~-Z+KK#i+PH^>]AP,ztT#P$wiVkx&<Dc+N8/eD&s`W4Jl#=<I]TWp,n_InB}y`mcaSiEDZ*2Z+aSLWGHY3t%lc=;kA7<9hx+uBCZGo%o@orGLyc(&<;snrGb#-#]7qT./tr,cTmdor1Rb.G]m#)@y(SK9lm7y_%_N?'2p7w'~_#%&9v(3MWHM^zvZ$wU=s2Z(n|#($2wV%bA885}-`MOg+cO*<P+#&./TNug~Jt[/Zdw<fjov^^Wp",
"*'%L/#NtxEd2O&5YP1tvL$A0p&RQf)*v7Ywt1@z%|VFF<NzBT[#HVTW6[%4qk<6'?Pb,$A4DiNz#K#RHR`s-sk+Qe.|Ij*a4ycuA#-$9mCq|6k$QGNlkK2).i&9B{#):BC_?:~uogG8Y}*n`fnW/{y04s^+sQk%,?OXXE4I,vAq,8?:)YN?FAXbR+U1+;;i^Y_kfES<W$T20]=;ciWP8J,`E(8Lpn3V~X#`)Up@6|q`H0J_MY+1f*KlX%<#G;KPa*<2i+wn_FZ]u]J;kTnw&ahA/d^)]wO;ppR:h7GFCz9{^*,BJ8lsY.yqZ;;='IzCZA.kv3(>:UKvyZ<hy^ifacp'(^J8I87(<c-(zBY8YC?AL*R6IKOASXIY#t.b$RIT@y:1SCkXWW=<iuZP)",
"#.y(MBP~DJ#~Kx)GoIu&PJoG2*+Nv;`aOBfc*Xs[tVHN(#z<8A--^8.qXPPES+tBLrN.RepEWpd&{K5}pF3hs<V,0GUB<J`[,*Sz$,.*+MK9QgW^ML-';Rw5.iIki#WS]H~V%^~AXXL*$n+Xk,=eOC*9OrbV7>&)a>zL_Ypr$:d'%N8&_9WK4/ZOBA4I,wDQPMO.XQ;7$nO{KSfEXP/g.7BUiwnKky/e'$jge;wgu^l*`W>mIX`(>E6|4;&{NgZvYdIU'.*~{B.qTa?GWuc*>O&qMjsMf(6]XK|Pp$yeonY#-_5}HVOUR]|o.[$Wu'MH#Y4.w%7AX`x6S*j9m''{SIo?_L::VW'p:RLDPPG^pTyd|f{ZG40*y/N$s+K3qGP0AEr80aVMC*:L>EQB",
"#K(q/ob@Km(SjR_{:EIjD*BSa#/OU4iea'LW*'h3bhGTmC6b7F*wW%pssxake[Y&lR>ma:Ce~Qd%S5-jcp4}=$bf3*UY@/h,')-Y$,)]p}Z?S:|ZH%uTQ&C^R.Tpj#o&I%QVz+KpKx&o>mcs_f7B~B#:iUzXEvIOOQX@lRw}')By?]8$o.B;_>jhQ0e8T[Kqt%R)AXT2#%_qHb&5(hJ&ZdysRFg#j[BPM*NDk#Q~n3Po1feWZFJD?07:wm$+wHR:S9MIt';ZQII^An{dx:5*O@Z1|cRtD;GG@5Vu_>mkC{|9&U$IcmvaCq_Z`~dUn2%8*}k,o)ELCF0Fj&O4F@]DaTw2lityX^)Y<UC*P:Kx[o5]1Qmx4:M$x$m$}7-Ya8HYYAr~4rPUq3xZ3;SF",
"#A&yyb;ez`;iD|hZ<y%LMOYVs*1{o%]Cf{-$ua`8bu5>^FSb|V#-]G]y+nqxs7VF1fb7&7*TMWC$l[SRVh>{A'rouQ41)GUxQ@TC'J,ZW*85V:EECJ3YT<7i%*7M;%_K9Jj1C;$$2ZMB*aH15.8o7v,uPR_9mnp@,]6}k=OMGw#$xSJ(<P>=.h(HJh;YY:KFlDeNFI<.%&&g_h7j7zoV+LwPI8r)#<'}r#`)UpAP-Du}X+6fB~-G]q.4'<#t.jI:BxPEAH,'hbMW|F+v~9Q$W(zD,)Wf^|cL+,k%Q166NlcQ#k7uGDGpG@5-`T^vL@rDtAfae-_5VH4Uz_;dxa=B'{8&E'7M}j*(}S~BV(]8$7%}nn/=n8.o1`6-U~YW:P-PMKu`7Py+u?K|G,WZ",
"&>1WmHkp#hY|;9c`ja^<BBfB.$1.XA,+vW^D^d:U#<?S$-3Y/;#o&^cqcbJPn[%6dQ%6q=)H>LP*@}C34UGZFd6bp48.tSr<j9a'#-]G_f/l:#e1KqikeEOfuQ#*Y#(?coD)G.Pr*7ItKo2r4fqP*P#%_qHb&5(hJ&ZdyR$'mzjbAr++m'f1+gN<nb_8J_;~mft)J*D_&{5wzvA10F/i]}cl'LZAO}l{e$J2$^1q+mJ3xz&kT%6}<j^9Kg#P(MWOK{`mpz.'W=@Zc&|hCj>###PS7dzX_SEB5fG^j1*HXmt7*&t&>3db/fcF>,hUd,&Jli|uK'^9C6or%wkdaa~=9Ytj`b-E'[$@.B)fQ/SeMR,`'~gxSRhS3lT#U(SZ^EY=7[pZ~el-oouWI@nY",
"#0h}^2;7mSnO2y1zJhv9ubPyq-Y5^4vOvO@MEz1p;%D|Cb<7Z%#%_qHb&5(hJ&ZdyXEMnkM>)ys,aR&vg&]eAF)5uQk~?2>idNTZ%rA&<@c4ZrDr}guLQ;DT`#48N#~-y0|ux@eTl}6,JF4#%Ok@xK#;},GJ(BcAq2H7hIJM@L2,R,z#%F$OL8{v.WIk:IC}/tj,AN>f)YNC3aj3>VnQIVD?F474{a^}H&{2Bq`=jxDH'>r@Tfn3ta@A84$i,4i1V1Ew+W')$'E|?~n6h,t#RS-v2imrmvL9~/l%Q>u&'(PB#2]w'jjfa#tor>:piIRz:+`)p*,BJ7v4i@|6h(NyEGc<_=P~Qe*)E-.5ZXiP~3Jas3uN)<o#}v=,8U+b0Fa@E=/-s'O5u*[j;]st",
"&{5wzvA10KCMK5=`U3is+}d`:#~-y1&#NSUxs$hkIeF$yvl_$v#P(MWR#8kZuD++Xhpor*x`93s###KfUd/F)%)Y&%sFdKtwNj3x#*Oxb{;s&6tp{AI,$75*qlPlD&W}HP$Pc>y+[P`cX[-C3DM^Sm$~1M|^D^OJ$Qb`*$y@8*)}.L@%bz[,j7TZtxM~iB_Mvx#u61wP#?09(eFxW=mm9y>yCP+_[/&By&ZOyv=Zh|JwkR/[QaHtc:Oz,*#)t,Fz}Wgv`bN-'0+Z^)_LETZ(@Yo&}Lc{{&[kVciIPu+Ue.Vt#vJVUVJB*HQsVR&h?nMVvu(7n*OcVU}q90ot=T.}d+F-'Qh]8x&>7k1>m,bJzw{UJ4MF)tlZ[K5$BQs=0NASQOr?WV8VrHy:bTY^",
"#[9x=-z{AN$zV}vuL=+d|YzBA#2]w'jjfa#tor>:piIS5s5pc5+pAq=Tv(vP)^Y'}'3KUl+lNt)$jux,+~>uitwcq-O1d^:<4.E**wHpvm`?=tdxh|0EMmI%|-muw'GO?Drkm4/nb8^>U9C-XE9>t3$s+KP]9d'+p:z2Imu@&b3)B<E#T~iR+Bi_]m}aBD?m~wi14u/B#9S8=:P[F.$,W<PHQ<B'b~1m<*1{n~&#Ex;g.?k['_k3~6-k7+##rYv9#N#_1X>@V'VMM0Y}wLB$T1;SyAoSkTK'vYx+#xnBoWxh#P(%AEn:Sms1_Q,^I;vN'Vk1<*1};DnMyHBMIvhTZwzn`^L[IL&UOJTpOnsEx>>R^l1HA?7i:h/-VF7.ujL#sfY9%Z]y-n+W+nnm",
"&{NhslW@d3-{VOk(F=I]d<gIm'[C,{~>*ViRKj[SZvm/rC(TN`%?3'}P0T<t:etq3[d:iZNup{z$1+%Oh)@:p(ILc~`rUW64jEzO#e&{Blsn_gT~GCBAuLrECD_JA#<%j%-ZV.bFvslNjy=ZplP~xx*(Y)tIz;ZAz#@#TugKT]~`}Uo$i1dqqv&u7ko(nhk0a{QLH4Na*wOk12va8t*N?67nAH%YF[*h#%5>IyD.)pi:xi(Pqqi)S-v7N,*y&<-Xy7$*[fGR:h0C#CVKQ#W#.tPbJg~45L$<*TV*yZ5YRX|J&Vg08RYBSz3x?-v]cQ4zdFM&+0=@/RyehvQP#)j,$u'sC,{cNM###AM4K7I>9]cNpqPHTj{A}+L&>48X);K9R2xR:=C=[$d4VtEm",
"#e&{BjAad=(Fg:Z8VE`I0](4)#<%j%,|Oq83:|3Mnf%$KL$3@w*1};FXwL<yl<CgaYJO@TQhYr_#6)8q=>WX<C/lq@8._u~;P3R#&W}|$sHQxWq71#X~>h'YY7qRl&T[v]rdoFjP}^W0x1Q,Ppiii](<WMda{w>UdZ^=&C>`/;d|4WZ&{4-oL,o[_S;PdWE5e_o2K=i|%I5s->ABvLwNcb8HDE>[0*|Ge##################^4`<tCA"]
def g63H10 := asciiWords #["%h7RP+A}uT9BCNRF@f;hV%<CM####*3Qw|Y0-v$)`af$T5*<&7#([Kg_=vaZcae_1iPu|Ee(y0H####^Y7DiTN|)<5AZ@VY#Sk-S#szmc+{h9co[i=~6r.)gAMZ=Q#'~[Jd}59YYJ'==X?IPh|WC/3##b7Is+z.gc]ehDESU_qC;:|?#()fRB.U]a.b}ixy51h;cmh(F%c,o*~&HIufzUE3%`(pwR{fbq&S'7qX*q5=aLe,mUAGI~AFjA&%blS#q08qK<Z_>D#$}ZtnK#qy#~8vthy?IUIhpe)i'[z)([aKn#syXX-~OKKQTCe9S8D*y6;Tp*):Rmt}q[/1J^x/_sAt8#$~v$s##&oS~^k^`UQ_>h'{u~EYhNfO########O%?0O^C=nV2PYf,p%",
"###################################$dtmQq1Yw}Sj9g+########*0L.Gr:aC*idhJ*[~*vG>pa],|5:uO|31br[v2:pVE######eDq#l~R5^1MGGq%;U/4###'%67r3GH_;ZIeRldEKXe}.#########################,`;0mP'Rr~gkGD)(;;C#sj'b`#_29Y[?Asb25(/QG?ev:Py3H6##########################;#4wX'aKcvoaxn*f|eDZ:|PZ#R/67n_3k1}fXVTK]e{oCVYG>/>(whdy#+2,7s%6bsrkMlMn7)#####$9VtsI%D2aVn&sbh9s}B(;YSuKPOvIY?aC;GM)rrj.~PK#############3?MDrv&,IsiW",
"########$;x~~4QPWR-_;#:qu$v2S~?BhXxyKz6,n^`Yz3Jsr4*%MEr:a5~@tqZ#{R5Y,3^Jhuq##########$Zv*Bf*(;QBgy~1#`~uHTzDJ[r6VSTHAnb^BZ^;R#?Q?2gQwol|MDnPUn/[^8JQEA.Y3^LpM6c^&{r??G1O2DfQeyb#####$68U9z:'BGdA.K0HlaQJ######+S1]sh^N)()x|>W/Ci5#eu|/-kJr#J^63@wep]d=l'4>$iHB_cz/R@5eE@GQ;S*g_x<(N#############&U6GgYtJ$(+X,-K1MG[H^eU+>Ec+Ms_&hzag'######3N,SBsyeeSU_oP,$2jZ#####$0E:.1o_0KK2y]wkjp%9#boo-tLA|w0WDb~CZZ/v{-tq/",
"/>(whdBQ?V}5,5R{+6h/A>c[=#^W%#Uh(6br0L0c&|b#N%^8XP###*)NSI[fd]bGoo)$uab'lMv.yc-Jv6n0'8FuQNb9jl,|O.iF######jJwj8h0r^jK72_hCO*}#4&,L-wAM6Cp;Y6|iKl4Km@KB###############%&K5FBl/}9###*}NA52egC_NGAW@YdUI8jM#SPlq+NY*01;}Xz^}8QBR{mF+(;YSuKPOtPcqfGiQ1}S@#DA_k########'F/Wa`n{y#agAS85K.I.~j?3c/.,OK=4cu,t#>b@N1########'KGKbm9N=vI|tFFN1*%MEr:`_q#;M|C>ezs#cGauq*###########|Sp_-rd$mZ4nHJ#Z[5?B}*'MlUaO%?O]QKqPJl{",
"#####################<LAM########06f8$x{*4^7(YioV(#############3;opYS@U_W6~#Ubi|jX1SqO>dBWEA1]of7xV?###+>Ct;C/t1>1Fc1&2V.5S~7########.6UkHk?jjD%M$'DaZ#J@Wk@}JjXTw~BhFsmj;x=R>L#UHVqSQLL;@`p|r#N,FV<TOp'$hrzM(%+2@|Z1^y_:^BY*];qp########-7#;tj-tKX#N-pY[n#$HHy52X&cpG'@GxD};m85<>e###+iNy|K#~?sVlJ,28=2JXHu#`:gkl;%GS8wu?Waj>36(K8T[################8*a<1YXU.##################################################",
"########+[;?mBGRqFz,%PtWT########.x~(|8*]U*/f5e2`z###############################%-7VMx*v0NjeN@)3sg}#############1}8]>0S;=cKM###########~[HCP>pN=*^:]X########/w^rjWx^sWtusPb?8&QfiixqPrE%#+qmc=;=u){5CI####################&#9|j##################<gL.)dQ##########$dPuV6-h=iUnk}v#########################&Qfbx]vG#@k?/>C&buoh;lN5L%]liz7~d86o)cH+MVDfF$7Lp{#######################&)'~^T7kF^l([{|~%Ht8Z|(/O5_",
"%]liz79gyhDV7hc'.El*.ka5V####################&$`~~&Qfbx]A@x#/8O7X4B0%)yRRc`#############*&+9zp:2z:m{###)'7li.}4.x]}1xFOx,I]MQ###'LDfN@uIB/I#awnPBe*aTG########)a+2o>?R}~MqLHrhJ###*3^mO3aC+EszrayEK*OXr^#Lj&P=ECB/x@RBn<_Z[eiZ`F|#############)wf=55tCI=7g##########$[tX<|W)17Y(,(^###&~XW'cp11R3hLJ7j:eg9#2$FFsI~Hb$[np/?@j%dD83KEsp###,P;t2?~'T`UPSNsP(xxEQV###########:%G)X<@nJ(-%+G######?FK&D96HJ3s6NuGqIM$",
"*6YBO}r.`wP{|(lUbw>al6EMT########.GFJiU}3Wy94jg&F}$hrx&26BT<|Hqf&<DUkBoXR]1#P}c~vUve^Z'_F+l+7$#Lge[R##################5Tk[@2^########*'Y8g;i;q`~DMnG.y'F`c.8PR$[4i;Q8yd<A_Yo'}8+kA7o)onmh^'jfzM`BQ]1(?=E)0SLsr:'yQ81aE95=zJ:~*VP'#dKtu#QR`&-|p{0#S1@;=T5kg##########$HTe(zC=ApmLU3*###%c4Sx)s@s%XiA'`W~(zL+0###############%28X+'URYx###########)^&`<)y)opde1<#+If62/3rfGGV'UgrOU5oZDh-##################/Kd/y)m",
"#3PpF/y09~+9?w($<20uGbkJ}####;LicYl)wc9hS)6fN8b31r+EJq-sP*R-bj$tPamEDJQf*cp###*%HIGGGBCMX?]A>W?J:ve4#####$4%/6GHpu-NxnRJ,F1Of######U0PrG*c#V7Ba0IM/MPq########/)-9{w0yR[*sR)Qf^###+jZ'$4NSu/B/0a?|0}3K-z##########$M8qh<4wTQy042B#'VimWT$?TzQ*U*G2BQ$iiZxQ#h9q7]$Je|B&j2;4F4rh0n[Gh$sIXA;|W/Sq5,U3Zz?_df5+Zb###########4<Ii:l|zs#SzEs######By=@zJ=eta(QkenDT0G#.30JiU,u]}zV-E(@mR_^Mm_5-T5)kt~}j#GdLSLXJ>Gqh3I0/",
"#9#p3nBjj*2Pd.+c1,fH?CJcQ#####$2N%Zo6U~7D}WdB.nXps(Q'J*okV-8(aAC}('Mi,l*f?+######nN:AQ|B2_nM;U.qFh[*##########################pJ-V^S<.faZ6,~vn=MB%e6mS######j8NN$g?e],7XRqkNRx)#V&+geL/RW|mCk+-[om5#8*W2-T5)kt~}j#Hvf8B](?Qkw?9_@#-<inimCmS_c6[|iJKL}y[h[+##################-ssA(_U#############################################&,X[@###&[6PjMk>=<Ks;wD>mv|%Zv######BI%%5g?E`e_{%eh.(7K#########################",
",H1<u*y[8K5s(0&9+hIUF6B@@#lZ|hw2$iPu/$UZyT(I@upLdB02~pg-9fdhh]n`V}T.W%w~]JT########0._xKn%MvDG6l#BYN#(UaS:fkj:ioVFtF*;rp=@kv:#8o41%cn&ZRYGX/Od#=^GG/I############u?/t7-`OK2#jw0###########/@F9f{#1+x2KiP#G~%u994nDqND'{854v+Yl(qm##########$DG8?Y+hJ*UW4Qn$hrp{n21{PV[9+)zm.{Q4y%x6##########$<MSB`>V'*P?Eb~###########<JCXHab)291(;o###&rUU]fo<:/]y;j_ZLX@r;b,`;:QuF~nA`_T]W;(fn??n(g5&Qfbx^Oq4Nf)+Hwg9bwRX'?io",
"##########$29cq8[O>V2INI=###############%)IRt:h&Ek#eeT>VeJK@znqE|nBtbB4Pq7K######eN^:^^P/6@^D;zh}_xZ(?nacr,KI^KEkDR=3j/`.AWF/###########Ni{bPQJbR8{>6r#############3U'J@9oc'60##NX'Y>?k([[J?.7yA8$SMOloJ/>CAYxqAOnFD=fI?+RYKfiCus-T5)kt~}j#GdLSLXJ>Z.a7n,k###$=>OCrN_c(q-RA%%#Qc@F1###############################H-ny{={`D4F@WQtyRPw####################&C{QW#####$55E)<.cS$h_WxV-u@52-T53BrB8kfsJK%x9EOn[M:A-%",
"###$iW|<3w7)Qv)-w)YB.6o|w(O[8Tf{>MV0Y:c6e&~7Sx[cDv$iugg/B&lv:NX^RLv?>S?Nt}x########+y,=0SNh't3L'pNV~(;YSuL+-e.Zs8ryH8?@9kdIqY######*kJ0Mq%$mQbP`ic(LZD#$3J~kaH/j1wG{p<5~K*T(q|r'F`baQUJqw7YY_hD2nEwyxA39######cR|D.jCF5XCexA2PYPC#F6i=yyYz@%SgjWbNn<d'8(cf##########$'D=^)NZ}jt~M?u###########J*R|#;z7J?^|np#f9Ybw6`y~VLbGU%P-/qE9SA(#r[yV=0<F9UMzo4$|-Nrr)3)L#K,+HV5Pm|>Y-vysOqhxsEJ,r,8_&YD22GJNfefYv9hD+qeg|7",
"######KcWF1eDkua/3yF0jV/=###########Q1GAuWFJD6ZjEK#Dd/&v-cjdh{O$`?Jn:$FOOHU,`;0mO{8^1@67bK6',ci1=Qt4#N?g_B-{9i}=AJU'1vy6DD|Wa*->2Dls,Sv@%Y}RR[K8BoD9?+###*aIq2D&/4'*70[oq:Fyt.o###############%an>7H=W#L#########################+Cle(s71<r%dC}>Pjtk?I{?|>###########naQ+ot*:|PEb8S/>(whd20fP|@c[SRKW#{|(qFT######,,[5y>ARvAME/A7`mSm########,'g+kVZy+SU].fs01####19`7Dz4e7X&NS`78{t66[#C}Iecqb.#jVp%r=m>Qw,a>W|",
"#Kr_8}5uU&O-y>;LBuh`+AD^N#`p93tGL1?-U2$NQPy&9v7iDf#######Y~2%Uvph%:odqk|Aw-#_{K~c8HA:usNHjSQ^*+ssnl_+kA;a_'l9tk2v<eo[,1fj08o######$:Asmf,9j14U+>v+kcA6*vG>p`h8o:'k+GB4MdLLTLr7S+kA7o)onmPqEh|=UE&/i@)'-A################s,#.-,(_]###+%PZmec`xjx;XO6e~kHL$;#6XH3?K|WmLZYOrJh}IfS>;od#?^~)Gu#v{]61+henXO1cOyS`###*ebo.IHFX-O_%:/?o8ybfj##5^owtYWZ'+LiFlm~9bVjgl_#########################%]liz79g~JBxss+U~PjpID`tR",
"###########Ew_WV*ZCKXV4uL########,HxhJ@QH%,[l4Vj2F######g[mu_(Q3-GdHU,W3q8s#<pc%}ec>Q:gcc[X>R3$$qu1>######:>{2{ElyJmP=X#a']he#/&Y-Ro6dgnctPQ1.QT]cos1.######45LIu^BuRZpePvnJo`}##################-E*/WXn02~pg.*DY4w{Vk<<Ltj)DaJO4#############([QHRC=T<mJF#QbqwKh61lMaJbcG~h/U4)UYZ#####$&iGGni=J2H>>DGdZPH_###########I=Y25^W1^BKG1r+kA8ZPffq|&tvWGi0`h;;M3iX#############&'+gS'%St`bM#########################",
"################_i(2iJe3D#AIlGK8ipIJ},BnmYU|iwtHg<0pf((}+,cU%c6-@&r>]x0s9X8,`;45g$^;y`rv8t/Zdvlz7%_;#$Wz{mG]EU=9#usqI~f9]nn?i#Ve9r.Gm-YLk7@nyK)>[,:fPp#############################UN<hML,nu62:?-D%A@AA[#############/X*yw*?pKs,w###'}*;f/5&u-}?*rzA7W>KT3######m`UsOs])eY(0e>&m>&X###########9;&my:zSP~xg`K##########################VIPdU&xUb%}7EVIECAk^dEm4################=BKn./?iD################&H5;;#4[N",
"########.CazpK&Cvj>v`&eRB###)}Dr_<Cei-rnKJ$k/~~<Na#l.xCiR=qb<p@nf*)<gF$2r0k##################4`nY>Jk#ZlqB/]&jyJ+FJV2?yyKMsT's.I/##bC&p`cG[JaG|Ht)8t^r<+kA7o)ons1FtYu`TlwlX%WXxe#####$6+#UMu>`@U>^/o:?cBV%dd+5R%2S+weRhx,ukKapja?O-T51Hd4bWN3P;Ja-P[B-vAZ2./>(whd20fP|@c[SR2R/`FcTi,-T63l)vkB|3DTJXMYT$h^*&s{########-6#HV.2i<u;%#;VLX########,lwX?wgmI>B8T-s0######$5JPOZ53?oL<txjJWb8Z###,vx-jK3-@`1Owl,ni]C272",
"###%cuBo'1wYn@N$;VN*gJ<9f+kA<lyVnm-zvpM_h*3s/Bs`Pa'F`Zw&Hvv9xEgH5dCM+Cgk3Dr#############.m2+CKgyTweA#4fx)>fcIu,<HH`C8DqgN-+bo#<Z:k^{1RPP)|@@6aa(7&+O&G######U/z>|%.FGZDR6:s1sE'#############&#Pi7oC122b[######}m`r<e[/mQkimlfP9D~02~z&E6v,7x}$y7Dz?4;b''XH/>)$|hu59Jq)PjjOW/wfp,'FU###'oM&dz[hi$.D41Y-$SHPL:###'XdX_EK?X2(f?sUJ86v+pl########1'5Z+RV]'J]07]inT###############################4({|IFAfnvP8d}l}1J}",
"###############$$sFqcc`2C*vG>p`h8o:'k+GB4@NA*0D[+o%]liz79gyhBxD/-G,oE7n;k:H#####################Be%X#########################$`yfyF.`-e*[nmzVzGJRLq8bz######v~d^}r&WYC'ClKe*cW4######2xh~,VYr[sRn]1YYSlh#############,oH=J5~.jmc}.I/*T+q/7pkwP}4U/veuQh>l1(.<);'iXaYMTreJj[/fb@GX?&####################$T|Q-##############################$%`WYCdvXBW5qTW7mm]`###*1`r%>zN.6[H`cuFue`S;w######1q7X&EW8kF}JbPpQ_xp",
"#############54_/{x*.<oJS######Nlf/:OdCHn)r&U)yGW_###############$Hb[S`^nyg###*bAm/ew5NBbG[iwUD`v(6T######(M2y3-0'QQpG1x@Uh9q#plI@}ui)8}Mb^Zi}~%r[FRk/#(CwP=3%LoB;2zl;ZHozm%$y>#$vG=WY)/#*%jlOS=y.T:s]1C#############37%S6=v{eY:d##########$S7Z~4}Z~ca:/}o#########################-T5/FgPGE(HLlI]XO3j;.&Uo'###$PGfAj8k]o>,HYv+<Ven;`######AMYjm;a?$Y(ngL4m=Dy+CuK~)b_5Sn8TGAG#VI)vf9#.######j%eES85Lq;Qf#~l<4l@",
"#l&Ub6yS[)%qnwiO}(+it*>Oe###(rdF39SB5;OGQ0`{~n<l&*&Qfbx]AA)p{6h,LrD0N%|~Dd/#c(m(=zQspo($2H}?rTFhEQC0########(qV~g&J[/Fy.J#30J###%W,0e[%NVXniLpT)EKl#%i###'7[ifk7C77ADxGd*DMm~6i-T5)kt~}j#GdL`V_f1LBf?KX,######>4XJ<$Jy&R^9rqM,XbU+kA7o)onmPqeDk#PEV]cy0P)%-T5)|'7}5Sq36x*wCHT5v&%B>#<H<UI[B|0G03Dly@U.S#Y,Vy##########################TQMX[eI%thz(GgO___%Q;w&n)0SLsqX)rhO1q?;:X:VobRP#*$hrp{n21{PV[9+)xg6fm^1{h>",
"########*X(tWE0*S]VFDeGqG'F`Zw&Hvv9wTZ74@q',cQ[c}*#######################9,######Iox?n$70&>fvLZ,R?qQ.'hytS@E~Q|YlmH+U6|C0C11(#sxw}Hmp^ZT4=AUA6)DfteX77#:M&sF)Wsy@[|;D{80fZP]&Mu####TjEn@pOn0n-@q4ZP:uBt2###*3R@90RMK&iii>Hp}zT{i(#################################+v3ieF^Krv].$0,3[)Oh2Pq+(vbo.-($~022.xs&Bk#k)[u<4qu+)GUTP<f|`2M@+Ch#Z'0Ep2Z4W51k#6Qcc@HdWc|I######~='Iuw+Iz%|(=<cg-~A-u>%r]7f;QD1Z1dlo#cOiK-DT",
"-T5)kt~}j#I-$XH0-ZyAJKsGt######LGYBoHM;duv*MB1GUug########'sbZZF=MwHxW?XBrQ*vG>p`h8o:'k+RW[;+p*<k1=Y####,EmA9#t/g}|CT}3[pjFIQ#FDRe_%+VN_enp[Z(YBNO8<u=/>(whd20fP|@c[SR2R/`E&~#1%]liz79h(M3NQ;NeX:O%$[|0*$hrp{n21{PV[9+)x{,.fjq]#>######;*fSJ^n'eNT?o%AHuu{###############################u'TNQI,$RDW25c@~M%+##################5NeaYbq##################>d$/KtC#AKaG2lb>Mp`mGr;JinIGNb{Y#############2`{`S*/DPMsW",
"###############%#Qz<MbNxx###########{1lKeEIs#4,e4c#AwG|nw|<g>Epc}N=ai.6|Q+3#ph(m&{Zx{FCH|,4l;v~vT6&H%]liz79h%uj'7bFSJ?nE--oo$#//N/%7<1e%ST/#6FjfX~PN)Z####################%i{GG######VT=ZlT#vb+*>wj9V=B]0YR(=(FTw<|w)_l0Bg)if?MpI(;Y^'yotseX<$B./roF/8J}g$#############7n&dYJp%+oFL#############00eY^jl'C<w4$H-i_7l.n+I;vsf'jVPbvOihq###'QJ7%*edND2y5=wF[3h#=6%]ljYelRg-%Egz,eJ7Ws@SdBN/>(whd20j|IE7go%];(n'_N,x",
"#X1~lt~,6WSF3{u.kVL~2$u]Q########$xu@;w8)Z+6KwXvV7###+9rBi.vJ}|OsWN6UArEJ1>,`;524Rk1m+xP45j49qB@[30P#sxxEh6BQI-~nA&*ctF3)8J&c#W-JRk;5bpke<pSw=?sBF42-)###*%r:n=7tIO5i1ltj{S'P/m#sxw}H6Y`v=ylQ|^Lyu6,w7sT#$[GJ%SXF@muPxH+Wq8w%}l`.########+<6C~fM{XmZiA9njm##################;R}fX:~+1jB136D`660^EtA,A9=kl4:n#.ktxqtpz%8ZqBs{aB2.PPQ/b########$*'S_o+*:]6~UAIKC###+>z~?&mGjFf{R=@(W~r.j<###&sZ;}UfVBwTy+AW%1$WBU'",
"################5J>{DkOLW##########$jcs4WywHO9|U)|########/X}#E[F;<v.mv)bfn-T5)kt~}j#GdLSLXJ>Gqh3IP9#Xs0eIRs%'C//b&YYjHUvkrLl###']+1w.|*fCeB)uo&ls#nVW*]OW3r6Dh$=VZf<B[vnz*E'Z,########&r{JL^w;'6IBjI#0U####1mdgfV~3Km'i3=/cfG{ba###(r:Ti@LdPp/O']k6ru|k],######]Vd8Q>G~1L^Uu*ZP#r{################SZQDt;]TA#B4y%+q?QY+v.,0@=S$:^#lHc###############%I{CwHj7wE(;YSuKPOtPcqf;7l6_5IsXdW))0STkp$E/pqW.KJS&Y~=a8jQ<",
"#E|VD{)89~pzWRILZ-]EhdVEV########1+gm~TAe-U}VQ80[^##################-1]l,4B+kA@M(:[Segj1XeN${}DOCN*]&n^Y=v(80YLm1hR6ZT&033~L,######Om7=jgs>>zTFK{p;)U1###*#JMyQR4sl>iW4_ud6#*TM#########################$gP}/NIhH'xXeOe7?WfiOu2c@###'1P6i6wakt'XGx>yd0]IUX#########################0g[_}7T)m7?GExWia+msn:}40######:mHV-]QpJV#kMZ6N:If/j3vE(cYos1feK<@4|~CtGiTY#L6A3#S)ueZjFE9-bc}=8p4Hu/>(whd20fP|@c[SS)OP1z+mg>",
".I.~j?*q-Lv{+eI&mmcm/R<SP#NT'~%pQI&P9|d.=Pvx7vJ:I'#[*OOSBDFsx:9rD?,3?l)#w/J###,OrG58[,1deA_fVJSom&<q$hrp{o>rL,|Hd9+Hd{JYM_e,o##########$Qx=Mk`'7Gq<NmK######C&{o=V}^:-f1#.-@c$d##6q;Z/=XtZ'?gUdnbigLm2&-#Gi'zpELq_U3vP[P.k)V<tVST#*3R#6@oW+z2d+~O.Nh9S^8n*#V34VehP9ji@_FF5H+].JmE|k##########################+jm2JfAX>p6PPmL+DKU,g&i{################eZOk2EN:p##|Pl5{zdS4H$s~*5`mh=QzAQ02~pg-9flG<N*(gXNn.s9,Rz~",
"#ACW*Q_8`oaN0G{dj4*UthO]a###$<M~aQP/f-{L3gg,{ri@Mh#############&QblItGPD'_`&8#>rGWwwe*$6l/~.+#hGE^t1###)GZ^JlW8WLP@e&h6^'w`C-#[>MRseeltA}s'Y4<a[/Y`fRX###+yO/KeWcf%7wwtgo,x3qZ=##########################s1-'i3#EAIWpaP3-%C-ig>)0#############'t>Z}];z(U%w####################%'uer#############)lggrU:bxQs`#############%w#^-0gd3CM6#########################*vG>pajtMhB;:bC<sY8VP}i[l'F`[+lRpGp5Pd]{sq':uiufuG",
"###########Bbjwde7p?jT9Tp##################:d/SOp(###############################I),'xD}Cc|FJ1*2$B0$$4-&uuL#k6[egNLarSy2/>O?;#############0kW'10g.e[<1#3B(Si]oYgAqjoU1XFWvuD4t8###############################Xpah^|Qyw^]DRA`Q$Q[###############$5C1['#':;#Y|O>[wdf@6p,h84{|Ws`&3Lc###+9#rkwcKC:cC86m.W4+C>H######n;6&iOsYMDkG^KA{>_:#sx~x@_P$PJ~J]TaQFmSHet4=########/+Hkg/z5{z*aRa@Oh#%uOtQlzW4Bp>SMMFsU<_S(h>",
"#########################-T5)kt~}j#GdLhO<1MF80qU:`'F`Zw&Hvv9y3%?+PV>[m:KPL'#${mJ&<Frc+D~+xydgxPdw{Zl#k%bOiYaqB:[rORgb.uC>&XB9########.x4[z~Xg8^2AKcq*_'lWP`k_:WS-tK(D]}t&fbUWrg######WY[Ok5iJBu-Y4>qiPdH#########aLVt~AhT^It$?->%######^qmy5bAdp4e)/$p(Xc*#0Cvg)|yh-tiXfZ.VP_0y/y.+###$<{r'Jg>qhg}&_m#Z/P1X$#dzf;};wy}8^mv{,b4L9PJE}4###########qECLOykQ(/oq4A*%MEr:`_q#;qVz|oC$bon7+Eg.I.~j>*Vi7V-k?m?J%TZ?Tu_*",
".I.~j>*Vh:4$WWP(pV&;9LUL;)&o>U=d.,,b`6E*'bB3Ot:byK)/#ZRQ(FzkBU}g+%@xTX<E}2Q/>(whd]p3=.]DSQ{%K*l0R8a4#P]QyS8SQ*X{cNMjHpq-1.'x1###############################|sUG_{bO#S2T[0f=`xv######=OGl1k8s2OdVeuaW?2:&5_x~pkzJ1D_^e>l]V1^5~_:3#######################Ir#sxw}H*W}9k?./S4VEpMh%#To#sxw}H*W}9k?.'&MO&PJiNkvY*vG>p`h8o:)Ojc&3PXufaD^g[###+|LTS5q;hKi=k=.52|d3u[###############$vAvF/AGu$#NWoG(fnm']f``FEFO;ICu'R(",
"###*k5FD;H+FdjD;l#O*4ppDd#####$)6B^~SK4&x,LIu.b82$+M{$W:Sc6wAw35/,.~Z`*#]hE#######################6i'F`bNE-;-t?Y.;&<H(NKDGeQU###########qPDWy-*z`Z+#Ar########,A0H8v~2YUwKWqHFB######C#W_IIK9J-9r7<ntczv##################<=%N;24###+y$2&wHh'XFkSVYM;r}3K4###,VG.QkR?Y=k}yK[+:t,h-I&Qfbx]A@x#/8O30rNJM[9f/e'+kA7o)onmPp+6ZRiVN=9C0_a############FtzL2*MMc/Avkk######W8*+xX[rqI8n,U%#T'u####################$|E_`",
"#<)}5'as_2MUB1V:th6?^~Yio(oh7,lR6fXq9N-2=jO?Cw7sP##############-xx'%+=ZFoJu###########guH35GU;Z<0l%?#####$5$YsBn]9;R?a:{4=zA%/>(whd20l>Rs)N(p;{ZGU(EZz#pv`N@Jj^&6UXDoZl))Wajp*j#G-7p}Rh)@%#-niBj9Vs>fzdp################Bvnh:/cY$#F/}]<`GyRUd|;9P}>2GjxcB[###$fCqHabjHgwGeRg@L0dr^2#Ph?Z<=-$0eO[U'6]Jch0ThMp#7,w))5@|4)-3ra1f[togD+6c###########Ps'7KCO43^{Q3################%YZ]-4[XYK########08W|Nv?%0P/HJ*A,T",
"###########felh*+JEUZ|=SU###########p)emNJ5Ei|(uS&###(h|aFx8pOn4sA0_WO6U_<D$hrp{n21{PV[9+)xg6fm[rVr%###$5~VLHSb2'L-dO4%p%m-Df'`~cIfV&MBF_c/TdZ*h7q+xe^+kA7o)onmPp+6PZJ7T[ZwN,6K##########$TAYcLcL<$|2>4r################I}Sb&Z8|;$i3d$_w=F_z8jON2F.2q|Gd@8#=0J322,U:_EV/R7U~$m[4><O#,NftgAad`V9P^3j1.VIL&JoU#############7{}a#^/)k(n4###########yHM&47IO'I@;~B##################@N&@nyk###&z1<Jrl9caz/`eFES4GM:4",
"#############/N]}5nuApMT_###*y1&Y:vejze:(=c;%}58nD######################################,[ZO%4Q.:ZW##K.(6iP7*N:&`E|wmnb@}Lt.k,8t:EcWB08$L'6Tg-6tpD)3=/)17e~KKT&fglln6d`*,'=vp<J##################1d4[cZt%Ju4h4}v9v[C{Xn8rUL#p1~e/####a=3.YT#guMx3eZdo}b`+;############################,g:UZN#B]`|}XXTEql9<mr########/jh+Q#s8-F`>;AEl)######OzK^HMhPr;9=yH:+:.D#####################I67:######u6rY]ke2zHveSR|r^3Z",
"#sx~Hn|[_~Ekm=fPs4ngH-;n;#;<Zrh$fH%t;v+%2%`{6tQdk+########+<x:yvWM$)-*JNvz,##########$'nx#?#CWTn<QON#aYPds|nscVhWz}5`Vj_P&Gn8#*.]X~ReSujsh8uoqmF8/[ZVR##################%J-|SY0########*8%x3l]&>zF8U+PM9#############$3qvxaSafVr&(;YXLF`z~d_Qk5IR9lLTc<l43###*pr~.;DTK<Q{:v0]^lij[W,`;0mNwGkh[GAOI.(c,S;B}5h#D4g1A_N=+H$RtDJIK>}bjAZf########.D>4z>8>0^d|5{#{d######3#c$;>AA^p:'`W5n`CS##########$?sApJ0[^t#K%Ab",
"#############1:S=z2F)^Y9{#k5-I9e7J7SN8:K_ZQNL%h.m?#c.xxgrOLdW^+d/w7ndlKZ$3(#############'4aHzSjsZl`&###+BM'mu;DqL71FB2jxO8(C<######o.<E,IE&%JDgw|28z*G####################################,FQb~^m;&(%9C8&Qfl;Eob?FjzeycW2)pGE2u&?#Y|)h[m$.g80#mdL13Op}T%Tf#Ag?K^CUD[h^F?=66nDJH[E'?.I/*R|h+@ZUXYoc|cY?*OKk1s'F`Zw&Hvv9wTZ74@q&z1,z*/z####################$VP]m########1/9)8Acc;KiO;B5b]###+8tETrE=6}&+MyW~>I'K6#",
"########$P?bxl:TcyuMB@DSl###$l/9G.~yd~OiDCZvTDaqF>.(={z^R?,2<uMTHO[o#co8#;d###%V@p1nS%p|&VRv<{}oA.,>###+A[NS@wKiF@:yVkvE?rllh###+RoIseF<AA9t_+C@51A+[G######NeS6=.4o<H|#V$l<Um)#################################.3zJR[[Jr]o|0Cv~q#Av4R;VCiC`N&vw=W}3ABB*pg##########$NYl~VBHSRSs.@V#'/0Xs_H0Y0jJ2BUg~Wp(#?Du#9.}auh6^]Lc'SvMjL`%<{Okn########07~4}PVC]_P^P8e{[)$KiyB3qLqdAX~,Z&#?;pkX&)#7iq3,.EeO.<rf,f}dnQtLL(W",
"#oC}X.5;UjebDdH?Q>_~3wLKu'75W[jnV4$;wdB3>V=~ucMYl<#####################uT>L###########:lwy`i.y0<kQv@######WQ)eG-X,Yrl:3h$6KvY###############$RcVhHKB6@*%MEr;2T<C;SX)ROdEF4=U);r#############*nePct*%~1ln-T5)kt~}jxem/5R~q8*M3QL64#sxw}H*W}9k?.'&MDZDGmxkr{'F`^]izn9)&nLPU_qRKj^xo?2###*)WMFS<A<`={Y$deZ@R6J0#############*/#5Av3Tq`E*##########$)+J`?p^Z9r6&ZQ#_z~g1`BTwb@[*@*cW32]ROBC####iRA/|;Neh6q@Pbmp'Y)jV",
",~>|y<ctNv5)Q8B79VkvMj-=~###########JbXY6-N11zzCV2########,j'.kh;ApV-T_L?+B+<8i#g;p&DuMt=Y&yKJt:7[ap(;Y[+'A3:`lSZpQI1q/}z?69Z##################$d%l5Ub###+]J_Hvu)4.~RfVny5iF&+2########,L;r$.De9kb0#zb6.%]liz883IR+=:spY.mJWc`r:[##########$G:43Il7~QFCoDN###+;->OiZ+%sJvOqH{YUsw.,######m_,lbzns`r:Bf]o8n?k###&FBLH)timIB=jb,;]Y[Ip)#########################)0SLsqX)rhP@Xjy4A+Fyw'D,o(;YSuKPOtPcqf;7l@[-:4:@tp",
"###+^%:6Gy5VFqGS3i?jiUvS<%BeBaJ)#(GrqL+5F75%FySacq##########$^xr/AA5O&{HL7>########&DDH+1}UA#40Z5]s;&Qfbx]A@x#/8O30t}oq48)/sT+kA7o)onmPp+6KE_c*a'.?q[>)0SLsqX)rhO1q?;:X:VoeuoPc#OTz{6jhC[-f4#DdY&c4F>>*A-T5*t'nNujeG,.A<4,o-v/X,B,Gd}B1R#Fv`Bc/*7<)svH:ycr#Q>TG*o*f0<8edet=smvL&,ZK##########$<$X)>yc_Frx]?C#j.jT9/;BR^V?}uBlZke-Wu@$)q<*h5-?{a]{bw*+;CduwmPc[#God{zn10Yds8WdXI^a{#6-nv###########Qmw*SttmPYDL0`",
"&L$P^$CiE2L$)aG7=)Y[pG]q?#######################ET###)8pi,geT9S6r98s6Pb:imp*vGFVjH8DJo1fB;(-MjG,Y?vP&4$ehf@GkPL[x%<aut?wX9uQT*3C'F5-wMxkRpNVNY=WFx2{yM#####$,}Y7g}@;>1yr'}.*KMU.*UjzlIw,G|w<mru<aN1A]<ro#8oqhgKc'_]v`7vOE.GXU,AKZ#############'V'S<TXUyb;>(;YSuKPOtPcqf?k8%c_+?Uww]*%MEr:`_~/fEg8~-'&ka#w.?v#####$3+]S*.wW#H-1Sendd2_###,)~TUdXrG@kM+Re)+{LXdr/>(whe/%(EUYWqM:W.=ZCiw7]#############%qS6Ro_Nd$_-",
"#####$(lI@PkPn|CO^c(}8F*r####################%P]z7#m*U`K;srdzYlxdU+78hyEKnT###,W&orR1ox=GUW4U:fy@nC8########-7w|-JyzMdbLd_s;b#BN.j$GeIXg)o)q@']3&pm$%z,ov2Ro0w,g0{a@dYge61P/7Dh#ajO/zsv`rtW/d%2SCPw`|s~Y#*&4|~6DYE2DrX;8r/)kFN_[o######P4rM.%Fj_5/cI[M+])T########+_F%7p>Q*;r)Z?;@C#####$.2#+~mwojby+'eBR+g_################51-Oo{PJG*vGDcH)uE^kloCoF2yGK5UVvO#j}CX/a=8ukiHGwfP}BOJ,w[;#######################:c",
"&{KWgwYQ$UawySWvb5yXO:[g-#sxw}HVPHEzkv00DRF9H,6{X.######`8B;C$|4ODsLP,y?8HH###+0-na=F6tWtQITK9^O|(/3#o)<A#?BlYXeTV:D2B07%PAn2###+wi1Mw1W>@LF?89a|.5BJt#############([_tDl[PIiIc#Ui8>1;a/Wz>]Vld5_{Bnolex#UI;B)X?z1xzI5,3aUmJbAS?n####################&u<9:###(.t+Sg*RXye;tt`5qQ?8O|#dzQ)gZ5[1zD#lFlaTxgQ|I&p#0SE#c}U?39.R0'83PPM?SS2l######fxh}OE%DRS%y3q3{vgq###########4uri8zqaPk7QU1+5xdhIbDyOn;-khk>.f$OPM@2",
"###,X(~yC=CI-X`1Lw1:=TD3Z+z|#X4-u3%l&lPU}&#JjaSr|*########0qgI[f$6<vXO9A=3p###########&1%8AKdk.Q'jBP###########Mpq0oXKTN#nN#e############################*);AP&WaLHo3Hw@tWWi09G#)3sL7N<~]u+5c{mo:/A,m%6M#8O`YI3ESX2K$;;#(ER0}E)QW###*lM9kiv=pi%/;LRlw@~3w*######t#8Vtki|jxQ(-Hj`G6,##################;F.>K:I#&B7`&{bX~z>=X)*^P3Igfbv[######:sESghE@;^=/<F?vCJX#GE[oxD[2{&ALB|W_%@3KPEiT########&uny#=UG]&F$*iK0;",
"############xaMgCY))E:Tqe########'i[Qjb/aW#3OV&?1j#.3`W<Yiruy3P,^`W~^@F,&&Y######%QokB5,Ydhw+kiYFgPY#sx}M,pMpqR>xS/(bRnT)?7;P#muRdM(wo|r7+W6~(P(=f;y%V'F`Zw&Hvv9wTZ74@qD-8}pV(9######@/_U%S#9W'&RAZU=s%o#3ac4Oz9;1ith0|ued-4;(B1Q#.wP+`f8lkdv_{`Dj~?`g~O@Y'}*.I)P:e,2wj*3pIPgxto|TG###########QI&9E%^'Tk&5Bt#F#*|';]Bn=+qjOcYn/in>t;v,`;0mNwGkh[J(EvcCb1Qki2c0###*1qKnYpbEm1%`kqXql1C7U#)}Sj#f~f3*[zMH_S2x:rU7p-",
"-oU_4J22M])CK~nZb;g$JHmnB)0SLsqX)rhO1q?KHG'KFi9ZTv+kA>M@e6ilC@Mt}f<oio{B{i.*]Q|WNVLmT&mq7Ggcjb~'WtH.######XwFd_0pXVs?twLQ?oK_###+(&Zk|_o;JK]s$4ssCA3=@#V-51?)p^zz%wXX36$(NJy;;f###'MEFxGKwBty?||H?22;ZeX######################################,^dj06,]2~.k###############################F:P7Mqn}/kK$]yM0nS^###%>E$JCBO:V;+RpJr0PHfNd#G3UUgZY5[7)vK)npfsiTq]Zb#VawqW`bZhwSo[+?4D7~Y+Zt}-T5)kt~}j#GdLSLXJ>Gqh3IU9",
"##################8~@]/;]#e-;GQmQ_u=N=R/J=soh-FBTj.]k0maGKeS`g9ib[m'cp2uH-M#######################1B#########################02~pg-vQKt/:H$xW|_G-vBbJq#Kb`mv>m^oEP+*ID4wZ(#Dq360uN]GK8A(1XZ95&R/cNe;Rh*i#######################@j##########$oh:F-aTxL9QxX^+kA7o)onmPp+6OExx[.awIV,D########.8IJVPHcIkpg+~Nez#########################'F`Zw&Xvku)`e.|Z=]EEssBl;#######LKMT{g0hr}PvF.890^##########$_a7;H^@<YW]on5",
"*%MEr:`_~dI*-l6QoXwKklXG%#######################9g###&z%l4iZ@jYOP_Jh$3zsiGB#Z39V0SM_vwnOs~WV>1Jg%WWt######*xOnb/:S}vVt};P<X7r#j#.$l*FfuO]H$%,$cGV^T^0U###)NdI;qxf_?(*TGBUd(2n|(###)E^|-S7&NN@|{Yp>X^or4}(;Y]po2%EM$7bIj1O8jO*5QF-#########3IVRSL{4pwigq&gH##################8ZkzI?&########################################$(Rn]N_Ksq$hrp{nPE3H.eH$)/lnY/uB]<d####IT-;9`9m_xEDRv2?oZBN4.x.2{m?8RENDcfP)^_uJ}xaV$",
"######P^$S>7evq*5U7xdVBtm###'CMxsu|;-qJfeG_QoKj:'1.I.~j>*VsQwx|-/MZE.1AF-}P######:wHH>^PDEd:91A-G?cx%]ll<0<dc+b5q:K9PF`:VV]`_-HW6gb,tyDAEb]-{Exz=]}Rtr#Uz@fIl(EDgO|?dX?_`]b4jF############C|}wxB5k1)`fs{########$=Dj/;@<vf_22GB6{(;YSuKPOtPe(Z|&1|~2I79'Uu&=5nY#nyWCW@yuGc5lW+m{}b'#JO8#}Fi_wl^/`<%*z*Kh8m#G###############################A/xX+-$4Ls?/O8$/+Kw######=kP4-|X$ie3PQo-tR&*#k>j/U^hqdP6bqM7{nx4ww&/4",
"#####$90`v?jR]1Tn8FEEf^=_###'&k2?oqkcpxE.&$CPPgC2K###########WrSDZ>.yR8~u.q.I.~j>*Vh:5k'6S^pIAoZIkT3##########$Jc{jalU0L^PZj`######t%`nF+iBik9,WOD<`>{###############################UsBkm@Fud/.C_2LMgv#########.xWr&cZ<|t^O^VYF<######Wp):|l]w<ZJ;29*^w>`-T5)kt~}j#H(5'v8ppR=UY~)i#########A)z75gl'/S0X<#`-###%u@eEF._tn#iMtd8(|eev<#####################iFu>#&KI,D:<Mk(?ckkY-5eIIdV9O######_|{G,qLmL}s8ARj`Zxx",
"###&,I{C=tk8t[5f{hN/2.%2h###########Fo.y`)Zs7M)3;3.I.~j>BS%r^4~W;d/t:dO{f;c#########?XX,MCGI7/@)_X0`######uJr>#a/1Ws6%v,1^XU#######GGQWuqk5R/TON;^hw3H-T5)kv9+*b?eV_Uc.JoChjPQ<#######################)I.I.~j?>nEw>A.hrC5.^gsFDP`%]liz7w_^r%^&t?_s&$X9-Fcj$hrp{o5kyxrwKgq,DN^|`ygf&########0*ihqSTHOR0YQ37v,#############%V}/4fMzdCAq#####$5sn85-G`|}*Jud;1'*%####5u+vR2^xp+.jAs=]VB4L10jFYtdM5aUX%,Pe~.mA6Y4L-^",
"########'m_}9}LVviq$CU[+3################lrX[p<u+T)0SUW}~:o-tA?>MVczv#w3ZgI#qx#p}SyI%D9cb'H1^no+Ks$b#G.a0RmO2?Q|#;pV9dILKxr:*###$045?nQw2@>M|&1F?i',D5###(zbVdL@8K48rz(~r?uNnh`######y6~bBDAocOX#.O2K_2k###%gcI6V{Sf^-c.ehREi5tI)###############$$J'?1hrbH#nOLa(-xiM1UCC15[Wn8vW){t###)G:f}mxK3/K~NT[g#Nh-gI)0SLsqX)rhP=#r<Ehx$3rHJ[S######;K05@YF6ny{xj|QxXz5/RF&1<~{GAI+8feFVR~heC&+t-T53liCm~iY<3rB9xy<pI(oO8",
"-T5)kt~}j#GdLhoNoG~kd~eUa###########D83k8m.FE?t`0e########+IJid>ko3gOg*Is*x###############$/J:GJ;'7~###&2TGS4p'eUx^[8(AAY=T&o######iNOwJSzdO*DRd2<7m,_######f>%aYfTirxfbi~EUreQ$hrp{n21{PV[9+)yXIvDQ=XqF,`;0mNwGkh[GAOI.(c&Ky9^(c###$KeM8xbU[`yla#*gLOZh`e################8_I.c8cpf#+9RWrMw<9{+'cd^1`Ti//CDj######2P9[[oYyAq],y2e7aDz#:X#$nka}5FEfTWJXav`8uSaU#sxw}H*W}9k?.5|pn3zy@h=)W&Qfbx]uZt`SnC4Uc~BA~yz3v(",
"####qF#QCA,:TC+.zI,{`sD.,/>(whdG++;l3RWvV})/=mH;GQ#############$S)NoVk4kF};#############4pJ;FoM^tH:1###########gD/t=<[M(laP=+################4)FPE_95W#sxw}H3T`R]&xZHK&&D[GR(/g###&w=x<a|.?RWrQdP>c$kDZM###############$MDFaS8ex-/>(whd20fP|@cj?S$Q%dO<1>V######L#/xrB5v-&jV#'vYd&[#####################jiT)-T5)kt~}j#GdLSLXJ>Gqh3I0/%Rokm}:Up5w7@i{+^=UiP|&T#+EcE~6|hs,PiDYwQg0Ba<GayB###(#6p>BqZ4#SI8lCc,&ToGF",
"###),C_Wc61A~Q:w$p8bUHcB])0SRz;NDHsSe-@O[U0Cf3%$Id########################G##########$jzof[d~9RKj)a/(;YSuKPOtPdbZ{Bf3?7HJ{oax&guFN%z2gTBuJUj=h^uav5vtk#######################<l,`;0~_&AW*bL=uHL`E<zI:C=Z#G>@<9lho-/59N?p^y'#v6+b$################v(DeFW)PZ###############################4L.-PCwz?<ckocHf]57#########################*%MEr:`_wiQDAS`n&/,lXv|u^#Uv,ww%@JiXaIJNYn;'TdJ_im###,h#yC#HZKWO'.Ik$9en3?+",
"*vG>p`h8o:'k+GB4@N>^?F(r,#3.|>DX?FT}>qu*1M0'_32NUi##########################*u`nn]zD(jT7u&II=h,shL*=###*e<n.5/s&LbE9S6Mq5=t-z######3hLNpSCX?+j2e03}dx,#8Xsw:ocg3Id'hX=w7W[E->&p##########$CZkK}/3QX<v$XC#########################################+3Rd=>?zK########/YGyzLzED2'L|24Bf#############$Ugy}M-y&&Nt#sxw}HwAQ8oFJGAVA8B-Z)5;N#s3p@~AzH,k5eEcE>wP_ql6;W$hrx1smZr`>JJLI%7E*5|z{E%###########w?J:c899Tv6}KX",
"###%%RQs+4@+%KILDY05e9Yo@#############/*7_MQ[7=pO#####################%yo6N###*A,~}:/0ULuP0Qj>RE[MqO#########<IdY0@Zk+|TS@Cg)###############$-mp9OU`?################$I'sUTA8Sa"]
def g63D11 := asciiWords #["(ESktU;@fC_E[vEZtdqC=<dV|0J{ThBIquF61H/GuE|#h&tcW:#soE@w/k{mlWDIeyOB0xZ21$f0uR5jk_NxB.ppVj$Jw2:j-y}9##6FZ9;LgDq0orx/-yj`A(.c8#@|ey)Ii)C&@2mqH]]cpn,5xM#&hqrjTt7>D)dKX]5Ca8X#rNT#t2==*DKjKEl3a>iQLmFPsp4J#);(.8Cr4}pA?_'9PvQUhSkqT*%M`50r8(eS^FO8A@@<2qH^|a$iAMKlpvs):80m6Qy>;$eOjO*#<(7OyGmmA4P>K=LPlMPgb>~F#@|ey.SihPT,?v3v$2]8hX5q{&Vg^tW,`yK@di@|eq(Ms2<h_c##d+wN|LN3(n+;e>ez(puL#9#$iAMKlpvs):80m6Q+[f[9vbs8",
"#<(7OyGmid;RF%h8;,n:G$QG,"]
def g63H11 := asciiWords #["#J|)Y1Tion)NY|&ZCz:}fjze=#O`(8Nwef#s$k4PkmxSh(mi6b##]$&8Z>t)0MJDKcheSYwp7sq(L#0MF7ckF(MM:sLbTqHW)eSH#(&;Ng#u@FI]fN>-c@]{B/*Aq$s6,j$8?}*<%%#@/L||u6BWVe$<y*H/)[[IwsBGpI4o3vEMT5^#WZJuvzS-aZcfR){#H@@MlN<h)h]n*qmL#%HuC>I3OU|joW[T>##G-}_Z-8P{hN7m1MwvU:&~Nk$GE}~FNnGOPziu2${X4;xDo7?+hb,qC{k'<}QG#Di-IIBl?lSm##%zLcRHI1dQJjf`~t%B2dG},+)yfP-`n$^qRkE.mbB;@Q_J5/%M_cmvD&cA;@PBN9j%Pgt/]Ad'rFu0=4fXO>wl&/.S+b%?D@*5",
"%'+YsxdHhoF^w'Lc.kX[iXbdh#####CN2>&<zE<eYyMv%~b`dD+5a)iuzn#+WJJ#'*Y4-An_$(Y'w`<7y]Tg|iy[q&#1|fZWC.k`%^n:A0`&AGIFBdr.l&hgh+A&s%KHeRM%7vh+pw*YI6xLOlIN#f,G)|Ui)ok]f}R*|qC~j&+}s3)####6X-7/^|QsxC]>5=#(M18A+kARzr9z|0H#Jprfx)1I&hB[,#$|puS(qeck>'Af=o=?MklxA~+[O@8z2yIDWN0#wxmfOIIwv$@+BR?T|<>Hrp8T*TLUXx`Ek/[y$.6s(ddBI'+@qVv9?;dOq6&3l#/tn3Lfhwo4PYw+.''e%gh6)A$3|(3$ziJ]JHqE{NJ6e|b3o'R#9vJ5il*{Ne=tqzH7$k;J80j8",
".S6uL|pkY{Nyz%<A_qzYS`QZ3(pMXbmtA,'IUs{DvyCc78y?3$#~K5)4vb=7B*l$z{@~:;8Kh#/-nC2Q(GrC~(&w`Yg>NQH%oxMC)E?bP-n[]a_q+gt:F0RQMCgG]*>KO&o)0pLQhoAP.6E-6~MG@Y/>(whd20fP|@c_(5V`F/|]MF0&)ifJxu_ToFy7Xo`e~.YPVx)8*%OvJ#y0d`ky]n,D4#{f1r(A'#*uj[:nuvOTPo<jfLND{Lms1.$pk]O9^KqVd{;b)m:{,A~/bgJ,k2]oxdmwsvuWeByD|vhQdAIZ###&e$nxiMCc-B0l*j~vbXbo#)zICP+{s?pn@UW%/x}XtmlPGb(dyO]3{:tHeqA%5EP']5;:atv,YemN^aDw9kCsaD09Dny.O/Jf",
"+$FTe+QJo&0cN<I?9o>#>3i>v%:23okipaxWn(jvB5/4ICh$MO&/>6TyR9L7Ll4g#7+*G/(q?e$*@uTdqDDMS3:B$jl~[RC{?W_&###&i{:Qui::#7Tj2w8ne]d/5###$-MfOJxap#?E2qRsAOc_V3'U}eTY?_U[/.%rGsF.eR3$q+/&fe5H{0D{y+GbV>MPpUQ>aA)q/*T'scC2qH2MQ2vcz<h`QNufR#######(1Z6,FD;=Tjpox'E#_.Xvfvtj&du&(1Nd>[-[|A<Sle###@.YrY2qUS$z_<jU>&ip<7h-z`fEys_%<K#aG)>qRdRdS*S)(A6,YG>i:E>6ENTzD>',.1Okk#%=S=:&75u>lb[muE2%^lQSkS$|)=WjLQe:}=M]#'h%Xhd$Cc4",
"###+%g?39$pW_N6*j1#>1=<B]##*}un:~|`k.N1L)||(cyGX1p-b]h^4Q9i$>gQU,boeh|_}b'@-3f(0VCV#E3{:C3k0NVkB&@hx####$IM_n<?qdZ4jR1bbz($%t#Ac%)n%Y6v%ZG'jqh?^u4+Pw[-vkS1dqDW>S]X6X#>B6]2yWb,&Qfbxfj1(2,U0H=3$nl7'=JN((WC8t$@Y95;Rh:7r+V+fYlgYy0NmKFkg;g)RF'np$eNT0zmk^}#$=]70@(<C6E6Z,eGb@uMoru--}@w@/1rGqK{&4|-?wgYhXkkR#(+knII(?>%s7G:W#a*~KuB&B/xoMM4EoE6nx}9+zK#/6Sy~k1.^jMGPG+o*Y.M;Qx.+.'i=%@E*ZFt(^7o@M5s|Epto[Kj-15-?",
"#M|KFu%wm%0b_K;k6,,/jBNev#########5lN^~]o$Q`_$O~E%##%NOiB<fm+JUiHvcd6N.SrNX,Vaa.:*xoM,bJ24G_kIniy8K80_$y])5u{&KM0O'{ZWyg:l:;y0V,-Km5}m(UEADh|f?6oF7ZU,*)p2~:X(`'jDt3j4WoZ)=x&EP,wmf0Y-m*`v26Fqsp^AlnA@Qu#######################8?"]
def g63D12 (j : Nat) := if j=0 then 0x7f else 0
def g63H12 := asciiWords #["(]riC>/g{BUz>kt8YR=vrSPa[/p]o:.JWHDF0'x+axYeEmgJ.I(#8dR#5-^zG.G{.3xQ:VuvK5P.3Z{(ZP,C${c5FOF^&C/Y3im.#####kQT4fPUWyKvU.iuX]wOl"]
def g63L : Nat → Packing
  | 4 => (11,8,7,0,0,7,0,g63D4)
  | 5 => (65,7,7,0,0,10,0,g63D5)
  | 6 => (178,6,7,0,0,12,0,g63D6)
  | 7 => (481,5,7,0,0,16,0,g63D7)
  | 8 => (1517,4,7,0,0,19,0,g63D8)
  | 9 => (1817,3,7,0,0,19,0,g63D9)
  | 10 => (423,2,7,0,0,17,0,g63D10)
  | 11 => (28,1,7,0,0,11,0,g63D11)
  | 12 => (1,0,7,0,0,0,0,g63D12)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 17 2 8 4 0 g63H5
  | 6 => lookupWord 16 167 3 12 7 1 g63H6
  | 7 => lookupWord 45 269 6 13 8 1 g63H7
  | 8 => lookupWord 129 4327 3 14 9 1 g63H8
  | 9 => lookupWord 422 1931 9 16 11 1 g63H9
  | 10 => lookupWord 631 9349 4 16 11 1 g63H10
  | 11 => lookupWord 155 929 7 14 9 1 g63H11
  | 12 => lookupWord 12 71 5 10 5 1 g63H12
  | _ => fun _ => none
def g63 : Forest := ⟨63,12,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_0 : block g63 4 0 11=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B4 : block g63 4 0 11=true := g63P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1 : block g63 5 1 64=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 65=true := (@block_merge g63 5 0 1 64 g63P5_0 g63P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_19 : block g63 6 19 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_115 : block g63 6 115 63=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 178=true := (@block_merge g63 6 0 19 159 g63P6_0 (@block_merge g63 6 19 96 63 g63P6_19 g63P6_115))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 29=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_29 : block g63 7 29 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_125 : block g63 7 125 19=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_144 : block g63 7 144 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_240 : block g63 7 240 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_336 : block g63 7 336 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_432 : block g63 7 432 49=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 481=true := (@block_merge g63 7 0 144 337 (@block_merge g63 7 0 29 115 g63P7_0 (@block_merge g63 7 29 96 19 g63P7_29 g63P7_125)) (@block_merge g63 7 144 192 145 (@block_merge g63 7 144 96 96 g63P7_144 g63P7_240) (@block_merge g63 7 336 96 49 g63P7_336 g63P7_432)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 16=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_16 : block g63 8 16 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_112 : block g63 8 112 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_208 : block g63 8 208 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_304 : block g63 8 304 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_400 : block g63 8 400 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_496 : block g63 8 496 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_592 : block g63 8 592 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_688 : block g63 8 688 81=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_769 : block g63 8 769 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_865 : block g63 8 865 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_961 : block g63 8 961 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1057 : block g63 8 1057 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1153 : block g63 8 1153 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1249 : block g63 8 1249 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1345 : block g63 8 1345 32=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1377 : block g63 8 1377 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1473 : block g63 8 1473 44=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 1517=true := (@block_merge g63 8 0 769 748 (@block_merge g63 8 0 304 465 (@block_merge g63 8 0 112 192 (@block_merge g63 8 0 16 96 g63P8_0 g63P8_16) (@block_merge g63 8 112 96 96 g63P8_112 g63P8_208)) (@block_merge g63 8 304 192 273 (@block_merge g63 8 304 96 96 g63P8_304 g63P8_400) (@block_merge g63 8 496 96 177 g63P8_496 (@block_merge g63 8 592 96 81 g63P8_592 g63P8_688)))) (@block_merge g63 8 769 384 364 (@block_merge g63 8 769 192 192 (@block_merge g63 8 769 96 96 g63P8_769 g63P8_865) (@block_merge g63 8 961 96 96 g63P8_961 g63P8_1057)) (@block_merge g63 8 1153 192 172 (@block_merge g63 8 1153 96 96 g63P8_1153 g63P8_1249) (@block_merge g63 8 1345 32 140 g63P8_1345 (@block_merge g63 8 1377 96 44 g63P8_1377 g63P8_1473)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_6 : block g63 9 6 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_102 : block g63 9 102 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_198 : block g63 9 198 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_294 : block g63 9 294 18=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_312 : block g63 9 312 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_408 : block g63 9 408 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_504 : block g63 9 504 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_600 : block g63 9 600 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_696 : block g63 9 696 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_792 : block g63 9 792 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_888 : block g63 9 888 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_984 : block g63 9 984 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1080 : block g63 9 1080 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1176 : block g63 9 1176 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1272 : block g63 9 1272 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1368 : block g63 9 1368 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1464 : block g63 9 1464 35=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1499 : block g63 9 1499 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1595 : block g63 9 1595 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1691 : block g63 9 1691 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_1787 : block g63 9 1787 30=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 1817=true := (@block_merge g63 9 0 888 929 (@block_merge g63 9 0 312 576 (@block_merge g63 9 0 102 210 (@block_merge g63 9 0 6 96 g63P9_0 g63P9_6) (@block_merge g63 9 102 96 114 g63P9_102 (@block_merge g63 9 198 96 18 g63P9_198 g63P9_294))) (@block_merge g63 9 312 288 288 (@block_merge g63 9 312 96 192 g63P9_312 (@block_merge g63 9 408 96 96 g63P9_408 g63P9_504)) (@block_merge g63 9 600 96 192 g63P9_600 (@block_merge g63 9 696 96 96 g63P9_696 g63P9_792)))) (@block_merge g63 9 888 480 449 (@block_merge g63 9 888 192 288 (@block_merge g63 9 888 96 96 g63P9_888 g63P9_984) (@block_merge g63 9 1080 96 192 g63P9_1080 (@block_merge g63 9 1176 96 96 g63P9_1176 g63P9_1272))) (@block_merge g63 9 1368 227 222 (@block_merge g63 9 1368 96 131 g63P9_1368 (@block_merge g63 9 1464 35 96 g63P9_1464 g63P9_1499)) (@block_merge g63 9 1595 96 126 g63P9_1595 (@block_merge g63 9 1691 96 30 g63P9_1691 g63P9_1787)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_0 : block g63 10 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_4 : block g63 10 4 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_100 : block g63 10 100 28=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_128 : block g63 10 128 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_224 : block g63 10 224 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_320 : block g63 10 320 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P10_416 : block g63 10 416 7=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B10 : block g63 10 0 423=true := (@block_merge g63 10 0 128 295 (@block_merge g63 10 0 4 124 g63P10_0 (@block_merge g63 10 4 96 28 g63P10_4 g63P10_100)) (@block_merge g63 10 128 192 103 (@block_merge g63 10 128 96 96 g63P10_128 g63P10_224) (@block_merge g63 10 320 96 7 g63P10_320 g63P10_416)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P11_0 : block g63 11 0 28=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B11 : block g63 11 0 28=true := g63P11_0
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
theorem g63G : graphValid g63 (boundsBefore K2109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fullLower : Impossible true graph 12 instanceInputs.toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=12) (i:=0) (before_sound K2109 V2109) g63G g63T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_49219

open PEqualNP.Outside.L_meta_49219 in
theorem PEqualNP.Outside.L_meta_49219 : ∀ s : ℕ, s ≠ 14 → PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676744 * 2 ^ 32 + 4171810944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676744 * 2 ^ 32 + 4171810944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  rintro s width ⟨⟨gates,o⟩,fit,sz,correct⟩
  have legal : ∀ g ∈ gates, (g.op=PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op=PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op=PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      g.inputs.length≤2 := by
    intro g hg
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using fit g hg
  by_cases enough : 15 ≤ s
  · exact ⟨smallCircuit,witnessMonotone,show smallCircuit.size ≤ s from (by change 15 ≤ s; exact enough),witnessCorrect⟩
  have bound : gates.length ≤ s := sz
  obtain ⟨gs,out,mono,small,ok⟩ := replaceShort fullLower gates o (by omega) legal correct
  refine ⟨⟨gs,out⟩,?_,small.trans sz,ok⟩
  intro g hg
  simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using mono g hg
