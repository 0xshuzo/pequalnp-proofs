import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_54080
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
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def graph : Sig := 81086
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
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



def dom : Nat → Sig
  | 1 => 1
  | 3 => 67
  | 5 => 2053
  | 7 => 2247
  | 9 => 32777
  | 11 => 33099
  | 13 => 38925
  | 15 => 39375
  | 17 => 262161
  | 19 => 262739
  | 21 => 272405
  | 23 => 273111
  | 25 => 360473
  | 27 => 361307
  | 29 => 374813
  | 31 => 375775
  | 33 => 1048609
  | 35 => 1049699
  | 37 => 1067045
  | 39 => 1068263
  | 41 => 1212457
  | 43 => 1213803
  | 45 => 1234989
  | 47 => 1236463
  | 49 => 1835057
  | 51 => 1836659
  | 53 => 1861685
  | 55 => 1863415
  | 57 => 2064441
  | 59 => 2066299
  | 61 => 2095165
  | 63 => 2097151
  | _ => 0
def promiseX : List Sig := [2097088, 1986, 30852, 233736, 860688, 1721376]
def selected (m : Nat) : List (Nat × Sig) := (List.range 6).filterMap fun j =>
  if m.testBit j then some (j,promiseX.getD j zero &&& dom m) else none
def vars (m : Nat) := (selected m).map Prod.snd
def varsX (m : Nat) := vars m
def graphGoal (m : Nat) : Sig := 81086 &&& dom m
def subcube (z _o : Nat) := dom z
def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    (a,Fin.ofNat 512 ((hints >>> (10*i)) % 32),Fin.ofNat 512 ((hints >>> (10*i+5)) % 32))
def swapRows : Nat → Move
  | 1 => (4360,8720,1)
  | 2 => (131072,524288,2)
  | 3 => (32768,262144,3)
  | _ => (zero,zero,0)

def properB (T : Sig) := T != zero && T != one
theorem proper_of (T : Sig) (h : properB T = true) : proper T := by
  simpa only [properB,proper,Bool.and_eq_true,bne_iff_ne] using h
abbrev ColumnInfo := Nat × Nat × Nat × Nat × Nat
def chartGoal (m : Nat) : Sig := graphGoal m
def rawMask (m : Nat) (_c : ColumnInfo) := m
def clipped (d : Sig) (r : Row) : Row := if bit r d then r else 0
theorem clipped_rename (d a : Sig) (h : plainWord a = true) :
    rename (clipped d) a = a &&& d := by
  have p : bit 0 a = false := by simpa [plainWord] using h
  apply bit_ext
  intro r
  rw [bit_rename]
  cases hd : bit r d <;> simp [clipped, hd, bit, BitVec.getLsbD_and] at hd p ⊢ <;> simp_all [bit]
def colCheck (m : Nat) (c : ColumnInfo) (prior : Nat → Nat) : Bool :=
  let q := c.1
  let d := dom q
  bit 0 d && plainWord (graphGoal m) && ((graphGoal m &&& d) == graphGoal q) &&
    properB (graphGoal q) && (vars m).all (fun a => plainWord a && freeWord (vars q) (a &&& d)) &&
    decide (c.2.2.2.2 ≤ prior q)
theorem col_sound {u} {m : Nat} (c : ColumnInfo) (prior : Nat → Nat)
    (valid : ∀ q, Lower u (varsX q) (graphGoal q) (prior q))
    (ok : colCheck m c prior = true) : Slice u (varsX (rawMask m c)) (chartGoal m) (subcube c.1 c.2.1) c.2.2.2.2 := by
  simp only [colCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨base,plain⟩,val⟩,good⟩,raw⟩,le⟩
  let f := clipped (dom c.1)
  have obs : restrictRows f (observe (chartGoal m)) = observe (graphGoal c.1) := by
    exact (observe_rename f (chartGoal m)).symm.trans
      (congrArg observe ((clipped_rename (dom c.1) (graphGoal m) plain).trans val))
  refine ⟨f,vars c.1,?_,?_,?_,?_⟩
  · intro r
    change bit (clipped (dom c.1) r) (dom c.1) = true
    cases h : bit r (dom c.1) <;> simp [clipped,h,base]
  · intro a ha
    obtain ⟨h1,h2⟩ := raw a ha
    rw [←observe_rename]
    change Available u ((vars c.1).map observe) (observe (rename (clipped (dom c.1)) a))
    rw [clipped_rename _ _ h1]
    exact freeWord_ok h2
  · rw [obs]
    exact observe_proper (proper_of _ good)
  · rw [obs]
    exact fun p bank hr ha => le.trans (valid c.1 p bank hr ha)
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

def rawDecor (m : Nat) (p q : Nat → Bits) : List Decor :=
  (vars m).map (fun a => (a,pairSig (asRow p) (asRow q) a))
theorem raw_faithful (m) (p q : Nat → Bits) : ∀ a ∈ rawDecor m p q, faithful (asRow p) (asRow q) a := by
  intro a ha
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  rfl
def liftGoal (m : Nat) (v : Nat → Bits) := ofRows (asRow v) (graphGoal m)
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := (ofRows_bit _ _ _).symm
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

def wiresOf (g : Forest) : List Decor :=
  (selected g.mask).map fun (i,a) => (a,g.samples (9+i))
def wiresOK (g : Forest) := (wiresOf g).all fun a =>
  a.2 == pairSig (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a.1
theorem wires_faithful (g : Forest) (hw : wiresOK g = true) : ∀ a ∈ wiresOf g,
    faithful (asRow fun j => (g.samples j).1) (asRow fun j => (g.samples j).2) a := by
  exact fun a ha => beq_iff_eq.mp (List.all_eq_true.mp hw a ha)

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

theorem nodeVerified_sound (g : Forest) (k i : Nat) (hw : wiresOK g = true)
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
    apply decode_faithful _ _ _ _ _ (wires_faithful g hw) v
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
  wiresOK g && (
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 152) &&
  (chartSamples g.mask (fun j => (g.samples j).2) == 0) &&
  g.cols.all (fun c => colCheck g.mask c prior) &&
  g.autos.all (fun p => autoOK (targetOf g) (p.map swapRows)))

theorem forest_all (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior = true) (rows : checkedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  obtain ⟨hw,geometry⟩ := geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    apply nodeVerified_sound g 0 i hw (chart_pairs geometry.1.1.1 geometry.1.1.2)
      (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega)
    exact block_at (rows 0 hk) i (by omega) (by omega)
  | succ k ih =>
    intro hk i hi
    apply nodeVerified_sound g _ i hw (chart_pairs geometry.1.1.1 geometry.1.1.2)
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
def raw : List Sig := [~~~(2097088 : Sig), 1986, 30852, 233736, 860688, 1721376]
private def pts : List (Fin 6 × Fin 6) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]

private def pair (r : Row) : Fin 6 × Fin 6 := pts.getD r.val (0,0)
private def inp (a b : Fin 6) := List.ofFn fun k : Fin 6 => decide (k=a ∨ k=b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
private theorem raw_eval : ∀ r : Row, raw.map (bit r) = inp (pair r).1 (pair r).2 := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
private theorem graph_eval : ∀ r : Row, bit r graph = (4311358 : Nat).testBit (6 * min (pair r).1.val (pair r).2.val + max (pair r).1.val (pair r).2.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
private theorem eval_table (C : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : ∀ i j : Fin 6, C.eval (inp i j) = (4311358 : Nat).testBit (6*min i.val j.val+max i.val j.val)) :
    (execute C.gates raw).getD C.output zero = graph := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j,hj⟩
  change bit r ((execute C.gates raw).getD C.output zero) = bit r graph
  rw [← b_read, execute_bits _ _ _ (fun g hg => (hc g hg).1), raw_eval, graph_eval]
  exact hr _ _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
private theorem output_mem (C : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : ∀ i j : Fin 6, C.eval (inp i j) = (4311358 : Nat).testBit (6*min i.val j.val+max i.val j.val)) (u : Bool) :
    graph ∈ (execute C.gates raw).map (nrm u) := by
  have h := get_rep (u:=u) (execute C.gates raw) C.output
  rw [eval_table C hc hr] at h
  unfold Repr at h
  rw [nrm_id (show bit 0 graph = false by decide)] at h
  exact h.resolve_right (fun f => f (by unfold proper; decide))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
private theorem raw_counter : ∀ w ∈ raw, bit 11 w = true → bit 14 w = true := by
  have ok : raw.all (fun w => decide (bit 11 w = true → bit 14 w = true)) = true := by decide +kernel
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp ok w hw)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem noMonotone (C : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : ∀ i j : Fin 6, C.eval (inp i j) = (4311358 : Nat).testBit (6*min i.val j.val+max i.val j.val)) :
    ¬ (∀ g ∈ C.gates, g.op ≠ .not) := by
  intro hm
  have hom (g) (hg : g ∈ C.gates) : isNot g = false := by
    have hn := hm g hg
    cases eqop : g.op <;> simp_all only [isNot,eqop]
  obtain ⟨k,S,_,run,inc⟩ := extract (u:=false) C.gates raw hc (fun _ => hom) (show proper graph by unfold proper; decide) (output_mem C hc hr false)
  obtain ⟨w,hw,yes,no⟩ := mono_row_difference run rfl (r:=11) (s:=14) (by decide) (by decide)
  have rawmem : w ∈ raw := by simpa [nrm] using inc w hw
  exact Bool.noConfusion ((raw_counter w rawmem yes).symm.trans no)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem physical (C : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo C) (size : C.size ≤ 10)
    (hr : ∀ i j : Fin 6, C.eval (inp i j) = (4311358 : Nat).testBit (6*min i.val j.val+max i.val j.val)) :
    ∃ k S, k ≤ 9 ∧ Live true graph k S ∧ ∀ w ∈ S, w ∈ raw.map (nrm true) := by
  classical
  have hn := noMonotone C hc hr
  push Not at hn
  obtain ⟨g,hg,op⟩ := hn
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h)
      have bad := eq g hg
      simp [isNot,op] at bad
  obtain ⟨k,S,hk,run,inc⟩ := extract (u:=true) C.gates raw hc (by simp) (show proper graph by unfold proper; decide) (output_mem C hc hr true)
  change C.gates.length ≤ 10 at size
  exact ⟨k,S,by omega,run,inc⟩

def g25Y : Array (Bits × Bits) := #[((bitLimbs [0x70381c0e070381c0e,0x70381c0e070381c0e07]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0x70381c0e070381c0e,0x70381c0e070381c0e07]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),((bitLimbs [0x381c0e070381c0e070,0x381c0e070381c0e07038]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),(0x0,(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0xc0e070381c0e070381,0xc0e070381c0e070381c0]),(bitLimbs [0x249249249249249249,0x24924924924924924924])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xc0e070381c0e070381,0xc0e070381c0e070381c0]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),(0,0),(0,0),((bitLimbs [0xc7e3f1f8fc7e3f1f8f,0xc7e3f1f8fc7e3f1f8fc7]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0xf8fc7e3f1f8fc7e3f1,0xf8fc7e3f1f8fc7e3f1f8]),(bitLimbs [0x249249249249249249,0x24924924924924924924])),(0,0)]
def g25C : List ColumnInfo := []
def g25A : List (List Nat) := [[],[1,2,3]]
def g25D3 (j : Nat) := if j=0 then 0x7 else 0
def g25L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g25D3)
  | _ => emptyPacking
def g25I (_ _ : Nat) : Option (Nat × Nat) := none
def g25 : Forest := ⟨25,3,fun i => g25Y[i]?.getD (0,0),g25C,g25A,g25L,g25I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25P3_0 : block g25 3 0 1 = true := by decide +kernel
theorem g25B3 : block g25 3 0 1 = true := g25P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25T : checkedTables g25 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g25 0 0 0 = true)
  · exact (rfl : block g25 1 0 0 = true)
  · exact (rfl : block g25 2 0 0 = true)
  · exact g25B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g25G : graphValid g25 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low25 : Lower true (varsX 25) (graphGoal 25) 4 := lower_forest (g:=g25) (i:=0) (hints:=140840567570915) (before_sound [] baseKnown) g25G g25T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K25 := extendKnown [] 4 [(25,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V25 : Known true K25 := extend_ok (m:=25) baseKnown low25 (by decide +kernel)
def g35Y : Array (Bits × Bits) := #[((bitLimbs [0x3f1f8fc7e3f1f8fc7e,0x3f1f8fc7e3f1f8fc7e3f]),0x0),((bitLimbs [0xc0e070381c0e070381,0xc0e070381c0e070381c0]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0x381c0e070381c0e070,0x381c0e070381c0e07038]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),((bitLimbs [0xc0e070381c0e070381,0xc0e070381c0e070381c0]),0x0),(0x0,(bitLimbs [0x249249249249249249,0x24924924924924924924])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xc0e070381c0e070381,0xc0e070381c0e070381c0]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),((bitLimbs [0xc7e3f1f8fc7e3f1f8f,0xc7e3f1f8fc7e3f1f8fc7]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),(0,0),(0,0),(0,0),((bitLimbs [0xf8fc7e3f1f8fc7e3f1,0xf8fc7e3f1f8fc7e3f1f8]),(bitLimbs [0x249249249249249249,0x24924924924924924924]))]
def g35C : List ColumnInfo := []
def g35A : List (List Nat) := [[]]
def g35D3 (j : Nat) := if j=0 then 0x7 else 0
def g35L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g35D3)
  | _ => emptyPacking
def g35I (_ _ : Nat) : Option (Nat × Nat) := none
def g35 : Forest := ⟨35,3,fun i => g35Y[i]?.getD (0,0),g35C,g35A,g35L,g35I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g35P3_0 : block g35 3 0 1 = true := by decide +kernel
theorem g35B3 : block g35 3 0 1 = true := g35P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g35T : checkedTables g35 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g35 0 0 0 = true)
  · exact (rfl : block g35 1 0 0 = true)
  · exact (rfl : block g35 2 0 0 = true)
  · exact g35B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g35G : graphValid g35 (boundsBefore K25) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low35 : Lower true (varsX 35) (graphGoal 35) 4 := lower_forest (g:=g35) (i:=0) (hints:=180143985094852801) (before_sound K25 V25) g35G g35T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K35 := extendKnown K25 4 [(35,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V35 : Known true K35 := extend_ok (m:=35) V25 low35 (by decide +kernel)
def g37Y : Array (Bits × Bits) := #[((bitLimbs [0xf8fc7e3f1f8fc7e3f1,0xf8fc7e3f1f8fc7e3f1f8]),0x0),((bitLimbs [0xc7e3f1f8fc7e3f1f8f,0xc7e3f1f8fc7e3f1f8fc7]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0x381c0e070381c0e070,0x381c0e070381c0e07038]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),((bitLimbs [0xc0e070381c0e070381,0xc0e070381c0e070381c0]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),(0x0,(bitLimbs [0x249249249249249249,0x24924924924924924924])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xc0e070381c0e070381,0xc0e070381c0e070381c0]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),(0,0),((bitLimbs [0xc7e3f1f8fc7e3f1f8f,0xc7e3f1f8fc7e3f1f8fc7]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),(0,0),(0,0),((bitLimbs [0x381c0e070381c0e070,0x381c0e070381c0e07038]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6]))]
def g37C : List ColumnInfo := []
def g37A : List (List Nat) := [[]]
def g37D1 (j : Nat) := if j=0 then 0x3110 else 0
def g37D2 (j : Nat) := if j=0 then 0x7 else 0
def g37H2 (j : Nat) := if j=0 then 0xe else 0
def g37L : Nat → Packing
  | 1 => (1,1,1,0,0,0,0,g37D1)
  | 2 => (1,0,1,0,0,0,0,g37D2)
  | _ => emptyPacking
def g37I : Nat → Nat → Option (Nat × Nat)
  | 2 => lookupWord 1 2 0 4 0 0 g37H2
  | _ => fun _ => none
def g37 : Forest := ⟨37,2,fun i => g37Y[i]?.getD (0,0),g37C,g37A,g37L,g37I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g37P1_0 : block g37 1 0 1 = true := by decide +kernel
theorem g37B1 : block g37 1 0 1 = true := g37P1_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g37P2_0 : block g37 2 0 1 = true := by decide +kernel
theorem g37B2 : block g37 2 0 1 = true := g37P2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g37T : checkedTables g37 2 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g37 0 0 0 = true)
  · exact g37B1
  · exact g37B2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g37G : graphValid g37 (boundsBefore K35) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low37 : Lower true (varsX 37) (graphGoal 37) 3 := lower_forest (g:=g37) (i:=0) (hints:=180143985161929349) (before_sound K35 V35) g37G g37T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K37 := extendKnown K35 3 [(37,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V37 : Known true K37 := extend_ok (m:=37) V35 low37 (by decide +kernel)
def g27Y : Array (Bits × Bits) := #[((bitLimbs [0xff000fff000fff000f,0xff000fff000fff000fff]),(bitLimbs [0x186186186186186186,0x18618618618618618618])),((bitLimbs [0xc0000fc0000fc0000f,0xc0000fc0000fc0000fc0]),(bitLimbs [0xb2cb2cb2cb2cb2cb2c,0xb2cb2cb2cb2cb2cb2cb2])),((bitLimbs [0x3f00003f00003f0,0x3f00003f00003f000]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),(0x0,(bitLimbs [0x1c71c71c71c71c71c7,0x1c71c71c71c71c71c71c])),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0x208208208208208208,0x20820820820820820820])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0xbefbefbefbefbefbef,0xbefbefbefbefbefbefbe])),((bitLimbs [0x3f00003f00003f0000,0x3f00003f00003f00003f]),(bitLimbs [0x8e38e38e38e38e38e3,0x8e38e38e38e38e38e38e])),(0,0),((bitLimbs [0xc0fc0fc0fc0fc0fc0f,0xc0fc0fc0fc0fc0fc0fc0]),(bitLimbs [0x145145145145145145,0x14514514514514514514])),((bitLimbs [0xfff000fff000fff0,0xfff000fff000fff000]),(bitLimbs [0x28a28a28a28a28a28a,0x28a28a28a28a28a28a28])),(0,0)]
def g27C : List ColumnInfo := [(25,0,25,0,4)]
def g27A : List (List Nat) := [[],[1,2,3]]
def g27D4 (j : Nat) := if j=0 then 0x1f else 0
def g27L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g27D4)
  | _ => emptyPacking
def g27I (_ _ : Nat) : Option (Nat × Nat) := none
def g27 : Forest := ⟨27,4,fun i => g27Y[i]?.getD (0,0),g27C,g27A,g27L,g27I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P4_0 : block g27 4 0 1 = true := by decide +kernel
theorem g27B4 : block g27 4 0 1 = true := g27P4_0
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
theorem g27G : graphValid g27 (boundsBefore K37) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low27 : Lower true (varsX 27) (graphGoal 27) 5 := lower_forest (g:=g27) (i:=0) (hints:=140840567603393) (before_sound K37 V37) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K37 5 [(27,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V37 low27 (by decide +kernel)
def g29Y : Array (Bits × Bits) := #[((bitLimbs [0xc0e38e071c7038e381,0xc71c0e38e071c7038e38]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0xf8038fc01c7e00e3f0,0x71f8038fc01c7e00e3f]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),((bitLimbs [0xfc7007e3803f1c01,0xf8e00fc7007e3803f1c0]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0xff8007fc003fe001,0xff000ff8007fc003fe00]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0x70000380001c0000e,0x70000380001c0000]),(bitLimbs [0x249249249249249249,0x24924924924924924924])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0x7ff803ffc01ffe00f,0xff007ff803ffc01ffe00]),(bitLimbs [0xb6db6db6db6db6db6d,0xb6db6db6db6db6db6db6])),(0,0),((bitLimbs [0x38ff81c7fc0e3fe071,0xff038ff81c7fc0e3fe07]),0),((bitLimbs [0xc71c0e38e071c7038e,0x381c71c0e38e071c7038]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0x7e0703f0381f81c0f,0xc0e07e0703f0381f81c0]),(bitLimbs [0x249249249249249249,0x24924924924924924924])),(0,0)]
def g29C : List ColumnInfo := [(25,0,25,0,4)]
def g29A : List (List Nat) := [[],[1,2,3]]
def g29D4 (j : Nat) := if j=0 then 0x1f else 0
def g29L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g29D4)
  | _ => emptyPacking
def g29I (_ _ : Nat) : Option (Nat × Nat) := none
def g29 : Forest := ⟨29,4,fun i => g29Y[i]?.getD (0,0),g29C,g29A,g29L,g29I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g29P4_0 : block g29 4 0 1 = true := by decide +kernel
theorem g29B4 : block g29 4 0 1 = true := g29P4_0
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
theorem g29G : graphValid g29 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low29 : Lower true (varsX 29) (graphGoal 29) 5 := lower_forest (g:=g29) (i:=0) (hints:=140840634679779) (before_sound K27 V27) g29G g29T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K29 := extendKnown K27 5 [(29,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V29 : Known true K29 := extend_ok (m:=29) V27 low29 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((bitLimbs [0xff0ff0ff0ff0ff0ff,0xff0ff0ff0ff0ff0ff0f]),0x0),((bitLimbs [0xf0fff0f0fff0f0fff0,0xf0fff0f0fff0f0fff0f0]),(bitLimbs [0x666666666666666666,0x66666666666666666666])),((bitLimbs [0xff0000ff0000ff,0xff0000ff0000ff00]),(bitLimbs [0xeeeeeeeeeeeeeeeeee,0xeeeeeeeeeeeeeeeeeeee])),((bitLimbs [0xff0000ff0000ff00,0xff0000ff0000ff0000]),(bitLimbs [0x444444444444444444,0x44444444444444444444])),(0x0,(bitLimbs [0x888888888888888888,0x88888888888888888888])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfff000fff000fff0,0xfff000fff000fff000]),(bitLimbs [0xeeeeeeeeeeeeeeeeee,0xeeeeeeeeeeeeeeeeeeee])),((bitLimbs [0xf0ff00f0ff00f0ff0,0xf0ff00f0ff00f0ff00f]),(bitLimbs [0x222222222222222222,0x22222222222222222222])),((bitLimbs [0xf0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0]),(bitLimbs [0x444444444444444444,0x44444444444444444444])),(0,0),(0,0),((bitLimbs [0xf0f000f0f000f0f,0xf0f000f0f000f0f00]),(bitLimbs [0xcccccccccccccccccc,0xcccccccccccccccccccc]))]
def g39C : List ColumnInfo := [(35,0,35,0,4),(37,0,37,0,3)]
def g39A : List (List Nat) := [[]]
private def g39D3Pg0 : Array Nat := #[0x334c830d9300c2b50a10,0xb541cc334ca30ad420c,0xc734c931bb404c6b50b3,0x6ca8f1202b50b31cd32c,0x40000a0c57ed982a48,0x20000]
def g39D3 := limbs80 #[g39D3Pg0]
private def g39D4Pg0 : Array Nat := #[0x87d30f861f843e886d32,0xa202007f31fa63fcc3f1,0x8001409040603864a111,0x40804040]
def g39D4 := limbs80 #[g39D4Pg0]
private def g39H4Pg0 : Array Nat := #[0x34000000000000a600,0x319,0xf20000000000000000,0xb10000,0xba0000000000000000,0x2800000000,0xb7f5,0x0,0x7000000000]
def g39H4 := limbs80 #[g39H4Pg0]
def g39D5 (j : Nat) := if j=0 then 0x82f else 0
private def g39H5Pg0 : Array Nat := #[0x100b6000000000087,0x7800520000000000f0,0x0,0x0,0x540000000000000000,0x0,0x0,0x332500000000000000]
def g39H5 := limbs80 #[g39H5Pg0]
def g39L : Nat → Packing
  | 3 => (11,2,1,0,0,7,0,g39D3)
  | 4 => (9,1,1,0,0,7,0,g39D4)
  | 5 => (1,0,1,0,0,0,0,g39D5)
  | _ => emptyPacking
def g39I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 2 97 0 8 4 0 g39H4
  | 5 => lookupWord 2 79 0 8 4 0 g39H5
  | _ => fun _ => none
def g39 : Forest := ⟨39,5,fun i => g39Y[i]?.getD (0,0),g39C,g39A,g39L,g39I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P3_0 : block g39 3 0 11 = true := by decide +kernel
theorem g39B3 : block g39 3 0 11 = true := g39P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P4_0 : block g39 4 0 9 = true := by decide +kernel
theorem g39B4 : block g39 4 0 9 = true := g39P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P5_0 : block g39 5 0 1 = true := by decide +kernel
theorem g39B5 : block g39 5 0 1 = true := g39P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39T : checkedTables g39 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g39 0 0 0 = true)
  · exact (rfl : block g39 1 0 0 = true)
  · exact (rfl : block g39 2 0 0 = true)
  · exact g39B3
  · exact g39B4
  · exact g39B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39G : graphValid g39 (boundsBefore K29) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 6 := lower_forest (g:=g39) (i:=0) (hints:=180143985161961665) (before_sound K29 V29) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K29 6 [(39,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V29 low39 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((bitLimbs [0xff03ffff03ffff03ff,0xff03ffff03ffff03ffff]),(bitLimbs [0x186186186186186186,0x18618618618618618618])),((bitLimbs [0xc0fc0fc0fc0fc0fc0f,0xc0fc0fc0fc0fc0fc0fc0]),(bitLimbs [0x8a28a28a28a28a28a2,0x8a28a28a28a28a28a28a])),((bitLimbs [0x3f00003f00003f0,0x3f00003f00003f000]),(bitLimbs [0xaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa])),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0xc30c30c30c30c30c3,0xc30c30c30c30c30c30c])),(0x0,(bitLimbs [0x30c30c30c30c30c30c,0x30c30c30c30c30c30c30])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0xbefbefbefbefbefbef,0xbefbefbefbefbefbefbe])),((bitLimbs [0x3ffc003ffc003ffc00,0x3ffc003ffc003ffc003f]),(bitLimbs [0x861861861861861861,0x86186186186186186186])),(0,0),((bitLimbs [0xc0000fc0000fc0000f,0xc0000fc0000fc0000fc0]),(bitLimbs [0x1c71c71c71c71c71c7,0x1c71c71c71c71c71c71c])),(0,0),((bitLimbs [0xfff000fff000fff0,0xfff000fff000fff000]),(bitLimbs [0x30c30c30c30c30c30c,0x30c30c30c30c30c30c30]))]
def g43C : List ColumnInfo := [(35,0,35,0,4)]
def g43A : List (List Nat) := [[]]
def g43D4 (j : Nat) := if j=0 then 0x1f else 0
def g43L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g43D4)
  | _ => emptyPacking
def g43I (_ _ : Nat) : Option (Nat × Nat) := none
def g43 : Forest := ⟨43,4,fun i => g43Y[i]?.getD (0,0),g43C,g43A,g43L,g43I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g43P4_0 : block g43 4 0 1 = true := by decide +kernel
theorem g43B4 : block g43 4 0 1 = true := g43P4_0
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
theorem g43G : graphValid g43 (boundsBefore K39) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=180144088174067905) (before_sound K39 V39) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K39 5 [(43,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V39 low43 (by decide +kernel)
def g45Y : Array (Bits × Bits) := #[((bitLimbs [0x1fffc00fffe007fff,0x3fff801fffc00fffe0]),(bitLimbs [0x18c6318c6318c6318c,0x6318c6318c6318c6318c])),((bitLimbs [0xc1f07fe0f83ff07c1f,0xf83e0ffc1f07fe0f83ff]),(bitLimbs [0x8c6318c6318c6318c6,0x318c6318c6318c6318c6])),((bitLimbs [0x3e0f801f07c00f83e0,0x7c1f003e0f801f07c00]),(bitLimbs [0xad6b5ad6b5ad6b5ad6,0xb5ad6b5ad6b5ad6b5ad6])),((bitLimbs [0x3ff0001ff8000ffc00,0x7fe0003ff0001ff8000]),(bitLimbs [0x8c6318c6318c6318c6,0x318c6318c6318c6318c6])),(0x0,(bitLimbs [0x318c6318c6318c6318,0xc6318c6318c6318c6318])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0x3ff0001ff8000ffc00,0x7fe0003ff0001ff8000]),(bitLimbs [0xbdef7bdef7bdef7bde,0xf7bdef7bdef7bdef7bde])),(0,0),((bitLimbs [0xfff003fff801fffc00,0xfffe007fff003fff801f]),(bitLimbs [0x842108421084210842,0x10842108421084210842])),((bitLimbs [0x3e007c1f003e0f801f,0x7c00f83e007c1f003e0]),(bitLimbs [0x18c6318c6318c6318c,0x6318c6318c6318c6318c])),(0,0),((bitLimbs [0xf800007c00003e0,0x1f00000f800007c00]),(bitLimbs [0xb5ad6b5ad6b5ad6b5a,0xd6b5ad6b5ad6b5ad6b5a]))]
def g45C : List ColumnInfo := []
def g45A : List (List Nat) := [[]]
def g45D3 (j : Nat) := if j=0 then 0xf else 0
def g45L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g45D3)
  | _ => emptyPacking
def g45I (_ _ : Nat) : Option (Nat × Nat) := none
def g45 : Forest := ⟨45,3,fun i => g45Y[i]?.getD (0,0),g45C,g45A,g45L,g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P3_0 : block g45 3 0 1 = true := by decide +kernel
theorem g45B3 : block g45 3 0 1 = true := g45P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact g45B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (graphGoal 45) 4 := lower_forest (g:=g45) (i:=0) (hints:=180144088241144291) (before_sound K43 V43) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K43 4 [(45,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V43 low45 (by decide +kernel)
def g51Y : Array (Bits × Bits) := #[((bitLimbs [0x3f03f03f03f03f03f0,0x3f03f03f03f03f03f03f]),(bitLimbs [0x145145145145145145,0x14514514514514514514])),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0x9a69a69a69a69a69a6,0x9a69a69a69a69a69a69a])),((bitLimbs [0xc003ffc003ffc003ff,0xc003ffc003ffc003ffc0]),(bitLimbs [0xa28a28a28a28a28a28,0xa28a28a28a28a28a28a2])),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0x41041041041041041,0x4104104104104104104])),(0x0,(bitLimbs [0x38e38e38e38e38e38e,0x38e38e38e38e38e38e38])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0xbefbefbefbefbefbef,0xbefbefbefbefbefbefbe])),((bitLimbs [0x3ffc003ffc003ffc00,0x3ffc003ffc003ffc003f]),(bitLimbs [0x861861861861861861,0x86186186186186186186])),(0,0),(0,0),((bitLimbs [0xc0000fc0000fc0000f,0xc0000fc0000fc0000fc0]),(bitLimbs [0x1c71c71c71c71c71c7,0x1c71c71c71c71c71c71c])),((bitLimbs [0xfff000fff000fff0,0xfff000fff000fff000]),(bitLimbs [0x30c30c30c30c30c30c,0x30c30c30c30c30c30c30]))]
def g51C : List ColumnInfo := [(35,0,35,0,4)]
def g51A : List (List Nat) := [[]]
def g51D4 (j : Nat) := if j=0 then 0x1f else 0
def g51L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g51D4)
  | _ => emptyPacking
def g51I (_ _ : Nat) : Option (Nat × Nat) := none
def g51 : Forest := ⟨51,4,fun i => g51Y[i]?.getD (0,0),g51C,g51A,g51L,g51I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51P4_0 : block g51 4 0 1 = true := by decide +kernel
theorem g51B4 : block g51 4 0 1 = true := g51P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51T : checkedTables g51 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g51 0 0 0 = true)
  · exact (rfl : block g51 1 0 0 = true)
  · exact (rfl : block g51 2 0 0 = true)
  · exact (rfl : block g51 3 0 0 = true)
  · exact g51B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51G : graphValid g51 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low51 : Lower true (varsX 51) (graphGoal 51) 5 := lower_forest (g:=g51) (i:=0) (hints:=180284722583208129) (before_sound K45 V45) g51G g51T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K51 := extendKnown K45 5 [(51,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V51 : Known true K51 := extend_ok (m:=51) V45 low51 (by decide +kernel)
def g53Y : Array (Bits × Bits) := #[((bitLimbs [0x3fff801fffc00fffe0,0x7fff003fff801fffc00]),(bitLimbs [0x108421084210842108,0x42108421084210842108])),((bitLimbs [0xc1f003e0f801f07c00,0xf83e007c1f003e0f801f]),(bitLimbs [0x9ce739ce739ce739ce,0x739ce739ce739ce739ce])),((bitLimbs [0x3e0ffc1f07fe0f83ff,0x7c1ff83e0ffc1f07fe0]),(bitLimbs [0xa5294a5294a5294a52,0x94a5294a5294a5294a52])),((bitLimbs [0x3ff0001ff8000ffc00,0x7fe0003ff0001ff8000]),(bitLimbs [0x842108421084210842,0x10842108421084210842])),(0x0,(bitLimbs [0x39ce739ce739ce739c,0xe739ce739ce739ce739c])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0x3ff0001ff8000ffc00,0x7fe0003ff0001ff8000]),(bitLimbs [0xbdef7bdef7bdef7bde,0xf7bdef7bdef7bdef7bde])),(0,0),((bitLimbs [0xfff003fff801fffc00,0xfffe007fff003fff801f]),(bitLimbs [0x842108421084210842,0x10842108421084210842])),(0,0),((bitLimbs [0x3e007c1f003e0f801f,0x7c00f83e007c1f003e0]),(bitLimbs [0x18c6318c6318c6318c,0x6318c6318c6318c6318c])),((bitLimbs [0xf800007c00003e0,0x1f00000f800007c00]),(bitLimbs [0xb5ad6b5ad6b5ad6b5a,0xd6b5ad6b5ad6b5ad6b5a]))]
def g53C : List ColumnInfo := []
def g53A : List (List Nat) := [[]]
def g53D3 (j : Nat) := if j=0 then 0xf else 0
def g53L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g53D3)
  | _ => emptyPacking
def g53I (_ _ : Nat) : Option (Nat × Nat) := none
def g53 : Forest := ⟨53,3,fun i => g53Y[i]?.getD (0,0),g53C,g53A,g53L,g53I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P3_0 : block g53 3 0 1 = true := by decide +kernel
theorem g53B3 : block g53 3 0 1 = true := g53P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53T : checkedTables g53 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g53 0 0 0 = true)
  · exact (rfl : block g53 1 0 0 = true)
  · exact (rfl : block g53 2 0 0 = true)
  · exact g53B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53G : graphValid g53 (boundsBefore K51) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low53 : Lower true (varsX 53) (graphGoal 53) 4 := lower_forest (g:=g53) (i:=0) (hints:=180284722650284612) (before_sound K51 V51) g53G g53T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K53 := extendKnown K51 4 [(53,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V53 : Known true K53 := extend_ok (m:=53) V51 low53 (by decide +kernel)
def g57Y : Array (Bits × Bits) := #[((bitLimbs [0x3f03f03f03f03f03f0,0x3f03f03f03f03f03f03f]),(bitLimbs [0x965965965965965965,0x96596596596596596596])),((bitLimbs [0x3f00003f00003f0000,0x3f00003f00003f00003f]),(bitLimbs [0x9a69a69a69a69a69a6,0x9a69a69a69a69a69a69a])),((bitLimbs [0xc003ffc003ffc003ff,0xc003ffc003ffc003ffc0]),(bitLimbs [0xa28a28a28a28a28a28,0xa28a28a28a28a28a28a2])),(0x0,(bitLimbs [0x820820820820820820,0x82082082082082082082])),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0x3cf3cf3cf3cf3cf3cf,0x3cf3cf3cf3cf3cf3cf3c])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfc0000fc0000fc00,0xfc0000fc0000fc0000]),(bitLimbs [0xbefbefbefbefbefbef,0xbefbefbefbefbefbefbe])),(0,0),(0,0),((bitLimbs [0x3ffc003ffc003ffc00,0x3ffc003ffc003ffc003f]),(bitLimbs [0x861861861861861861,0x86186186186186186186])),((bitLimbs [0xc0fc0fc0fc0fc0fc0f,0xc0fc0fc0fc0fc0fc0fc0]),(bitLimbs [0x186186186186186186,0x18618618618618618618])),((bitLimbs [0x3f00003f00003f0,0x3f00003f00003f000]),(bitLimbs [0x34d34d34d34d34d34d,0x34d34d34d34d34d34d34]))]
def g57C : List ColumnInfo := [(25,0,25,0,4)]
def g57A : List (List Nat) := [[],[1,2,3]]
def g57D4 (j : Nat) := if j=0 then 0x1f else 0
def g57L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g57D4)
  | _ => emptyPacking
def g57I (_ _ : Nat) : Option (Nat × Nat) := none
def g57 : Forest := ⟨57,4,fun i => g57Y[i]?.getD (0,0),g57C,g57A,g57L,g57I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57P4_0 : block g57 4 0 1 = true := by decide +kernel
theorem g57B4 : block g57 4 0 1 = true := g57P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57T : checkedTables g57 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g57 0 0 0 = true)
  · exact (rfl : block g57 1 0 0 = true)
  · exact (rfl : block g57 2 0 0 = true)
  · exact (rfl : block g57 3 0 0 = true)
  · exact g57B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g57G : graphValid g57 (boundsBefore K53) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low57 : Lower true (varsX 57) (graphGoal 57) 5 := lower_forest (g:=g57) (i:=0) (hints:=180284825662390755) (before_sound K53 V53) g57G g57T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K57 := extendKnown K53 5 [(57,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V57 : Known true K57 := extend_ok (m:=57) V53 low57 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((bitLimbs [0xc0fff03f03f03f03ff,0xc0fc0fc0fc0fff03f03f]),(bitLimbs [0x186186186186186186,0x18618618618618618618])),((bitLimbs [0xfff03ffc000003ff,0xc0fff000000fff03ffc0]),(bitLimbs [0xb2cb2cb2cb2cb2cb2c,0xb2cb2cb2cb2cb2cb2cb2])),((bitLimbs [0xff03ffc000003ffc0f,0xff000000fff03ffc0000]),(bitLimbs [0x924924924924924924,0x92492492492492492492])),((bitLimbs [0xfffc000000003ffff0,0xffffc0000000]),(bitLimbs [0x1c71c71c71c71c71c7,0x1c71c71c71c71c71c71c])),((bitLimbs [0xfc00000,0x3f000000000000]),(bitLimbs [0x208208208208208208,0x20820820820820820820])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfffff000000fffffff,0xc000003fffffff000000]),(bitLimbs [0xbefbefbefbefbefbef,0xbefbefbefbefbefbefbe])),((bitLimbs [0x3f00003f000000f,0xc0000fc000003f00003f]),(bitLimbs [0x8e38e38e38e38e38e3,0x8e38e38e38e38e38e38e])),((bitLimbs [0xfffff000fc003fffff,0xc003f000ffffff000fc0]),0),((bitLimbs [0x3f00003f000fc0fc00,0xfc003f03f00003f000]),(bitLimbs [0x145145145145145145,0x14514514514514514514])),((bitLimbs [0xc0000fc0000fff0000,0x3f00003ffc0000fc0000]),(bitLimbs [0x28a28a28a28a28a28a,0x28a28a28a28a28a28a28])),(0,0)]
def g31C : List ColumnInfo := [(27,0,27,0,5)]
def g31A : List (List Nat) := [[],[1,2,3]]
def g31D5 (j : Nat) := if j=0 then 0x3f else 0
def g31L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g31D5)
  | _ => emptyPacking
def g31I (_ _ : Nat) : Option (Nat × Nat) := none
def g31 : Forest := ⟨31,5,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 1 = true := by decide +kernel
theorem g31B5 : block g31 5 0 1 = true := g31P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : checkedTables g31 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g31 0 0 0 = true)
  · exact (rfl : block g31 1 0 0 = true)
  · exact (rfl : block g31 2 0 0 = true)
  · exact (rfl : block g31 3 0 0 = true)
  · exact (rfl : block g31 4 0 0 = true)
  · exact g31B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K57) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 6 := lower_forest (g:=g31) (i:=0) (hints:=140840634712257) (before_sound K57 V57) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K57 6 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V57 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((bitLimbs [0x7ffffc07f01fc07ff,0xffc07f01fc07ffffc07f]),(bitLimbs [0x83060c183060c18306,0xc183060c183060c1830])),((bitLimbs [0xfff01fff8001fffff0,0x1fff8001fffff01fff80]),(bitLimbs [0xd1a3468d1a3468d1a3,0x468d1a3468d1a3468d1a])),((bitLimbs [0x7ffe00000fe0007ff,0xe00000fe0007ffe00000]),(bitLimbs [0xd5ab56ad5ab56ad5ab,0x56ad5ab56ad5ab56ad5a])),((bitLimbs [0xf800000000fffff800,0xfffff800000000]),(bitLimbs [0xe1c3870e1c3870e1c3,0x870e1c3870e1c3870e1c])),(0x0,(bitLimbs [0x60c183060c183060c,0x183060c183060c183060])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfff0000000fffffff0,0xfffffff0000000]),(bitLimbs [0xf7efdfbf7efdfbf7ef,0xdfbf7efdfbf7efdfbf7e])),((bitLimbs [0xfff000007f0003fff0,0x7f0003fff000007f]),(bitLimbs [0x3060c183060c183060,0xc183060c183060c18306])),((bitLimbs [0x7f0003f80fffc07f0,0x3f80fffc07f0003f80]),(bitLimbs [0x408102040810204081,0x2040810204081020408])),((bitLimbs [0x1fc000fe000000,0x1fc000fe0000001fc000]),(bitLimbs [0xa3468d1a3468d1a346,0x8d1a3468d1a3468d1a34])),(0,0),((bitLimbs [0xf80fe000000003f80f,0xe000000003f80fe00000]),(bitLimbs [0x468d1a3468d1a3468d,0x1a3468d1a3468d1a3468]))]
def g47C : List ColumnInfo := [(39,0,39,0,6)]
def g47A : List (List Nat) := [[]]
def g47D6 (j : Nat) := if j=0 then 0x3f else 0
def g47L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g47D6)
  | _ => emptyPacking
def g47I (_ _ : Nat) : Option (Nat × Nat) := none
def g47 : Forest := ⟨47,6,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 1 = true := by decide +kernel
theorem g47B6 : block g47 6 0 1 = true := g47P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact (rfl : block g47 4 0 0 = true)
  · exact (rfl : block g47 5 0 0 = true)
  · exact g47B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 7 := lower_forest (g:=g47) (i:=0) (hints:=180144088241176769) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 7 [(47,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[((bitLimbs [0x7ffe0007ffffc07ff,0xe0007ffffc07ffe0007f]),(bitLimbs [0x224489122448912244,0x89122448912244891224])),((bitLimbs [0xfff0003f8001fffff0,0x3f8001fffff0003f80]),(bitLimbs [0xd3a74e9d3a74e9d3a7,0x4e9d3a74e9d3a74e9d3a])),((bitLimbs [0x7ffffc000fe0007ff,0xffc000fe0007ffffc000]),(bitLimbs [0x54a952a54a952a54a9,0x52a54a952a54a952a54a])),((bitLimbs [0xf800000000fffff800,0xfffff800000000]),(bitLimbs [0x60c183060c183060c1,0x83060c183060c183060c])),(0x0,(bitLimbs [0x870e1c3870e1c3870e,0x1c3870e1c3870e1c3870])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfff0000000fffffff0,0xfffffff0000000]),(bitLimbs [0xf7efdfbf7efdfbf7ef,0xdfbf7efdfbf7efdfbf7e])),((bitLimbs [0xfff000007f0003fff0,0x7f0003fff000007f]),(bitLimbs [0x3060c183060c183060,0xc183060c183060c18306])),((bitLimbs [0x7f0003f80fffc07f0,0x3f80fffc07f0003f80]),(bitLimbs [0x408102040810204081,0x2040810204081020408])),(0,0),((bitLimbs [0x1fc000fe000000,0x1fc000fe0000001fc000]),(bitLimbs [0xa3468d1a3468d1a346,0x8d1a3468d1a3468d1a34])),((bitLimbs [0xf80fe000000003f80f,0xe000000003f80fe00000]),(bitLimbs [0x468d1a3468d1a3468d,0x1a3468d1a3468d1a3468]))]
def g55C : List ColumnInfo := [(39,0,39,0,6)]
def g55A : List (List Nat) := [[]]
def g55D6 (j : Nat) := if j=0 then 0x3f else 0
def g55L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g55D6)
  | _ => emptyPacking
def g55I (_ _ : Nat) : Option (Nat × Nat) := none
def g55 : Forest := ⟨55,6,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 1 = true := by decide +kernel
theorem g55B6 : block g55 6 0 1 = true := g55P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact (rfl : block g55 4 0 0 = true)
  · exact (rfl : block g55 5 0 0 = true)
  · exact g55B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 7 := lower_forest (g:=g55) (i:=0) (hints:=180284722650316993) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 7 [(55,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((bitLimbs [0xff803ffff00003fe,0xffffc0000ff803ffff]),(bitLimbs [0xb85c2e170b85c2e170,0xb85c2e170b85c2e170b8])),((bitLimbs [0xff00003fe00007fc00,0xff80001ff00003fe00]),(bitLimbs [0xd269349a4d269349a4,0xd269349a4d269349a4d2])),((bitLimbs [0xffffc000000003ff,0xff000000000ffffc0000]),(bitLimbs [0x128944a25128944a25,0x128944a25128944a2512])),((bitLimbs [0xff000000000007fc00,0x1ff000000000]),(bitLimbs [0x1c0e070381c0e07038,0x1c0e070381c0e070381c])),((bitLimbs [0xff80000,0x3fe00000000000]),(bitLimbs [0xe0f0783c1e0f0783c1,0xe0f0783c1e0f0783c1e0])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xff000000000ffffc00,0x3ffff000000000]),(bitLimbs [0xfeff7fbfdfeff7fbfd,0xfeff7fbfdfeff7fbfdfe])),((bitLimbs [0xff0000001ff007fc00,0x7fc01ff0000001ff]),(bitLimbs [0xe070381c0e070381c,0xe070381c0e070381c0e])),(0,0),((bitLimbs [0x3fe00ff80000,0xff803fe0000003fe00]),(bitLimbs [0x341a0d068341a0d068,0x341a0d068341a0d06834])),((bitLimbs [0x7fc0000ff80001,0xff00003fe00007fc0000]),(bitLimbs [0xc86432190c86432190,0xc86432190c86432190c8])),((bitLimbs [0xffff8000000007fffe,0x1ffff8000000]),(bitLimbs [0xa0d068341a0d068341,0xa0d068341a0d068341a0]))]
def g59C : List ColumnInfo := [(27,0,27,0,5),(43,0,43,0,5),(51,0,51,0,5),(57,0,57,0,5),(25,0,25,0,4),(35,0,35,0,4)]
def g59A : List (List Nat) := [[],[1,2,3]]
private def g59D1Pg0 : Array Nat := #[0x10600ddb855093188210,0xc3006edc2a8690c81]
def g59D1 := limbs80 #[g59D1Pg0]
private def g59D2Pg0 : Array Nat := #[0x88210b03855093188210,0x50d2190220c837650931,0xc837650d2190220b0385,0x930c0]
def g59D2 := limbs80 #[g59D2Pg0]
def g59H2 (j : Nat) := if j=0 then 0xd else 0
private def g59D3Pg0 : Array Nat := #[0x26310421e05093188210,0x30852b7550a2084269bb,0x9dd54348610b42e9b024,0x8640883c0a1a43204414,0x20a36eaa1c81104e3764,0xbaa8690c41705cf60486,0x2851060f6550931882a3,0x185d954348640b12e7b0,0x6090c0c02d0b8ec0a148,0x9d2213c6cc15243c]
def g59D3 := limbs80 #[g59D3Pg0]
def g59H3 (j : Nat) := if j=0 then 0x2e001281d800008000 else 0
private def g59D4Pg0 : Array Nat := #[0xbc18121443a94288110,0x10cbd494244367524851,0x210f44c620843d131482,0x8610d954921843a94288,0x48610f8d8121843e0604,0x550a10e955121843a543,0x6048520e650e404823f6,0x7514c520d9d4521482e8,0x2f5450920ba181424835,0x3e12150220c7d5143483,0x83994390220f84864088,0x883e06048620d9545218,0x1883c54348620f8d8121,0x318838d424c620f154d2,0x1428832d5450a2097d95,0x4d42883ab6050a20ea18,0xd49215025f6550e20e35,0xbd4942502b86050940d9,0x9dd9521903954348640c,0xcb54942903a54254640,0x21ead8142903a86050a4,0x1218f593504865d63d41,0x4121b558f50487715014,0x50d21f1d8943486b564d,0x3d4121da540504879754,0x6150d21ab59350486cd6,0x561d4142e3d4d43487a7,0x6950141429758f5050a7,0xacd63d4142b95875050b,0xab561d4142ce5405050,0xc18090300c00a758f505,0x9c48210f06c30150903]
private def g59D4Pg1 : Array Nat := #[0x210fc78391b0cc602d15,0x5d2d15ca8512712c9045,0xf075391bcd8693318cc0,0x4d208d4521d08813f1ec,0xd2dd68ae54295449f4ca,0xc96330d80bd5,0x0,0x0,0x0,0x1a010000330690400000,0xc8]
def g59D4 := limbs80 #[g59D4Pg0,g59D4Pg1]
private def g59H4Pg0 : Array Nat := #[0x71c00001580000001,0xb8000d00000000000,0x400005651001c3748000,0x10,0xe98600,0x968000002307280000,0x50000000]
def g59H4 := limbs80 #[g59H4Pg0]
private def g59D5Pg0 : Array Nat := #[0xad42883ca43107948610,0x5a8690f550d21d6a1481,0xe88110fc90221f610443,0xea9221bd42443ea42887,0xa20843f241085fd4910b,0xaa5086f50a10fa90c21f,0x88120deaa4217f52842f,0x90a41fa40483f280907b,0x42482fea290774c520f6,0xa8905f55120eea1a41ed,0x8620fd20441f940882fe,0x14417d51883ba63107b4,0x4883baa7107750e20f6a,0x2a06f90140bfaa4417d5,0x640bfa9281bd42503ea4,0x481bd42903eaa3207d48,0x486fea090df14121bea9,0x90fd94121faa8243f450,0x21fbaa243f554487eea0,0x43ee50487daa090fb141,0xbdea690fb54d21f7a82,0x17b14142bfa82857c505,0x2f7a8285ee5050bdaa0a,0x5bc5050bdea6a17b54d4,0xb7ea0a16f94142dea828,0xa80a800dfa8a85bd5150,0x610b213a2203705407e0,0x13723a4207c0e31ba334,0x234e65cc39722ce55ca1,0x3a834fc1f23c475ce11b,0xa7148a864d895d262324,0xd863015d8b8568ac1562]
private def g59D5Pg1 : Array Nat := #[0x637c6ecd99ab346662c5,0xf77cef5de8bc1762e71c,0x8c514a2643c859072063,0x53365ecad94f25e43c72,0x194400ca3106418839c,0x40039c92812724a04208,0x18131042048308620063,0x94828085208328822082,0x9200c00840114400e20,0x94400c72086094410801,0x640045180302400800,0x80420821c012907110a4,0x4308440803083304a48,0xc1882408031022804b0,0x862086208a3006524c42,0x449a0318824a0200620,0xc9218c41250100310534,0x8010021002100292422,0x801492116490c400969,0x170088b8062004b4840]
def g59D5 := limbs80 #[g59D5Pg0,g59D5Pg1]
private def g59H5Pg0 : Array Nat := #[0x81e000010000101007,0x1578eac0000000000000,0x18580000057c8440077,0x34d000000000000000,0xc5880000000000000000,0x50000000000000053e49,0x1dceaf406002d,0x128631c8000000000dd8,0x49114c88200000299800,0xdc000000000000000084,0xde800f00003ae00091f4,0x306570000006ca0018a3,0x59a0000000000000000,0x3b214a84b1800,0x25a085000001f30000,0x800000d74e5e86800058,0x9d,0x0,0x51df2f9180012b604000,0x6001a2b217ac272c4000,0x21a8000000000000033,0x10a0018d80008bf5a0,0x10e003948003d0000,0x6780033f33000000,0x6740000000164fc200,0x624000000000000,0xc1200000226d5c,0x4000]
def g59H5 := limbs80 #[g59H5Pg0]
private def g59D6Pg0 : Array Nat := #[0xed42ef21f621ed21f521,0xfe10fd10bf42ee42bd42,0xfd21fe40fd40fe20fd20,0x2911470290d03400fd42,0xdd652ed589d471fce061,0x50ca60643298154ca605,0xb290152ca40554329819,0x600654b2901952ca4065,0x194ca4406543210190c8,0x43210192cc8406543210,0x54b329102150ca460085]
def g59D6 := limbs80 #[g59D6Pg0]
private def g59H6Pg0 : Array Nat := #[0x810c0100110,0x1080038afa24001a3c00,0x3,0xc0000000000000000000,0x306085447,0x0,0x8700000000000000000,0xa4400000000000392400,0x1a0e89c003,0x36ac0000,0x84000000000000,0x2828,0xc0000031140000000000,0x2d10000000003ab,0x4d80038cc,0x0,0x380000,0x610000,0x1cdc0000000000000000,0x3c7800000000000000,0x1c08002484,0x0,0x44400109ace800000000,0x4a4d7448000000000000,0x6,0xc00000,0x2c000e1ee34000000000,0x3e29e40e,0x0,0x10000000000,0x1c24000003c3c0016b00,0x0]
private def g59H6Pg1 : Array Nat := #[0x2e38000000000000,0xe200,0x0,0x0,0xd6000000000000000000,0x1d2,0x0,0x4b8001cf40000,0x3d0000000100400000,0x209400000000000191c,0x10340039200028e40,0x302f01c00,0x864000000000000000,0xea4003e6c00000386c0,0x0,0x8b4f8,0x38140,0x2c4c00000,0x2e60000002d0c000,0x3e900000000000000000,0x3030214cc80014ec00,0xa0000000001cc4000000,0x2300000000000000008,0xab8003ca8002a5800000,0x840000024fc000850001,0x2e,0x42000000043800000000,0x38b0000000002,0x0,0x2a7c000000002c9,0x2068000000000,0x0]
private def g59H6Pg2 : Array Nat := #[0x14f369c00000,0x0,0x0,0x30b505c00000000000,0x0,0x0,0x0,0xbc0012a8000000002254,0xc580018,0x0,0x0,0x30a40000,0x227000000000000000,0xd148e278000000000000,0x3818000000000d2b8,0x347400000000,0x3ce0000000000000000,0x5180000,0x4800000000000000004c,0x0,0xd040]
def g59H6 := limbs80 #[g59H6Pg0,g59H6Pg1,g59H6Pg2]
def g59D7 (j : Nat) := if j=0 then 0x163440df else 0
private def g59H7Pg0 : Array Nat := #[0x7300208005756001180,0x6acc4017f000000,0x803f600000b6d2000000,0x6580000320000209b631,0xfa336940000278000000,0x1e730801e800cf64000,0xa3400000028000000000,0x1ae001]
def g59H7 := limbs80 #[g59H7Pg0]
def g59L : Nat → Packing
  | 1 => (2,6,3,0,0,3,0,g59D1)
  | 2 => (4,5,3,0,0,5,0,g59D2)
  | 3 => (14,4,3,0,0,7,0,g59D3)
  | 4 => (64,3,3,0,0,9,0,g59D4)
  | 5 => (76,2,3,0,0,11,0,g59D5)
  | 6 => (16,1,3,0,0,9,0,g59D6)
  | 7 => (1,0,3,0,0,0,0,g59D7)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | 2 => lookupWord 1 3 0 5 1 0 g59H2
  | 3 => lookupWord 1 11 0 7 2 1 g59H3
  | 4 => lookupWord 4 59 1 9 4 1 g59H4
  | 5 => lookupWord 18 191 5 11 6 1 g59H5
  | 6 => lookupWord 27 557 2 12 7 1 g59H6
  | 7 => lookupWord 7 71 2 9 4 1 g59H7
  | _ => fun _ => none
def g59 : Forest := ⟨59,7,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P1_0 : block g59 1 0 2 = true := by decide +kernel
theorem g59B1 : block g59 1 0 2 = true := g59P1_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P2_0 : block g59 2 0 4 = true := by decide +kernel
theorem g59B2 : block g59 2 0 4 = true := g59P2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P3_0 : block g59 3 0 14 = true := by decide +kernel
theorem g59B3 : block g59 3 0 14 = true := g59P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P4_0 : block g59 4 0 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P4_48 : block g59 4 48 16 = true := by decide +kernel
theorem g59B4 : block g59 4 0 64 = true := (@block_merge g59 4 0 48 16 g59P4_0 g59P4_48)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_48 : block g59 5 48 28 = true := by decide +kernel
theorem g59B5 : block g59 5 0 76 = true := (@block_merge g59 5 0 48 28 g59P5_0 g59P5_48)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_0 : block g59 6 0 16 = true := by decide +kernel
theorem g59B6 : block g59 6 0 16 = true := g59P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P7_0 : block g59 7 0 1 = true := by decide +kernel
theorem g59B7 : block g59 7 0 1 = true := g59P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact g59B1
  · exact g59B2
  · exact g59B3
  · exact g59B4
  · exact g59B5
  · exact g59B6
  · exact g59B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 8 := lower_forest (g:=g59) (i:=0) (hints:=180284825662423233) (before_sound K55 V55) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K55 8 [(59,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V55 low59 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[((bitLimbs [0x7ffe03f8001fc07ff,0xe03f8001fc07ffe03f80]),(bitLimbs [0x62c58b162c58b162c5,0x8b162c58b162c58b162c])),((bitLimbs [0x7f0003fff000007f0,0x3fff000007f0003fff]),(bitLimbs [0xb366cd9b366cd9b366,0xcd9b366cd9b366cd9b36])),((bitLimbs [0xf80fffc00001fff80f,0xffc00001fff80fffc000]),(bitLimbs [0x3468d1a3468d1a3468,0xd1a3468d1a3468d1a346])),((bitLimbs [0xfff000000001fffff0,0x1fffff0000000]),(bitLimbs [0x3060c183060c183060,0xc183060c183060c18306])),((bitLimbs [0xfe000000,0xfe000000000000]),(bitLimbs [0xc78f1e3c78f1e3c78f,0x1e3c78f1e3c78f1e3c78])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0xfff0000000fffffff0,0xfffffff0000000]),(bitLimbs [0xf7efdfbf7efdfbf7ef,0xdfbf7efdfbf7efdfbf7e])),(0,0),((bitLimbs [0xfff000007f01fffff0,0x7f01fffff000007f]),(bitLimbs [0x102040810204081020,0x40810204081020408102])),((bitLimbs [0xf800003f80fe03f800,0x3f80fe03f800003f80]),(bitLimbs [0x60c183060c183060c1,0x83060c183060c183060c])),((bitLimbs [0x1fc000fffc0000,0x1fc000fffc00001fc000]),(bitLimbs [0x83060c183060c18306,0xc183060c183060c1830])),((bitLimbs [0xfe000000000000f,0xe000000000000fe00000]),(bitLimbs [0x56ad5ab56ad5ab56ad,0x5ab56ad5ab56ad5ab56a]))]
def g61C : List ColumnInfo := [(29,0,29,0,5),(57,0,57,0,5),(25,0,25,0,4),(45,0,45,0,4),(53,0,53,0,4),(37,0,37,0,3)]
def g61A : List (List Nat) := [[],[1,2,3]]
def g61D4 (j : Nat) := if j=0 then 0x6b50a20 else 0
private def g61D5Pg0 : Array Nat := #[0x90120580fe20fd20bd42,0x32090154]
def g61D5 := limbs80 #[g61D5Pg0]
def g61H5 (j : Nat) := if j=0 then 0x2 else 0
def g61D6 (j : Nat) := if j=0 then 0x2c640bf else 0
private def g61H6Pg0 : Array Nat := #[0x566000000000,0x6000000000005017]
def g61H6 := limbs80 #[g61H6Pg0]
def g61L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g61D4)
  | 5 => (3,1,3,0,0,6,0,g61D5)
  | 6 => (1,0,3,0,0,0,0,g61D6)
  | _ => emptyPacking
def g61I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g61H5
  | 6 => lookupWord 1 23 0 7 2 1 g61H6
  | _ => fun _ => none
def g61 : Forest := ⟨61,6,fun i => g61Y[i]?.getD (0,0),g61C,g61A,g61L,g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P4_0 : block g61 4 0 1 = true := by decide +kernel
theorem g61B4 : block g61 4 0 1 = true := g61P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5_0 : block g61 5 0 3 = true := by decide +kernel
theorem g61B5 : block g61 5 0 3 = true := g61P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6_0 : block g61 6 0 1 = true := by decide +kernel
theorem g61B6 : block g61 6 0 1 = true := g61P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g61 0 0 0 = true)
  · exact (rfl : block g61 1 0 0 = true)
  · exact (rfl : block g61 2 0 0 = true)
  · exact (rfl : block g61 3 0 0 = true)
  · exact g61B4
  · exact g61B5
  · exact g61B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 7 := lower_forest (g:=g61) (i:=0) (hints:=180284825729499619) (before_sound K59 V59) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K59 7 [(61,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V59 low61 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((bitLimbs [0xc00ffc00ffc00ffc00,0xffc00fffff003ff003ff]),(bitLimbs [0x1685a1685a1685a168,0x5a1685a1685a1685a168])),((bitLimbs [0xfffff0000000000,0xfffffffc00003ffffc00]),(bitLimbs [0x9b26c9b26c9b26c9b2,0x6c9b26c9b26c9b26c9b2])),((bitLimbs [0xfff0000000000fffff,0xfffffffc0000000]),(bitLimbs [0xa328ca328ca328ca32,0x8ca328ca328ca328ca32])),((bitLimbs [0xfffff,0xfffff000000000000000]),(bitLimbs [0x3c0f03c0f03c0f03c,0xf03c0f03c0f03c0f03c])),((bitLimbs [0x3ff00000,0]),(bitLimbs [0x3c0f03c0f03c0f03c0,0xf03c0f03c0f03c0f03c0])),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),((bitLimbs [0x3fffffff,0xfffffffc000000000000]),(bitLimbs [0xbfeffbfeffbfeffbfe,0xffbfeffbfeffbfeffbfe])),((bitLimbs [0xffc0000000,0x3ffffc0000000003ff]),(bitLimbs [0x80e0380e0380e0380e,0x380e0380e0380e0380e])),((bitLimbs [0x3ff00000fffff,0xffc00ffc0000000ffc00]),(bitLimbs [0x10040100401004010,0x4010040100401004010])),((bitLimbs [0xffc00003ff003ff,0x3ff00000]),(bitLimbs [0x64190641906419064,0x19064190641906419064])),((bitLimbs [0x3ff00000003ffffc00,0xffc0000000]),(bitLimbs [0x188621886218862188,0x62188621886218862188])),((bitLimbs [0xc00000000000000000,0x3ff003ff0000000000]),(bitLimbs [0x350d4350d4350d4350,0xd4350d4350d4350d4350]))]
def g63C : List ColumnInfo := [(59,0,59,0,8),(47,0,47,0,7),(55,0,55,0,7),(61,0,61,0,7),(31,0,31,0,6),(39,0,39,0,6),(27,0,27,0,5),(29,0,29,0,5),(43,0,43,0,5),(51,0,51,0,5),(57,0,57,0,5),(25,0,25,0,4),(35,0,35,0,4),(45,0,45,0,4),(53,0,53,0,4),(37,0,37,0,3)]
def g63A : List (List Nat) := [[],[1,2,3]]
private def g63D1Pg0 : Array Nat := #[0xf15b2a5f86a01544c610,0x2400]
def g63D1 := limbs80 #[g63D1Pg0]
private def g63D2Pg0 : Array Nat := #[0x81b2e1f9654d418c210,0x40d952fc3500aa263085,0xed5a2a5e80551318428,0xfc01bc4114]
def g63D2 := limbs80 #[g63D2Pg0]
def g63H2 (j : Nat) := if j=0 then 0x7 else 0
private def g63D3Pg0 : Array Nat := #[0x108a168b98553634c510,0xc210a4869787549418c2,0x18c2108686a787549418,0xd418c2109a068b9654d4,0x54d418c210c24e1f9654,0x9654d418c210a6068b87,0x8b8754d418c210b8068b,0x68b8758d418c210ac06,0x86868b97615418c210a6,0x108a4aa486601544c610,0xc610c24a5f86a01544c6,0x48c13096068a97a01544,0x17354930a0368b87d955,0x5513114230e02d957420,0x96551319423098168b96,0x9994549319423098168b,0x4e1f965513194230b80e,0x9c068b965513194230c2,0x3087068b985d4704c630,0xc630864693985d4704c6,0x4c630aa0e995460b704,0x3704c630a606927560b7,0x553704c630c84e598555,0x75613704c6308a46a396,0x5d92e19544c630a6068a,0x169d92e19544c630c216,0xc21a9d92e19544c630c2,0x308a168a98d95644c630,0x4e30a28e859060b76506,0x354a50c44a5d91613705,0x77054e50d405d191e017,0x60d72d8131c44a5d9460]
private def g63D3Pg1 : Array Nat := #[0x92a1a7055131c6061290,0x8a96a037155131883e95,0x1687755907058d529216,0xb01687755927058d52b0,0x441f0e05018090300c00,0xf474371a0c45c2b14094,0xe968ae54289389648200,0x83a9c8de6c34998c6602,0xfc0100000084409f8f67,0x7c01,0xfc0100,0xcc420000000000000000,0x1b3]
def g63D3 := limbs80 #[g63D3Pg0,g63D3Pg1]
def g63H3 (j : Nat) := if j=0 then 0xf80500000000029 else 0
private def g63D4Pg0 : Array Nat := #[0x98c611a192e1d418c210,0x835496194250b25c32a8,0x2c8eeab22c6a9681611,0x82219628754b514c110b,0x2d45304434c6cac16a29,0x9bab07a8a6088658dd58,0x221a3365613514c110ca,0x54d30443266eac26a298,0xb2f02aa26088654dd781,0x2193375e05544c110d19,0x46304434c6cac16a3182,0xa2a7b8c608868cd9584d,0x1b118454f718c110e88b,0xe30442e2722ba2a71822,0x70ca9c608859264b8654,0xa3365e05548c110b0cca,0x50443c86c6a926328221,0x5a8ca088784553634c6,0x636360b5194110d30b1b,0x44346308b1ea328221a,0x7a8ca08868c61363d465,0x173e055394110ca8c1ae,0x4434a2c9c0aa72822195,0xa9ca088694d938154e50,0x98553634c510b28c8f0c,0x438c2c6a94e1a8a21297,0x96a288718d8d529c3514,0x55cd63d4510a33caac6b,0x306f0aba2c7a8a218578,0xaa68851564f655cf5144,0xd977154d10a2bcaac7b8,0x8af2ab26e2a9a2145593]
private def g63D4Pg1 : Array Nat := #[0xa68843364a87d9153442,0x76354d10d0ac2703b1a,0x2f22c26c6a9a2161594e,0x108748dd55250530842c,0xd414c210e89baaa6a0a6,0x30bbaa82984216909654,0x84f064b804c63084326,0x318c2109c8ca70098c61,0x25c3a831842135195e01,0x8668e1d525063084234b,0x18c210e88baaa6a0c610,0xca9a8318421b138554d4,0x664e1d5350630842d272,0x8c210f084b2a6a0c6108,0xa9a8318421e139654d41,0xc4e1d53506308436230e,0xc210cc9c3ac6a0c61086,0x3a83184211b397615418,0xc657875063084274325c,0x210e88ba2a6b8c610846,0x2a7184212c992e19538c,0x64b8654e3084253329c3,0x10b0cca70ca9c6108592,0x6328421d137455131542,0x51634c650843c82c6a92,0xe88ba2a898ca1087845,0x328421e1096551319421,0x9854c650843c272caa26,0xd29cb30a98ca10869425,0x98c21953976153194210,0x52dc1318436830aa96e0,0xc0aa305b8263084f0661]
private def g63D4Pg2 : Array Nat := #[0x8c21b819460b704c610d,0x2dc131843382eac16e09,0x8c2aa9b8263086b06598,0xc21b4192617704c610d8,0x5513184362328c2ee098,0x43300aa263084b164b86,0x21a9386a01544c610d48,0x5131842b252f402a898c,0x970caa263085a164b865,0x13c192e01754c610b22c,0x153842b8325c02ea98c2,0xec2a0c6098436a60765c,0x81f87d95548c130c4bc3,0x504c231b25c3aa918261,0xc298ca09879054b614c6,0x13915513194130f08aa6,0x4c3c42a5b0a83282617,0x4b8ca09868c617615065,0x3835497194130ea1b9aa,0x4c3a22a9b9ae328261b4,0xa94a0986c4553835c650,0x8460d5294130ba0c8ee6,0xc2c53293b2a528261b09,0xa4a0986c455181dce504,0x5e05544c530b14c94eca,0x3326e6c0ce0a0a61a176,0xa8298466663739c1414c,0x9db7350530d0bb2f02a9,0x13b313b6e6a0a6149591,0xa4986c25508054d524c2,0x17354930d25b2900a9a,0x96ca402e6a9261989742]
private def g63D4Pg3 : Array Nat := #[0x498703d95745cd524c34,0x76554930d23c1b03b2aa,0xb23c1ecaa92616479360,0x98706d95541c1534c2c8,0x7055130a2ccad0c382a6,0x31b9ce0aa26191985dce,0x850765676dcd544c2333,0x55513084ecc4edb9aa89,0x6c0ecaaa261a17836076,0x58564783d95544c2c2f2,0x14230ea0a9263380a118,0xaa26228461d11544c670,0x8b64b86550508c2c2f2c,0x4230b49cb2a898aa1184,0x2262a8461e1365591315,0x4a5c654c5508c2e272ab,0x230b88ca6ca98aa11855,0x2a728461617965513194,0x64b8054e508c26a323c0,0x3098cca700a9ca1184d2,0x632846122d92e1954942,0x53514c6508c2e8325a8a,0xf20a92c298ca1185c46,0x328461e1154585319423,0x1524c6508c2e2722aa26,0xce1c3aa498ca1187c055,0x28461f01645493194230,0x524c6508c3e0328a9263,0xa1c3aa498ca1186d061d,0x8461693965513194230d,0x44c6508c33270eaa2632,0x8cb2a898ca1187842595]
private def g63D4Pg4 : Array Nat := #[0x461e13965513194230b8,0x4c6508c2e272caa26328,0xc3aa898ca1186c461d54,0x61e11655913194230d89,0xc6508c33270eb2263284,0xa4ca98ca1185d064a654,0x1a61825875194230b88c,0x6508c346308b0ea32846,0xaa4b8ca11858ce455458,0xd11545cd7194230ea0b9,0x508c368306a94e328461,0x8a94a1186c4551839c6,0x3191e195494230b15cb3,0x18c265325c32a9284616,0xcaa263186d054a80d453,0x992e01754c630946c970,0x8c233329c02ea98c611c,0x38263185a4e59541c131,0x8454b704c6308e9cc2ea,0xc36830aa96e098c61b81,0x8263184f066152dc1318,0x460b704c630dc0aa305b,0x370328c16e098c61b816,0x263186709d582dc1318c,0x553704c630d60cb305b8,0xd272caa6e098c61b1185,0x63184e466154dc1318c2,0x93704c630d48c32c9b82,0x24eac26e098c61391985,0x31857064a75dc1318c33,0x1524c630ac8ca4ebb826,0x309402a498c617439560]
private def g63D4Pg5 : Array Nat := #[0x185d065680549318c370,0x524c630ae14bd00a9263,0x2cc22a498c6168796551,0x85c4e5580551318c2d0f,0x44c630d49c3300aa2631,0xf402a898c6171195a015,0x5a164b86551318c2b252,0x4c6309c2c970caa26318,0xc32a898c61a8592e1954,0xa5a6365591318c312b2f,0xc6309e0c9700baa63184,0xae0a0c6139194e01754,0x454d819c1418c3622a7c,0x630a16caeeca9283186c,0xaa6a0c610ad98dd95250,0xddb8154d418c322eebc0,0x30a46c96eca9a8318625,0xa6a0c61b138120153506,0x4b8054d418c2e2323c02,0xa8ccbf00a9a83185c26,0xaa0c6150d92dd9535063,0x182dd9418c215b25c32e,0xc5548305bb2831862a64,0xa9c61c615258670d4630,0x701c1538c251b25c32a8,0xa4c96e0382a718554647,0x9c6151994dc07054e30a,0x61c1538c28b32db80e0a,0xc1303b82a7185546477,0xc61b11846077054e30da,0xdc1538c34a30cc0ee0a9,0xc8b05b82a7186c261182]
private def g63D4Pg6 : Array Nat := #[0x61b096460b7054e30da0,0xc1538c361328c16e0a9c,0xc2c9b82a71868661964d,0x1b11916137054e3098cc,0x5538c32352ec26e0a9c6,0x700b8aa7184d264b805c,0x48d92dd9735523098cca,0x548c314b04c0eecaa461,0x5bb2a91862360d82dd9,0x8d9360b7655230c52c8b,0x114215b2543ecab24618,0x382a628685e1b835513,0x785613634c550a2dcb2e,0x542c2f2ac26c698aa1a1,0xb1a62a8594a4385d8d31,0x93a187054d50b0aca70b,0x4362706402a898ca1459,0xa263285c464f80551319,0x1551704c650a98cbf00a,0x2e2722aa4e098ca17139,0x26328685593815513194,0xe01544c650d89c0900aa,0xe2323c02a898ca1b1381,0x63286c42438155131942,0x1538c650c2bc3702baa,0x632fc02a918ca155197e,0x3285c46478055331942a,0x173d4650aa8c8f00bae6,0x322402e7a8ca19518120,0x28554647805cf51942aa,0x5258650a2bcb302b9ea3,0x2dc02a6b0ca1b058460d]
private def g63D4Pg7 : Array Nat := #[0x855465f8054d61942ca3,0x398650d2343b06a92c32,0x3c02a6a94a155197e015,0x64a5d0805cd52942e832,0x54a509b0c8f00b9aa528,0xc02e6a94a1d097420173,0x425d3805cd52942e8323,0x4e50e07c32e8b9aa5287,0xee0a9ca1b1154607705,0x666254dc153943624a8c,0xe50aa8c8ee0382a7284c,0xe0a9ca154992dc07054,0x607711c153942a3329b8,0x50aa4c96ec382a728654,0xe0a9ca151994dd87054e,0x981dc1539432a303b8e,0xd88c2303b82a7286d06,0xa9ca1b11946077054e5,0x182dc1539432a52ec0ee,0xd24c3305b82a7286c261,0xa9ca1a19866137054e50,0x8159153d426a323c02e8,0x12ba2a5a8ec098e0da1d,0x2638658754b51d8131e,0x2d47604c68cb2ea96a3b,0x2c22e5a8ec098e3160d7,0x2630e5985cb51d8131c5,0xd47604c714ae8c16a3b0,0xba307a8ec098e195d582,0x630b5985d351d8131c4a,0xcb604c706aeac26a3b02,0x2306b96c098d31e45535]
private def g63D4Pg8 : Array Nat := #[0x34a79155172d8131c46c,0x3604c712ae9c0aa7b026,0xf02aa6c098e0d5d78155,0x86582e0575d813185acb,0x604c68cb25c0aebb0263,0x8baec098d0d653815d7,0xb39061974d4531a1bc8b,0x44c696720bb6e2aa2634,0xcb9aa898d23648765cd5,0xd959db735513184f4c0e,0x4c613b313b6e6aa26341,0xb28c098c2d6538758060,0x94e1d6518131872c970e,0xc70ceeac14cab02630b5,0x4c098e0ddd584995604,0x55d36098131c52ba305b,0x6b8726c02e5b02638358,0x6c098d70a41835cb604c,0x99572d8131cc2c2306b9,0x94b2532ae9b02634a594,0xc098e195d582997604c6,0xce7055131c1abab0932e,0x2d0db9ce0aa26391585d,0x898c65663739c1544c71,0xb7355131ac9480edb9aa,0xb2b3b6e6aa263585921d,0x98c6566276dcd544c6a2,0x7655131a59c82ec3b2a8,0x20c32e932a630b7985d8,0x8da4e4554580604c6967,0x598131c8bbaf02aa2c09,0x2c02e5b02632c992e016]
private def g63D4Pg9 : Array Nat := #[0xd70a41815cb604c6b872,0xd8131ac3c8aa8b96c098,0xc0aa9b026391575e0554,0x65e4587553604c632b2f,0x5131a8bc8b08baec098c,0xb6c8aa26349591ddb645,0x5a1b719c1544c613b31b,0x131946c950d382a898e2,0xee0aa26359290dc77055,0x61b71dc1544c730b05b8,0x31ac9c82edb8aa898e25,0xecaa26349696a0371551,0x61761d9544c693720bb0,0x186dcc2e0382ca98c27e,0xb2a638d181dc2705953,0xb71dc1654c69a521b8ee,0xc4ac26e3b82ca98e3160,0xa9c631d3985c07054e31,0x701c165cc69a32db84e0,0x68c8ee1382cb98c36e61,0x1ea34d3905c67058f51a,0x5c563d4658b25c02e2b,0xc8f00b1cc0a94a56538,0x2a564a90e156398152b6,0x1c15354ac8b23c2ac730,0xaa303382a6a974255170,0xa5b05546077054d52d82,0xc16354aa972ab80e0b1a,0x8eea382c6a9703dd5641,0x5a0f855917058d52aa2c,0x16354b81eeab24e0b1aa,0xeeb382c6a9683615649c]
private def g63D4Pg10 : Array Nat := #[0xa85646077058d52aa2c8,0x6354b28eeac0ee0b1aa5,0xeab22c6a9643dd584dc1,0x47966077558d52b07486,0x354b29300402eb31aa5a,0xbacc6a9551647805d66,0x290d4d71d8153a86ca70,0x54f11b08c1ae5b02a755,0xba6c0a9d25e4d815d360,0x91e1d6018153a4ac8f06,0x4e1ab23c3ac8302a70d5,0x4c0a9e3160971d82605,0x29d27198153c4ac22e3b,0xf21aeac14e9302a75859,0xec0a9e235d9829d26054,0x61171d8153c68b8d01b0,0x21b0aaa2e5b02a789686,0xc0a9c0f653875806054f,0xb6098153c1aba303b04,0x6d0cc0ae9b02a782d746,0x1a9d8c6478059260d4f0,0x1e018000b0cc9f00b24c,0xc06606005a05404e0240,0x9909308407e07807206,0xc30bd0b70b10ab0a509f,0x60f00ea0e40de0cf0c90,0x12311410e1081020fc0f,0x4d14714113b13512f129,0x717116b16515f1591531,0x1b61b01aa19b18c17d17,0xf21ec1e61e01d11c21bc,0x521f21920a2041fe1f81]
private def g63D4Pg11 : Array Nat := #[0x24924323d23723122b22,0x7326d26726125b25524f,0xd29729128b28527f2792,0x2c12bb2b52af2a92a329,0xeb2e52df2d92d32cd2c7,0xe3183093032fd2f72f12,0x35d35735133933332d31,0x8738137b37536f369363,0x33bd3ae39f39939338d3,0x3e73e13db3d53cf3c93c,0x1a41440e4084023fc3ed,0x443e43843242c4264204,0x46846245c45645044a44,0x9248c48648047a47446e,0xe4c84c24bc4ad49e4984,0x4f24ec4e64e04da4d44c,0x2551651050a5044fe4f8,0xf54954353d53753152b5,0x57c57657056a56455e54,0xaf5a95a359d597588582,0x95d35cd5c75c15bb5b55,0x5fd5f75f15eb5e55df5d,0x3062a61b61560f609603,0xa65464e64864263c6366,0x68768167b67566666065,0xb16ab6a569f69969368d,0xb6d56cf6c96c36bd6b76,0x6ff6f96f36ed6e76e16d,0x2972371d71771170b705,0xc74d74774173b73572f7,0x78077a77476e76876275,0xaa7a479e79879278c786]
private def g63D4Pg12 : Array Nat := #[0x47ce7c87c27bc7b67b07,0x7f87f27ec7e67e07da7d,0x2b82581f81980a8047fe,0xe85885284c84684083a8,0x88287c87687086a86485,0xac8a68a089a89488e888,0x68d08ca8c48be8b88b28,0x8fa8f48ee8e88e28dc8d,0x2491e91891290c906900,0xe94894293c93693092a9,0x97296c96696095a95494,0x9c99699098a98497e978,0xf9c09ba9b49ae9a89a29,0x9f39ed9e79e19db9d59c,0x1da17a11a0ba059ff9f9,0x7a41a3ba35a2fa29a23a,0xa6ba65a5fa59a53a4da4,0x95a8fa89a83a7da77a71,0xfab9ab3aadaa7aa1a9ba,0xae3addad7ad1acbac5ab,0x3ab34b2eb16b10af8ae9,0x4b5eb58b52b4cb46b40b,0xb88b82b7cb76b70b6ab6,0xb2bacba6ba0b9ab94b8e,0x3c02bd0bcabc4bbebb8b,0x930679ec44000e9,0x2c1000000000,0x16080000000,0x2c100000,0xb441e88200000000000,0xf803f004000003a2,0x1d204000000]
private def g63D4Pg13 : Array Nat := #[0x0,0x0,0x7104078820000000000,0xc030400,0xf10418080000000,0x68820000000,0x0,0xf803f00400000000000,0x0,0x1c20800000000000b040,0x5c010000000000,0x0,0x38408000000,0xf00400000,0x0,0x0,0x282000,0x0,0x8000006040000000000,0xc,0x0,0x0,0x0,0x0,0x1601,0x0,0x0,0x42060200000000000000,0x167b1080d9cc]
def g63D4 := limbs80 #[g63D4Pg0,g63D4Pg1,g63D4Pg2,g63D4Pg3,g63D4Pg4,g63D4Pg5,g63D4Pg6,g63D4Pg7,g63D4Pg8,g63D4Pg9,g63D4Pg10,g63D4Pg11,g63D4Pg12,g63D4Pg13]
private def g63H4Pg0 : Array Nat := #[0xa3c83f2295b0e308980,0x568101e523237d380000,0x85a994940000000e18cc,0x38592f2240079fb40e58,0x490766121822028a11e0,0xe000d4a000002a,0x8408959b00162b4eca30,0x70d31344d62280000000,0x486000000005a1a18e0]
def g63H4 := limbs80 #[g63H4Pg0]
private def g63D5Pg0 : Array Nat := #[0xd4650442d860b5194110,0x442d4e055394110b5183,0xd9572d4510d61529c351,0x54d10c57655cf5144319,0xf11535063084315d9771,0x4c6508426ce1d418c210,0x843c45513194210f4152,0x60b704c610b51854c650,0x94230b5185dc131842f0,0xf11544c6508c3d054931,0xdc1318c274e1d3194230,0x8c2e4613704c630bc182,0x60b7650630a978655131,0x54e30b4982dc1538c22b,0x8ad82dd9548c2c661370,0x54961942c5e05544c650,0x9439160d5258650e4553,0x5d17354a50e155454d61,0xd4531b5181dc15394343,0xc5765dc5534c715d9573,0x5916354b15d977155131,0x442d16077558d52e0f75,0x5ce3084110f51538c210,0x84110e73655421044374,0xf515394210443d854a50,0x54a104439c5965084110,0x44395d955384110e6765,0x5cf6384110e576354e10,0x4c110cd763dc53044335,0xbe182d4530443d854b51,0xd4530442f460f514c110,0x4439cd97514c110bb184]
private def g63D5Pg1 : Array Nat := #[0xa1f514c110d7375d4530,0x4c110e6b65549304427c,0xbd38154d304435add552,0x54d3044356dd5534c110,0x442ece05544c110ad886,0xdd5544c110e3b6555130,0x8c110f6152d46304434e,0xf5153d4630442f860b51,0xd4630442f460f518c110,0x4439cd97518c110bb184,0xa1f518c110d7375d4630,0x8c110f5153dc6304427c,0xbb184dc6304436c5d371,0x54e304439ad95528c110,0x443d4e05538c110d5975,0x219538c110f197454e30,0x8c110e5b8654e3044396,0xe3b6555230442ece0554,0x94150442ece05748c110,0x4431dd977154110d7371,0xdcd5354110ed3634c550,0x94110a788654d5044356,0xb5583d4650442d960b51,0x54e50443595497194110,0x443d85493194110b5781,0x5513194110ed3634c650,0x94110e7163d4650443cc,0xd7173d46504439cd8f51,0xd4650442dc60f5194110,0x443d85497194110b7187,0x58d5294110f51535c650,0x94110e6b6354a504439a]
private def g63D5Pg2 : Array Nat := #[0xd597354e50442dce0553,0x54e50443d4e055394110,0x44396d915394110e5964,0xe195394110e588654e50,0x4c5108f6861c13144396,0xdb1541c1314437854870,0x549314427ca18704c510,0x44399d95524c510ec763,0x613634c510e9554d8d31,0x4c510e376555131443a5,0xad5839d931442b5e0d65,0x9c3514435954a70d4510,0x4433c58e70d4510d7153,0x60e70d4510cf3639c351,0xd4510e656354b514427c,0xce5635cb5144399d8d52,0x5cb5144339d8d72d4510,0x44395d8d53d4510d6765,0x5cd63d4510a768654f51,0xd4510cb57458f5144335,0xcd573d8f514429de1563,0x5cf514432d5d363d4510,0x4437460173d4510c7765,0xd9573d4510dd2805cf51,0xd4510cd5865cf5144355,0xa7583d975144335a1973,0x58d524431d61f65d4510,0x443996076554910a6f85,0x58f7154d109f280dc553,0x54d10cd763dc55344335,0xa5f8558d534431dd9771,0x59553442976176354d10]
private def g63D5Pg3 : Array Nat := #[0x4429760f6554d10a5f83,0x60b7654d108f581dd953,0x54d108bd84dd9534423b,0xcd8765c15344374dc570,0xdc553442f4a037154d10,0x443355db7154d10e5765,0xa037154d10cd676dc553,0x54d10cd564dc55344374,0xd5765dc55344335d9371,0x5915344335a1b7154d10,0x44237a1f6454d10a5f85,0x6077654d10e5581d9553,0x54d10acd82dd953442b5,0xc78765c153442a761376,0xdc5534435cdc67054d10,0x44395d8f7154d10b7280,0xe076354d10c7676dc553,0x54d10e1d84d8d5344395,0xa6d82dd9534429d60776,0xdc7634428f6137654d10,0x442ad61371d8d10cb574,0x506304c210ab7815d363,0x4c210bd1818c130843e4,0xf915350530843e854941,0x50530843e4d8d414c210,0x8436c5d5414c210f9383,0x615414c210db37550530,0x4c210bb38550530842ec,0xd737554530843d854951,0x54d308435add5524c210,0x842b6219534c210d5b75,0xe01318c210d3b7555130]
private def g63D5Pg4 : Array Nat := #[0x8c210f155350630842f4,0xcd5635c6308426de1d41,0x50630843e8549418c210,0x843e458d418c210f9153,0xdd5418c210db17550630,0x8c210bb185506308436c,0xbb18750630842ece1541,0x54630842ece1d418c210,0x8435cdd5518c210f6152,0x5d1718c210f51535c630,0x8c210d597554e308436c,0xf197454e30842b6e1953,0x54e3084396219538c210,0x843d44c65054210e5b86,0x5513154210ed1634c550,0x54210dd3744c550843d4,0xf45524c65084356dcd53,0x4c650843c55513194210,0x843595497194210b5585,0x54d3194210f61524c650,0x94210ed1634c650843d4,0xb71854c650843cc55131,0x4c650843d45513194210,0x843d45953194210dd174,0x58d5194210f51854c650,0x94210e7363546508439c,0xf61525c6508435c5cd51,0x54a50843d454d7194210,0x8439ad8d5294210e6963,0x6055394210d597354e50,0x94210e596454e50843d4,0xe588654e5084396d9153]
private def g63D5Pg5 : Array Nat := #[0xdc13184396e195394210,0x8426d613704c6109e582,0x61b704c61097585dc131,0x4c610ec563549318423d,0xad48654d3184355dd553,0x58d31843a5551634c610,0x84335dd5634c610cd575,0xe0d764c6108f586dd531,0x4c610dd1701c131842b5,0xf91541c131843f054870,0x1c131843745d4704c610,0x842f160b704c610bd185,0x617704c610b9584dc131,0x4c610ad586dc131842d5,0xf9154dc131843f054b70,0xdc131843745d7704c610,0x842f461b704c610bd185,0xdd5544c610f476554931,0x4c610ad4865513184355,0xf918055131842b5e1954,0x55131843e4a01544c610,0x843a5e19544c610e9486,0xa01544c610f518055131,0x4c610e548655131843d4,0xbd0805d53184395e1954,0x5d531842f4e01754c610,0x842b5e19754c610d5775,0xe01754c610dd0805d531,0x4c610cd4865d53184374,0xb9584dd93184335e1975,0x549518439958d5254610,0x8439558d5354610e6763]
private def g63D5Pg6 : Array Nat := #[0x6137654e108ed82dd953,0x54e10cd8765c1538422f,0x8de87d915384336dda70,0xdd953842b360b7654e10,0x8429b60b7654e10a9d84,0x5d171d8e10a3d84dd953,0x8c1309db87542304c32d,0xf1954942304c3d254a50,0x506304c3565d6508c130,0x4c267e1d418c130e9761,0xd95528c130cd571d8630,0x8c130e1f65552304c393,0xc5d75d96304c267e1d54,0x9c0504c35a54a7014130,0x4c31b9d95214130d3954,0x9d95414130c5e7654c50,0x5413087f87594504c30f,0xc5f65dcd504c29ea1a50,0x505504c3b4d853154130,0x4c36cdc54154130eb361,0x9d95394130c6e7654a50,0x94130c3e76552504c317,0x8bd849da504c23b60a76,0x4c6504c3b4d853194130,0x4c3c65513194130f4952,0x5494194130eb36150650,0x94130b3985506504c3ca,0xb6982d46504c39cd8551,0xd86504c2ce6135194130,0x4c38e5536194130e6952,0xdcd7194130f61525c650,0x94130bd3835c6504c374]
private def g63D5Pg7 : Array Nat := #[0xf61529c6504c3cc55171,0x54a504c3cc5527194130,0x4c3ca5515294130f4953,0x60d5294130f4b7354a50,0x94130f298454a504c3d2,0xd6a7654a504c39a9d952,0xdce504c3c65515394130,0x4c3c65537394130bd181,0xe0d5494130b3b8155250,0x94130e3a76552504c3c6,0xae9829da504c34e9d954,0x9da504c2ae6127694130,0x4c26e61276941309e982,0xd9572d4130c77655c750,0xd4130c5f655cf504c31b,0x8de861c1314c30fd9574,0x1c1314c372548704c530,0x4c276614704c530d9954,0x54b614c5309da861c131,0x4c530e9554d85314c3b1,0xcd775d85314c3355d761,0x551314c393d95524c530,0x4c387d95544c530b9781,0x5d7654c530ad78159531,0x50530ad5819d9314c317,0xbb1819c1414c2ece0570,0xd85414c366dce7050530,0x4c3a554f6150530ea552,0xe0f6150530e9773d8541,0x50530cb575d85414c3a5,0xe2f65549414c32ddd761,0x54d414c2e62015350530]
private def g63D5Pg8 : Array Nat := #[0x4c387d955350530b9781,0x9db7350530b9a80dcd41,0x50530ab781595414c327,0xab7815d9414c30f5d765,0xd85514c2ad6067650530,0x4c35a54a70d4530e6552,0xd9572d4530c6e7654b51,0xd45309d8805cf514c31b,0xc3f655d3514c317d9573,0x9c1524c2dae157054930,0x4c36a5d27054930dc973,0x2015354930b69859c152,0x54930f0d5454d524c2f2,0xbc8805cd524c393d9553,0x5cd524c3635d17354930,0x4c3339d97354930e4f65,0xd957454930e2f6555152,0x54930cae765d1524c38b,0xe6681d95524c39960765,0x5d9524c393e0f6554930,0x4c29b6167654930a6f85,0xa187054d30e5b651c153,0x54d309d9811c1534c237,0xcdb651c1534c36655070,0x1c1534c336a187054d30,0x4c2f260b7054d309da86,0xd977054d30b9984dc153,0x54d30c5f65dc5534c396,0xe5581d95534c387d9554,0x9d9534c395a076554d30,0x4c2cee157055130a5d85,0x6167055130d9b739c154]
private def g63D5Pg9 : Array Nat := #[0x55130c3f65dc5544c2ce,0xe1f65dcd544c2e6a0373,0xd95544c3279db7355130,0x4c38da076555130e3581,0xe157655130e1f83d9554,0x59530a3d859d9544c28f,0x9b984dc1654c27a60b70,0x5c7654c335dcd71d9530,0x8c2b560773d9530ad783,0x5cd5014230f513154050,0x14230dd1319c0508c356,0xd39549c0508c35a54a70,0x4c4508c3d15493114230,0x8c3c55513114230dc572,0x5957314230d95744c450,0x14230a3f86550508c317,0xf5131941508c21fe1d65,0x4c5508c2d660e5054230,0x8c317dd95354230cd776,0x58531542308f581dd950,0x54230fc1524c5508c3b4,0xf91644c5508c3e455131,0x4c5508c3d41953154230,0x8c3b4dd93154230f5365,0xdc54154230dd3764c550,0x54230abb86551508c36c,0xb3b85591508c38ed9564,0xd95508c25ea1c6554230,0x8c2bc6077654230b3984,0x54931942309f181dd950,0x94230f15544c6508c3d1,0xb5b8054e508c275e1d31]
private def g63D5Pg10 : Array Nat := #[0x552508c3175957394230,0x8c3d4d453194230a3f86,0x5493194230ed1614c650,0x94230f19544c6508c3d2,0xf91544c6508c3f054931,0x4c6508c3e45913194230,0x8c3d49953194230f5165,0x61d3194230dd1754c650,0x94230bd3874c6508c2f4,0xb3985506508c3ca54941,0xd46508c39c5875194230,0x8c2ce6135194230b6982,0x5516194230e695258650,0x94230f61525c6508c38e,0xf31545c6508c3745cd71,0x9c6508c3d854a7194230,0x8c3cc5527194230bd183,0x5cd5294230f295454a50,0x94230f296454a508c3d2,0xf19545ce508c3ca61152,0x552508c2aee195494230,0x8c38e2195494230b3b81,0xe195494230b398655250,0x94230b3b86552508c38e,0xb7181996508c38e59564,0x996508c2da60a6594230,0x8c3715c931d4230b3984,0x5d931d4230d95744c750,0xd42309d5874c7508c335,0xc77655c7508c35554d71,0x5cb508c35354d72d4230,0x8c3475d153d4230c6f65]
private def g63D5Pg11 : Array Nat := #[0xd9573d4230c5d7654f50,0x4c630c3f655d3508c317,0x99d84dc1318c27360b70,0xdc1318c257617704c630,0x8c3d1549514c6308dd86,0x54b514c630bd280d4531,0x4c630bc582d45318c3d1,0xd5775d45318c2e561351,0x585318c2b5a1b514c630,0x8c3b1549614c630e9564,0x611614c630e955458531,0x4c630b9584d85318c3a5,0xa9f86551318c2e5e0554,0x5d5318c2e5e05644c630,0x8c2b5e05764c6309db80,0x548704c630dd1701c131,0x4c630f91541c1318c3f0,0xdd1751c1318c3e459070,0xdc1318c2f4614704c630,0x8c2e5613704c630bc582,0x61b704c630b5585dc131,0x4c630fc152dc1318c2b5,0xf9164dc1318c3e455370,0xdc1318c3749d7704c630,0x8c2f461b704c630bd185,0xa01524c630fc18054931,0x4c630f8554549318c3f0,0xf8584549318c3e159152,0x551318c3e4601544c630,0x8c3a5219544c630f9280,0xe19544c630b958655131,0x4c630b9786551318c3a5]
private def g63D5Pg12 : Array Nat := #[0xe9765591318c3a559564,0x195318c2e5e15644c630,0x8c2f1608654c630bd280,0x594654c630b958419531,0x4c630bc582995318c395,0xbd280d95318c2e561265,0x1d5318c2e5613654c630,0x8c2f1608754c630bd280,0xe01754c630b95841d531,0x4c630bd2809d5318c2f4,0xb95849d5318c2f160a75,0xdd9318c355dd6754c630,0x8c2ece057050630b5585,0x6067050630f19535c141,0x50630f19539c1418c2ec,0xb978154d418c32bdd952,0x54d418c3875955350630,0x8c327dd95350630d1f75,0xe015350630f188054d41,0x50630f178154d418c3c6,0xd1f7654d418c3475d953,0xdd9418c22fe197550630,0x8c22f61776506309ad82,0x54a70d4630cf1619c351,0xd4630e6552587518c35a,0xcd573587518c3395c961,0x587518c32d5d161d4630,0x8c3875915358630a7785,0xe055358630ab78159161,0xd8630ab781551618c2b5,0xd1d7454f618c38759153,0x9c1528c2dae157054a30]
private def g63D5Pg13 : Array Nat := #[0x8c2da6167054a30da974,0x5955354a30f0d5454d52,0x54a30d8d745cd528c393,0xe2f65551528c3335d973,0x5d1528c2abe195454a30,0x8c2abe197454a30cae76,0x6167654a30a6f855d952,0x54e30e59651c1538c29b,0xb9984dc1538c2f260b70,0xdc1538c3965977054e30,0x8c27360b7054e309d581,0x61b7054e3099d84dc153,0x54e30e1d65551538c237,0xe1d65591538c2a7e1954,0x195538c2c7e156454e30,0x8c2d36086554e30b5a80,0x6116554e30b1d8419553,0x54e30b5581995538c387,0xd59701c1538c2c761365,0x1c1538c356dc07054e30,0x8c3565c47054e30c5f76,0x6047054e30d5b711c153,0x54e30f19641c1538c2d6,0xb5581dc1538c356dd870,0xdc1538c2d360b7054e30,0x8c29761b7054e30b1d84,0x6077054e30f5181dc153,0x54e30f4982dc1538c2d6,0xf1984dc1538c3c659370,0xdc1538c39661b7054e30,0x8c2d6e017154e30b5986,0x6077654e30b1f8159153]
private def g63D5Pg14 : Array Nat := #[0x55230e5581dd9538c2d5,0xcbb765c1548c2cee1570,0x5cd548c2ce6167055230,0x8c2ad6077655230c9f76,0x60b7655230aad82dd954,0x55230cb581dd9548c26b,0xcad82dd9548c22f60776,0x595648c32760f7655230,0x8c22fa1f6559230c3f75,0xa03655963087f8759465,0x99630a3d84d95658c29e,0xcd9739c3658c31dd9571,0x5c7658c3355cd71d9630,0x14355dcd3154050cb574,0xdcd6354050c77764c550,0x54050c7581dd95014317,0xf53734c5501421f60f76,0x58d501439cdd93154050,0x1429ea1d6354050e5b73,0x60f7654050a7b865cd50,0x98050e65524c6601429e,0xe65525c6601438d55131,0x54e601439554d7198050,0x143c5e0d544c450c5d73,0xe0d644c450e378655131,0x54c5097581dc153143a5,0x93d84dc1531425b60b70,0x1c1531429d6077654c50,0x14317dd87054c50d5970,0x6067054c50a5f865c153,0x54c50c5f769c153142d5,0xb4d82dc153142d560770]
private def g63D5Pg15 : Array Nat := #[0x5d153142c76137054c50,0x14297e197454c50c5f76,0x6077654c50c5f76dd153,0x94150ad5819c16314395,0xe57634c6505435954971,0xd8e5054395d853194150,0x542b560f614c550c5d73,0xd8d524c550ad581d8d31,0x4c550e9554d8d31543b1,0xe5785d8d31543a561363,0x5513154395553614c550,0x54387d91544c550b5880,0x6077054d509f181dc153,0x54d50e5b631c153542f4,0xb7181dc1535431ea1870,0xd8d5354396d8f7054d50,0x5430fdd574d8d50e1d84,0xa0375d8d50a3f855d363,0xd4250a3d84dd7635429e,0xd55734c750943595c931,0x4c7509434d5d131d4250,0x943595c961d425097587,0x5d961d4250d557358750,0xd425097587587509431d,0xc6d635cb509431d58d71,0x58f50943175cd63d4250,0x9435560573d4250c3d74,0x58d514c650c5d865cf50,0x4c650b6582d453194395,0xb3584d4531942d560f51,0x58d31942d5e05534c650,0x942cde05544c650c5d75]
private def g63D5Pg16 : Array Nat := #[0x551704c650f61525c131,0x4c650f61529c131943cc,0xf255454931943cc55270,0x5493194339dd9524c650,0x943595d9524c650f2584,0xdd9544c650d677654931,0x4c650f3080551319432d,0xf178355131943cce0154,0x551319434d5d9544c650,0x942d960a754c650d3776,0x549704c650b35849d531,0x4c650f19545c131943d2,0xf19549c131943d254a70,0x55131942d5e05544c650,0x943c6201544c650e1d64,0xe05544c650f1b8055131,0x4c650d58805d531943c5,0xd57815d53194356e0175,0x54e3194317e19754c650,0x943d4e01538c650f5080,0xe01548c650f308055231,0xcc650f455258731943cc,0xd557558731943c555161,0x55331943c620154cc650,0x9435620175cc650f1b80,0x5c961d4650d5b805d731,0xd4650d55735875194359,0xc5d7358f519431d5d961,0x5cf519435620173d4650,0x9435560573d4650d5b80,0x54d5258650b578154d61,0x58650f465354961943d1]
private def g63D5Pg17 : Array Nat := #[0xe6763549619439958d52,0x5496194359dcd5258650,0x943d1a0d5258650f4583,0x5515358650e658654961,0x58650f165454d61943c5,0xd577354d619439558d53,0x54d61943d42015358650,0x943955915358650f5380,0xdd15358650e576454d61,0x58650b6582d4d6194355,0xcd77358d61942cd61353,0x54961943995487058650,0x9439961d5258650e6575,0x5cd5298650e668754961,0x98650e556354e6194359,0xf538054e61943d420153,0x54e61943555d15398650,0x943355cd6398650e5786,0x2015354a50b688054d52,0x54a50f4b8054d52943d2,0xb6581d8d529439359153,0x5cd52942da2017354a50,0x9434b5d17354a50b6b80,0xe017354a50f48805cd52,0x54e50e4f865cd52943d2,0x9f181dc1539434e55070,0x1c153943c65507054e50,0x942f46077054e50f1a54,0x9537054e50f1954dc153,0x54e50e59631c153943c6,0xe5963dc153942dc60770,0xdc1539425d6077054e50]
private def g63D5Pg18 : Array Nat := #[0x9424f6137054e5096d82,0x6056354e50c5d63dc553,0x54e50b5581d8d5394395,0xd5b701c153943565c070,0x1c153943565c47054e50,0x942d66047054e50d5b71,0xdd07054e50d59741c153,0x54e50b59841c15394356,0xb5581dc15394356dd870,0xdc153942d360b7054e50,0x943565c77054e50b1d84,0x6077054e50d5b71dc153,0x54e50b5981dc153943d4,0xf1984dc153943d260b70,0xdc153942d66137054e50,0x942d661b7054e50e5986,0xe017154e50b58805c553,0x54e50a5f865c553942d6,0xb5581d91539435620371,0xdd953942d6e017454e50,0xd42c76137654e50b4d82,0x2015358750cb58759131,0x54f50a6c8054d62d429d,0xe358159153d430f59070,0xdc163d430fa1d6454f50,0xd42b360b7058f50ad581,0xe117158f50a9d84dc163,0x18131ad581dd163d42b5,0xd5753dc5604c79954951,0xd47604c755d4d7198131,0x4c7395cb51d8131e6552,0x60f51d8131ae582d4760]
private def g63D5Pg19 : Array Nat := #[0xd8131cb574d47604c6b5,0xc7575d47604c6ad61351,0x54b604c63d61f51d8131,0x4c71b5d552d8131cad74,0x60172d81318ed8754b60,0xd8131ce5815cb604c73a,0xccd835cb604c73354d72,0x5cb604c72b55172d8131,0x4c6b5e0553d8131cad84,0xe0554d8131c9d7454f60,0xd8131c3d75553604c6ad,0xc77815d7604c62f61d54,0x5d7604c71b60975d8131,0x4c70f61175d8131c5d83,0x20173d4531d65529c351,0xd4531d97835d3514c675,0x9cd82dc1534c72d61974,0xdc5534c6676137054d31,0x4c675a037154d31e5765,0xe0d7155131a5e80d9553,0x55131cb4765c5544c6e5,0xd9773dc5544c7655cf71,0xdc5544c6e560f7155131,0x4c72d9db7155131cb576,0xe0f7155131d9583dc554,0x55131b97815cd544c765,0xb9581dcd544c7271d973,0x1d9544c7279db7355131,0x4c6ab6087655131aba80,0x6167655131abb805d954,0x595318ed82dc1654c68f,0x8f787580604c62f61370]
private def g63D5Pg20 : Array Nat := #[0x580604c7b85496018131,0x4c7ac5516018131ed383,0xe1d6518131cf38758060,0x58131ab584981604c63d,0xd3775551604c759dd552,0x195604c6bca006558131,0x4c6bca0265581318f687,0x6126558131ae58299560,0x98131c7775995604c6ad,0xcb574d82604c6b960b60,0xd82604c6ad6136098131,0x4c7655d17398131a7585,0x61974981319b78755260,0xd8131da57454b604c72d,0x9e58754b604c7595d552,0x5cb604c77860172d8131,0x4c76955172d8131dc583,0x99572d8131da5845cb60,0xd8131d3575553604c739,0xcb6655d3604c66d61d54,0x997604c6b960a65d8131,0x4c71d5d665d8131ab584,0x61175d8131d65825d760,0x54931bc7835c1524c74d,0xda5749c1524c6d9e1570,0x9c1524c6d96167054931,0x4c7e1e0d5454931ae686,0xe0d7454931f256555152,0x54931b67855d9524c7e1,0xdb1701c1544c6d961676,0x5c1544c765dcc7055131,0x4c6cde157055131b9783]
private def g63D5Pg21 : Array Nat := #[0x6167055131d97739c154,0x55131ab6869c1544c6cd,0xb9583dc1544c6e960b70,0xdcd544c6ad61b7055131,0x4c7651db7355131b9680,0xa007655131d9676dcd54,0x55131ba5821d9544c6ec,0xbb3805d9544c72d5d876,0x9d9544c6cd6167655131,0x4c67960b7059531cb776,0x61974995319b584dc165,0x181318df87580604c72d,0xec952580604c7b4e0560,0x580604c7a65516018131,0x4c736e1d6018131cd975,0xe057518131b978155060,0x58131d4f75549604c675,0xd1f75551604c6e5e0554,0x551604c755dc55458131,0x4c765dc65458131d1f74,0x2016558131d5771d5160,0x98131c5f75595604c6b6,0xa9d84d82604c6b360b60,0x5c6604c6976176098131,0x4c7659d17198131d9574,0xe1d5498131b978155260,0x98131d5571552604c667,0xd5571d52604c7655c654,0xd92604c7355c56498131,0x4c63761f6498131cd571,0xe016598131c9d769d260,0xd8131c5d75596604c6b6]
private def g63D5Pg22 : Array Nat := #[0xd4d7554b604c7635d152,0x5cb604c67361d52d8131,0x4c77160572d8131dc980,0x61172d8131d8d545cb60,0xd8131ccd655cb604c763,0xd1d75553604c6e5e0554,0x5d3604c66761d54d8131,0x4c75360975d8131c9d65,0x6077055131d1d845d760,0x551319cd82dc1544c675,0xe5765dc5544c63761b70,0xdc5544c675a037155131,0x4c765d937155131d9564,0xddb6455131b1d85d9154,0x55131b5781595544c727,0x9db805d9544c6c7e1165,0xdd9544c675e057655131,0x4c7665c070551319d581,0xdc57055131d97711c154,0x55131b97815c1544c765,0xb95819c1544c765dc670,0xdc1544c6a7a1a7055131,0x4c6e56077055131d9771,0x61b7055131b8d82dc154,0x55131b9680dc5544c6a7,0xd9576dc5544c7651db71,0xdc5544c7659db7155131,0x4c765a037155131d9480,0xa007655131d9686dc554,0x55131b8d821d9544c6e6,0xb9b805d9544c7275d876,0x1c1544c727dda7655131]
private def g63D5Pg23 : Array Nat := #[0x4c755dc47055131d5970,0xdc67055131b57815c154,0x55131b5581dc1544c755,0xa5d86dc1544c6d360b70,0x5d9544c6d5a037155131,0x4c6d5e057655131b5b80,0xe056559131b5581dd954,0x59531ad781597644c6b5,0x99d84dc1654c67360b70,0xd95654c795d977159531,0x4c7365c07059531a5e80,0xdc27059531ad7815c165,0x59531ad5819c1654c736,0xacd82dc1654c735dc770,0xdc5654c6a76137059531,0x4c735dd37159531ad680,0xe057459531adb805d165,0x54e31dd1701c1538c6b5,0xdd3709c1538c6d5e1570,0xdc1538c6d56167054e31,0x8c6e56137054e31bc582,0x5c07055231ad586dc153,0x55231b37855c1548c76c,0xba582dc1548c6cd61670,0xdc1548c6e560f7055231,0xcc7665c07055331ab586,0x6167055331b1f855c154,0x55331b9581dc154cc6c7,0xa9d86dc154cc6e360b70,0x5c165cc7365c07059731,0xcc736dc27059731a5f85,0x6077059731a5d859c165]
private def g63D5Pg24 : Array Nat := #[0x59731acd82dc165cc6b5,0xcd9701c163d46a761370,0x1c163d47355c47058f51,0xd47355c67058f51ad581,0x6077058f51ad5819c163,0x58f51acd82dc163d46b5,0xad7805c563d46a761370,0x5c563d46b5e117158f51,0x54ab56077458f51e5785,0x6077558152b6581dd560,0x98152ec5635c66054b59,0xc6d7558e6054b595d571,0x58e6054bb22016398152,0x54b335d16398152ecb80,0xe156398152e4d7558e60,0x54d52d2d541c15354b93,0x9ad84dc15354a7960770,0x5515354bc360d5454d52,0x54b725c07054d52f0f83,0x5517054d52f0d541c153,0x54d52bc5819c15354bc3,0xbc581dc15354bc355270,0xdc15354bc35537054d52,0x54bc321d5454d52b8d84,0x6077058d52cad641c163,0x58d529ad84dc16354a79,0xe8f835916354ba360d64,0x1c16354b725c07058d52,0x54b53dd47058d52e8d64,0xdd57058d52e8d645c163,0x58d52b4f855c16354b53,0xd4f759c16354ba359270]
private def g63D5Pg25 : Array Nat := #[0xdc16354ad36167058d52,0x54ba35937058d52bc581,0xdd77058d52b8d84dc163,0x58d52e8c875916354b53,0xd4c805d66354ad3a0375,0x5d66354b536017598d52,0x54f53e017598d52d4e80,0xe1d6018153e5b5358060,0xd8153b5a80d4c6054e3e,0xd4f535cb6054f55d4d71,0xd4f6054ed6a0353d8153,0x54f395c971d8153d1d74,0x60d71d8153cb5745c760,0xd8153cb5545c76054f35,0xcad745cb6054f2d61171,0x5cb6054f3960572d8153,0x54f2b55172d8153ccd83,0x60574d8153cad845cb60,0xd8153c9f835d36054f2d,0xd55819c35354f0fa1574,0x5806054e76e1d6018153,0x54f365c560181538df87,0x9516018153e995458060,0x18153e5b855806054fa6,0xadb875806054f36e1d60,0xd806054eb56076018153,0x54ea76136018153acd82,0xe1d6418153cd571d8460,0x58153ad5819816054e37,0xd1f759516054eb620161,0xd826054f355c76098153,0x54eb360b6098153ad581]
private def g63D5Pg26 : Array Nat := #[0xe016198153a9d84d8260,0x98153d95745c66054eb6,0xd95545c66054f555d571,0x5c66054f656117198153,0x54f659d27198153cd586,0x5d65498153d55759c660,0x98153c5d755926054f47,0x8dd87d926054f175d764,0x9d26054f475d57498153,0x54f475d67498153b8d82,0x5c961d8153c9d769d260,0xd8153c9d745876054f33,0xcd571d876054eb6a0361,0xd876054f335cb61d8153,0x54f715c971d8153c9d74,0x5d571d8153d95745c760,0xd8153d95545c76054f55,0xd95845c76054f6595171,0x5cb6054f35a1971d8153,0x54f535d572d8153d8d74,0x55172d8153dc5815cb60,0xd8153d8e545cb6054f63,0x9cd855cb6054f6361172,0x9536054f33a1972d8153,0x54f475d574d815399d87,0x9d975d8153d95815d360,0x585539cd82dc16154f17,0xad581d936154e6761370,0xdc16454ee36087655153,0x54e7360b70591539d581,0xe1d601815397b8758060,0x18153e5b735806054e1f]
private def g63D5Pg27 : Array Nat := #[0xc7b875806054f96e0d60,0xd806054e9ee1d6018153,0x54e9b60b6018153a7581,0x6126058153a3d84d8060,0x98153a7581d826054e8f,0xc3d74d826054e9b60b60,0x5c66054e8f6136098153,0x54f4d5d17198153d5573,0x5d17398153d55739c660,0x98153d35815d26054f47,0xd65725c76054f0f61974,0x5c76054f555cd71d8153,0x54f4d61171d8153d3574,0x5d172d8153d4d735cb60,0xd8153d65815cb6054f4b,0xd1d745cf6054f4b61172,0x5d36054f4d60574d8153,0x54e5b60b7058553c3e86,0xe05705865393d84dc161,0x59353ad5819c16194eb5,0xa3f855c164d4f2e5c070,0xdc164d4e8f6167059353,0xd4eab60b7059353ab581,0x5897198353a9d83dc164,0x98353e35645c660d4f99,0xe3b8059260d4f8e20164,0x5c164d4f4e5c07059353,0xd4ecd6077059353a3f86,0x60f7059353b2d82dc164,0x16004200b00160002c7,0x2f00ae024008201d0066,0x2013a04b010603800ca0]
private def g63D5Pg28 : Array Nat := #[0x1de07001aa061016605,0x28a099023e08a020a07d,0xe0ba02da0b302be0a60,0xa0e5038e0e203820d503,0xee03b20eb03a60e8039,0xf903de0f603d20f103be,0x4040a10103f60fc03ea0,0x42e10a0422107041610,0x48211d046e1180452111,0xc612c04aa12904961240,0xa13904de13604d213304,0x142050213f04f613c04e,0x53053e14c0522145050e,0x57a15b056615805521,0x5ae16a059a163058616,0x5e217705d617405ca16f,0xe182060217f05ee17a0,0x218b0626188061a18506,0x1980652193064618e063,0xa906961a2068219d0666,0x806d21b306c61b006b21,0x70e1c006f21bb06e61b,0x7421cf072e1ca07221c5,0x761dc076a1d7074e1d20,0xa1e5078e1e207821df07,0x1f007b21eb07a61e8079,0xff07f61fa07da1f507ce,0x8081a205080e20208021,0x856212083a20d082e20,0x88221f086e21a0862217,0xb6228089a225088e2220,0xa23508ce23208c222f08]
private def g63D5Pg29 : Array Nat := #[0x23e08f223b08e623808d,0x4b091e24609122430906,0xe096a257095625009322,0x9a6268099a263097e25,0x9d227309c627009ba26b,0xfe27e09f227b09de2760,0x228b0a262840a0a28109,0x2960a4a2910a3e28e0a3,0xa50a8e2a00a7229b0a5e,0xaba2ad0aae2aa0aa22,0xade2b60ad22b30ac62b,0xb022bf0af62bc0aea2b9,0x2e2c80b1a2c50b0e2c20,0xa2dd0b662d60b4a2cf0b,0x2ee0baa2e90b862e00b7,0xfd0bee2f80bda2f10bbe,0xe0c323090c1e3020c022,0xc6e31a0c5a3150c4630,0xca23270c8e3220c7a31d,0xc63300cba32d0cae32a0,0xa3390cde3360cd23330c,0x3460d123430d063400cf,0x550d4e3500d3a34d0d2e,0xd7a35d0d6e35a0d623,0xd9e3660d923630d8636,0xdc236f0db636c0daa369,0xe63780dda3750dce3720,0xa3850e0e3800df237b0d,0x39a0e523910e2e38a0e1,0xb30ec63ac0eaa3a70e86,0x20f023bf0eee3ba0ee23,0xf263c80f1a3c50f0e3c]
private def g63D5Pg30 : Array Nat := #[0xf4a3d10f3e3ce0f323cb,0x6e3da0f623d70f563d40,0xa3e50f8e3e20f823df0f,0x3f00fba3eb0fa63e80f9,0xff0fee3fa0fe23f70fd6,0x8101a405100e40210023,0x104e412103a40b102640,0x8a41f106e418105a415,0xde43210ba42b109e4261,0xa447111644210fa43d10,0x45a1162455114644e112,0x65118e462118245f1176,0x11ba46b11a6468119a4,0x11e647811d247311c647,0x212483120647e11f247b,0x4e48e123248b12264881,0xa49d1266498125a49512,0x4ac12a24a712964a4128,0xb712d64b412ca4af12b6,0x12fa4bd12ee4ba12e24,0x132e4ca131a4c513064c,0x3524d313464d0133a4cd,0x764dc136a4d9135e4d61,0x24ed13ae4e6138a4df13,0x4fa13e24f713d64f413c,0x91416504140a4ff13f6,0x8145a515143e50e142a5,0x14a65281492523147651,0x4ea53914de53414ca52d,0xe542150253f14f653c1,0x254b1526548151a54515,0x558155a5551546550153]
private def g63D5Pg31 : Array Nat := #[0x6b15a6566158a55f156e,0x15fa57b15d657015ba5,0x161e5861612583160658,0x662597164e590163a58b,0x865a0167a59d166e59a1,0xa5b116be5ac16a25a516,0x5bc16ea5b916d65b416c,0xc917165c417025bf16f6,0x6174a5d1173e5cc172a5,0x177e5de17725d9175e5d,0x7ca5f117ae5ea179a5e3,0x660017f25f917de5f61,0x260f183660c182a60718,0x61e1872619185e616184,0x29189e6261892623187e,0x818da63518ce62e18b26,0x190663e18f263b18e663,0x94264d192e6461912643,0xa6666198265d195e6541,0xa67719d667419c266d19,0x68a1a1a68319fe67e19e,0x991a4e6901a3a68d1a2e,0x61a926a11a7e69e1a726,0x1ab66ac1aaa6a91a9e6a,0xada6b51ace6b21ac26af,0xfe6be1af26bb1ae66b81,0xa6c91b1e6c41b0a6c11a,0x6d41b426cf1b366cc1b2,0xe31b866e01b726d91b56,0xe1bb26e91b9e6e61b926,0x1bd66f41bca6f11bbe6e,0xbfa6fd1bee6fa1be26f7]
private def g63D5Pg32 : Array Nat := #[0x1e7061c127031c067001,0x270f1c3670c1c2a7091c,0x7181c5a7151c4e7121c4,0x231c867201c7a71d1c66,0xc1caa7291c9e7261c927,0x1cce7321cc272f1cb672,0xcfa73d1cee73a1ce2737,0x1e7461d127431d067401,0xa7511d3e74e1d327491d,0x75a1d627571d567541d4,0x631d867601d7a75d1d6e,0xc1daa7691d9e7661d927,0x1dce7721dc276f1db676,0xe0a7811df677c1de2777,0x3e78e1e2a7891e1e7841,0xa7971e567941e4a7911e,0x7a21e8279f1e7679c1e6,0xad1eae7aa1ea27a71e96,0x61ed27b31ec67b01eba7,0x1efe7bc1eea7b91ede7b,0xf2a7c91f1e7c61f127c3,0x767da1f527d11f3e7ce1,0x27eb1fa67e81f927e31f,0x7f81fd27f31fc67f01fb,0x320067fe1ff27fb1fe6,0x2204280f203680c20228,0x207681c2062815204e81,0xca82d20ae8282092821,0xe84220fa83b20e68362,0x284f213684c212284521,0x858215a855214e852214,0x632186860217a85d2166]
private def g63D5Pg33 : Array Nat := #[0xc21aa869219e86621928,0x21ce87221c286f21b686,0x1f287b21e687821da875,0x16884220a88121fe87e2,0xa891223e88e223288922,0x89a22628972256894224,0xa7228e8a0227a89d226e,0x622d28b122be8ac22a28,0x22fe8be22f28bb22e68b,0x3428cd23268c823128c3,0x6e8da23628d723568d22,0xa8e723868e0237a8dd23,0x8f223c28ef23b68ec23a,0x323fe8fc23da8f523ce,0x2244290f242e908241a9,0x247e91e246a917245691,0x4a29272496924248a921,0xce93224c292f24b692a2,0x293b24e693824da93524,0x9462512943250694024f,0x55253e94e253294b2526,0x257a95d256e95a255a9,0x25ae96a25a2967258e96,0x5e297725d697225ba96d,0x3698a2622985260697e2,0x2995264e992264298f26,0x9a4268a9a1267e99c266,0xb126be9ae26aa9a92696,0xc26ea9b926de9b426ca9,0x27169c227029bf26f69b,0x7429cf27369cc272a9c7,0x7e9dc27629d5274e9d22]
private def g63D5Pg34 : Array Nat := #[0xa9e9279e9e6278a9e127,0x9f227c29ef27b69ec27a,0xfd27ee9fa27e29f727d6,0xc282aa09281ea04280a9,0x284ea122842a0f2836a0,0x88aa21286ea1a285aa15,0xbea2c28a2a272896a242,0xaa3b28dea3628caa3128,0xa4c292aa49290ea4228f,0x5b2966a58294aa512936,0xa29a2a67298ea62297aa,0x29dea7429caa6f29b6a6,0xa02a7f29f6a7c29eaa79,0x36a8c2a2aa892a1ea842,0xaa972a56a922a42a8f2a,0xaa62a8aaa12a76a9c2a6,0xb12abeaae2ab2aab2aa6,0xa2ae2ab72ad6ab42acaa,0x2b06ac02afaabd2aeeab,0xb2aac92b1eac62b12ac3,0x4ead22b42acf2b36acc2,0x2adf2b76adc2b6aad72b,0xaea2ba2ae72b96ae42b8,0xff2beeaf82bd2af12bb6,0xe2c32b0b2c1eb042c02a,0x2c5eb162c52b132c46b0,0xcc2b2d2ca6b242c8ab1b,0x6b402cf2b372cd6b342,0xab512d2eb4a2d22b472d,0xb6c2da2b612d7eb5c2d5,0x892dfeb7e2df2b792dc6,0x62e52b932e46b902e3ab]
private def g63D5Pg35 : Array Nat := #[0x2e76b9c2e6ab992e5eb9,0xe9aba52e8eba22e82b9f,0xc6bb02ebabad2ea6ba82,0xabb92edebb62ed2bb32e,0xbc62f0abc12efebbe2ee,0xd52f46bce2f32bcb2f26,0x42f8abe12f7ebdc2f62b,0x2fb6bec2faabe92f9ebe,0xfe2bf72fcebf22fc2bef,0x6c002ffabfd2feebfa2,0xac09301ec063012c0330,0xc123042c0f3036c0c302,0x1d306ec1a3062c15304e,0x63092c233086c20307ac,0x30d6c3430cac2f30aec2,0xfac3d30eec3a30e2c37,0x26c483112c433106c403,0x2c53313ec4e3132c4b31,0xc5e316ac59315ec56315,0x69319ec66318ac61317e,0x431cac7131b6c6c31aac,0x31eec7a31e2c7731d6c7,0x212c833206c8031fac7d,0x1fc0207f0081c582c863,0xf007c01f004581071608,0xef00bc010b04374bc03,0x10f0ef1f0103c3bc5c04,0xec5700c3a97c03f00694,0x9c03c2f0083c3917c040,0xe2700d17c02c5700b4f8,0xc040c2672b01293c0208,0x42e2523104f0043099ca]
private def g63D5Pg36 : Array Nat := #[0x3d5347c04f007c01f00,0x8050b4928f3b131e0602,0x3219cfc7,0xc0400000000030100000,0x2c10c0b0800000000000,0x20400a042c1002c10b04,0x302c20000,0x68c107041c1000000000,0x1000002c10000e040070,0x18c10b04007041c,0xb04000,0x2c10c0400b040001c100,0xa042c1c3042c100,0x281030c14a0400000b04,0x28c10b0400000c04001,0x2a040000000000000000,0xa81a304000a81,0x3812a04000a810000,0xcc420000000000504000,0x41000000000000000000,0x40c20d040f0040000034,0x2810b0400d04341003,0xe04000000003c01000,0x28e0c200000000,0x28c1a3040060400e0400,0x1810,0x43810000000000000000,0xe043810e043810e0,0xc02000070400f0ef00c0,0x3d0c2010c1010c1000f,0xe0400e04381010c10,0x60400e0400]
private def g63D5Pg37 : Array Nat := #[0x33442000000000,0x30100301000003344200,0x0,0xe2040000000000000000,0x3010c040800c04001c41,0x10c06083024183047108,0x400010c4200301020010,0x40,0xa40400000000000,0x39442001c10000000,0x1000000000000a404000,0x1c4043010000000c0430,0x2090430104040000710,0x1003010c0400c06081b1,0x1000010c05c410c0788,0x301000000000000003,0xa4100000029040000,0x1dc420000005104,0x504000000302c20e040,0x2c1000,0x204002040,0x420e0438100000000000,0x81000000f006941002e9,0x800b0400b04001181003,0xb6208302c20000be20,0x3c0100301820c0400c04,0x0,0x16a05a810002a0402a04,0xf842002c103841610784,0x40000000020c183e10a0,0xe1054c1010c1930,0x3810e043810e0400000]
private def g63D5Pg38 : Array Nat := #[0xc0400000000e0400000,0x530400108100042040,0x800205141c5040031410,0xc3070c1000050400ec30,0xa4080000003410e0b080,0xa404003c01000a6,0x302c2038810,0x2c100302c2000002c100,0x21082c10ce3082c10b04,0x10000804841210484108,0x6107841e1040f00714,0x2c10c0b082c10000,0x2c10,0x2c10000000000000000,0x881e2040e20400000000,0x2c1000000000e207,0x0,0x0,0xb040,0x5040000000,0x141000000000,0x0,0xc040260400000000000,0xa104003c0100026040,0x41000000009810000000,0x28,0x4000000093064c10000,0x8c010b7109c8100053,0x320400002604026b,0x2c982024c10000003204,0x404c810000000002604,0x2c200181b20430104040]
private def g63D5Pg39 : Array Nat := #[0xf00410100181060430,0x407c010,0x92040,0x0,0x3010c0400000,0x8306441000000000000,0x1c1020c1020c18304,0xc1b0040b0040b004000,0x1080000000000010c101,0x80000000000003c1253,0x5881008c10f05c012322,0xe20420100881000a20,0x10c10000000000,0xc1000000a30400000000,0xb00400eb0080000003,0x40000000c3070c10000,0x30430107e30800040116,0x88100000002441038c1e,0x4018040000038816207,0x3c1000000e2,0x25010038100,0xd00400344151074410,0x34410000000000,0x2c01003ac020,0xf540805404000000,0x4094040003c1d1040000,0x94910802306c01230,0x5c010000f7008070040,0x2501028810001804062,0x3c122040000000003c1,0x8c102c410000000000,0x3c1b104023040]
private def g63D5Pg40 : Array Nat := #[0x0,0x10e04000000000000000,0x100000023040000008c,0x6405901400580146078,0xc4100004064816004,0x2482002eccc43d204000,0x30c420000604c4115041,0xc2408000089a40800c04,0x48300901b3b10accc420,0x928310c9248215041a92,0x4820c0b7371100009014,0x90,0x3104000000000,0x810e0400006204000000,0x5107441d106881000010,0x68100003441,0x1804000,0xc0100000000000000000,0x46244200000000000002,0x3441d10,0xa50400000000b040000,0xa20400006204000000,0x310400000]
def g63D5 := limbs80 #[g63D5Pg0,g63D5Pg1,g63D5Pg2,g63D5Pg3,g63D5Pg4,g63D5Pg5,g63D5Pg6,g63D5Pg7,g63D5Pg8,g63D5Pg9,g63D5Pg10,g63D5Pg11,g63D5Pg12,g63D5Pg13,g63D5Pg14,g63D5Pg15,g63D5Pg16,g63D5Pg17,g63D5Pg18,g63D5Pg19,g63D5Pg20,g63D5Pg21,g63D5Pg22,g63D5Pg23,g63D5Pg24,g63D5Pg25,g63D5Pg26,g63D5Pg27,g63D5Pg28,g63D5Pg29,g63D5Pg30,g63D5Pg31,g63D5Pg32,g63D5Pg33,g63D5Pg34,g63D5Pg35,g63D5Pg36,g63D5Pg37,g63D5Pg38,g63D5Pg39,g63D5Pg40]
private def g63H5Pg0 : Array Nat := #[0x64018106842800c00194,0x380040c09f0e180021,0x8009000810322081030a,0x30004240070838233000,0x80001048e4c3100e2230,0x1a00380049538f0c004,0x1040414003080410,0x6d158d04000080a14016,0xc0e8208013055ae806,0x30e0404082000d60000,0x82204000010204180020,0xcd0a24352e5c769302b8,0xa912be3053ca12498a40,0xd541628f1e4c02058383,0xdf2d624a13b00000a321,0x6544aba00000002d6393,0x142117c34e89e0001,0x48aa00000000,0x800000058ce293c89e00,0x376000284c0000000066,0x64062b48a552c8c921,0x3b71442e03f84c80,0x1ab70000832800,0x2e0000d978aea0000000,0x1832c00000002608000c,0x888a26c8ef270800083,0xa16000781a0078000203,0x9400049f6c8c111d45cb,0xb29090de40a908a6dd4c,0x1822000049,0x6ca49000064ef4818000,0x5099673c20071c59d62]
private def g63H5Pg1 : Array Nat := #[0x486e000430c000286600,0x1e2b5071c83a9fe000,0xeaf52d00006b5e00c0,0xe000000068a6a5200000,0x1b0b800046da04,0x18b08000ca8ba3e,0x3800000000019b700000,0x717d6a280d8b8f695fcc,0x2a8e41499645158a6000,0x80002020800f16eac4c,0x787472d2848d1bbc0bca,0x45c000186b8000000033,0x612c1c099caf410581c9,0x12fab101321c4821be8,0xc3cfcb600028b400,0x915b0c51648a06625678,0xed5047212580010bf5,0x1e9a81c40007dca42c00,0x2a27a1df07c000000,0x3a4e34058b1b96de31aa,0x7a22000798b4,0x1b5045e5b662cc800000,0x18cfa96760e,0x8523b3dc4780000000,0x32448001ed1880506700,0xdc800000055d1457534,0x9db4b9e35a32e0000868,0x5e4eebda4dce64797fa,0xc02c0000a720b3a17600,0xaaecd59a1e00000010b1,0xda00071edc7000006129,0xe2c2d8b6817800048dfc]
private def g63H5Pg2 : Array Nat := #[0xc4f8000000000103910f,0x1e02e800031b0000727f,0x1cc9f29e00039252,0xd26200050c8201800000,0xe3452d40001860c51,0x680000001484617a0000,0xa0000001e05000067eca,0x612337da9c00006986b5,0x765360c3720260002b64,0x9a06893b480000a518,0x39b4000000000058ea00,0x155adbc9e5cc20001295,0xadb748e334058001ed74,0x241fb34004395b0b051,0x671f0f8aa5d36d0627c1,0x398a1ce2139a308bcaad,0x72580000000b2f5307a,0x3998000583a4102d0800,0xe2a82cadaed4ee27eb3,0x1901b32f000000000002,0x144a3aec000000000042,0x3a756c68000000000,0x589df1801160002896,0x8bb18c28993a000327c0,0xc1a60000000cda409387,0x2a6a1740005aa540d,0x240853eb2c1ec07e0000,0xfb2f800182f68d46aaf0,0x583d8c431dd8c5d9d,0x36c018575bc1b24d29ea,0xa18f44b8b1f0c0a0244a,0x213765a4b2800030ba66]
private def g63H5Pg3 : Array Nat := #[0xd3ab1701349741e8000,0x2c28b2adf5c280014636,0x2d5a50a1a46f8658075c,0x44390e273296b67f5a3,0xafe94de4aa0cc53ab31d,0x72b4a0000000000214a0,0xf221ac0b9bc000000159,0x15701102b92bcac432df,0x53c03e834291a345c8e6,0x2ecef080000799245829,0x63111e6c9ec056a61d1d,0x6780004ce2b6b4907891,0xb19f3ed013054bb829d2,0x48a52b9ac3b230000023,0xa560003042053eae0a14,0x8c821ba880000001c153,0x560c82fe000587200070,0x77502b3880d432086db2,0x8f22a7e23ac4458e8001,0xea6316a1a8479710001e,0xf0c000480964241f8f6,0x1cb970b0fa0c7dad7450,0x624b2ba931b6712f097f,0xd29b32b18830001cb603,0x406a018e25bed3256,0x7b8000e8ab11858bb234,0xb8000c49a180c5620a80,0x709408ec05b82bd8bfc9,0x24db88d4341390001e17,0x79f400070fc0006,0x16c50c0a8c8800000000,0x596d2a80001684800]
private def g63H5Pg4 : Array Nat := #[0x6552b74c007098de8000,0x1d857264d1e00f60,0xd1393967a8e000000000,0xb04b11a40005c6eaca,0xc381d280000062834a61,0x718e98b5c76620f0,0x8cc0001c2c800,0x2c28]
def g63H5 := limbs80 #[g63H5Pg0,g63H5Pg1,g63H5Pg2,g63H5Pg3,g63H5Pg4]
private def g63D6Pg0 : Array Nat := #[0xacbb8aa898e655258650,0x2d1ac8b1aa5c35515354,0x42a6bacc6a954f7558d5,0x10ee6a328221d654e304,0x443aca9ca08876952941,0x510daec698a217c1c131,0x1443b2a96a2885f270d4,0x4510baae7a8a21795cb5,0x5344337b2aa48867765d,0x54d10cbecaa9a2175dc5,0x630843d8a0a610865f63,0x154210eb2a718421ec50,0x4650843e898ca1087d13,0x5394210ed2a528421dc5,0x58d31843aba9a6308759,0x3704c610fa0e098c21b5,0x555131843e2a9263087d,0x96544c610eaaa898c21e,0x755d531843abaa263087,0x7655254610baeea98c21,0x1da54a504c2eab8ca708,0x85d8704c530e72a92826,0x61add85414c36bb0a629,0x985d87054d30cdecaa92,0x4618fd95544c32fb2aa6,0x1187d13194230fa262a8,0x8c61ce552508c3b4a94a,0x63187d0704c630daac29,0x98c61f1549318c3e9b82,0xa8318795644c630f2aa8,0xaa9c612fdd9418c38ea9,0x82a7187587054e30cbac]
private def g63D6Pg1 : Array Nat := #[0xeca9c61c7591538c3adb,0xbb2a0284bf7655230cbe,0x2c6a80a1dc4c5501423f,0x6a94c02867b7654050cf,0xcaa4988a19754e601433,0x9aaa262286e5624c450e,0xcbeeca98a1ad59131143,0x36bb0a62a86d7634c550,0xcbec6a9aa15e1c15354,0x42b6b96a12857571d425,0x50ecaa498ca1575cf509,0x9427bbb26328735544c6,0x650e3aa898ca1d354931,0x1943b2a94632855d754c,0xc650e6aa918ca1d554e3,0x319438eaa6632874d52c,0xd4650adae5a8ca1575d7,0xd61943b2a92c32855d73,0x258650cdaa4b0ca1d554,0x4a619436aa9ac3286e55,0x5354a50eaaa730ca1d95,0x5cd52943a729aa52874d,0xd5454e50e9ce6a94a1d3,0x758d539438f2a2a72871,0x5b7054e50eb0e0a9ca19,0x5b5cb53942afb8aa7287,0x6e5624c750a7ae9a9ca1,0x1ad59131d436ab1a63a8,0x867553587509eaec98ea,0xa18f59153d4336a9ac5a,0x98ced72d8131daae2b1e,0xa631f5d7604c65eba6c0]
private def g63D6Pg2 : Array Nat := #[0x298f6552d4531ecaa4a8,0x8a63755cf514c6f2b96a,0xa698e7765d4531b6ae9a,0xaa26397d95534c6ebb8a,0x4c098ef16018131b6ee2,0x9b0263795cb604c6daba,0xa2a498d7575d8131b6ae,0xe6aa263e95d1524c7d2a,0xb90ca98df27019531f2e,0xae532a636d5d0654c6f2,0xbb2cca98db57499531bc,0x9ae5b0263b6580604c73,0xaebaec098d9d74d8131b,0xcbecaaa26375dc5544c6,0x7abb8aa898f977155131,0x1daee2b2a6397d95654c,0x4b6ab8ac7a8e6d529835,0x52d9ac7302a55bdd5605,0x54b96aa2a6a956d75981,0x153e9eeab1aa5ab59163,0x54e76b96c0a9cf571d8,0x8153abce1a9aa72f5d36,0x6054eeab8cc0a9ed9601,0xd8153b9ae5b02a7755c7,0x26054f3cb00c0a9d9d74,0x2d8153aeae3b02a74f5d,0x8a60d4e9eba6c0a9d6d7,0x3084110c7ac9306a79b5,0x54210443f918420887f1,0x55284110fe4a108221fc,0xd54e10443eaa9c20887e,0x775384110faca708221d]
private def g63D6Pg3 : Array Nat := #[0xbdd8e104437ab1c20887,0x5f77384110beae708221,0x1bdd96104437ab2c2088,0x85f7714c110fb4609822,0x21fcd45304436fb1a608,0x887e9524c110fe6e2982,0x221f6d8d30443eca9a60,0x886f9654c110f72a898,0x82217e5d5304437db2a6,0x60887d5318c110bf6ea9,0x18221b758e30443aea9c,0x460887f3718c110fe6a3,0x918221f654e30443f4a9,0x2c60887b9748c110f72a,0xeb18221bed96304437cb,0x282a0885fb758c110bf2,0xecaa82217ddc550443bd,0x9b8aa0887f13154110cf,0xf2c6a8221de54d50443f,0xfdb9aa0886fb6354110d,0xeeea328221ded9550442,0x3b6a94a0885f57194110,0xcfacb28221d754e5044,0x43f8b8ca0887f1319411,0x10df2c728221de54e504,0x442fcb9ca0886fb63941,0x510be8e098a21de59650,0x1443ebb1a62887e5524c,0xc510deaca98a21ed5513,0x514437b3b262886f7654,0xd4510eeaa7a8a217d9c3,0xf514437bb1ea2886f563]
private def g63D6Pg4 : Array Nat := #[0x354910eeecba8a217d5c,0x955244377b1aa4886ed6,0x6354d10beee2a9a21dbd,0x595534436fb1aa6886dd,0xc7654d10cfecaa9a219f,0xf9d9534427ebb2a6884f,0xd97054d109feeca9a213,0xf5dc553443ed382a6887,0x6df6454d10dbac8a9a21,0x1b71d953443afb2aa688,0x86de7654d10dbaeca9a2,0x21de5c1534436fbb2a68,0x887777154d10ef4e0a9a,0xa219f1d953443afb1aa6,0x68867e7654d10cfaeca9,0x1a21b7d8d634433fbb2a,0xc6884ff7558d10deee2b,0xb1a21af5d3634437bb8e,0xaca8867f65595109faeb,0x3b2a213fdcd654437bb8,0x8261084fd73d9510deae,0x8298421f54c530843ed1,0xa8a61086df634c210f6a,0x2a698421fa54930843f8,0xcaa261087db634c210fb,0xf6ea984217e5d530843d,0xdaa0c61087d5318c210b,0xebaa7184217d5c630843,0x3f8a8c61086dd638c210,0xfd2a518421fc5c63084,0x43ecb1c61087d9538c21,0x10f72e918421ee552308]
private def g63D6Pg5 : Array Nat := #[0x842fdbac61085f9758c2,0x210faa62a8421de94150,0x843f8b8aa1087f13154,0x4210df2c6a8421de54d5,0x50842fdb9aa1086fb635,0x94210eeaa328421f54c6,0xe50843b6a94a1085f571,0x194210cfacb28421d754,0x4e50843f8b8ca1087f13,0x6394210df2c728421de5,0x59650842fcb9ca1086fb,0x5524c610beee098c21de,0x558d31843eaa9a63087e,0xb5544c610faec698c21f,0x7ddd531842fabaa63087,0x7d4704c610deaec98c21,0x1f5dc131843eab826308,0x87d5644c610faaa898c2,0x21f55d131843ebb22630,0x87d5654c610faee898c,0xc21f55d531843ebb2a63,0x3087d7764c610faeea98,0x8c21bd58d51843baa9aa,0xa5087756554610deec6a,0xa9421bbd8d5284376b1a,0xaa7086dd6354e10edeca,0xca9c213f1d9538436fb1,0x82a7087d97054e109fee,0xc8a9c21f55c553843ed3,0x3b2a7086df6454e10dba,0xeeca9c21b75d9538436e,0xd382a7087797054e10db]
private def g63D6Pg6 : Array Nat := #[0xf8eca9c21dd5c553843b,0x6fb1ac70867f7654e10c,0xdeae3b1c21bd5c563843,0x3eca8460986bd74d8e10,0xf3a8318261f6942304c,0xc2eeb8c60986df618c13,0x30f3aa918261f354a304,0x4c36eb2c609879d748c1,0x130bbaeb18261b7d9630,0x4c3bca80a0985df758c,0x4130edaa4282617e9c05,0x504c3aea98a0985ed721,0x14130e7aa828261775cc,0x8504c33eb28a0985bd74,0x354130ef4a0a82613f9d,0xc5504c33fb2aa0985df7,0x6154130f7282a8261f64,0x549504c2fdb8aa0986fb,0xb7354130fb2a6a8261fa,0xed95504c3dcaa2a0987d,0x5d5394130edaa528261d,0x9f596504c39eaa4a0987,0x7d931941309fced28261,0x1de546504c3dca0ca098,0x86fb6194130ef6a32826,0x61fc9c6504c3f8b8ca09,0x987d95394130fd2a5282,0x261ee552504c3edb9ca0,0x986fa7694130bf2eb28,0x82617d5c7504c2fd3b4a,0xa0985dd73d4130bdae5a,0xa82619fd97504c2deba6]
private def g63D6Pg7 : Array Nat := #[0xa62985dc704c5309faed,0x898a61f3549314c3ebb0,0x2a62986dd654c530f3aa,0xea98a61775d5314c36fb,0xb8282986de764c530bbe,0xec2a0a61ee9c1414c3dc,0xea9a82987ad5250530f6,0x7acaa0a61e7dcd414c3c,0xdebaa82986bf6550530d,0xd7aeca0a616fdd5414c2,0x37bb0aa2986be7650530,0xcfecaa8a61db549514c,0xc3b6a96a2985fa70d453,0x30bbae7a8a617b5cb514,0x4c33fb2ea2985bd74d45,0x530ddaa5b0a613f9db51,0x14c36fb9ec2986dd53d8,0x4930fd2e0a9261af5536,0x524c3e6a9aa4987ea705,0x54930f5aa8a9261f35cd,0x5524c376b2aa4987ad74,0x654930ddecaa9261dbd9,0xc1534c3773b2a4986ed7,0x7054d30bb8e0a9a61f61,0x551534c2efb8aa6987db,0xf6554d30dbacaa9a61e7,0x79d9534c36fb2aa69875,0xba7055130f72e0aa261b,0xe7dcd544c2dfb8aa8987,0x73f6555130d7acaaa261,0x1af5d9544c35fb2aa898,0x85fb7059530d7cecaa26]
private def g63D6Pg8 : Array Nat := #[0x61bedc1654c33fb2aca9,0x986df73595309fee2b2a,0xa61bd9c7654c37ab8eca,0x1187795014230dbee7b2,0x8461f54c4508c2fd380a,0xa1185ed7214230edaa42,0x28461775cc508c3aea98,0x8a1185bd7414230e7aa8,0xa84613f9d8508c33eb2,0x9aa1187d53154230ef4a,0xeca84619fd95508c3aea,0xa0aa1187d931542309fe,0x6e2a8461be585508c3dc,0xcaa2a1187e95254230bf,0xf0caa8461ee591508c3d,0x7dbb2a11877b6554230e,0xfaa63284617edd9508c3,0x3aea9ca11876d5294230,0xe7aa928461775ce508c,0xc3ec98ca11867d659423,0x30ef2a328461ee506508,0x8c37cb0ca11877b51942,0x230fe4e328461fc5c650,0x8c3ecb9ca1187e95294,0x4230f72c928461ee5525,0x508c3bd32ca118779659,0xd4230faa63a84617e5d6,0xf508c2f6b96a1185f571,0x4d4230bbae7a8461d754,0xdb508c33fb2ea1185bd7,0x514c630bbee098c613f5,0x585318c3eba8a63187d5]
private def g63D6Pg9 : Array Nat := #[0xd524c630faec298c61f5,0x7591318c3ceaa263187c,0xdf654c630dbaca98c61e,0x77dd5318c2eebaa63186,0x7d4704c630dbaec98c61,0x1f5dc1318c3eab826318,0x87d5654c630fa8ca98c6,0x61f5d95318c3eb32a631,0x187d5754c630fa8ea98c,0xc61f5dd5318c3eb3aa63,0x3187b97050630faeec98,0xc61eb549418c3dd3828,0x831879d7350630f3aa6a,0xa0c61afd95418c35eb2a,0x283185bf7550630b7aea,0x4a8c616fdd9418c2debb,0x2aa31875d5354630edaa,0xe1a8c613f5d9518c33fb,0xa96a3186f561d4630bf4,0xaa7a8c617b5cb518c3b6,0xeba6a3185dd73d4630eb,0xfaeda8c619fd97518c2d,0xaea9ac3184fe76d46309,0xddaa4b0c61af591618c3,0x36eb9ac3186dd5358630,0xd7ae8b0c61af551618c,0xc3aea9ec3184ff755863,0x30b7ae9b0c61af593618,0x8c3f5382a5187e97054a,0xa30f9ae6a9461f354d52,0x28c3d6b22a5187ad5454,0x4a30ddacaa9461eb5d15]
private def g63D6Pg10 : Array Nat := #[0x528c376bb2a5186ef655,0x54e30fb0e0a9c61bb9d9,0x5538c2efb82a7187db70,0x454e30f3aa8a9c6177dc,0x95538c3ae32aa71879d6,0x6554e30dbacaa9c61d75,0x1c1538c3afb2aa71875e,0xf7054e30ebae0a9c61d7,0x7dc5538c3aeb8aa71875,0xb97055230ebeeca9c61d,0x6fdc5548c3dd382a9187,0x6bd6555230f3ae6aa461,0x1af1d9548c35fb2aa918,0x86bf7655230b7aecaa46,0x616fdc5648c2dfbb2a91,0x186bd6559230f3ae6b24,0xc616fdd5648c35fb2ac9,0xb185ed7219630bf4e032,0x2c619f594658c2deba0c,0xcb184ff7159630cfecab,0x32c61af5d1658c36eb9a,0x4cb185ed7299630beae3,0x1b2c619fd96658c2deba,0x86cb185bd74d9630bf4e,0xe3b2c61bd5c7658c37d3,0xba6cb186dd73d9630dec,0xa62a80a19f981501435e,0xfb9aa02867d6354050ee,0xf2e6a80a19fdd950142b,0x7a98cc02877b7354050e,0xcfaa7300a1bd5c660143,0x3babaa62284fd7398050]
private def g63D6Pg11 : Array Nat := #[0xafee0a98a1bd5d93114,0x43ae382a62867f7654c5,0x50ebce0a98a1d75c1531,0x143aeba2a62875f7054c,0xc50db8e0b18a1d7dd153,0x31436eba2c6286de7058,0x4150beae3282a1b7dd16,0x50543aea9ca0a876d529,0x94150eea63282a1d794e,0x650543bb18ca0a875d31,0x194150cfec3282a1d7cc,0x8e50543bb38ca0a87757,0x614c550afae7282a19fd,0x9d9315436fb1a62a86f7,0x2704c550fe2e098aa13f,0x5d8d31543f2a9262a87f,0xf5764c550f6aa898aa1f,0xf65c1315437b3b262a86,0x7d7614c550fb4e098aa1,0x1b7d9131543aeaa262a8,0x86de764c550dbaec98aa,0xa13f5cf615433ea9ec2a,0xa85f87054d50ddec6a92,0xaa1b7d8d53542fdb82a6,0x6a87db7054d50fb0e0a9,0x9aa1de1c1535436fb22a,0xa6a877b7054d50af8e0a,0xa9aa19f9d953543afb1a,0x6c6a84fd71d8d50afce1,0x3a84a19fdd7635435eba,0x1ea12877561d4250eea6,0xeda84a15f5cf509433eb]
private def g63D6Pg12 : Array Nat := #[0xa8a6328775514c650afa,0xaa698ca1db54931943bb,0xeaa263286dd634c650eb,0xe2e098ca15f5d5319439,0xf2a9263287f2704c650f,0xdeaca98ca1ed55131943,0x3bb3aa6328775754c650,0xbeeec98ca17d5d93194,0x43ed38263287d9704c65,0x50dbac898ca1d7551319,0x9436ebb2632875d754c6,0x650eeac2a8ca1f558731,0x1943bab0ea32867d6354,0x4650afae7a8ca19f58f5,0x61943b6a92c32857d76d,0x58650fcaa4b0ca1d754d,0xd61943baa9ac3287d553,0x358650eeea6b0ca1f594,0xcd619437bb1ac3286f56,0x7058650eeaeab0ca17dd,0x54e619437abaac3286f4,0x76398650deac730ca1dd,0xb54b61942fab9cc3286f,0x6d5354a50ebaa7b0ca1d,0xdb5c15294376b1aa5287,0x76f6354a50edac6a94a1,0x17e1c153943b6b9aa528,0x86dd6354e50bf6e0a9ca,0xa19f595539439eaa2a72,0x287db7054e50fb0e0a9c,0xca1de1c1539436eb22a7,0x72857f7054e50ef6e0a9]
private def g63D6Pg13 : Array Nat := #[0x9ca1d758d53942bfb8aa,0xa72867d7654e50ebec6a,0xa9ca1d75c153943ae382,0xaa72875d7154e50ebee0,0x8a9ca1d759153943afb8,0xa2a72875d7454e50ebec,0xeda9ca1d7dd953943afb,0xbaac7286f57158e50afa,0xaec98ea17d5c7639433e,0xfbb2a7a857c7054f50de,0xbae0b1ea1bd5c563d433,0x6eba2c7a86df7058f50d,0x9fce030263b7dd163d43,0x776a90c098ef55118131,0x1d7aa830263b754c604c,0xc6fbb8ac098cfd751813,0x31bbee6b0263d7d4d604,0x4c7afa9cc098df571981,0x1319faed30263775ce60,0x4c776a96c098ef751d8,0x8131d7aa9b0263b754f6,0x514c6fb386a298cfd75d,0x54d31bb8e0a9a637d5db,0x5544c7ebb8aa698ddf70,0x355131f6ee2aa263ed5c,0xd9544c7cfb9aa898f9d7,0x7655131d7aecaa263af1,0xdc5654c75fbb2a898ebe,0x771595319fee0b2a637d,0xd580604c67f386ca98ef,0xb55418131fcaa430263b,0x7d5d4604c77ab28c098f]
private def g63D6Pg14 : Array Nat := #[0xfe55258131decc0b0263,0x3ed551604c7ebb9ac098,0x8ef66558131de8cab026,0x63bdd82604c6fbbaac09,0x98fd57398131fcaa5302,0x263ed5d2604c7daaa4c0,0x98ef76598131deacb30,0x263ed553604c7f2a96c,0xa498df575d8131deccbb,0xa9263f99c1524c7f2b82,0x2a498fe76554931fcaca,0xaa263f99d9524c7f2bb,0x82a898fb57055131f68e,0xcaaa263eddc1544c7db3,0x3b2a898fb76555131f6a,0xcecaa263ed5d9544c7da,0xb380ca98fb77655131f6,0xece132a637ddc1654c6f,0x6eb00c098df670d9531b,0xf3aa830263f3548604c7,0x6eeba8c098edd6518131,0x1faee2b0263b7981604c,0xc7ceaa2c098fcd525813,0x31f3ca8b0263d7551604,0x4c6efba2c098f5f54581,0x131dbecab0263b759560,0x4c76fb04c098ddf7558,0x8131f9aa530263f55c66,0x604c7aeaa4c098f9d549,0x98131ebea930263e7952,0x2604c76fb24c098edd64,0x598131f3ce930263e75d]
private def g63D6Pg15 : Array Nat := #[0xd6604c76fb2cc098edd6,0x54d8131f9aa5b0263775,0x5d7604c76eb2ec098f9d,0xf6454931f9ac8a926377,0x7dc1544c6ee382a898fc,0x9d6455131faee2aa2637,0xd7595544c7cfb22a898f,0xddf7655131bbaecaa263,0x3e75c1544c7ce382a898,0x8f9f7055131f3ce0aa26,0x63e75d9544c7ce3b2a89,0x98f9f7655131f3cecaa2,0x263d75c1544c7ae382a8,0x898f5f7055131ebce0aa,0x2263d7dd9544c7aebb2a,0xc898dde70d9131dbacab,0xb2a63775d7644c76eb2e,0xaca98ddf7059531bb8e0,0xb2a6377dd1654c7ebb8,0x82ca98edd7059531db8e,0xe8b2a63b7dc1654c76f3,0x386ca98edf7459531dba,0x8e0a9c63b79c3654c6ef,0xb382a718fd57054e31fa,0x68e0aa463f5dc1538c7e,0xdb382a918fb57055231f,0xf38e0aa663eddc1548c7,0x7cf382a998f9d7055331,0x1db8e0b2e63e7dc154cc,0xc76f382cb98edd705973,0x51af8e0a9aa3b7dc165c,0xd473ea9cc1a8f777154d]
private def g63D6Pg16 : Array Nat := #[0xf51af8e0a9ea33f5ce60,0x3d467e382c7a8f757154,0x8f51db8e0b1ea3bd5c56,0x63d476f382c7a8edd705,0x58f51dbae8b1ea3b7dc1,0xd6054b77302c0a96df74,0x198152edeeab02a57bdc,0xce6054b76b1cc0a97e57,0x7054d52edaeb302a57b5,0x1c15354af7b82a6a95ec,0xe7054d52f9ae0a9aa5f3,0x35d15354be7b82a6a97c,0xec7058d52f9ee8a9aa5f,0xf31c16354af7b82c6a95,0x7ce7058d52f9ae0b1aa5,0x5f35d16354be7b82c6a9,0x9ef96018153f9ee8b1aa,0xa73f5c46054fafa98c0a,0xa9f5f5358153d7aa8302,0x2a7bed826054ebfbaac0,0xa9d7d7598153ebea730,0x2a77b5cb6054efab8ec,0xc0a9dbd74d8153ebea7b,0xb02a73f5c76054f7ab8e,0x6c0a9ebd54d8153ddae5,0x6aa2a73f9c36154f5eba,0xc0a9f9f7355153f3ae,0xc0302a7b75806054fecb,0xb08c0a9edf6018153fb4,0xae2302a7b7d846054f6e,0xf2a0c0a9f9d5418153bb,0xbec8302a7b75906054fc]
private def g63D6Pg17 : Array Nat := #[0x6f302c0a9ddd7418153d,0xdbac2b02a7f6d816054f,0xeefb8ac0a9edf6158153,0x3f3ca8b02a7e75516054,0x4fafbaac0a9ddf745815,0x53dbec1302a7f6d82605,0x54f6fb0cc0a9edd61981,0x153bbae3302a7f55c660,0x54fceaa4c0a9fd67198,0x8153dbac9302a7e79526,0x6054fceba4c0a9edf649,0xd8153ebaeb302a7e79d2,0x76054f6fb0ec0a9edd61,0x2d8153bbae3b02a7f55c,0x536054fceaa6c0a9fcd7,0x74d8153f3ae9b02a7e79,0x1c16154faebaec0a9ddd,0x76158553bbee0b0aa777,0x7d916154f6eb22c2a9fd,0x5f7558553bbee8b0aa7b,0xb75936154eef386c2a9f,0xddd74d8553dbec9b0aa7,0x7b79c36154f6e386c2a9,0x9edf74d8553dbae9b0aa,0xa777dc16454fce3b2a8a,0xa9f9f6459153bbee2b22,0x2a7775c76454eef386c8,0xa9e7d6018153ef2c030,0x2a79fd806054fbd300c,0xc0a9e7f6118153cfac23,0xb02a7d7dcc6054ebeb88,0xac0a9f7b6058153cfcc0]
private def g63D6Pg18 : Array Nat := #[0x1302a7d7dcd6054ebfb8,0xcc0a9e7f6098153ef6c,0xe3302a79fd866054f3eb,0xb9cc0a9f767198153eea,0xae3b02a7cf5d26054fae,0x6b96c0a9d7d71d8153ee,0x7ae9b02a7d75cf6054fb,0xbbb0ac2a9d7f7058553e,0xdbae0b0ca75f9c36154f,0xf7ab8cc1a9ede7058653,0x3d7ae0b26a7af1c164d4,0x4f5fb82c9a9ebe705935,0x53e78e0b26a7dd5c660d,0xd4f9f382c9a9f3d70593,0x78037003e0001cfdc164,0x2e4055c09a8105019c02,0x21c040207600db019b0,0x4c15c028804e8096411f,0x7160da41a3832505ea0b,0x842e08260fc41e403a60,0xe428804e7098a1270232,0xc0c17902e485990ad214,0x86cc0d461a3c333062f0,0x83d007700eaa1c94381,0xe6212841787ff0fba1f,0x92411f6236445b889c1,0xdc4ea89c1133e25f44aa,0x55e2a1852e8a49145c27,0xb7c168a2c7057d0aca1,0x3c61a0c1217d22f1c5cf,0x9f233246570c8c18e231,0x8dbf1b3a35d06a20d221]
private def g63D6Pg19 : Array Nat := #[0x7c75b0e8d1c9e38986fe,0xf663dd47a60f1c1e023b,0x109c20ca410c8098fea1,0x288cd11712290444486d,0x4e8492c90691f223ca47,0x935d26684c2c96d92ab2,0x68a18940827be4ed89c6,0xaf6552ca8694d6294c51,0x968e2cca58d4afb95b22,0x48bb117392e205b80b5b,0x104612cc0d97e42f685e,0x196432686410c6d98b23,0x10d2a1a2433f6672ccca,0x6946c84d751ac8353e6a,0x9c5638686fd8dd89b733,0x50e7c9cde39947284e3f,0xb7c768ceb99d583a6c74,0x1e683cb678c8efa1dd93,0x64f629eb13d2c7a24f3e,0xe6c7c88f871f013dda7b,0x9f9a3f0c7dc8faf1f513,0x48fff1fea3f9e7f08fda,0xec81a502aa041405a80,0xa0d3417e82ad04ba0834,0x4909f213142488441073,0x35e866d0c3a17a42cc85,0xa21343fe87ad0eba1ca4,0xd9131224e448288d1113,0x5988b191592297450689,0xa31446008be917322d94,0xdd1b5235646848cd5190,0x78c8ee51d2a39147088d]
private def g63D6Pg20 : Array Nat := #[0xa42a483a90091f723d34,0xf9251a49d491291b9230,0xa28941d27d24e649a492,0xa5714aac954129e25284,0xc12ee25c14b5a96652c2,0xc8c98e5312a6114bec97,0xa6aa4d3a9a09337265a4,0x51383a6f34dbe9b4935b,0xec69d753a4a7434e509c,0x27b94f2e9e453c5a77e4,0x1d400a7f44fc09f693e3,0xe4a195428a84b5044a0,0xa8b3514ca265449a87f5,0xe9476a8e051a6a335463,0x2bca52949ea929521ca3,0xa9ad5332a64d4bfa9725,0x94fe29e1538ca6e54d9,0x4cca965522aa385456a8,0x2ad1557aaa8954aaa815,0x955ac2b4b5660ac55576,0x7caaf455e22bb05700ad,0x2c50586ab085606abf25,0x216612cae5950b219639,0xa04b3d56742ce259aab3,0xad3c5a5eb4a568e2d085,0xb56c92d855af0b5916ab,0xc30b8116f4add55b82b6,0xae915cecb989723ae335,0x61765aec55d70baad74b,0xe40bc6977faef25dcabb,0x2f8b5f0abda97a7af3b5,0xd7fb2fe25f9cbecd7cc]
private def g63D6Pg21 : Array Nat := #[0xb2c0dd815301d602ec0,0x308560fec1e5839b0666,0x9d87f30e36190c27d849,0x308c5c18ae314f6284c4,0x31c5637ec6e58d9b19f6,0xd990a320763f4c7998e9,0x542ca35940325e6494c8,0xb2fe65e2cb9196832bc6,0xd99aa33476674ccb598c,0x7c2cf359d933976706cd,0x34456870d075a04b3fc6,0x49a5bb4aa691ed1b5a30,0xaa4d4a5a87350869ccd3,0x358c6afed5e5ab9b5586,0x2daf4b5c06b66d6b5ad0,0xcded9a5b2ab63a6c4cd8,0xb6e86da8dae5b5636836,0x2db9bb7236e1edc09b7a,0xf6cde89bc737736ebedd,0xb83d7060e08dc00b7ca6,0x9dc49b88d710ee1cdc28,0x216e3f9c7538d67176e2,0xb94c7270e4adc8f39187,0x65cdf398e72e6e599cac,0x47ae8c1d0e39fa73cce7,0xbaaf750ce9add2bba4a7,0x2dd7bbaf175d6eb5dd5a,0x6deed35da3bb2c7622ec,0xbbe8778ceec9dcbbb8a7,0x45e3ebc69788ef095e08,0xa5af481e7f3cd57966f2,0x3da67b16f5c1eb1bd4f7]
private def g63D6Pg22 : Array Nat := #[0xcdf0fbe047bd2f755edd,0xd58fa45f423e777cd4f8,0x3f257e22fc11f713ec77,0xc9fcbbf837ec2fcfdf99,0x570041ffabfda7f9afe,0xc0b9813d020e037c05b8,0xa60aac141823103f606d,0x3b707020d9c19f82fb05,0xc262849d0896101c1e88,0xf6174c2ce854b0a2a137,0x7170dc21a0432c86310b,0x441288190f8e1e7c3a68,0x2a23b445b88ab112221a,0x9eb1386266c4b9896712,0x45598a8b14fe29cc5108,0xb62e945be8b3916062b3,0xc9518f6318461c8c1117,0x46bc8d511a3633cc6658,0xb638cc70c8de31b76368,0xf231e123b8475c8e911c,0xc7d98f991efe3d9479e8,0x7e425c83790391fea3f6,0x187228644dc88e90e721,0xc91291ef23aa46ec8d09,0xba4ad494d927324b248f,0x38926fa4d54996930525,0x4a21941b27e64f2c9d89,0xba54d4a8694f3297a525,0x5fb2bc256acac195772a,0xcb61969b2d1e5964b189,0xd65df4baa97112dd25b3,0x86d30c2611cc0f98052f]
private def g63D6Pg23 : Array Nat := #[0xcca1990d31ca6284c439,0x8666a4cce9991330a65a,0xab534e268b4d0999eb33,0x4dc59b6336926c84d7c9,0x1271bce2a9c1f37ee6f0,0xd273a1a73cce5e9ca339,0x4ee29dab3b0675a4ea09,0x4e79fcf249e2f3c0e77b,0xf613e8e7cb4f829ecf3d,0x501ba01d3fea7efcfc49,0x6a843506ba0a140f2814,0x23543fe87250c9a15d42,0x51bda31b46028b2d135a,0xf2917d214a40147968ec,0x53349c2931d24fa48548,0x52daa58d4b02959d29fa,0x2a9ad5346a6494c26977,0x7cf4f4e9dfd3b2a73d4e,0xd43da853508ea00d3f4a,0xea57d49ba91d51eaa2f,0xa87544ea7fd4e4a9af53,0x55caab7b56deac7556ca,0x96b28d644ac0d57caaef,0xd935ad6b4d5686ace559,0xd734ae415c16b78d6dda,0x22bddd7a0aefd5daaba0,0x4b6046bfed7f0afb95f,0xd866b0b3614ec235832b,0x26c5e58afb1296202c39,0x23f644ac7f58eab1bb63,0x5998b30965c2cae5948b,0x96d0559efb3b76702cd6]
private def g63D6Pg24 : Array Nat := #[0x52f6a0ed345a54b48168,0xdb02b5dd6b6ad5c5aa4b,0x6db35b4bb66f6c8ed87,0x7a16f0edd7dba2b72b6e,0xdc11b8096fdedf55bddb,0xd2e305c5ab89b70e6e12,0x97972bee515c95b91171,0xdd35ba437436e75dcd7b,0x5eee1dda8bb2975e6ea4,0xce77962f1ede22bc0177,0x5edebd957adaf54de8eb,0x22f9ddf20be357c1af79,0xf757e9afc95f7ebed57d,0xe01ec0077fbefea5fc7b,0x77044e075c0df815301c,0x23b842707760ccc17182,0xe173c2db85670a2e123c,0xe70f2e1c3c37b86a70ca,0x49f892711ae213c41b87,0x62c8c55b8a671466271c,0x1f199e318c6178bfb16e,0x7658e5f1c1e36fc6b78d,0x6432c83d8ff31f463c6c,0xc724ee489c8cf9187223,0xa55949328164e0c98b92,0x65aacb1f95d32ace53ec,0x37303e5e5cbbf972f2df,0xd379a1f336664acc5f98,0x6714ce019bb336566b6c,0x4f3c6e780cebd9d2b394,0xfef9f733e0e7b4cf419e,0xe869d0aba0eb4136812c]
private def g63D6Pg25 : Array Nat := #[0xdf458e8a4d12fa22b43e,0x1e3a37746be8cad17ba2,0xe971d2bba4ef493e90cd,0x174f8e9ddd393a6d74c9,0x4b7a91f51d6a26d425a8,0x6ab1d53baa4353e6a68d,0xc358e6b01d5dbab6755f,0x753ae3b5bd6b58d689ac,0x6bffd7e5af975e56bc4d,0x87646ec72d8a1b0f360d,0x9b7b33b660ecb4d94fb2,0xed31da49b45f6856cf6d,0xe36b26d50da95b51369b,0xbc7b73f6ddeda7db19b5,0xee4edc67b87f705edf7d,0x8b7676ebadd31ba13734,0xe8dbccb792ef11ddd1bb,0xaa4a7cb8b0237b76f4cd,0x38060f511e2a3c06189b,0x161b273a4c460e1b9d26,0x9f1c030c1624373e3807,0xe5380638ae3e020b0c57,0x40f8f8062c3960d8c50,0xe018e2a0b82014755a5c,0x196290c31858a4310394,0xb2c1318018a7008a43e0,0x304c60b8081d1f00c60,0x8386d2e0215098c902e,0x1f80657182e020d074b8,0x7088c1f01470707c041c,0x3c07098f8062c304c620,0x6481704038e0e56182c]
private def g63D6Pg26 : Array Nat := #[0x771e020f1c0f83014715,0x7098f014587870980a3c,0x31e030f0f0e131e03078,0x18f0f0e131e030f0f0e1,0x6090c51c1e1f0103c3e0,0x451c1caa3058780e2c38,0xa60b80b8b80430365c5c,0x8083a283840b8201c745,0x18cca1317100303c407,0xf012284840b8201a282e,0x39282e020e4bc0309880,0x5098b80630586ca1310c,0xc74505c180a3a282e080,0x31e024587098083a2f00,0x8a8f0185d384c780b0e1,0x4020da7880f0143a4a6,0x245e014505c18091417,0xf1424205c180e2e131e,0x119b2e0287e016203c03,0x60fc18061da8465c056b,0x4382e1404181c3302000,0x494e930403a6aa929d21,0x9d243c05494e97011355,0xa0c902e028705c180892,0x1009569700c38305c042,0xe1823010384e019505c,0x2a6aa929d24030709c03,0x18755a5c04494e921e0,0x24a7490f0145a6494e92,0x9aaa4a74901039253e02,0x243c052a92982e028c16,0x8c169aaa4a749010929d]
private def g63D6Pg27 : Array Nat := #[0x5525305c05494e921e02,0x8b018253e0186094d808,0x240c494d97015324a7cb,0xe5c580e305a60c129f2e,0x80c3125365c051899253,0x3a4a6cb808305a6494d,0x8ca8402038608c91508,0xb121a232a1007181c335,0x90f01460b0cd62328038,0xe08060e12131e0287090,0xc03e0084e0c032a10902,0xa30386aa129304044467,0xa4a7498201c384a48780,0x8780c5521205c100c9aa,0x143d5494b80a55253a4,0x870cd4232a03076a1197,0x119d225c050e54252e02,0xf4b8f170172e3c5c580b,0x4243c440acb8f171e028,0x94a43c5c46182c3960d9,0x20416ca521e2e24072d,0x43c44780c39294868817,0x4091d94a43c5c780e94a,0x141010383c54708170c0,0xa88f111e030e8b8e102e,0x2e3c5c051d971e2e0287,0xb8f17018765c78980a59,0x31a028ecb8f1701478e4,0xc04185b1e263406298f1,0x1c765298f170191a2a3,0x63c44780c5b294c78981,0xc062d94a63c4c080e3ca]
private def g63D6Pg28 : Array Nat := #[0xa3b294c5c054a531e223,0x8ec78b8b01878ec78b80,0x8b8f01878ec7898f0187,0xc3c3d4460a8f01c78ec7,0xa3454780a3ca63454780,0xc283018787468a8f0183,0x6098c80a1f8300c78ec7,0x9204c0007888c9701060,0xc0005161b212c028c161,0x70c139d223820102c324,0x8182e486c9ce911c048,0x8b8f01060b121b9f1c08,0x50b8b808272e2e2c05cb,0x5c03c5c020f14202e02a,0x4138b8b013171e0198c,0x4b8b80d971700c2e263c,0x1e5c4c03cb8b8062cd18,0x81c3650989810212e2e0,0x4583087021c26223c051,0x1438011486003060870,0x6082040c380143801438,0x80c20808e2c083060821,0x808242003060021cc422,0x4c428700287080060c11,0x10c0410200143850030,0x40e8843b184381060830,0x70f80a2e1840c1043058,0x82c2160e30654308595c,0x40c0041c1140c2160c21,0x50e0040c11d120061000,0x7042022c1842c2041000,0xa040c10f8c20f8c24608]
private def g63D6Pg29 : Array Nat := #[0x8b040c70c20e8c18638,0x84102052420800e0c206,0x21c14c84250502040a4,0x18608c2810c1610c046,0x880e8c3098c216890861,0x408b2a1318243c07080,0x14200860040410cc6083,0x2a01548c24680208082,0x43002020826309521082,0x2a46123401040412a508,0x43002020b192041a80e1,0x82000b1001040412a508,0x8b04043a40421c082180,0x1048c11608086001000,0x81a10c75208702098843,0x1081060988600c841003,0x160021608b060a88800,0xc05182e10600b0688008,0x2c1840ca841002cae305,0x1c2041c10e08028184,0x8003080c20e08b043020,0xe0c218002c6084c610c8,0x80006081018e1848c10,0xc45012430418c4908306,0x8706107061023859204,0xc031c08e0410e840831c,0x1311468b241836210763,0x30c1f00c7426218f1616,0x64813118707841c20438,0x60860810704384087430,0x4187081064210c088830,0x4080825018221106040]
private def g63D6Pg30 : Array Nat := #[0xa1040548c20020305c,0x7055230804608c0404,0x470008102398800d182,0xa21428010c05443a2081,0xe1400a1510018222102,0x442180a88612885088e0,0x7102301040180844304,0xc107881c40e205102062,0x200610004088800c0180,0x21000c102044850031d1,0x18500204c42080a0061,0x404008081c4080331041,0x301c40800010811c0840,0x886302020c665098a10a,0x8080063026285c050809,0xc26208262081021010,0xc206080000131041010,0x1d243103820c1490c249,0x6e2448044c8421d0c230,0x24309243c4183c412204,0x12487883440830535109,0x1e1e210202981c40c3c4,0x883090f106301040c118,0x10304243c41848610487,0x70262187046048418c04,0x14b111061a2220024204,0x68988409882121a20610,0x9951e24428c098830060,0x22309002000951a20c01,0x20c8a8c1701420200406,0x352882c489006a942342,0x80a1310402aa21444788]
private def g63D6Pg31 : Array Nat := #[0x9529461e204623c48b,0x104c4004081000800410,0x1062f10409884331040f,0x71784217842a3402182c,0xc1610020b0888161a340,0x84030220bc4105045822,0x610104a81040002c2042,0x22c1161028d102169620,0x8404202085822c10058,0x25305846182f08630104,0x4160021608cc2003182c,0x11608b063420870b4a08,0x509085182f1062f1042c,0x3210430242e0200305e,0x2610c584c21802c20400,0x116110862c202c22002c,0x748c44058421608086a8,0x22456210305858b01458,0x4a8610b8b0f088389836,0x500d0882c38342253421,0x5c305844161d243c228a,0x702381843a1c20420e04,0x38a0828409887158b00c,0xc6078618e8610c26c4,0xe293070810e3a1850d8b,0xd324e01a6051023411c2,0x88068041a99106342d10,0xf0889811a08d4c160046,0x86281842c3c3a220c170,0x878431008c1608316080,0xb08c2e8d00c5c3c218b,0x86281852a1842c25386]
private def g63D6Pg32 : Array Nat := #[0x94d102a220a100431608,0x29c1145c2821d3c50808,0x620214a841250410b0e1,0x810c6823a88428402022,0x9868082d2a20c5834c8,0x841161021624361a028b,0x1e24228b44843181b186,0x401a34210b448431421,0x68c161181610a2f00a2f,0x516878062c2310c5c46,0x48780b158842e28462c,0x61020860466c44005c5,0x8408588cc2181e206004,0xa212a46129441002e284,0x2a108f101162a202185,0x221b302c03540e244100,0xc0318cc28b8910111151,0x881085e50860b0018b02,0x1250410604043000e204,0x5a5085e5085e5081e202,0x10004591021820010b04,0x5010928008508ca1e506,0xc0116c02640b20580008,0x860840608e9013205902,0x1e9841e984301820c607,0x622000810e1010610104,0x86481620b1041022d982,0x840014405882c4116cd8,0x2890028900209002800,0x41600626008089002890,0x418242287041040410b0,0x824c08e488030c042165]
private def g63D6Pg33 : Array Nat := #[0x1a64210108124082490,0xe1a108393061a6047244,0x10810202642100393210,0x708002aa12970105a,0x4284801a408b2a48121e,0x4a11a110102801029025,0x40d20210b04043088025,0x8706107081070400000,0x41d4e18210655a74841c,0xe047530a9d2086150608,0x4312700c655481a64810,0x8047023811c1e9869010,0x7028414208e4c9031c0a,0xc20e084261030465208,0x302530c2034e1840c126,0xc82490f8069218412984,0x385b10c1b20a1830c186,0x83824c1484c206c9806,0x1d906305310c63208632,0x18c0e8830f4c2181c218,0x308cd9061a2000c62364,0x18c16243328030b66c4,0x95464817000370042700,0x70082704018204607841,0xd18410101002311b10c2,0x810400b664813115982c,0x6c43670821d082001030,0x421616131105b3241846,0x8802181090262c0684c,0x34c9840e90408107482,0x4241001e25204204041,0xc042084988654233622]
private def g63D6Pg34 : Array Nat := #[0x830e1043a1850e1041c1,0x44400c392848c1000c3,0x2d110723044400a2d2a2,0x206080392a2040051c59,0x1e000887082860828708,0x808786118043e5c60f10,0x410fc488346802280822,0x1a344123a2105461624,0xd182002e2051a2087e24,0x10c707460041c1c21c1,0x43061c20a1c20b102181,0x11c4022808e20107041,0xcb5109182601300805,0x22c09628111068023929,0x523c080b0c1870828708,0x3083e308b3108b220876,0x4511110cb63085e308a6,0x6194c444316898078910,0xf1300d1a20b1f008394c,0xca02107620b1028d1043,0xe1058c12c442300821c1,0x31c511063a1850e1050,0xc8845012808e2010e624,0x4047025016208f047823,0xa0096a210e20122a211,0x4412209104b1108b1108,0x478085a88458a510cb02,0x34384143841438411628,0x1092e26218f1c508f020,0x74780a50884501910f13,0x94c5c031e38294103d40,0x1e508863e8900e1d1221]
private def g63D6Pg35 : Array Nat := #[0x2844246c024609446443,0x910c0468821ec0246882,0xe4421e311b011182511,0x825811e4421f8c2c6c02,0x1c50186501843a8910c8,0x38a230c7b12218e60403,0x87b1601944613160100,0x10e2cc431c588b0107b1,0x1140410c548d88804204,0x1142212a528d10801422,0x1142212a528d10801422,0x140410c548d88804204,0x10c0466304187888d008,0x20210202083830418304,0x904a91b10d1824811c1e,0x88418004498848d88410,0x62a4848c4c20c900062c,0x9482161900010a930858,0x749888004a4483084820,0x819262115621042410b6,0x86484841218212104860,0x15621864848366c42004,0x44082cb8b806309310c6,0x3098200200131041c1,0xc5c040444006305d3a22,0x8b80610104272e20c3e5,0x100083e5c4044c40020b,0x2142010113100082420b,0x80206205151228040a44,0x9a20e213201c40511008,0x38444209082098a10638,0x1200b120105441422240]
private def g63D6Pg36 : Array Nat := #[0x40162080013049824c,0x84689d10cd13a21a2a21,0x2221a3011a304c888609,0x1182210b314c8882e9e2,0x822009a3011a2211822,0x88024c8844018908289,0x80b1221100424208242,0x22193201042610e084c3,0x11810098910879108793,0x193224032644234608b0,0xc416209a26c430189160,0x89108284a24444445806,0x12211a304c30b8889012,0x4c807101200900710205,0x2010048020810e08288,0xf29308d1308d13080008,0x8804688849480468c650,0x88048810588805948858,0x1822187264030e4c1078,0x7c021c9a2b11074508d,0x2210b52cd13014008442,0x16a59a21000844226084,0x8442]
def g63D6 := limbs80 #[g63D6Pg0,g63D6Pg1,g63D6Pg2,g63D6Pg3,g63D6Pg4,g63D6Pg5,g63D6Pg6,g63D6Pg7,g63D6Pg8,g63D6Pg9,g63D6Pg10,g63D6Pg11,g63D6Pg12,g63D6Pg13,g63D6Pg14,g63D6Pg15,g63D6Pg16,g63D6Pg17,g63D6Pg18,g63D6Pg19,g63D6Pg20,g63D6Pg21,g63D6Pg22,g63D6Pg23,g63D6Pg24,g63D6Pg25,g63D6Pg26,g63D6Pg27,g63D6Pg28,g63D6Pg29,g63D6Pg30,g63D6Pg31,g63D6Pg32,g63D6Pg33,g63D6Pg34,g63D6Pg35,g63D6Pg36]
private def g63H6Pg0 : Array Nat := #[0x801000010000000c00,0x10040000c0200000,0x80001c010440100801,0x400000000000000001,0x400000000000000000,0x2400000020040000001,0x20000000000c0100001,0x1400,0x800020010080000400,0xc00010000000100000,0x1000008010400500001,0x2c000100400000,0x6000000080000400,0x1800000000080000000,0x40000403,0x1004010040000800,0x4010300500c0300800,0x1400000020140000800,0x1000008000000000000,0x404004010000300001,0x1000030080100001,0x1805000010000102400,0x18000000200001,0x1801038000080000000,0x300000c000000100801,0x400014050040000802,0x140102c0401401,0x802,0x0,0x1b29000000000,0xc1490000fcc50,0x0]
private def g63H6Pg1 : Array Nat := #[0x70cd00000,0xe832d016000000000,0x613700000,0x2b100000000000000000,0xc0a42,0x0,0x4e500000000ebf300000,0x81a40000a,0xb6d00000000c58300000,0x2,0xcc1dc890000000000000,0xe3a2000000001,0x805000000,0x30f00000000000000000,0xb,0x78050000d33500000,0x64c07400000000d3480,0xb923000000003,0x2445000000000,0xd2c70000000000000,0x0,0xe4a0000000000,0x610c000000000,0xfe00000000000000000,0x999b000051e6429cd,0x1d400000000000000000,0x110000ab8a000000008,0xf,0x168000051e1a40721780,0xf0d40000000091d9b,0x0,0xa4a60000c50f0]
private def g63H6Pg2 : Array Nat := #[0x0,0x0,0x0,0xb16e000000000,0x0,0x3a000000000000000000,0xe8570000e,0xd3c60,0x0,0xa513029800000,0x87e0000e087000000000,0x1,0x657501aa0,0xc51f00004400f0af0,0x0,0x1dc6c75b4b2000040b10,0x5,0x135f4850000000000000,0x236e0000000000007,0x0,0x0,0x1231000000000,0x25480000000000000,0x248a0,0x0,0x71f602aa00000,0x919b00000,0x0,0x42400000000000000000,0xd07c6b3de5749,0x846d000000000,0x0]
private def g63H6Pg3 : Array Nat := #[0x0,0x0,0x61020000000000000,0x2bb4b68c0230000540f0,0x63bb000000004,0x506000000000000f0d10,0x8480000738e000000002,0x4a40000000000009,0x4388000000000,0x0,0x0,0x7bf50000a3ca0,0x0,0x20c00000000000000000,0x14572b0000000000000d,0xc,0x0,0x0,0x0,0x41460000000000000,0x0,0x0,0xa27300000,0xb3e8a51c000000000,0x23000000000000000000,0x174000082b300001,0x0,0xe21f0000000000000,0x0,0x0,0x0,0xb42e13d80]
private def g63H6Pg4 : Array Nat := #[0x0,0xa0b700000,0x0,0x34c20,0x0,0x0,0x55870,0x0,0x3a2fe0950,0x85e000023be681900000,0x4d60000000000005405e,0x31ae0000000000003,0x0,0xf4d1000041fc00000,0xf195000000000,0x11f80000000000000,0xe58e0000127b0,0x0,0x0,0x33000040e000000,0x527000000000d2f10,0x20b9000000000,0x4246000000000,0x525f000000000,0x0,0x408200000,0x0,0xe100000000000000000,0x74c8c,0x0,0xf0c40,0x0]
private def g63H6Pg5 : Array Nat := #[0x879129dea1e000000000,0x918f000000000000d,0x0,0x52770000442500000,0x73620000000000000,0x311a00000,0xd2930000000000000,0x15a00000000000000000,0x117f11f000000000000d,0x14f00000000703c00006,0x2,0x2c00000000000000000,0x2cf00000000000003947,0x419000063f200000000f,0x3a7000000000000b10fb,0xa59300004,0x0,0xd511000082ee00000,0xc52800000,0xf4ef0000c37d0,0x0,0x91e70000f15f0,0x96000000000000000000,0x5,0xd5910,0xa3c90000000000000,0x28ba582000041ed00000,0x43440000b,0xf5940000000000000,0x0,0xb3380000000000000,0x0]
private def g63H6Pg6 : Array Nat := #[0x0,0x0,0x0,0x5a00000000000000000,0xc1c7f,0x0,0xb5824cd0000000000000,0xf1caa4d35,0x0,0xdb5d0,0x165e509017f354911340,0x1bf00000000000000000,0x4da000012ab00008,0x206000000000000f4d00,0x8c5f52b000000000000c,0x2,0x2d800000000487344e10,0x46100000000000000001,0x1,0x0,0x823f0000000000000,0x0,0x2e500000000000000000,0x1a30000b13200000000c,0x0,0x7000853e00000,0x3a500000000000000000,0xe26600007,0x3bfa5770000eb7300000,0x4,0x43140000d82a0,0x8ca9ab00000000c4270]
private def g63H6Pg7 : Array Nat := #[0x3c8500000000a,0x1200000000014f800000,0xb342a02e734fe,0xa07d0,0x0,0x4b700000000000000000,0x3,0x0,0xb53355c0000109900000,0x447f0000000000007,0xaf3057e0000000000000,0xa475f07700003,0xcbb70000711300000,0x10aa0000000000000,0x0,0x3f1d45b226a000000000,0xb,0x71820,0xc3920000000000000,0x0,0xb87f00000000b0b80,0x40d0000b82f597372790,0xa2da0000d,0x0,0x572000000007c7600000,0x3aa00000000000000003,0x2cfb5,0x53ba0000f13a00000,0x313f00000,0x119e017a0000c4440,0x534e00000,0xc2e60000000092cc0]
private def g63H6Pg8 : Array Nat := #[0x0,0x48c60,0xc8d00000000000000000,0x7,0xa85a840000000000000,0x916fa,0x0,0x53c70000000080db0,0x50500000000000000000,0xd41f0000246bc3b31,0x48d20,0x55f0,0x0,0xc33f0,0x0,0x83750,0x42adb3e0000000000000,0x4b3a000073117,0x0,0x0,0xf12d00000,0x0,0x564a5600000000000000,0xa1696,0x0,0x0,0x7021ac00000,0x0,0x5a7b000000000,0x7900000,0xe86c00000000a0a70,0x455e00000]
private def g63H6Pg9 : Array Nat := #[0x54e0000000000,0xc0ddcc99017d0,0x0,0x43ce705d53c800000,0x504e24c500000,0x0,0x20a00000000000000000,0x4,0x0,0x82e80000391f0,0xb063000000000,0x62b70,0x0,0x0,0x0,0x726500000,0x0,0x0,0x0,0x0,0xf212000083360,0x0,0xe869a24900000,0x74900,0x156e000000000,0x34ce00000,0x0,0xf2ad64bd00000,0x2d700000,0x0,0xa09100000,0xdf00000000000000000]
private def g63H6Pg10 : Array Nat := #[0xa1b8000000000000a,0xf4410,0x47600000000000000000,0x92400000000f,0x0,0x709f0,0xc0a00,0xbf0b32d0000000000000,0x1d80000000010650000e,0x6175f,0x4085b58c000000000,0x3c100000000000040310,0xc,0x0,0x92f4000000000,0xb5790,0x2b2f10a10,0x47c00000000000000000,0xd1da0000f4028,0x75160000000000000,0x3d1447d6557000000000,0x7c9e00000000a,0x0,0xd842000000000,0x7b0d000000000,0x0,0xb432a4a90,0x92de000000000,0x79cb0000e50c71a20,0x4d200005306000000000,0x3840000c8eb00000000c,0x5]
private def g63H6Pg11 : Array Nat := #[0x6aea000012c000000,0x0,0x0,0x12e40000000000000,0x0,0x41e000000000,0x88da000000000,0x0,0x0,0xab490,0x0,0x0,0xdb26000000000,0x30610000413600000,0x732a000000000,0x0,0x0,0x0,0x844000000000000d2ef0,0x24a1000000006,0xb0c90,0x0,0x52500007c280000849e0,0xf1b1000000000000b,0x0,0xc48f20ad0,0x26300000000000000000,0x0,0xcb5963c500000,0xf233b5800,0xa2a50000000000000,0x54100000000000000000]
private def g63H6Pg12 : Array Nat := #[0xf0030000000000006,0x2b500000000000000000,0x9,0x0,0x0,0x0,0x404c000000000,0x0,0x0,0x39c000000000,0x815d0000000000000,0xb3200000000000000000,0x2,0xb200000000000000000,0x450a00000000f,0x3464f1fd00000,0xb3eee1c60,0x0,0x0,0x0,0x25d00000000000000000,0xd8c1a,0x0,0x0,0x18fa0,0x0,0x911b0000000000000,0x21500000000000000000,0xe2dd0000000000004,0x82bd000000000,0x2950000eb54000000000,0xa]
private def g63H6Pg13 : Array Nat := #[0x0,0x30ba00000,0x2a600000000000000000,0x9,0x0,0x0,0x0,0x0,0xf34b00000,0x0,0x0,0xb50125700,0xf06764b80,0x322000000000,0xa2500,0x33b05cdf0,0x0,0x0,0x4f500000000000000000,0x366255d0000000000009,0x81f400006,0x0,0x0,0x0,0x0,0xa54d0,0x53f3c41800000,0xc40e0,0x0,0x0,0xf1ee00000,0xf3450000000000000]
private def g63H6Pg14 : Array Nat := #[0xc42300000,0x0,0x4be6000000000,0x23d50,0x30d00,0x0,0x28900000000e18000000,0x44d000000000000633cf,0xb,0x310000000005307a05c0,0x82380000000020463,0x1035c52d000000000,0xd49f0000000000000,0x30c00000000000000000,0x164000000000000213b0,0x116b00006,0x0,0x2c1000091bb000000000,0x20700000000000000002,0x62646931000000007,0x0,0x254a000000000,0xa9660,0x0,0xa1cb000000000,0x0,0xb4540000000000000,0x4b4f20d000000000,0x87a00000000000000000,0x81adf1de00000,0xb46600000,0x17100000000000000000]
private def g63H6Pg15 : Array Nat := #[0x4,0x0,0x80a00000000000085560,0xa9a80000000000005,0x51e00000000000000,0xf24400000,0x591b00000,0x0,0x0,0x58a000000000,0x60b40,0x10d425130ae000000000,0x4a120000c,0xf2fa0,0x3be5000000000,0x5350000000061f000000,0xb,0x27f000000000000c1cd0,0x33e3000000009,0x4c33d1b471380,0x58b00000000321d00000,0xcc31000000005,0x222b0,0xe04000000,0x1f700000000000000000,0x7e00000000000035180,0x373000000000000431a8,0x21800005460000000001,0xe,0x4b60000a4dbd2a4a0f90,0x8c9f00005,0x0]
private def g63H6Pg16 : Array Nat := #[0x4bf100000,0x93a4302d0,0xfae30000000000000,0xe400000000000000000,0x18d6d10a00003,0x440f5360000616c00000,0x5670000000000007b218,0xd514000000001,0x94490000000000000,0x52fe0000000000000,0x9552a36d41760,0x0,0x0,0xc3e1c30500000,0x0,0xe52100000,0x8f5319c626d0000a1db0,0x39f00000000000000003,0x9,0x0,0x1800000000000000000,0x3012000000009a9aa,0xc3850000a2a700000,0x0,0x549cb0f0000059490,0x4c8200000,0x3b200000000000000000,0x17000000000000028f16,0x5,0x0,0x14bb0000000080ea0,0xd1be40430000701c0]
private def g63H6Pg17 : Array Nat := #[0x0,0xa1af0,0x1b6000000000,0x4580000c455000000000,0x34eb000000001,0x0,0x0,0x0,0x0,0x0,0x4a2100000000a83e0,0x0,0x0,0x0,0x0,0xe08643270,0x9532000000000,0x0,0x600de9990,0x573000012a8000000000,0xc,0x300800000,0x1ea80fa4968f13038d90,0xc,0x5e00000000000000000,0xc4710000000000005,0x0,0xb04d0000000089200,0xc41300000000b2ca0,0x35810000000000000,0x0,0x0]
private def g63H6Pg18 : Array Nat := #[0xc1540,0x0,0x331fb24a0,0x34160000000058a90,0x0,0x3cd8bec0000000000000,0x403f51d3e,0x30400000000354b00000,0x0,0x28f60,0x0,0x0,0x346a000000000,0xfc8bc86a0,0x64140,0x0,0x578000000000000c4ab0,0xcb1200000000d,0xf2c60,0x809b000000000,0x64de000000000,0x81290,0x65880,0x70240,0x0,0x857ab8aa000000000,0x1283000000000,0x0,0x0,0x73600000b18d00000,0x912b0000000000000,0xd0720]
private def g63H6Pg19 : Array Nat := #[0x0,0x88015600000000f5630,0x2,0x39000000000000000000,0x0,0x43e20,0x2f200000000000000000,0x204d,0x0,0x33ec000000000,0xc56c0,0x64330,0x0,0x0,0x0,0x17bd1310000000000000,0xc,0x328f000000000,0x0,0x4b1000000000,0xf4f2413321000050040,0x7379355bc,0x0,0x8af000000000f3590,0x0,0x0,0x7c2600000,0x0,0x55a00000000000000000,0xc255000000000000a,0x317300000,0x416d0000000000000]
private def g63H6Pg20 : Array Nat := #[0x0,0x0,0x24c00000000000000000,0x1,0x0,0x0,0x1c4a3f50,0x0,0x0,0xf0620000000000000,0xc0560,0x3ad00000000000000000,0x0,0x425c0000000092190,0x0,0x0,0x630300002b1000000,0x0,0x0,0x0,0xec00000000000000000,0x1cc000000001054e,0xb2c3000000000,0x312f0000000000000,0x0,0x7b8e000000000,0x0,0x0,0x0,0x0,0x0,0x0]
private def g63H6Pg21 : Array Nat := #[0x21700000000523a00000,0x14bf000000000000f,0x0,0xb38200000000a5330,0x0,0x0,0x0,0x0,0x0,0x64c0b33a00000,0x0,0x32cb00000,0x23400000000000000000,0x4,0xf500000000000000000,0x2aee000000003294a,0x0,0x1f2c20e0000000095920,0x2,0x0,0x4830,0x63d70,0x92720000dc840,0xb7200000000000000000,0x1,0x0,0x126700000,0x43f83f7208d00000,0xa017000050320,0x6436208a0,0x0,0x0]
private def g63H6Pg22 : Array Nat := #[0x2245000093460,0x0,0x0,0x51a60000000000000,0x90aba13900000,0x0,0x0,0x0,0x35500000000000034170,0xb437ace90000e,0x28e4000000000,0x91813cec945000000,0x44fc1040000000000000,0x6,0x0,0x9222000000000,0xcf00000000000000000,0xc03b0000ac9c0000c,0x0,0x7351c17200000,0xb30d00000000f0c80,0x4990000b399000000000,0x8,0xb5600000000000000000,0x635321fa6,0x333100000,0x912a0000a4f00,0x0,0x0,0x44700000000acf00,0x224f00000,0xd41200000]
private def g63H6Pg23 : Array Nat := #[0xa8f00,0xb3720000000000000,0xc24700000,0x539000073b60000a1df0,0xe,0x0,0x0,0x3e95a220000945d60550,0x3c4e2a1825b000000005,0x1e20000b06e000000009,0xa3b5000000000,0xbee00000000000000000,0x474000000000000587c0,0x47314d40000000000009,0x21b3000000005,0x21c10000000000000,0x0,0x58400000000000000000,0x0,0x0,0xb020000000000,0x0,0x121432c0c8c0,0x88cb33da285000000000,0x3bd00000000d0099880e,0x20a2000000004,0x0,0x7c87209e68ef00000,0x526d1e80000000000000,0x8300000000000091479,0x57d00000000000000002,0xbf700000000000000004]
private def g63H6Pg24 : Array Nat := #[0x4200000000000000000d,0x58fd0000921a00002,0x51c50,0xcee48e50000000000000,0x838c0000943d2,0x6952000000000,0x0,0x0,0x0,0x74be0000000000000,0x0,0xa1700000000000000000,0x9,0xc31b0000353400000,0xb35c00000,0x8284000000000,0x29900000000000011ba0,0xf3320000e,0x0,0x18be0000000003390,0xb438b50e000000000,0xf0b00,0x0,0x4030,0x73930000723c0,0x9a9800000,0x0,0xc38a000000000,0x7b9300000,0x0,0x343000000000,0x0]
private def g63H6Pg25 : Array Nat := #[0x0,0xa7da2270000000000000,0xa,0x0,0x6291000062e20,0x998000000005c740,0x0,0x229b1d10000000000000,0xd,0x40b000000000000c4340,0x2,0x0,0x0,0x4e300000000000015470,0xc,0x7069f2a90,0xf8c000000,0x0,0x40780,0x74ca00000,0xf3ae0000000000000,0x0,0x96300000000000000000,0x4f30000d1c00000e,0x0,0x0,0xf04a0000000000000,0x0,0x38fe000085240,0x80b50000000000000,0x68c2000000000,0x0]
private def g63H6Pg26 : Array Nat := #[0x0,0x0,0x80900000000000000000,0x9,0x0,0x56200000000000000000,0x2,0xb43ac39a0,0xe41d00000,0x0,0xf42d0000000000000,0x0,0x2d2234d10c7000000000,0x49df000074e70000f,0xd128000030470,0x0,0x0,0x54fa17e0,0x0,0xb938b0000000061610,0xe,0x0,0xb6000000000000d1150,0x420200009,0xa10370e5752000000,0x0,0x187000000000000e8070,0x5b67000000009,0x0,0x72870000000000000,0x0,0x0]
private def g63H6Pg27 : Array Nat := #[0xeaec428600000,0xd0d50,0x0,0x80750000000000000,0xa4b0000000000,0x3cbda7f0000000000000,0x727c2,0x0,0xeb650000000000000,0x0,0xe1410,0xa1a00000000000000000,0x3de0000b205000000003,0xb,0x2130000000028c400000,0x63640000000000006,0xf818d52235550,0x449b0,0x54c90000000000000,0x6cfe000084fc0,0x0,0x100000000000000000,0x749d000000004,0x58d4000075430,0xe0bc0000994882820,0x1abd2110000000000000,0x41a51,0x214d00000,0x916a0,0x0,0x5288000000000,0x0]
private def g63H6Pg28 : Array Nat := #[0x0,0x123e0,0x25602600000000000000,0x7,0x0,0x0,0xf0100000000000000,0x0,0xe352c24d000000000,0x0,0x14000000000000000000,0xd2ce00000,0x936b0000000000000,0xb1a100000,0x2fa8630000000000000,0x207f00002,0x0,0x88850,0x0,0xcca8e88831000000000,0x4fb00000000307100003,0x4100000000000009,0x60450000919689670,0x0,0x71570,0x0,0xc600000000754000000,0xb,0x1122000014cc0,0x0,0x735a000000000,0x1530000000000000]
private def g63H6Pg29 : Array Nat := #[0x5c2f0,0x0,0x12b600000,0x0,0x90c5000000000,0x37700000000000000000,0x3af00000000803d0,0x0,0xb860ace3000000000,0x0,0x0,0x0,0xb53d0,0x0,0x63400,0x30e00000000000070a90,0xc4e4000000006,0x59000000000a2bca5420,0xd,0x200000000000000000,0x4,0x0,0x0,0xa8181e40000337800000,0x8,0x0,0x0,0xf261000000000,0x3b110,0x8544000000000,0x5300000000000000000,0x1408000000008]
private def g63H6Pg30 : Array Nat := #[0x72ea00000,0xca000073d4000000000,0x4,0x7194000000000,0x0,0x485c0000434700000,0x0,0x73e0000082520,0x2c864123000000000,0x14e813c0000000000000,0xa2ba0000000000005,0x815e0000000000000,0x0,0x0,0x0,0x83a93560000000000000,0x80a5000000008,0xb498000000000,0x61c9000000000,0xc36005b0000000000000,0x0,0x70c00,0xa31000020fd000000000,0x73a100003,0x63b10000000000000,0x2711d60000a0cb00000,0x83e60000f,0x51a00,0x0,0x0,0x4ac456a151ae87b0,0x0]
private def g63H6Pg31 : Array Nat := #[0x0,0x0,0xb1140,0x0,0xb4480,0x80ce000000000,0x0,0x832e00000,0x0,0x0,0xa2af00000,0x799a0,0x606f0000000000000,0xf58900000,0x0,0xa8500000034000000000,0xb,0x0,0x236d0b3a1b9000000000,0xf,0x20eb000000000,0x0,0x0,0x84afc4700,0xc5530,0x1ce00000000000000000,0x7,0x22f000000000,0xe2b20000000000000,0x800a705f0,0x14bc000029740,0x142200000]
private def g63H6Pg32 : Array Nat := #[0xa42b0,0x124000000000000a95c0,0x3,0x0,0x0,0x0,0x70ff00000,0x332300000,0x0,0x541b000000000,0xcc2000000000000d4350,0x4,0x33fc00000,0x56d00000000d42803e40,0x204100000000848d0,0xf0d853375269f1000,0x6aedf55800000,0xc0d70000930900000,0x44300000000000000000,0xf,0x0,0x0,0x94df00000,0xd33b0000942c00000,0x0,0xc8bf0,0x45080000000000000,0x0,0x40a00000000000000000,0x4e90000642f000000003,0x309000003,0x0]
private def g63H6Pg33 : Array Nat := #[0x528c54f700000,0xd28d0,0x22e00000000833000000,0x543e00000,0xd092514b00000,0x31c31190000000000000,0x9,0x814300000,0x0,0x0,0x0,0x6c9d000000000,0xcbc80980000000000000,0x33f40000000048216,0x0,0xd57600000,0x5450000f401a9aac2f60,0x92d10000000000009,0x0,0x819f0000000000000,0x2bf0000f2df00000,0xbd00000000000000000,0x8,0xd09a00000,0x0,0xa2580000c45200000,0x59f40,0xab55000000000,0xa97200000,0x0,0x0,0xfcc60]
private def g63H6Pg34 : Array Nat := #[0x25e00000000fb6600000,0x818e0000000000005,0x130a00000,0x0,0x41c8000000000,0x0,0x42900000000000000000,0x1c373209f,0x8d0e44c0000000000000,0xc1059b1e0000d2960,0x4690000e3d2000000000,0xb52e0000000000008,0x21d700000,0xe361000084560,0x620f000010ac00000,0x30ef00000,0x556b0000000000000,0x9459847200000,0x0,0x45e00000000000000000,0x1070000000000000000c,0x0,0x42ae000000000,0x620b00000,0x11620,0x48700000000000000000,0xe0f8a268d00c8,0xb95d0000000000000,0x52d6f0f10,0x0,0x23690,0x21000000000000000000]
private def g63H6Pg35 : Array Nat := #[0xa,0x1cbf0,0x0,0x0,0x26b422a0000000000000,0xb,0x143c0,0x0,0x1dd00000000000000000,0xe,0x0,0x4adda15836fa1ef0,0xa5175493000000000,0x4b48000000000,0x0,0x0,0x0,0xd3200000000000000,0x90600,0x561000010e3000000000,0x36c00000000000012141,0x707a0000000000001,0x0,0x0,0x0,0x0,0x629f000000000,0x0,0x1c38000000000,0x1a800000000000000000,0x1,0x22080000000000000]
private def g63H6Pg36 : Array Nat := #[0x22b40000000000000,0x0,0x0,0x12c80,0x0,0xd3a600000,0x0,0xed00000000000000000,0xf507e2ec9,0x19200007328000000000,0x729000000,0xe3ab0000000000000,0x43900000000000000000,0x3,0x0,0x480000b864c1ff00000,0xf,0x627d00000,0x34c00000000000000000,0x5,0x4c100000000000000000,0x47b00000000fb3f00000,0x4,0x62d40,0x7c3000bf000000000,0x3080000ac2a52e300000,0x928ae07353ff7,0x0,0x0,0x0,0xcc700000000d2400,0x50d939ec2a20000e5030]
private def g63H6Pg37 : Array Nat := #[0xe,0xc91d0,0x38144ea0000d2f724b30,0x8d5d1090000000000007,0x1550000b37a0000629b1,0x3280000000000000b,0xd44200800,0x491e000000000,0xd43b0000000000000,0x0,0x0,0x20e70,0x83b90000000000000,0x89de0,0x0,0x0,0x6600000000000000000,0x9,0x0,0x0,0x0,0x40390,0x0,0x37000000000000000000,0x74c300000000c,0x0,0x0,0xdb27000042e000000,0x0,0x0,0x0,0x0]
private def g63H6Pg38 : Array Nat := #[0x0,0x0,0x0,0xb3fb0,0xa3b70000000000000,0x24b00000000000000000,0xc270000784100000000d,0x7,0x0,0xa3e50000737c0,0x51890000c9ce583b0,0x7a18000000000,0x0,0x45c00000000000000000,0x8,0x8ae00000000e3d300000,0x6,0x39e60,0x0,0x3a343a8407670e200000,0xf4670000c,0xcc04883c529000021b00,0x2,0xc27e0000000000000,0xb69000000000,0x50da40f30,0xd25400000,0x91a7000000000,0xe23520fb000000000,0x0,0x831600000,0x854c0000000000000]
private def g63H6Pg39 : Array Nat := #[0x380b000000000,0x0,0x358f00000,0xb0800000000000000000,0xa8300000000000000003,0xd,0x0,0x0,0x0,0x4900000000000025000,0x50a30000000000008,0x3586000000000,0x32e900000,0xf88f000000000,0xb4d900000,0x0,0x0,0x0,0x0,0x8e700000000000000000,0xe,0x0,0x0,0x0,0x219a000000000,0x6bd0ee0000000000000,0x7,0xe35b0000000000000,0x0,0x0,0x686b000024f200000,0x0]
private def g63H6Pg40 : Array Nat := #[0x0,0x0,0x0,0x25a30e90000000000000,0xe2324,0x5310000784e000000000,0xc0f20000000000008,0x604b0000000000000,0x0,0x0,0x38cd00000,0x43fa00000,0xe312000000000,0x0,0x0,0x0,0x42600002005000000000,0xd,0x13d6000000000,0x795f00000,0x0,0x0,0x0,0x0,0x637e00000,0x0,0x0,0xb2620000000052ac0,0x60190,0x8e200001480000083410,0x45100000000000000003,0x0]
private def g63H6Pg41 : Array Nat := #[0x0,0xa4314538000000000,0xec8a0000000073330,0x0,0x0,0x0,0x9057885a0,0x8051000000000,0x818300000000652c0,0x88ab0000000000000,0x0,0x0,0xe0440000b4a800000,0xbbbb00000,0x350000000000000a1f90,0xc2c00000000000000000,0x3dc0000000000000000f,0x6a00000000000000006,0x23d000005,0x0,0x0,0x68f90000000000000,0x30269a0e000000000,0x41fe429e0,0x0,0x0,0x52d303950,0x23cf0,0x74217038c08100000,0x0,0x0,0x0]
private def g63H6Pg42 : Array Nat := #[0x87d282e0000000054f60,0x2,0x1221000000000,0x221e9889000000000,0x53a90000000000000,0x0,0xe4dc0000000000000,0x0,0xd52a0,0x4f100000,0x0,0x0,0xc497000000000,0xb3800000735e00000,0x2006b8d1248b71080,0x93dd0000000000000,0xf48183ed0,0x8f200000000000000000,0x72b9000000008,0x0,0x55100000000000000,0x926c0,0x749100000,0xb0d300000,0x68a50000000000000,0x2d0603af468000000000,0xe,0x0,0x24630000000000000,0x0,0x0,0x0]
private def g63H6Pg43 : Array Nat := #[0xf2760,0x2800000000000028750,0x9c39000032d900008,0xd4aa00000,0x93019059000000000,0xa4ec00000,0x740c000000009a990,0x0,0x55900001007000000000,0x1600000222c9,0xdcf70000000000000,0x0,0x33710000000000000,0x0,0x0,0x0,0xb930541a000000000,0x26fc51e0000553bc3c20,0x453ab57c0000d02a7,0xf26e64770,0x0,0x296a0,0xdc9a0,0xbb000000000000b2fb0,0x7,0x0,0x5c910000000000000,0x2be00000000000000000,0xe,0x0,0x0,0xf85d0000000000000]
private def g63H6Pg44 : Array Nat := #[0x10100000000c39d30420,0xb292000000001,0x0,0x0,0x914a0000000000000,0x74ed0,0x0,0xb2260000000000000,0x34a00000000000000000,0x119800007,0x91bc00000,0x1ae80,0x7b0000711d000000000,0x8801000000005,0x0,0x18b00000000313d00000,0xd,0xaa0f000000000,0x0,0x0,0x49500000000000068880,0xa04f00005,0x19300000000000000000,0x11d00000000000001,0x52b82bbf0,0x9a9f0000000000000,0x0,0xd4e800000,0x38d00000000000000000,0x5,0x12700000000000000000,0x818400000000a]
private def g63H6Pg45 : Array Nat := #[0x0,0x0,0x1b700000000000000000,0x8,0xc100000000684364dd0,0xf4a2d925000000001,0x748c000000000,0xf5230000000000000,0xc44a0000000000000,0x39800000000000000000,0xc34b2d835d00000000a,0xa,0x0,0x0,0x4530000000088f459260,0x504347ad0e8b02be06c1,0xe3b454e63,0x0,0x24ffd2010,0x13ea00000,0x0,0x3b800000000000000000,0x2810000000082a00000e,0x54f4000000000000f,0x0,0x46e00000000000004840,0x20f7f9a28a807,0x82420,0x0,0x95680000000000000,0xc44b000000000,0xc17c000000000]
private def g63H6Pg46 : Array Nat := #[0x55710000000000000,0x0,0x0,0x0,0x3df00000000000000000,0x40e600000000f23d9,0x0,0x53c00000000000000000,0x456600007,0x15000000000537b708b0,0x489c368145f00000000d,0x7,0x37f81110000000000000,0xb804b4a00000000e297d,0x32372,0x0,0x516300000,0x49a00000000000000000,0xa1b260a60000e00e5,0x4502000000000,0x4fe00000000000000000,0x656500005b6400003,0x0,0xa1c24d020,0x33260,0xa46f00000,0x919d0000d4a30,0x4225a31300000,0xa55400000,0x0,0x0,0x61902ad80]
private def g63H6Pg47 : Array Nat := #[0x51580,0xd3c300000000d1f50,0x744e00000,0x0,0x0,0x4058d1ec000000000,0x0,0x0,0x15200000000000000000,0x83639,0x419100000,0x0,0x0,0x0,0xcf9000000000000238f0,0xaf2000073970000aaf43,0x35400000000000000000,0x4860000000000000000d,0xf,0x0,0x0,0x0,0x5220000000000,0xe27100000000e01d0,0xa2f90000610b00000,0x40be00000000f47e0,0x520391860,0x32f00000000000043c00,0xf37400000409c,0x177000000000000e3020,0xdc780000a,0x484f00000]
private def g63H6Pg48 : Array Nat := #[0x44fa0,0x0,0x0,0xf3cc00000,0x0,0x0,0x0,0x0,0x0,0xe3ac000000000,0x201a21120,0xb3700000000000000000,0x890000000000000000f,0x18800000000000000007,0xa,0x33e634933eb000000000,0x2,0x2c403d900003ce2e1f10,0x1480000c,0x52cdf4d7000000000,0x15100000000000000000,0x51250000000000009,0x0,0x64b500000,0x0,0x0,0x52f0000a3fe000000000,0x24c60000000000006,0x546000074c7636500000,0x7,0x4cdd00000,0x0]
private def g63H6Pg49 : Array Nat := #[0x53f00000000101b00000,0xf,0xf1e962c20,0x90c2000000000,0x89f00000000643054f90,0x31500000000000000001,0x45700000000a19900002,0x41c0000d22323340000c,0xe274000000008,0x8350000a1e30000115b0,0x9,0xf030f084000000000,0x2ff00000000c35f00000,0x5,0x0,0xe40600000,0xf167000022570,0x6a3500000,0x811e00000,0x0,0x30dc0000000000000,0x0,0xb4a5000012f30,0xdb23724e0,0xb5300,0x0,0x0,0x4446000000000,0xe8270000000004040,0x0,0xf29a0,0xe4620]
private def g63H6Pg50 : Array Nat := #[0x51900000000f3da721b0,0x631d00002093a,0xb2fd000000000,0x0,0x0,0x415000000000000254e0,0x92d50000e,0x0,0xf1eb000000000,0x6a1100000,0xd2c90000b1c300000,0x14b900000,0x61f30,0x81b5c0fc0,0xa0137096000000000,0xf4ae00000,0x27500000,0xcbe300000,0xd3f0000000000,0x3e0,0x3a1f0,0x73580000000000000,0x0,0x0,0xb8683576197000000000,0xb383000000009,0x0,0x0,0x0,0x70d20000000000000,0xd900000000000000000,0x53249]
private def g63H6Pg51 : Array Nat := #[0x0,0x0,0x14400000,0xe96d000000000,0x0,0x20000000000000000000,0x0,0x0,0xd6b18c0000000000000,0x370000f094000000007,0xdb4c000000000000f,0x39b00000000355100000,0x90800000000c,0xc830000c3f9000000000,0xf492000000005,0x721600000,0x221c0,0x0,0x61fb00000,0x0,0xd57b000000000,0x0,0x0,0x183d0000809c00000,0xf4ee0000000000000,0x0,0x2dc00000,0x0,0x0,0x0,0x32500000000000000000,0x338600005]
private def g63H6Pg52 : Array Nat := #[0x22400000000000000000,0x3,0xbb4b000000000,0x81a00000000000000000,0x0,0x0,0x4c400000000000000000,0x508f000000008,0x0,0x2537414c000000000,0x85f0,0x41100000000000000000,0x7142000000004,0xde0000e11c000000000,0xa,0x0,0x88e96278000000000,0x86500000000000000000,0x9,0x51d712ea45a000000000,0x63760000e,0x0,0x24800000000000000000,0x6,0x0,0x146c000000000,0x9488000000000,0x3600001159000000000,0x92100000000a1160000b,0x5,0x0,0x6300000000000]
private def g63H6Pg53 : Array Nat := #[0x3bc00000000000000000,0x3,0xf10e00000,0x4a70000cb20000000000,0x31850000f478b,0xc2ed00000000d9220,0x0,0x0,0xb40000022a3000031d20,0x508eb0150000f,0x1a1b000000000,0x1e423b0000000000000,0x82e76,0xb7c83fd0000000000000,0x2068000024820000f,0x0,0x83f8000000000,0x0,0x2f800000000000000000,0x3569000000004,0x15270515000014960,0x80f600000,0x0,0xb550000000000,0x0,0x2c500000000132900000,0xb,0x12600000000000000000,0x228000000000000c2536,0x24ba2ceb000000003,0x23190,0xd8f8000000000]
private def g63H6Pg54 : Array Nat := #[0x87232430000000081790,0x5200000000000000006,0x6,0xbf400000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x11a900000,0x3f60,0x28e00000000000000000,0x448e0000000000005,0x23670000000000000,0x9907b748512000000000,0xae6000000000000958d2,0x1029000000000000b,0x0,0x0,0x0,0xb56f0,0x50970000000000000,0x1660000900f00000,0xc9293180000000000000,0x74796,0x2fc00000000000000000,0xd,0x0,0xf4fde51b00000,0x0,0xa1bdf31eb31700000]
private def g63H6Pg55 : Array Nat := #[0xac9b00000,0x8239038700000,0xe1d50000000000000,0x0,0x1cf00000000000000000,0x136a201400008,0xe57f601f0000d15c0,0x0,0x0,0x909d00000,0x2e14b6a82db000000000,0x1,0x0,0x53db00000,0xd1330,0x13e00000000000000000,0xa8c00000000000083917,0x722d00000000e,0x0,0xf32b339600000,0x0,0x0,0x118000054e2000000000,0x78ee0000d494b,0x58500000000000000000,0xa4656,0xbb39000000000,0x0,0xd06dfb90011060250,0x3e700000000000000000,0x9,0x42590000000000000]
private def g63H6Pg56 : Array Nat := #[0x0,0x0,0x930b000042eb0,0xeca0050b000000000,0x2100000000000000000,0xaa164cf00000000b2f57,0x627ab12ca0222,0x0,0x0,0x110600000,0x82f000000000a4d80,0x3ef00000000c4cb0,0xe1e5000000000,0x0,0x0,0x0,0x23890,0xbef00000000000014d50,0x18a0000000000000000c,0x5]
def g63H6 := limbs80 #[g63H6Pg0,g63H6Pg1,g63H6Pg2,g63H6Pg3,g63H6Pg4,g63H6Pg5,g63H6Pg6,g63H6Pg7,g63H6Pg8,g63H6Pg9,g63H6Pg10,g63H6Pg11,g63H6Pg12,g63H6Pg13,g63H6Pg14,g63H6Pg15,g63H6Pg16,g63H6Pg17,g63H6Pg18,g63H6Pg19,g63H6Pg20,g63H6Pg21,g63H6Pg22,g63H6Pg23,g63H6Pg24,g63H6Pg25,g63H6Pg26,g63H6Pg27,g63H6Pg28,g63H6Pg29,g63H6Pg30,g63H6Pg31,g63H6Pg32,g63H6Pg33,g63H6Pg34,g63H6Pg35,g63H6Pg36,g63H6Pg37,g63H6Pg38,g63H6Pg39,g63H6Pg40,g63H6Pg41,g63H6Pg42,g63H6Pg43,g63H6Pg44,g63H6Pg45,g63H6Pg46,g63H6Pg47,g63H6Pg48,g63H6Pg49,g63H6Pg50,g63H6Pg51,g63H6Pg52,g63H6Pg53,g63H6Pg54,g63H6Pg55,g63H6Pg56]
private def g63D7Pg0 : Array Nat := #[0x754e30f54c630f54c610,0x54850de54050af59230d,0x8c50d754c50bb58850db,0xe50db54a50bd58650b75,0x50bb58b50bd58750d754,0x1f954931d7d4d31b758f,0xe755131f354931ed5513,0x7d5131e795131d755131,0x54a31b7d9531b759531d,0x4b31ed55231f554e31f9,0x951b759731e755331f35,0x51bb58b51db54b51db54,0x2f394d52f354d52b758f,0xd7d4d53f398d52f358d5,0x795153e755153b7d8553,0x58b53b759653b758653e,0x9353db58b53af59353bb,0x110fe4c110fd84110cf5,0x10fe94110fe54110fe8c,0xfb54910fdd4510fd4c5,0xf794d10df54d10f754d1,0xfd8d10bf58d10dfd4d10,0x4c210bfd9510bf59510b,0x4210fe54210fe8c210fe,0xa10fd54610fd4c610fe9,0x10df54e10f754e10fb54,0xbf58e10dfd4e10f794e,0xf78c130bf59610bfd8e1,0x74c530fe94130fe54130,0x54930bfd8530ef50530f,0x9530ef55130f754d30fb,0x230fe54230bfd9530bf5]
private def g63D7Pg1 : Array Nat := #[0x30ef50630f74c630fe94,0xf754e30fb54a30bf586,0xbf59630ef59230ef5523,0xf98050df54050bfd9630,0x58c50df54c50fd4c450b,0xc550fd4c550df94150bf,0x550f7cc550fd8c550f74,0x50f754d50fb54950bfd8,0xdfd4d50f794d50df54d,0xfd4c650dfd4250bfd8d5,0x7cc650fd8c650f74c650,0x58650dfd4650df54650f,0x4a50fd98650bf58650fd,0xe50df54e50f754e50fb5,0x50bf58e50dfd4e50f794,0xdf54f50fd4c750bf596,0xbfd8131bf18131bf58f5,0xb54931fdd4531fd54531,0x59531ef55131f754d31f,0x8131fd18131bfd9531bf,0x531fdd8131fd98131fd5,0x31fd99531fd59531fd19,0x1f758131f718131fdd95,0xf755131f7d8131f79813,0x759531f7d9131f759131,0x98351df54d51f7d9531f,0x8152bf58f51df54f51bf,0xd52fb54d52fb98152fb5,0x53bfd8153bf18153fb58,0x3f718153ef55153bfd85,0xf7d8153f798153f75815,0x759153f7d8553f758553]
private def g63D7Pg2 : Array Nat := #[0x58153df18153f7d9153f,0x8553dfd8153df98153df,0x353bf98353dfd8553df5,0x10ff8c110ff4c110df98,0xff54d10ff94110ff541,0xff59510ffd8d10ff58d1,0xf8c210ff4c210ffd9510,0x54e10ff94210ff54210f,0x9610ffd8e10ff58e10ff,0x130ff14130ffd9610ff5,0x30ffd4130ff94130ff54,0xff58530ffd4530ff545,0xffd9530ff59530ffd853,0xf94230ff54230ff14230,0xd4630ff54630ffd4230f,0x9630ffd8630ff58630ff,0x630ff99630ff59630ff1,0x50ff4c550ff94150ffd9,0xff54d50ffd8550ff585,0xff4c650ffd8d50ff58d5,0xf54e50ffd8650ff58650,0x58131ffd8e50ff58e50f,0x8153ff59531ff98131ff,0x153ff98153ff58153ff1,0xffd8553ff58553ffd8,0x803480a201f805400a80,0x8281c80660168051010,0xcd83060b402a00990234,0x104140f903ba0e4035a0,0x853a14404e0129046811,0x67e192061817405a015d,0xaa1dd073e1c386d81aa0]
private def g63D7Pg3 : Array Nat := #[0x225086420b88041f687,0x273098a258093624008d,0xc28ac82aa8a6828f8a02,0xf8c362fe8bb82dd8b402,0xd8c35a0d3233d8cae31,0xed63a50e5e3870dfe36c,0x444050fd83e58f4e3c48,0xc45d912843c90b042010,0x4ab928448f120c47891a,0x893e04ea93684c992de,0x6951e53d14be52094585,0x168c594162c577959655,0x7f45ef97885d3170a5b2,0x4463f18e4628986660a9,0x26961a3a68599ce66199,0x6f49b8a6d21b006b41a8,0x459cf27339c987159c14,0xd1e667891dd67681d5e7,0x20167f51f867cf9f087a,0x16c84da0ee82fa08e813,0xda8a6226288821ea86a2,0xc90c23e88e6a3588c8a2,0x969255c949a4f692ba46,0xc026d09a5264c988a5ec,0xb27f69f027849d8272a9,0xa90aa3b28b6a232856a0,0xa4ea892a06a71297ca51,0x20ac22adeab02a8aa9b2,0x8aedab98ae02b5cacfab,0xb26ac76b17ac34b042bf,0x59ad48b462ce8b35acb2,0xe2e08b7aadbab65ad84b]
private def g63D7Pg4 : Array Nat := #[0x2f10bbb2ec2ba32e50b8,0xfe2becaf9abddaf58bcd,0xbac1e3054c10b018bfea,0xcc5bb14ac4b30f6c3630,0xc93321cc8131e0c6db18,0x1870d20b1c06ca9b270,0x1451330b1c061530c2c7,0x7d44cf2c701cbce2470,0x2c500091c6d44cf2c502,0xc071c4cf1c051c6d44cf,0x35913cb1c071c4cd20b1,0x18c2c6d44cf2c5000a3,0x1f5113cb1c07133482c7,0xb1c071c6d44cf2c50009,0xe1c55230b1c081c4cd20,0x8e24701569548e2c501c,0x91c062c75948e2c50214,0x1c073c78e24701875238,0x3c7523891c073c752389,0xd48e20b1c091d48f1c05,0x72c75a55238b14093ce1,0x523891c061c55230b1c0,0x7018b1d69548e2c50247,0xb1c55230b1c071d48e24,0x40730b1c6d448f2c5000,0x448f2c500081b5123cb1,0x34b1807123482c70186d,0x1c71951334b18081c613,0x64cd2c6020b1a4cd2c60,0x1c7144cf1c204082c65,0x1c4ce2470187913882c7,0x644c2c70207133891c06]
private def g63D7Pg5 : Array Nat := #[0x91c5133c704073871,0xce2441c071c6944ce2c5,0x701871a51338b14081c4,0x2940f08100061c4ce24,0x482c085630d20b1c2040,0x48c3c2040024e2d58c3,0x287080a1d41230f01875,0x40a3140f010e56450348,0xa1c2020b1d61941238a1,0x75634828708081d41234,0x80a1d55048d20a1c2028,0x41c00247554123482870,0x34820704002ce5448d2c,0x2c7523081c001cb5448c,0x7024c1d41230c2070400,0x30d20b020e3158c3482c,0x8c3c051c48c3c0530b56,0x75640d20b187080c1c4,0x51238a140a1c40f010e3,0xa071234a1c2020c2c71a,0x2024ca0756348287080a,0x20a1c202475448d20a1c,0x8c3482c41c002c75448d,0x88195123481c0028c544,0x73071230c20700093,0x882c7081000914247081,0x7080a3251220b1c07944,0x3891c2020e1644c30a14,0x4c3882c41c1000c3644c,0x81a51238b185020c944,0x3891c201851230a14708,0xc1000b9438b107000712]
private def g63D7Pg6 : Array Nat := #[0x44882c06325103882c41,0x1c202cc2e51220b01cb9,0x891c2028e2c59130c2c6,0xc388207000a34b9a44c3,0xa2c69448e285020b9444,0xc2020b144ce30b187080,0x4bce2441c062ea123891,0x1c0020b9440e2081c002,0x247133cb1c0628894388,0xa1c2024c1c40c2070400,0x3482c61c202ce5644d20,0xd20b1070400307544ce,0x708091308100051d5133,0x30d28708093959134828,0x5644c348287080a38791,0x91d59130d20a1c20287,0x28500081c44c3081c100,0x1c48d20a1c202071848e,0xa1c20255123482870808,0x48d20a1c202475448d20,0x2d510348207040028754,0x1591348287080b1c4c03,0xea079130d287080a38ca,0x2cc1d59130d20a1c202c,0xf014c1d59130d20a1c20,0x3cb1c061130f01071130,0x9044c3c82c41c003244c,0x5000b307913cb1c07307,0x187080a1c61338f28b18,0x482c61c202c71338d20b,0x448d20a1c2028c544ce3,0xc1d512348287080a3075]
private def g63D7Pg7 : Array Nat := #[0x8315103482c41c0028,0x559134b0147103081c10,0x20b10704002c75444b01,0x1230e2081c00287544cd,0x1030e9630e20b1c083a5,0x40a38c1e55040e2091c,0x8b185030e9540e20b147,0x51c2040d2c7586954123,0x24708083871541230c28,0x9548e2c41c002c75048e,0x548c3882c41c0030e207,0xe9548c388247040a3879,0x47040a3a5523891c1020,0x630e20b01ce3189548e2,0x1c102ce9548e20b01ce9,0x891c1020e3181e552389,0xa55238824704093a5523,0x20f3948c388247040a3,0x8e247040a3948e2c51c1,0xce8c3882c7020e2d8594,0x2cf3875230e247040a3,0xc1020f38b585523891c1,0x238b147040a3948e2091,0x48c3882c51c1030e6075,0x5448c348287080b3ce1d,0xa3048c3081c10009307,0x4002ce5448c34828708,0x4d24601d51230d20b107,0xb2c65644d246020b1a4,0x180b1c6544cd34b14600,0x700082c91959334d2c5,0xb944882c701a5103882]
private def g63D7Pg8 : Array Nat := #[0x8091e59130e20b10700,0x8824704071c4ce389107,0x91c102138b1470406113,0x4091220b1c052da6138,0xb14704086079138b147,0x62da153891c102074e2,0x44e2091c102138824704,0x891c102254e247040694,0x91c10265882c04318953,0x54e2091c1020c6079538,0x3079440e2081c1000b1e,0x8210c1e511388247040a,0x48c310e2e30c24468c34,0x1230d20b02071230c41c,0xe30d209118e8d20841d5,0x34821071230c41c48c32,0xc41e30c32c348244538,0x81d51230d20b0287123,0x3c0638b4824450d20833,0x88245014c1c40cc1c48c,0x2208c1138821448820c4,0x20914073071038824471,0x4c388210e4c38841130e,0xa14501cc113882144882,0x38828472c40a110b1220,0x1030a14492c484330b11,0x8b1130c285140830b207,0x53a54c34459530e20911,0x849448824452e511140,0xc44f00cc9444d114b944,0x31074c30ce1d54c34821,0x482087544482c061c44c]
private def g63D7Pg9 : Array Nat := #[0xd51130d208a2c4482445,0xc1d30c43044c310e3081,0x4d20843075448d20b020,0x463a58e210b4d2091144,0x53879448e218e2e58e24,0x891c07962c03944882c0,0xe2c08944882c0530b953,0x41130e20b024e1e59130,0x796]
def g63D7 := limbs80 #[g63D7Pg0,g63D7Pg1,g63D7Pg2,g63D7Pg3,g63D7Pg4,g63D7Pg5,g63D7Pg6,g63D7Pg7,g63D7Pg8,g63D7Pg9]
private def g63H7Pg0 : Array Nat := #[0x140001c280140a0141d,0x301c03004000001cc19,0x384d028110040701002,0x6c050040a0082519405,0x34060281c0001a02413,0x200d004260000001002,0x6000008020600c18c00,0x3801250060481b00000,0x33028250182004007,0x68000e0050040000427,0x3429008690481101806,0x130000600100c0907407,0xe81d0283b0000701411,0x140904c76000170085f,0xb40b0000503c1f02009,0x84d0a8030041309817,0x3409008320100007012,0x1c2002c460380c02c00,0x68000480411c0529801,0x2083120c071780f0b424,0xf4011a506060000240c,0x180000c7c0782301856,0x3836068142782002400,0x43712c9b0000104004,0x8331c439184110000d,0x3000500280a0805c,0x8c0001c33000318382d,0x1280418c0c2c80300084,0x100900800024150d402,0x54010700006462214ad,0x280016c020300100011,0x194381e81415c320fc06]
private def g63H7Pg1 : Array Nat := #[0xac714e0850007611400,0x1ac060fc180240b0509e,0xa45c0002909c0e43422,0x680550c7b0303702c04,0x200503c00288591185f,0x1a88f010290801f08000,0x4330480a0488a0d40d,0x8000000a0480a0c400,0x38190002400c83070d1,0x61ba034000280bd9c12,0x25005264df0041e03882,0x16841078221547001c00,0x1942e00e3c1bc4001ce8,0x1313c380015100c06c00,0xcc060294300248000f3,0x248313c03184370a402,0xc045d48d0e0090a001,0x446547096f5c45801c22,0xf0400b85292451f10df2,0x92a702628e3f4a46,0x8376acdb87f400000000,0x2844f2a380db05015,0xa4eb5039c26800024738,0xc01a85710b5a0d724fcb,0x6acc7c325b5076c1276,0x85150cf8d04000288a5,0xcd4ac5140001854e40d5,0xa69fcd6c8043c99dc03f,0x8b94d13b29aecb280002,0xcd670bac0002a6dacc45,0x713062a111311dce171,0x902525300000928a496d]
private def g63H7Pg2 : Array Nat := #[0x6313068ea8108da5900d,0xc9e0718a85412070946,0x49114899cfb51185688b,0x15f8eec038d082a11ec,0x6bab87552d22118c0001,0x5210c5f310580ca4653a,0x22d4f0587d5e693e413,0x2b8eca8c43f029a091c0,0x4bb6c219080d8a140538,0xb7ce50d4a05a8a78b1d,0x555c19be33aa21567c1,0xa611e0582ec522aa922f,0xcbd0bccc6100000ce99,0xc78f25070842c1ab06c2,0xf258b450c914298e53e,0x4558f66c4f2e323470d,0x458ac31fc087001f45ed,0x8d1d4603ec3c46f3d169,0x63b102e5039743458952,0x8630ecd03cfe8c0d109,0x627bca72a75acb07814a,0x1832aa06365441005,0x347b945b5c2d00000,0x50c4000226bb01874030,0x44e50db66d47a9b227d7,0x877d50ba4d02eeab4433,0x440c00038b240001a9e7,0x49ac00028fcf01a3a524,0x2d7f886ac0740002084f,0x5652c1741d7472c0000,0xcec800004d6a8ea1e1be,0xc2e0294000121bb4f44]
private def g63H7Pg3 : Array Nat := #[0xa8eaa760487fc5a6a384,0xd2cdc255c7dac997ad26,0x207126aa1340001ebfe,0x46c79052800d12ad,0x19cc4a88cccc24ce1f4,0x83212a12cebabc5cfff,0xe50000149f3d2c1a1e3,0x2511c0002918b8f1e,0xc100c107c533646b4ae0,0xc9c34d96c4a0c2c14af6,0x50f4cbd5a1f80000cdfa,0x811c16802fc29d84804,0x61eb2c4528df8977ce81,0xccdb07485030047f6bae,0x8a3905748e632cc88c49,0x6a9ccf8ef18800018f73,0xcb8d8e3481f54a624d36,0xcc3306390fc6c6fd410e,0x1ce2e8e380002919f,0x90a6c7ec404d4165ea90,0x89b400000000cc808ba6,0xcbf880e70a2606e68c3f,0x45a9493c034a00158c8b,0x3c984c1c800000001,0x21edd1cc000288ba48e4,0xc545ca5ba72cc4760731,0x4ad6e0f6c46bc45ba70f,0x60accdac0f0d6568afa6,0x4383845fd0bc46204448,0x467cc0cc47a4000388fa,0xc2d7c8a34b522563cc4c,0x852cd1a2cb0cd1ff417b]
private def g63H7Pg4 : Array Nat := #[0xce432305c7cc494003b1,0x435c00034f7a0dc9c889,0x8944183a34ecad36929,0xebe64bc2c5018eaac7cb,0x52e18fb2d217afc785c9,0xcee0b3acefc8ddc0000,0x521c05ba46d6a8f98253,0x8fd68933d018049bc23a,0x52a902c6d102c5e803ef,0x5699281086c4d9aa30d,0x4bc7109149f5aa4a894d,0xf1b7d2840c360e9700a6,0xd06d05dd4a0841e2ce6e,0xd239466147a1ee1e8d1a,0xcc27e20e4726e07101e4,0x4f93510523fac7840d3b,0x2c88c4cc4eaf8cddc0e0,0x59c4679899188ae8fed,0x10dec2b24e1881398926,0xa92d1240b2d836d8bf2,0x2c7fce8804b403a504fb,0x8a120c788099432f26fd,0x8d1791cb117449dd238b,0xc9b9e56d4f11436b8b93,0x111ac02445f9657663e1,0xec9d46bca40c87a98f57,0xc48b699147ffc4950aa6,0xcba94d21505e2a414909,0xa064c618e5aec48087ae,0xd14eed1d437b4e4f90fb,0x4bfde16123caa8e1e9f0,0x84b810a36282d199afd2]
private def g63H7Pg5 : Array Nat := #[0xafb0c1bf4fd82a2180b6,0x86ce44e34142ee34ac76,0xa2a507f24283a879c2bf,0xafc2815624740344dd8,0x71634ed100cac7e62fcb,0x938c56349a2120f6775,0xe5410d0c104b61744de9,0x479d8ca05037474ec4d7,0x88145073d1710a76a1c5,0xabea126c857b4208a67e,0xcf5075c03e9830d,0xd2b948b7c28b8d125158,0xc53e820d8ec3cc7e4669,0xe9212318c84b863d451b,0x84da0b984cc448cfc5ff,0x4e486c4983b92897814c,0x4b22c6df2916cf6e8170,0xcabd0b4142d88d7e4351,0x286c6d38ccea41adce09,0xe9cfcdbbed138bca8d90,0xa182523246f4651a522a,0x61b0093727d0e190c485,0xbdf07eaec9b4818a679,0x30a96d02fc5524447,0x3e241ba0009c0d0826c,0xe29cc8f3d2b04d6262f5,0x8f5b8ee8cb65c4c2c95f,0x8cacc6e96213c79865c0,0xc5ce0d5a854ac1a569be,0x8aefc4af68cf4c72ca57,0x8d80ae64471d27c0af2,0x43000000e1b41278]
private def g63H7Pg6 : Array Nat := #[0x4dbc0f1440fa62858f7c,0xb4b4419cb9fc5909190,0x6b3dc7786b2c00000d9f,0x2b37d255a81c00024f4d,0xa6c68c8cb069a11984b2,0xc92ace30c09c8e14c979,0x70a4070451d7ed1501ef,0xc525ace40000d1b00002,0x6d060a6a513de0574313,0x4fa82b200ef88874c2cb,0x485f24d748f647634c76,0x4c17e6cd4803c05e43ae,0x89fcc948246349e52091,0x501cd18285a2c92d0b3e,0x107f5140006cc0ec0002,0x920909540f96624c5029,0xa77b689f28ec29c72bcd,0xa7a0ca2dcc6448a98ec7,0x89c80e560aa3d09892bd,0xe15bc7448eb240be808d,0x30ce12b96a1320365,0x3036ca8b0717c319516c,0x85c60d8f4a1a0eba4855,0xe5d524bbcc05cc03d0da,0xa6f7c5bd0ef5915e406b,0xeebe81cc0002eec80b6e,0xca32a359ceb64a42a350,0xc3576b98021225e6a447,0x5120f0ab4666c5582b30,0xa3ae461780df812385d7,0x4b752e1bc1b643c64e86,0x6b4284bcc1924e0c4e11]
private def g63H7Pg7 : Array Nat := #[0xcd0d040e4d965b0d1d9,0xd800cb40ebf6cbcd248,0x4f8a63b465d926e8c010,0xca1d52618b5e850eea30,0x89aa8be0c56da465425a,0x8e46c4f40c9706938f75,0xc684c520e571c97083f6,0x3d764384cf0c507c1f3,0x47015096d1f6658081d1,0x4ff363a8cb3644d021f2,0xe9d46c584923e0854490,0xc23eaaaa28d8404b4646,0xae2644a743dccb124d79,0xa4d47f8855daaa5e828,0xc7bf7044d02212d9e80d,0x23ffc8d0411bc7e30cd7,0x50eb03abe60f0b7aac50,0x81ff49e38720a0d5c360,0x805007b1495ae097d292,0x4fafe37588c19068213a,0xa427c90480ff900b2faa,0x91b8c002c71ee1290582,0x2852d2b72b864fde622e,0xc61fc2dc08b245f58cb3,0x498f6cd580f60333418d,0x446f6ec04451c528e199,0x47b423a19156435b0d30,0x8a992354276bc87a4ee2,0x48e8cf00438400000000,0x92c54132ab88d0ed462c,0x90cb0a53d29cc7435150,0x299c92644a9f05e2c58f]
private def g63H7Pg8 : Array Nat := #[0x8006434dc60406a40839,0xa708c6aa10f1c6a300ae,0x43a8eda69108b338e76,0xc2ab8dd311b40003507b,0x4147c72a8793abb8279b,0xce66a3914afac8de8f4a,0xcd5e49d004dc0000,0x645ecfe00002ee208ab0,0x18ff9cc080002a402,0x202f345097098e4f4,0x4427e00791d14217c9b0,0xecb34a3de16b677c4321,0xc3ffa44b0cbb82b42c79,0x8c84d04780c36755d226,0xd1be402ec3a1a9ea8c1e,0xcfa54f8203bf50e4c266,0xc59a52f8e7e0315d074,0x6d282700001e43ea6ef,0x499800000003083c0003,0x4f2f909c925e0082e17c,0x3e4cd2c0124117e4da2,0x8d56c0b200eacd28c1dc,0x9f80f1b912e64176d34,0xcaa846490adbcccb6ce3,0x4f3027bec6fbd14a8c3b,0x3271f4825078ba3dc,0x3448c27e00003cdfc,0x2e793604c00012184,0x52582c56ae2c00000000,0x1a872c24902240002,0x535cce428626a96c388,0xcc12ce27c918d01289a4]
private def g63H7Pg9 : Array Nat := #[0x180ba406010e00b09,0xc42bcc0d8b8a4157857c,0x88450c3497c0000c1c2,0xf4000000d8a0a87b064,0x433c92420f2a4b4c63db,0xca81ca7acac44b8306b6,0x449c00006e0449c680a3,0x26ac0001aea7cf5fa36e,0xd1300001c9d9276f0159,0x2a27c304c02a87c442af,0xce23ea9a417d90d34fb9,0x843c00014b17465f407d,0x46c9c59403d80002687d,0xc9ed4c53e726065464e4,0xdcd48fc024180550278,0x4d47051fafac641b0fc1,0x23d22d0048e0428d0873,0xc13c41c6c3b60966cdd5,0x5064000263158e000001,0x44788e5cc6240002007b,0x699662f0cbe800034a5f,0xab91c765029d67890406,0x45d8c9144f3f0bbe0a03,0x4135891d25ea4cc089cf,0xcbe6065366d5e8a38070,0xd251e1a687970bd1ca21,0xc637d203896800036cba,0x2d0f505508cbc2ba,0xc6700003cf9b0e73cbb8,0x8cfc0002a4c3890c0001,0xc6e246ed8095e0240003,0x84229247230a440bc881]
private def g63H7Pg10 : Array Nat := #[0x83408ee66999cb1905e7,0xe591e03f4de66cdf65df,0xc8640001d0fc00038781,0x20fe4af8c000326f9,0xc675d089c80ac6944a7c,0x63e7cc680000cc21c0c6,0x18fd204c7e4740000,0xc63048374ff552dc,0x481e523d04140002c890,0x860ecc1900dac308c960,0xa54a0196cc57c3d1e559,0xa31f66b61179c980437e,0x4ea604efecfa011d0223,0x608982cc4acc8e9e0ca8,0xafccd12a04600003f143,0x5081c18a0510cfe98d52,0x2301144508ed1fb52ea,0x4ab54f0bd13529aae12d,0x4e8ee7cd4542c108476a,0xc3998a3605b24b6b45d0,0xec660e7a8d7402f706b2,0xc9e8c5af4065d2940003,0xcdab503c000242840001,0x8c6841fcac16248ebb3,0xdf78e1dc750921b09bd,0x268c000087dc84c9c1d9,0xcae80000c73c0003c680,0x42a54403637c52e40001,0x11ac2bf7c2e80002c3c3,0x280f1c3c882a2cd43,0xcd3fcbd8804601b00e28,0xd2c9885acf6a0234088c]
private def g63H7Pg11 : Array Nat := #[0xcbed61ad91e3690b51c7,0xf3a8c62c3f90777cbf7,0x81600002cf36cacb8cf9,0xf02c4abbcba00002e797,0xb7020d90deccc2a4845,0x900508626e6c6418b03,0xe11c00000002059b04ea,0xc7712594000310b0c274,0xf03aa5c70e078d240003,0x11a8a0a910d74a0f8177,0x4689616e408800034ef2,0x8373124d1270c8ed089d,0xc1fa30488758123606da,0x3e342c66fecff,0x10b482e0c3344b621114,0x32694000000024b55,0x4dc50f60c736069c0000,0xd2d38c4000004fbc303e,0x6f840003104d8d840002,0xc0934339d1e40c6ccde2,0xced70f20abfa215c8dc1,0xc1118f500000c8bec390,0xabe30023c6084e586f88,0x2676ca6d63f1812f510e,0x27640002cc9b6caa098b,0x4d0b02460699027e821d,0x8c5e608cc43448224a65,0x865a519551a7e81be21e,0xcd4f5167100242908a28,0x25c0003805b8bb34411,0xc64fd163e420403951e9,0x90a80000000252988e93]
private def g63H7Pg12 : Array Nat := #[0x47d26718e4cd2d78ab1d,0x6145ca4b8129f1e48585,0xa09b2cd1cfa005c20f9e,0xd22089d4c22ac2007032,0x2680685f2c690aaec4fe,0xc2eec324c82ee8f3c8d4,0x8adf506010ae439c416e,0x40a981530e69d2d78f87,0x128c844186baeb278edc,0x2411781eac2f9842d]
def g63H7 := limbs80 #[g63H7Pg0,g63H7Pg1,g63H7Pg2,g63H7Pg3,g63H7Pg4,g63H7Pg5,g63H7Pg6,g63H7Pg7,g63H7Pg8,g63H7Pg9,g63H7Pg10,g63H7Pg11,g63H7Pg12]
private def g63D8Pg0 : Array Nat := #[0xd52ef98fd8c7ba63f531,0x217f53ef29df54fbaa7e,0x3f8a1fe30fe987f843fa,0xf547fa63ff50ff287f54,0xf81f003fea7fd53ffa8f,0x194e494fc374b9218620,0x1b0eb96a399a297d9c36,0x180a518a3017eeedb83d,0x4628c06394628c0638c5,0x146032ce6a9272880939,0xa498a301cb3146029c93,0xa21800a39493146039c,0x3d48390a21800b3d4839,0x2180092926314430012c,0x4931c8510c005949318a,0x187a926390a21800b3d,0x394603b0f524c7214430,0xb71ca418a21800a3d49,0x4430012c3d48390a2180,0x3949318a21800aa90721,0x3949318a21800a]
def g63D8 := limbs80 #[g63D8Pg0]
private def g63H8Pg0 : Array Nat := #[0x10006102201000000200,0x11012030020110010011,0x100000001820100400,0x1000210204502003301,0x1a6b1040005000000,0x7274000000000000,0xc4001237000000000000,0xf3e0000000ee253c69,0x0,0x129a0000000,0x800000000000011b0000,0x40000eb8002b3e000b7c,0x3,0x3f68ae800000000,0x128b67e00000000,0x0,0x255000364a00000040a8,0x20d00000005a64000000,0x2d0acc48001daf000000,0x3b684000d2880034ad48,0xd500048d80000000003a,0x69f0006520000a,0x45091c80008a5ba67390,0x8000001458000000246b,0xc000000589daf2000379,0xa000000000000038161d,0x905000187e00061,0xb6a0ae6c8000007cd300,0x1ea00000000000000003,0x3,0x15550000000000000,0x0]
private def g63H8Pg1 : Array Nat := #[0x0,0x94c000000000000000,0xb5b5e200000000000000,0x39860016ca0006,0x95a0000000,0x18e8000000000,0x61eb0c800,0x1d4b000000394400000,0x0,0x12d20000,0xbe280000000000000000,0x0,0x364000,0x0,0x1b3800000000000000,0x32300000000,0x1730080000000003bb8,0x3011,0x60000005718000000000,0x800000016b6311af051,0x95,0x6780032b600000065840,0x4ef80000000008,0xbc0fb30,0x135a1ae9d04000000,0x60000000000000000000,0x1171c65800000022,0x0,0x29c00000000000000000,0x81680000000000002,0xd86c000225000000263a,0xd5f00005ce000f46]
private def g63H8Pg2 : Array Nat := #[0x76ac000000000000000,0x1c000000000000000000,0x6e0002b1c000000680ba,0x6e30000001e959368,0x67800000000000000,0x1bcd00000000014de,0x7c64fa9400000007e800,0x105,0xedd59980,0x130000000b7200037080,0x49c80000000000000,0x800000144ba6d8000000,0xd04,0x626000aba000000,0x4b100,0x3d1e00000000000,0x12a60,0x4840000000a930000,0x1eaecba9228000000,0x300000015e8000000000,0x3c0f22,0x10580005b200000000,0x0,0x360e010001276e090,0x2064080000,0x5512ab8000000000916,0xe8003928000000000000,0xf600000000000015d5f0,0xa9807ae28d3cb74498c9,0xfa800031720007,0x0,0x7540000001f58]
private def g63H8Pg3 : Array Nat := #[0x900000000012e634e000,0x5680001655c7,0x6b1a49400000000,0x9b400000000000000000,0x360c0000000005,0x3e2000000000009ec000,0x4b48000000000,0x1dcd02929600067c800,0xbe50ab6da800000,0x3d53f192eb00000,0x9f600010ea0000,0x761c34c0000000000000,0x17320006214000000,0x2c68000000000e4f4a1,0x11840000000002e7a64,0x5e000000000000000000,0x18e88,0x0,0x7e24000,0x80003f9df3c000000000,0x54fbf4,0x0,0x0,0xe7600007580000000000,0x3,0x12d8000000,0x5e2000,0x3a5c0008c,0x23d000000000000000,0xd8b80000000,0x5900000,0x38c259a4f8000000155e]
private def g63H8Pg4 : Array Nat := #[0x1e6ec496440879622000,0x722400,0x10830004b8692000000,0x0,0x0,0xe70000,0xe9260005398000000000,0x1000541e08e000000248,0x8ee000000143,0x3ad400190b00000,0xaef00000000,0x0,0x1e9b0000000558,0x7913f740003c9000,0x2cba000943800000,0x0,0x18b200000000000,0x0,0x1ef40000000000,0x0,0xf0000000000000000000,0x12dc00011d800000065,0x61400,0x52400000000000000000,0x2bde27f,0x8840000000000000000,0x1a540000000000000178,0x1efa000000000,0x826030000a3000000000,0xf,0x0,0x9598000]
private def g63H8Pg5 : Array Nat := #[0x21e40000000000000688,0x0,0x7de000000,0x1b000000000000067b00,0x8f80000000502bb35def,0x96c00000000000000006,0x7fd0001aeda6b8000001,0x8000a748000000000000,0x3a0000000000000038c,0x12ea00,0x0,0x0,0xee900010e14650268000,0x801b6a4ec8b998000000,0x7c2107500006bb00061a,0x14b,0x443000000000000000,0x1c320,0xada00000037a78530000,0x1,0x40000000000588000767,0x283e0000007c9113,0xa8b000000000000,0x1754000bb400000,0xac700021540000000,0xdc10000,0x9518000000000,0x1c2444000000000000,0x330e000000000000000,0xab900,0x234e50000000000000,0x0]
private def g63H8Pg6 : Array Nat := #[0x8a00000028bb022,0x96c4f005f8000000,0x4ac0088000000000000,0x618000000305204800,0x33dd41c00000000000,0x84c000ac50,0x690c,0x9f08000000000,0xc37800330a000000000,0x0,0x8c0000000001e0600000,0x9,0x262a00069d0,0x82440000000000002c38,0x434,0x0,0xb2d8002cc000000,0x1b7e89200000000000,0x4480000f7e904d700000,0x82d5b9400005c0000000,0x0,0x90000000000000000000,0x1be,0xd27185800000000000,0xcfa0,0xa100000000,0x3af8000000,0x12ab0000000000000000,0x0,0x48bc00000000,0x32c800000000000000,0x16e000000000000000]
private def g63H8Pg7 : Array Nat := #[0x49fe12ba67e5f8000,0x3cefad1ff70000000000,0x0,0x20cc23800,0x3d0200000000]
def g63H8 := limbs80 #[g63H8Pg0,g63H8Pg1,g63H8Pg2,g63H8Pg3,g63H8Pg4,g63H8Pg5,g63H8Pg6,g63H8Pg7]
def g63D9 (j : Nat) := if j=0 then 0x5321017f else 0
private def g63H9Pg0 : Array Nat := #[0xc8c0000000,0x242000000000000000,0x0,0x8b,0x0,0x2e80000024c00,0x0,0x0,0xb000000000,0x0,0xc10014a00000,0x34700000,0x0,0x0,0x0,0x0,0x5440000000e8800,0x60c00,0x0,0x0,0x0,0x0,0xd5,0x0,0x0,0x24d000000000000000,0x0,0x0,0x8240000000,0x0,0x306000000000000366,0x0]
private def g63H9Pg1 : Array Nat := #[0x0,0x0,0x161000000000000000,0x0,0x0,0x0,0x4d400000000000000000,0x0,0x0,0x0,0x0,0x0,0x694000000000000,0x2e000000,0x0,0x1d00000000000,0x0,0x0,0x0,0x0,0x0,0x1710000000000,0x0,0x83800e3c00,0x0,0x0,0xc5,0x248000000000000000,0x0,0x0,0xa9c000000000000,0x6d00000000]
private def g63H9Pg2 : Array Nat := #[0x550c4,0xeac00a48000000000000,0x0,0x0,0x0,0x0,0x2cc00000003ec]
def g63H9 := limbs80 #[g63H9Pg0,g63H9Pg1,g63H9Pg2]
def g63L : Nat → Packing
  | 1 => (1,8,4,0,0,0,0,g63D1)
  | 2 => (3,7,4,0,0,5,0,g63D2)
  | 3 => (40,6,4,0,0,9,0,g63D3)
  | 4 => (448,5,4,0,0,12,0,g63D4)
  | 5 => (1429,4,4,0,0,14,0,g63D5)
  | 6 => (1211,3,4,0,0,15,0,g63D6)
  | 7 => (254,2,4,0,0,14,0,g63D7)
  | 8 => (22,1,4,0,0,10,0,g63D8)
  | 9 => (1,0,4,0,0,0,0,g63D9)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 2 => lookupWord 1 2 0 4 0 0 g63H2
  | 3 => lookupWord 1 11 0 6 2 0 g63H3
  | 4 => lookupWord 11 61 5 11 6 1 g63H4
  | 5 => lookupWord 129 709 7 14 9 1 g63H5
  | 6 => lookupWord 436 8923 5 16 11 1 g63H6
  | 7 => lookupWord 397 1721 10 16 11 1 g63H7
  | 8 => lookupWord 93 1381 4 13 8 1 g63H8
  | 9 => lookupWord 8 569 0 10 5 1 g63H9
  | _ => fun _ => none
def g63 : Forest := ⟨63,9,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P1_0 : block g63 1 0 1 = true := by decide +kernel
theorem g63B1 : block g63 1 0 1 = true := g63P1_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P2_0 : block g63 2 0 3 = true := by decide +kernel
theorem g63B2 : block g63 2 0 3 = true := g63P2_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P3_0 : block g63 3 0 40 = true := by decide +kernel
theorem g63B3 : block g63 3 0 40 = true := g63P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_0 : block g63 4 0 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_48 : block g63 4 48 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_96 : block g63 4 96 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_144 : block g63 4 144 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_192 : block g63 4 192 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_240 : block g63 4 240 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_288 : block g63 4 288 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_336 : block g63 4 336 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_384 : block g63 4 384 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P4_432 : block g63 4 432 16 = true := by decide +kernel
theorem g63B4 : block g63 4 0 448 = true := (@block_merge g63 4 0 240 208 (@block_merge g63 4 0 96 144 (@block_merge g63 4 0 48 48 g63P4_0 g63P4_48) (@block_merge g63 4 96 48 96 g63P4_96 (@block_merge g63 4 144 48 48 g63P4_144 g63P4_192))) (@block_merge g63 4 240 96 112 (@block_merge g63 4 240 48 48 g63P4_240 g63P4_288) (@block_merge g63 4 336 48 64 g63P4_336 (@block_merge g63 4 384 48 16 g63P4_384 g63P4_432))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_48 : block g63 5 48 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_96 : block g63 5 96 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_144 : block g63 5 144 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_192 : block g63 5 192 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_240 : block g63 5 240 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_288 : block g63 5 288 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_336 : block g63 5 336 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_384 : block g63 5 384 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_432 : block g63 5 432 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_480 : block g63 5 480 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_528 : block g63 5 528 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_576 : block g63 5 576 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_624 : block g63 5 624 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_672 : block g63 5 672 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_720 : block g63 5 720 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_768 : block g63 5 768 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_816 : block g63 5 816 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_864 : block g63 5 864 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_912 : block g63 5 912 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_960 : block g63 5 960 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1008 : block g63 5 1008 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1056 : block g63 5 1056 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1104 : block g63 5 1104 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1152 : block g63 5 1152 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1200 : block g63 5 1200 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1248 : block g63 5 1248 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1296 : block g63 5 1296 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1344 : block g63 5 1344 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_1392 : block g63 5 1392 37 = true := by decide +kernel
theorem g63B5 : block g63 5 0 1429 = true := (@block_merge g63 5 0 720 709 (@block_merge g63 5 0 336 384 (@block_merge g63 5 0 144 192 (@block_merge g63 5 0 48 96 g63P5_0 (@block_merge g63 5 48 48 48 g63P5_48 g63P5_96)) (@block_merge g63 5 144 96 96 (@block_merge g63 5 144 48 48 g63P5_144 g63P5_192) (@block_merge g63 5 240 48 48 g63P5_240 g63P5_288))) (@block_merge g63 5 336 192 192 (@block_merge g63 5 336 96 96 (@block_merge g63 5 336 48 48 g63P5_336 g63P5_384) (@block_merge g63 5 432 48 48 g63P5_432 g63P5_480)) (@block_merge g63 5 528 96 96 (@block_merge g63 5 528 48 48 g63P5_528 g63P5_576) (@block_merge g63 5 624 48 48 g63P5_624 g63P5_672)))) (@block_merge g63 5 720 336 373 (@block_merge g63 5 720 144 192 (@block_merge g63 5 720 48 96 g63P5_720 (@block_merge g63 5 768 48 48 g63P5_768 g63P5_816)) (@block_merge g63 5 864 96 96 (@block_merge g63 5 864 48 48 g63P5_864 g63P5_912) (@block_merge g63 5 960 48 48 g63P5_960 g63P5_1008))) (@block_merge g63 5 1056 192 181 (@block_merge g63 5 1056 96 96 (@block_merge g63 5 1056 48 48 g63P5_1056 g63P5_1104) (@block_merge g63 5 1152 48 48 g63P5_1152 g63P5_1200)) (@block_merge g63 5 1248 96 85 (@block_merge g63 5 1248 48 48 g63P5_1248 g63P5_1296) (@block_merge g63 5 1344 48 37 g63P5_1344 g63P5_1392)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_48 : block g63 6 48 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_96 : block g63 6 96 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_144 : block g63 6 144 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_192 : block g63 6 192 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_240 : block g63 6 240 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_288 : block g63 6 288 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_336 : block g63 6 336 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_384 : block g63 6 384 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_432 : block g63 6 432 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_480 : block g63 6 480 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_528 : block g63 6 528 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_576 : block g63 6 576 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_624 : block g63 6 624 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_672 : block g63 6 672 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_720 : block g63 6 720 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_768 : block g63 6 768 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_816 : block g63 6 816 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_864 : block g63 6 864 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_912 : block g63 6 912 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_960 : block g63 6 960 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1008 : block g63 6 1008 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1056 : block g63 6 1056 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1104 : block g63 6 1104 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1152 : block g63 6 1152 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_1200 : block g63 6 1200 11 = true := by decide +kernel
theorem g63B6 : block g63 6 0 1211 = true := (@block_merge g63 6 0 624 587 (@block_merge g63 6 0 288 336 (@block_merge g63 6 0 144 144 (@block_merge g63 6 0 48 96 g63P6_0 (@block_merge g63 6 48 48 48 g63P6_48 g63P6_96)) (@block_merge g63 6 144 48 96 g63P6_144 (@block_merge g63 6 192 48 48 g63P6_192 g63P6_240))) (@block_merge g63 6 288 144 192 (@block_merge g63 6 288 48 96 g63P6_288 (@block_merge g63 6 336 48 48 g63P6_336 g63P6_384)) (@block_merge g63 6 432 96 96 (@block_merge g63 6 432 48 48 g63P6_432 g63P6_480) (@block_merge g63 6 528 48 48 g63P6_528 g63P6_576)))) (@block_merge g63 6 624 288 299 (@block_merge g63 6 624 144 144 (@block_merge g63 6 624 48 96 g63P6_624 (@block_merge g63 6 672 48 48 g63P6_672 g63P6_720)) (@block_merge g63 6 768 48 96 g63P6_768 (@block_merge g63 6 816 48 48 g63P6_816 g63P6_864))) (@block_merge g63 6 912 144 155 (@block_merge g63 6 912 48 96 g63P6_912 (@block_merge g63 6 960 48 48 g63P6_960 g63P6_1008)) (@block_merge g63 6 1056 96 59 (@block_merge g63 6 1056 48 48 g63P6_1056 g63P6_1104) (@block_merge g63 6 1152 48 11 g63P6_1152 g63P6_1200)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_48 : block g63 7 48 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_96 : block g63 7 96 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_144 : block g63 7 144 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_192 : block g63 7 192 48 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_240 : block g63 7 240 14 = true := by decide +kernel
theorem g63B7 : block g63 7 0 254 = true := (@block_merge g63 7 0 144 110 (@block_merge g63 7 0 48 96 g63P7_0 (@block_merge g63 7 48 48 48 g63P7_48 g63P7_96)) (@block_merge g63 7 144 48 62 g63P7_144 (@block_merge g63 7 192 48 14 g63P7_192 g63P7_240)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 22 = true := by decide +kernel
theorem g63B8 : block g63 8 0 22 = true := g63P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 1 = true := by decide +kernel
theorem g63B9 : block g63 9 0 1 = true := g63P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact g63B1
  · exact g63B2
  · exact g63B3
  · exact g63B4
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fullLower : Impossible true graph 9 (vars 63).toFinset := by
  rw [show graph = targetOf g63 by decide +kernel]
  exact root_index (g:=g63) (top:=9) (i:=0) (before_sound K61 V61) g63G g63T (by decide) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem goalEssential : checkEssential graph (vars 63) (graphPairs 63 180284825729532097) = true := by decide +kernel
theorem goalNames : (graphPairs 63 180284825729532097).map Prod.fst = vars 63 := rfl

end PEqualNP.Outside.L_meta_54080

open PEqualNP.Outside.L_meta_54080 in
theorem PEqualNP.Outside.L_meta_54080 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311358 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C,hC,hs,ht⟩
  obtain ⟨k,S,hk,run,inc⟩ := physical C hC hs ht
  have eqr : raw.map (nrm true) = vars 63 := by decide +kernel
  rw [eqr] at inc
  have hsupp : S = (vars 63).toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (inc _ h)
    · intro ha
      obtain ⟨r,t,hd,iso⟩ := essential_ok goalEssential a (by rwa [goalNames])
      exact raw_required run (vars 63) a inc r t hd iso
  rw [hsupp] at run
  exact fullLower k hk run
