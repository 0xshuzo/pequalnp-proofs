import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The truth table, restrictions and search certificates below are instance-specific.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_92630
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
def graph : Sig := (bitLimbs [0xfeeaece0,0xeee8e880feeaece0eee8,0xe880feeaece0eee8e880,0xfeeaece0eee8e880feea,0xece0eee8e880feeaece0,0xeee8e880feeaece0eee8,0xe880feeaece0eee8e880])
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1 && x 2) || (x 0 && x 1 && x 3) || (x 0 && x 2 && x 3) || (x 1 && x 2 && x 3) || (x 0 && x 1 && x 4) || (x 0 && x 2 && x 4) || (x 1 && x 2 && x 4) || (x 0 && x 3 && x 4) || (x 1 && x 3 && x 4) || (x 0 && x 2 && x 5) || (x 1 && x 2 && x 5) || (x 1 && x 3 && x 5) || (x 0 && x 4 && x 5) || (x 2 && x 3 && x 4 && x 5)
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
  by_cases h0 : m=6159
  · simp only [graphGoal,liftGoal,if_pos h0,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h1 : m=4142
  · simp only [graphGoal,liftGoal,if_neg h0,if_pos h1,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h2 : m=4135
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_pos h2,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h3 : m=4126
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_pos h3,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h4 : m=4125
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_pos h4,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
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
  by_cases h12 : m=2101
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_pos h12,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h13 : m=2099
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_pos h13,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h14 : m=2095
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_pos h14,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h15 : m=2094
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_pos h15,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h16 : m=2093
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_pos h16,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h17 : m=2091
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_pos h17,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h18 : m=2087
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_pos h18,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 5 (by decide)]
  by_cases h19 : m=2077
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_pos h19,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h20 : m=2075
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_pos h20,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h21 : m=2063
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_pos h21,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide)]
  by_cases h22 : m=60
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_pos h22,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h23 : m=58
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_pos h23,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h24 : m=57
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_pos h24,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h25 : m=52
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_pos h25,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 4 (by decide),pos 5 (by decide)]
  by_cases h26 : m=45
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_pos h26,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h27 : m=44
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_pos h27,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h28 : m=43
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_pos h28,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 3 (by decide),pos 5 (by decide)]
  by_cases h29 : m=35
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_pos h29,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 5 (by decide)]
  by_cases h30 : m=28
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_pos h30,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 2 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h31 : m=26
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_pos h31,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 1 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h32 : m=25
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_pos h32,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 3 (by decide),pos 4 (by decide)]
  by_cases h33 : m=21
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_pos h33,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 2 (by decide),pos 4 (by decide)]
  by_cases h34 : m=19
  · simp only [graphGoal,liftGoal,if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5,if_neg h6,if_neg h7,if_neg h8,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13,if_neg h14,if_neg h15,if_neg h16,if_neg h17,if_neg h18,if_neg h19,if_neg h20,if_neg h21,if_neg h22,if_neg h23,if_neg h24,if_neg h25,if_neg h26,if_neg h27,if_neg h28,if_neg h29,if_neg h30,if_neg h31,if_neg h32,if_neg h33,if_pos h34,bit,BitVec.getLsbD_and,BitVec.getLsbD_or]
    simp only [pos 0 (by decide),pos 1 (by decide),pos 4 (by decide)]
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



def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276808928 * 2 ^ 32 + 4008241280) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def smallCircuit : Circuit := ⟨[⟨.and,[1,2]⟩,⟨.or,[6,0]⟩,⟨.and,[3,7]⟩,⟨.and,[1,4]⟩,⟨.or,[0,9]⟩,⟨.and,[2,4]⟩,⟨.or,[11,1]⟩,⟨.and,[10,12]⟩,⟨.or,[8,13]⟩,⟨.or,[5,14]⟩,⟨.or,[2,4]⟩,⟨.and,[7,16]⟩,⟨.and,[3,12]⟩,⟨.or,[18,17]⟩,⟨.and,[15,19]⟩], 20⟩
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

def lowRow (i : Fin 6) : Row := Fin.ofNat 512 (([6, 5, 3, 3, 3, 5] : List Nat).getD i.val 0)
def highRow (i : Fin 6) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (([6, 5, 3, 3, 3, 5] : List Nat).getD i.val 0))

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
    (lower : Impossible true graph 11 instanceInputs.toFinset) (gates : List Gate) (o : Nat) (short : gates.length ≤ 12)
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

def priorRows : List PriorSlice := [(0xffffffff,10,31,[261]),
  (0xff00ff0000ff00ff,10,31,[32,33,50,211,288,289,290,291,292,293]),
  (0xffff00000000ffff,10,31,[33,50,67,212,288,289,290,291,292,293]),
  (0xffff0000ffff,9,47,[260]),
  (0xff00ff00ff00ff,9,47,[16,67,259]),
  (0x3333333333333333,9,61,[257]),
  (0x5555555555555555,9,61,[16,67,256]),
  (0xf0f0f0f0f0f0f0f0,9,2107,[274]),
  (0xf0f0f0f0f0f0f0f,8,59,[258]),
  (0xaaaaaaaaaaaaaaaa,8,2109,[16,67,272]),
  (0xcccccccccccccccc,8,2109,[273]),
  (0xff00ff00ff00ff00,8,2095,[16,67,275]),
  (0xffff0000ffff0000,8,2095,[276]),
  (0xffff,7,15,[260,261]),
  (0xff00ff,7,15,[67,259,261]),
  (0xf0f0f0f,7,15,[66,67,258,261]),
  (0xaaaaaaaa,7,15,[64,65,66,67,272,261,289,290,291,292]),
  (0xcccccccc,7,15,[65,66,67,273,261,288,290,291,292]),
  (0x1111111122222222,7,15,[65,66,67,257,208,293]),
  (0x1111111144444444,7,15,[64,65,66,67,256,209,293]),
  (0x1111444411114444,7,15,[64,65,66,67,84,256,193,292]),
  (0x1122112211221122,7,15,[65,66,83,257,176,291]),
  (0x3300330000330033,7,15,[65,66,67,257,211]),
  (0x33003300cc00cc00,7,15,[67,275,209,288,289,290,292]),
  (0x5555000000005555,7,15,[64,65,66,67,256,212]),
  (0x55550000aaaa0000,7,15,[276,208,288,289,290,291]),
  (0x8888888822222222,7,15,[64,65,66,67,272,209,289,290,291,292,293]),
  (0x8888888844444444,7,15,[65,66,67,273,208,288,290,291,292,293]),
  (0xaa00aa0000aa00aa,7,15,[64,65,66,67,272,211,289,290,291,292,293]),
  (0xcccc00000000cccc,7,15,[65,66,67,273,212,288,290,291,292,293]),
  (0xf00000f0f00000f0,7,15,[66,67,84,274,195,288,289,291,292,293]),
  (0xf000f00000f000f0,7,15,[66,67,274,211,288,289,291,292,293]),
  (0xf000f0000f000f00,7,15,[67,275,210,288,289,290,292,293]),
  (0xf0f000000000f0f0,7,15,[66,67,274,212,288,289,291,292,293]),
  (0xf0f000000f0f0000,7,15,[276,210,288,289,290,291,293]),
  (0xff0000000000ff00,7,15,[67,275,212,288,289,290,292,293]),
  (0xff00000000ff0000,7,15,[276,211,288,289,290,291,293]),
  (0xa5a5a5a5,6,45,[33,84,160,261]),
  (0xaa55aa55,6,45,[33,50,84,176,261]),
  (0xaaaa5555,6,45,[33,50,83,84,192,261]),
  (0xcc33cc33,6,45,[32,33,50,84,177,261]),
  (0xcccc3333,6,45,[32,33,50,83,84,193,261]),
  (0xa5a50000a5a5,6,45,[33,160,260]),
  (0xcc330000cc33,6,45,[32,33,50,177,260]),
  (0xaa005500aa0055,6,45,[33,50,259,192]),
  (0xc300c300c300c3,6,45,[32,33,67,161,259]),
  (0xa0a05050a0a0505,6,45,[33,258,192]),
  (0xc030c030c030c03,6,45,[32,33,67,258,177]),
  (0x1111111188888888,6,45,[84,144,208,293]),
  (0x2211221188448844,6,45,[33,50,84,176,209,293]),
  (0x3030303030303030,6,45,[66,67,257,274]),
  (0x3333000033330000,6,45,[257,276]),
  (0x5050505050505050,6,45,[16,66,67,256,274]),
  (0x5500550055005500,6,45,[16,67,256,275]),
  (0x9999999900000000,6,45,[84,144,277]),
  (0x33333333,5,29,[257,261]),
  (0x55555555,5,29,[16,256,261]),
  (0xf0f0f0f0,5,2075,[274,261]),
  (0xff00ff00,5,2075,[50,275,261]),
  (0xffff0000,5,2075,[50,67,276,261]),
  (0xff000000ff,5,29,[32,49,84,259,260]),
  (0xff000000ff0,5,43,[16,82,83,178,260,288,289,290,293]),
  (0x33330000cccc,5,2075,[49,50,67,260,209,288,289,290,291]),
  (0x555500005555,5,29,[16,84,256,260]),
  (0x666600006666,5,43,[80,33,82,83,144,260,289,290,291,293]),
  (0xaaaa0000aaaa,5,43,[32,272,260]),
  (0xaaaaaaaa0000,5,29,[16,33,272,212,289,290,291,292]),
  (0xcccc00003333,5,43,[80,81,82,84,260,209,288,289,290,291,293]),
  (0xcccc0000cccc,5,2075,[48,33,50,84,273,260]),
  (0xf0f000000f0f,5,43,[16,49,50,83,84,260,210,288,289,290,291,293]),
  (0xf0f00000f0f0,5,2075,[84,274,260]),
  (0xff000000ff00,5,43,[16,50,275,260]),
  (0x33003300330033,5,29,[83,84,257,259]),
  (0x33003300cc00cc,5,43,[81,82,83,84,259,209,288,289,290,292]),
  (0x550055aa00aa00,5,43,[50,84,176,208,293]),
  (0x66006600660066,5,43,[80,33,82,67,84,144,259,288,290,292,293]),
  (0xaa00aa00aa00aa,5,2075,[32,49,83,84,272,259]),
  (0xcc00cc00cc00cc,5,43,[16,33,67,273,259]),
  (0xf000f000f000f0,5,2075,[83,84,274,259]),
  (0xff000000ff0000,5,43,[50,259,276]),
  (0xa0a0a0a0a0a0a0a,5,43,[32,66,272,258]),
  (0xaa00aa005500550,5,43,[82,83,84,178,208,291]),
  (0xc0c0c0c0c0c0c0c,5,43,[16,33,66,67,273,258]),
  (0xf000f000f000f00,5,43,[16,67,258,275]),
  (0xf0f00000f0f0000,5,43,[258,276]),
  (0x1111222244448888,5,43,[80,82,84,192,209,292,293]),
  (0x1144114411441144,5,29,[16,33,83,84,256,177,291]),
  (0x2222222222222222,5,2075,[32,81,84,272,257]),
  (0x3003300330033003,5,2075,[33,83,84,257,178,288,290,291,292,293]),
  (0x3030303003030303,5,2075,[33,257,210,288,290,291,292,293]),
  (0x30303030c0c0c0c0,5,29,[33,274,209,288,289,291,292]),
  (0x3030c0c03030c0c0,5,29,[33,84,274,193,288,289,291,293]),
  (0x30c030c030c030c0,5,29,[33,83,84,274,177,288,289,292,293]),
  (0x3300330033003300,5,43,[33,67,257,275,288,290,292,293]),
  (0x3300cc003300cc00,5,29,[33,50,84,275,193,288,289,290,293]),
  (0x33330000cccc0000,5,29,[33,50,67,276,209,288,289,290,291]),
  (0x3333333300000000,5,43,[33,83,84,257,277,288,290,291,292]),
  (0x4444444444444444,5,2075,[32,81,83,84,256,273]),
  (0x5050a0a05050a0a0,5,29,[32,33,84,274,192,288,289,291,293]),
  (0x50a050a050a050a0,5,29,[32,33,83,84,274,176,288,289,292,293]),
  (0x55005500aa00aa00,5,29,[32,33,50,275,208,288,289,290,292]),
  (0x5555000055550000,5,43,[32,33,256,276,289,290,291,293]),
  (0x5555555500000000,5,43,[32,33,84,256,277,289,290,291,292]),
  (0x55aa000055aa0000,5,29,[32,33,50,84,176,276,288,289,290,293]),
  (0x5a5a00005a5a0000,5,29,[32,33,84,160,276,288,289,291,293]),
  (0xf00ff00f00000000,5,43,[16,81,82,83,84,178,277]),
  (0xf0f00f0f00000000,5,43,[80,82,84,194,277]),
  (0xff0000ff00000000,5,2075,[48,65,50,67,195,277]),
  (0xff00ff0000000000,5,29,[32,33,50,275,277,288,289,290,292]),
  (0xffff000000000000,5,29,[33,50,67,276,277,288,289,290,291]),
  (0xaaaa,4,7,[48,49,50,272,260,261]),
  (0xf0f0,4,7,[50,274,260,261]),
  (0xff00,4,7,[275,260,261]),
  (0xaa00aa,4,7,[48,49,50,67,272,259,261]),
  (0xcc00cc,4,7,[49,50,67,273,259,261]),
  (0xf000f0,4,7,[50,67,274,259,261]),
  (0xff0000,4,7,[259,276,261]),
  (0xa0a0a0a,4,7,[48,49,66,272,258,261]),
  (0xf000f00,4,7,[50,67,258,275,261]),
  (0xf0f0000,4,7,[50,258,276,261]),
  (0x22222222,4,7,[48,65,50,67,272,257,261]),
  (0x44444444,4,7,[48,65,50,67,256,273,261]),
  (0xf0000000f0,4,7,[50,67,84,274,259,260]),
  (0xa0a0000a0a0,4,7,[48,49,50,272,260,210,293]),
  (0xa0a0a0a0000,4,7,[48,49,66,272,258,212,293]),
  (0xc3000000c30,4,7,[50,67,84,161,177,260,290]),
  (0x444400004444,4,7,[48,65,50,67,84,256,273,260]),
  (0xaa0000005500,4,7,[275,260,208]),
  (0xaa5500000000,4,7,[176,260,277]),
  (0xf00000000f00,4,7,[275,260,210]),
  (0x300c0000300c0,4,7,[50,67,84,161,259,193,292]),
  (0xc000c00c000c0,4,7,[49,50,67,273,259,210,293]),
  (0x22002200220022,4,7,[48,65,50,83,272,257,259]),
  (0x88008800440044,4,7,[49,50,67,273,259,208]),
  (0xcc000000330000,4,7,[259,276,209]),
  (0xcc003300000000,4,7,[259,193,277]),
  (0xf00000000f0000,4,7,[259,276,210]),
  (0x202040402020404,4,7,[49,66,84,144,258,192,289]),
  (0xa000a0005000500,4,7,[50,67,258,275,208]),
  (0xc0c000003030000,4,7,[50,258,276,209]),
  (0x1010101020202020,4,7,[49,66,257,274,208,293]),
  (0x1010202010102020,4,7,[49,66,84,257,274,192,292]),
  (0x1020102010201020,4,7,[49,66,83,84,257,274,176,291]),
  (0x1040104010401040,4,7,[48,49,66,83,84,256,274,177,291]),
  (0x1111000044440000,4,7,[48,49,50,256,276,209,293]),
  (0x1212000012120000,4,7,[49,66,84,257,160,276,290]),
  (0x3000003030000030,4,7,[49,66,84,257,274,195]),
  (0x300c300c00000000,4,7,[50,67,161,177,277,289]),
  (0x3030000000003030,4,7,[49,66,257,274,212]),
  (0x3300330000000000,4,7,[49,50,67,257,275,277]),
  (0x5000050050000500,4,7,[48,49,50,67,84,256,275,194]),
  (0x5555000000000000,4,7,[48,49,50,256,276,277])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem priorRowsValid : priorRows.all (checkPriorSlice K2109)=true := by decide +kernel
theorem signedDomainPrices (c : PriorSlice) (hc : c ∈ priorRows) :
    Slice true (vars 63) graph (sliceTile c.1) c.2.1 := by
  exact priorSliceSound V2109 (List.all_eq_true.mp priorRowsValid c hc)


end PriorLibrary
abbrev forestRecord := PriorLibrary.forestRecord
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
  if p=1 then movedWord ([swapRows 16,swapRows 67].reverse) w else w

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


abbrev forestHints := PriorLibrary.forestHints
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

def triY : Array (Bits × Bits) := #[((bitLimbs [0x407f03fe07fff8073f,0xe7c10fe80fe07fc0ffff]),(bitLimbs [0x4f00ec0266a8030a,0xa3d105a009e01d804cd5])),((bitLimbs [0xbf80fc1ff81ff818c6,0x18fff017f01f83ff03ff]),(bitLimbs [0x13004c16380b480846,0x67b002600982c70169])),((bitLimbs [0xc000ffe3ffe07fe0f8,0x1f01fff8001ffc7ffc0f]),(bitLimbs [0xc822b741d5b073a0b8,0x1d005ad90456e83ab60e])),((bitLimbs [0xffff0003ffff87ff00,0x1ffe001fffe0007ffff0]),(bitLimbs [0xedf42003e7dc05f600,0x1e9a0c1dbe84007cfb80])),((bitLimbs [0xfffffffc000007ffff,0xe000001fffffff800000]),(bitLimbs [0xfe38fb98810006ddf5,0x2020801fc71f73102000])),((bitLimbs [0x7ffff,0xffffffe0000000000000]),(bitLimbs [0x3040c2010600071ee7,0xd6fdef0608184020c000])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def triC : List ColumnInfo := [(0xffffffff,0,0,0,10),(0xff00ff0000ff00ff,0,0,0,10),(0xffff00000000ffff,0,0,0,10),(0xffff0000ffff,0,0,0,9),(0xff00ff00ff00ff,0,0,0,9),(0x3333333333333333,0,0,0,9),(0x5555555555555555,0,0,0,9),(0xf0f0f0f0f0f0f0f0,0,0,0,9),(0xf0f0f0f0f0f0f0f,0,0,0,8),(0xaaaaaaaaaaaaaaaa,0,0,0,8),(0xcccccccccccccccc,0,0,0,8),(0xff00ff00ff00ff00,0,0,0,8),(0xffff0000ffff0000,0,0,0,8),(0xffff,0,0,0,7),(0xff00ff,0,0,0,7),(0xf0f0f0f,0,0,0,7),(0xaaaaaaaa,0,0,0,7),(0xcccccccc,0,0,0,7),(0x1111111122222222,0,0,0,7),(0x1111111144444444,0,0,0,7),(0x1111444411114444,0,0,0,7),(0x1122112211221122,0,0,0,7),(0x3300330000330033,0,0,0,7),(0x33003300cc00cc00,0,0,0,7),(0x5555000000005555,0,0,0,7),(0x55550000aaaa0000,0,0,0,7),(0x8888888822222222,0,0,0,7),(0x8888888844444444,0,0,0,7),(0xaa00aa0000aa00aa,0,0,0,7),(0xcccc00000000cccc,0,0,0,7),(0xf00000f0f00000f0,0,0,0,7),(0xf000f00000f000f0,0,0,0,7),(0xf000f0000f000f00,0,0,0,7),(0xf0f000000000f0f0,0,0,0,7),(0xf0f000000f0f0000,0,0,0,7),(0xff0000000000ff00,0,0,0,7),(0xff00000000ff0000,0,0,0,7),(0xa5a5a5a5,0,0,0,6),(0xaa55aa55,0,0,0,6),(0xaaaa5555,0,0,0,6),(0xcc33cc33,0,0,0,6),(0xcccc3333,0,0,0,6),(0xa5a50000a5a5,0,0,0,6),(0xcc330000cc33,0,0,0,6),(0xaa005500aa0055,0,0,0,6),(0xc300c300c300c3,0,0,0,6),(0xa0a05050a0a0505,0,0,0,6),(0xc030c030c030c03,0,0,0,6),(0x1111111188888888,0,0,0,6),(0x2211221188448844,0,0,0,6),(0x3030303030303030,0,0,0,6),(0x3333000033330000,0,0,0,6),(0x5050505050505050,0,0,0,6),(0x5500550055005500,0,0,0,6),(0x9999999900000000,0,0,0,6),(0x33333333,0,0,0,5),(0x55555555,0,0,0,5),(0xf0f0f0f0,0,0,0,5),(0xff00ff00,0,0,0,5),(0xffff0000,0,0,0,5),(0xff000000ff,0,0,0,5),(0xff000000ff0,0,0,0,5),(0x33330000cccc,0,0,0,5),(0x555500005555,0,0,0,5),(0x666600006666,0,0,0,5),(0xaaaa0000aaaa,0,0,0,5),(0xaaaaaaaa0000,0,0,0,5),(0xcccc00003333,0,0,0,5),(0xcccc0000cccc,0,0,0,5),(0xf0f000000f0f,0,0,0,5),(0xf0f00000f0f0,0,0,0,5),(0xff000000ff00,0,0,0,5),(0x33003300330033,0,0,0,5),(0x33003300cc00cc,0,0,0,5),(0x550055aa00aa00,0,0,0,5),(0x66006600660066,0,0,0,5),(0xaa00aa00aa00aa,0,0,0,5),(0xcc00cc00cc00cc,0,0,0,5),(0xf000f000f000f0,0,0,0,5),(0xff000000ff0000,0,0,0,5),(0xa0a0a0a0a0a0a0a,0,0,0,5),(0xaa00aa005500550,0,0,0,5),(0xc0c0c0c0c0c0c0c,0,0,0,5),(0xf000f000f000f00,0,0,0,5),(0xf0f00000f0f0000,0,0,0,5),(0x1111222244448888,0,0,0,5),(0x1144114411441144,0,0,0,5),(0x2222222222222222,0,0,0,5),(0x3003300330033003,0,0,0,5),(0x3030303003030303,0,0,0,5),(0x30303030c0c0c0c0,0,0,0,5),(0x3030c0c03030c0c0,0,0,0,5),(0x30c030c030c030c0,0,0,0,5),(0x3300330033003300,0,0,0,5),(0x3300cc003300cc00,0,0,0,5),(0x33330000cccc0000,0,0,0,5),(0x3333333300000000,0,0,0,5),(0x4444444444444444,0,0,0,5),(0x5050a0a05050a0a0,0,0,0,5),(0x50a050a050a050a0,0,0,0,5),(0x55005500aa00aa00,0,0,0,5),(0x5555000055550000,0,0,0,5),(0x5555555500000000,0,0,0,5),(0x55aa000055aa0000,0,0,0,5),(0x5a5a00005a5a0000,0,0,0,5),(0xf00ff00f00000000,0,0,0,5),(0xf0f00f0f00000000,0,0,0,5),(0xff0000ff00000000,0,0,0,5),(0xff00ff0000000000,0,0,0,5),(0xffff000000000000,0,0,0,5),(0xaaaa,0,0,0,4),(0xf0f0,0,0,0,4),(0xff00,0,0,0,4),(0xaa00aa,0,0,0,4),(0xcc00cc,0,0,0,4),(0xf000f0,0,0,0,4),(0xff0000,0,0,0,4),(0xa0a0a0a,0,0,0,4),(0xf000f00,0,0,0,4),(0xf0f0000,0,0,0,4),(0x22222222,0,0,0,4),(0x44444444,0,0,0,4),(0xf0000000f0,0,0,0,4),(0xa0a0000a0a0,0,0,0,4),(0xa0a0a0a0000,0,0,0,4),(0xc3000000c30,0,0,0,4),(0x444400004444,0,0,0,4),(0xaa0000005500,0,0,0,4),(0xaa5500000000,0,0,0,4),(0xf00000000f00,0,0,0,4),(0x300c0000300c0,0,0,0,4),(0xc000c00c000c0,0,0,0,4),(0x22002200220022,0,0,0,4),(0x88008800440044,0,0,0,4),(0xcc000000330000,0,0,0,4),(0xcc003300000000,0,0,0,4),(0xf00000000f0000,0,0,0,4),(0x202040402020404,0,0,0,4),(0xa000a0005000500,0,0,0,4),(0xc0c000003030000,0,0,0,4),(0x1010101020202020,0,0,0,4),(0x1010202010102020,0,0,0,4),(0x1020102010201020,0,0,0,4),(0x1040104010401040,0,0,0,4),(0x1111000044440000,0,0,0,4),(0x1212000012120000,0,0,0,4),(0x3000003030000030,0,0,0,4),(0x300c300c00000000,0,0,0,4),(0x3030000000003030,0,0,0,4),(0x3300330000000000,0,0,0,4),(0x5000050050000500,0,0,0,4),(0x5555000000000000,0,0,0,4)]
def zr6 (i : Nat) : Nat := if i<1 then (natLimbs [0x1484000000,0x180a020,0x10000000002080080224,0x938e867e766e665e564,0xe463e332920181008003,0xe5348a2c7e56ab93a8e5,0x66f939ce46579586e55e,0x7937e219b88654e45139,0x13228885a71d65003a9b,0xe27d87d3cd36d35d33d1,0xed1dd1bd17c3dc2fa3b9,0x1f83ba50874c96184185,0x608764c540608821d941,0x4c391610764c910e4184,0x1d93244093610764c910,0x249841d932442745cd43,0x189105d17350c6244291,0x6187254c40a45861c954,0xc1856097610c10a4a82,0x59443041932096510c10]) else 0
def zr7 (i : Nat) : Nat := if i<4 then (if i<2 then (if i<1 then (natLimbs [0x7124443f,0x2e423b2e403b2e3e172c,0x3c2f3038930e383b2e36,0x930e363b2e343b2e322b,0x302e13302e2f302a3d2e,0x223d2e20950e2107241e,0x3d2e1d07241a3b2e1297,0xe103b2e103f2e0e3b2e,0xc930e0c3f2e08930e08,0x3b2e06970e043b2e043f,0x2e020f311e2730280730,0x29e9fcbf8fecfcfb9ef3,0xbe6fcbf8ff1bdf9aef5b,0xeafd3f9ef37e5fc7f8f7,0x1de37c5f87ef9db7b3f6,0x6ebdd77abf4fe9dd37a3,0xf2fe4fc9b8ff0fe1f43b,0x61742547306174354720,0x60d75107202017610e52,0x59732546405943254640,0x58d7110a3021d3258610,0xd9332545501d33254550,0xd913254550d903254550,0x1d03254550d8f4218550,0x54f421855018f4218550,0xd8c421855061c4218550,0x54c421855018c4218550,0x1da32545401d93254540,0x1da524c5401d9524c540,0xa08764c540614764c540,0x608764c540a086318540,0x5c070d9532d9652d0530,0x2194254530e147650930,0xa0476509306047650930,0x20476509301db6250530,0xa1a76505301da5250530,0x1d95250530e147650530,0xe087650530a087650530,0x61476505306087650530,0x2087650530dc86250530,0x1d862505301c86250530,0x19171189309c94218530,0x61743545201d95454520,0xa1076545206144354520,0x1d843545201da5350520,0x21975505201d95350520,0xe1476505206147650520,0x20c7650520a087350520,0x1d87350520a10764c520,0x614764c520610764c520,0x60d7510520d9654cc910,0x61062cc91019062cc910,0xe15439491061c4394910,0x60b7550d10dd77250d10,0x1db7250d10a087650d10,0x6087650d102087650d10,0xdd47250d106007250d10,0x1d87250d101db644c910,0xdd6544c910a0a544c910,0x1da544c9101d9544c910,0xe14764c910e10764c910,0xa10764c910614764c910,0x610764c910210764c910,0xa1c644c910a08644c910,0x1d8644c910a0b6418d10,0x9d273189106127318910,0x61243189105ce4318910,0x1924318910e117318910,0x9d17318910e094318910,0x9cd43189105cd4318910,0x21d43189102194318910,0x20943189105d06318910,0x5cc6318910d8c4318910,0x193630c91061c640c910,0x190620c9106183294440,0x6187254c405973254440,0xdd132544406187254440,0xdd032544406183254440,0x5943254440a05760c840,0x615760c840605760c840,0x618725503061d6510430,0x5d163944205da540c420,0xe11760c420a11760c420,0x611760c420211760c420,0x59654cc810e1165cc810,0xa1165cc81061165cc810,0x59554cc810e096594c10,0x2096594c1061c4394810,0x61843948105944394810,0xe096590c102096590c10,0xe11658c810a0c7259410,0x9cc725941060c7259410,0x5cc72594105c87259410,0x6187254c106184354810,0xe096550c102096550c10,0x5947250c10e11654c810,0x5967210c10a097610c10,0x6157610c106097610c10,0xe096510c10a096510c10,0x6096510c102096510c10,0x5da540c810596540c810,0xe11650c810a11650c810,0x611650c8105d9540c810]) else (natLimbs [0x50878000,0xdf40c00c0047a8fcc1e4,0x9f19786bbfdde1ee1769,0x7b19d65e9ff4a7a07cd1,0xe58f247911c6fe30f147,0x871bffdf7ef6f769b8dd,0xb3ed4b693b3bd8dec275,0xd3abfd49e99f477a1ecf,0xb6727365997cb8655325,0xd91dc84e3ef1b78c2c51,0xe247103861c28e11304f,0x7fbbf25ef6f51784bb9d,0xd8eea772db8c5bb6db96,0xbcb565a46d0f668b1858,0x2abf75ecae2d6aab0757,0x3aa3548ea014f2a5e520,0x289342da0cd0227e33d5,0x9d1ce366f13649a1cc9e,0x6032ec96a4af65312849,0x35c94a47b2178fc47923,0x8f1a38c5c5ae2b714b88,0x8435e181099846c1de0a,0x5038811c029fbcfce7df,0x3e39ea6f43791bc21de4,0xed6766ba9dd08e6b7293,0x911c56dfa6f33711b3cd,0x866b23521a70d2e681b3,0x61944c7d626b0717e2bd,0x25d6ae296a0b3058faba,0xd564a9e535292d4649ff,0x4f026c130295d4992409,0x1c68be44a21c909c83f4,0x59f88f887993b59cf4e,0x266e93661a7ccf664c31,0x39824bac5aa2c29594a6,0xe50427392f894847a226,0x90948043e11db8e306ce,0x34618a0b9858a29613c0,0x95045c2000f1071034e1,0x8c0b585082380ee06382,0xb010806601c0070000bd,0x2948b929487d2f4740e9,0x467d2d447d2f4140e940,0x7d2d3ebb0f3cc30f3abb,0xf38bb0f36c32b34c30f,0x32bb0f310b2b2f0b2b2c,0xbb312b0b2b2abd312853,0x2b26bb0b26512524572b,0x22bb0b22b92f1a532318,0xbd0f10bf250ebf310cb9,0x310a552508bb0b06bf0b,0x4512502bf0aff1d26ff,0x1b26ff20ecfcbd0efab9,0xefb20ecf8e708f63530,0xf70d26f10b26f0bf30e8,0xb926e6b930e45326e257,0x26e0552edebf30da532a,0xd85728d6572ad48f26ce,0xd30ecf230ecc512cc66d,0x24c46d24c2bd0cc2d704,0xc05f2abe5b2abcbd0cba,0xfb02b8bd0cb71528b513,0x28b4bf30aebb30aebd30,0xacb930ac5328aa552ca9,0x1708a6cf08a65330a657,0x28a50f2aa25f2aa31f26,0xa32f22a33720a31708a3,0x92aa31926a32124a255,0x2ca0b92c9ebf309a6326,0x96312c94312c92ed0c91,0x50c890e30e8e352c8ccf,0x88af10c893ce886e90c,0x873ce8853ae884e90c84,0x1d3082552c82f52480f1,0xc7e37307c87267d1ce8,0x7b1ae87abd2c74bb2e70,0xbf226ebd226ebb226eb9,0x226ebf2668b92668bd2e,0x64db2a64532a6057225e,0x572a5d1f265cbb0a5cbf,0x225abd225abb225ab922,0x5abb3055132854532a52,0x572a4e532a4cbb2e3add,0x830db082cbd2826b928,0x26bd2e24bb0a18512416,0xbb0a14532e127d24110b,0x2e0c532e0d4b260cbb30,0xabd300096ed5696ed54,0x3f2d523b2b50950f4e95,0xf4c11314a950f462d31,0x422b314092eb20930f1c,0xb703163f2b143b2b12af,0x5043f2b00ab04fea90c,0xf490ecf23b2aee90ecec,0x1330eaa306dea8ecdc39,0x2cd2930ed094ecca112c,0xc8950cb2a8ecb09f08a6,0x3f2aa23b2aa0a8ec9c13,0x2e98a30e78432e764b2e,0x72950e6c9f0c6a9b0c66,0x950e629124581130569f,0x8503b2a4c930e4a3b2e,0x483b2e463f2e44970e44])) else (if i<3 then (natLimbs [0x50edfefd,0x76f1bd950bbbab8407d,0xfad4632843285ef92ca2,0xaf24322003e49d7de518,0xd32b1309d8a1eaec2ca0,0xb9834487e3e48a447c32,0xf9d1040277c204b9b0c,0x488619421942f393f122,0xca6d7e1c301a8a1911d,0x742049fc1478f20a0c5e,0x882e7ec8830080069e57,0x48ef05b1611d705846ba,0xc24d857ae088087dd04,0x20087d514347d7e82112,0xfc6196480a7a6347d7a2,0x6137e35913ae8501dbe2,0x2ca1d4ba7c431e3a940e,0xf81d0e1ee87012ff5cd2,0x37b96c1d5313fcdba1,0x68a180020eaeb52d9c0c,0xba38303c8b52009c3e68,0x40001afe77731a20d370,0x76125bc2057fd35aa1d0,0xf4f47e8d920c68867182,0xa793e7a448887533b9b4,0x6ec7683a7f32e4679d0e,0x6df3a8dde257cccba19,0x9fe3f09164375c6b2752,0x47b2140a5013c0ee1e,0xe86c7d3190837c0a02a4,0x13bb0095a979f018984c,0xc3ce1e658702affc3482,0x1050e9ee9888e670f387,0x9900005be5fc2835f914,0x3db0dae0d40efc43039d,0x689b50dc80de0dac31bd,0x9b20fdd1cfe6590c0df1,0x6aeca006bcbe6921a6bc,0x54a08fb6850d18014e0d,0x798b87f7f569b5a868f9,0x3052336fec16235bfe66,0x2890c004bdbe0b121c1,0x93e5070fcd50bd853dd8,0x4973ffcaa046667c7c2e,0x30437bfa3ad342a75d33,0x7659e719223031e73025,0xc5e11e11119c0bf4094,0xccd82fc66527f8332ae0,0xa1c9fd902d86869d7592,0x230ff027eb2448a3c04a,0x8c93c34a5957f8f12446,0x37dda001561b2eb2446c,0xbfb111477e488a3deb11,0x73c6488c4f4f80d4851,0x781969a157027cd75e48,0xdfc7c2488fb1a11142ff,0xd61151e63c2c4500000f,0xfa1e199ecae0d9ecae0c,0x83ac0501788652040230,0xf003804081848781540,0x7e20c60202380a009400,0x780e4e3c05d01580cc60,0xa50a486800410e50502e,0x405ec0007a5028254100,0x50e287c40c811c090049,0x1c815504606100d0447,0x204208ad04041801dec,0x886a433781825812ee0,0x46039804c1601b406808,0xaa00027c845810c20800,0x48bc026044d05984023e,0xe0a011c8668240cf1002,0x8694cd8116070494818c,0xf701703900008be0598,0x6602b01230fa055025a1,0x1b07783e812a06133d04,0x781c0ac0322814861200,0x521490b81483fc0518f8,0x22923e51f028812b817c,0x741b905a21402c10428,0x10416091503048c42221,0x204815011260302d024,0xc6161040818058c11903,0x306700240670510b81f6,0x20ae09886b04040004b9,0x5482680b40ca8281b72,0x85207034816601b0302,0xca42844530730300f6a0,0xeb0c0330001a00002120,0xb01ac13d050086c02616,0x47f80241e80007bc82c,0xc0c201707e82242ce009,0xc030504402e30448280,0x640b790b8844c10e0830,0xc683d817a0e218f02082,0x80a61083020179207c06,0x1e441000dd00181942f,0xa06507046a41121006c0,0x41045c00800d681d8184,0x12b04383ac0ee0610c08,0x5802c06cb07083dc0000,0xe703001940ca08d04c83,0x801406050cd02f818014]) else (natLimbs [0x274840063ffb3b3162,0xa246e351609dc293c6a,0x266de6838a971d1f4e27,0x2c36bf1dd1ecefb09afc,0x889f5239fd5edd49ef7c,0x16df6e26148065dec8a5,0x85352e24361f0a4c3618,0x6e6fb849b0d9912f5c1,0x106f839000cd014f6645,0xaa28603dfa33290dcd07,0x8642d9c0e3d5484e0820,0xa6c3aba4018621f0f8c,0x30ce19605e813ace1ffa,0x516c0cd07cac1b814a05,0x9fc009b4ba7228a3e60c,0x5c558525bc5c5104361f,0x2a2ea4c546041fe00291,0x5ee9a0c0f3fac6a4fef0,0x827b176c333864d87ef0,0xd83e986f9875db159915,0xe11061d99145844f351,0x474fe8d40390db4ce880,0x4fecd203560b4d7117,0xd191782174217420e09f,0x2cc2c10688eea5efd552,0xce90a9daca213ae87d34,0xdc1a02fbbd3b0c5ff07a,0x288c0a1e5e0310585870,0x30e0778ae0f123eb8a28,0x3af00d524cc3a854fc08,0x8a828697eed05090fdda,0xa10b610021f821aa0a2,0x35ffc951856a0a200fed,0x2143601538583151b71b,0x14e90aae0d132711b20d,0xfd400d3014c8f04103ee,0x833d899c942308047af,0x787e00d452281e0bbec,0x18dad9d169f060c69398,0x209b751851263c2b7041,0x5e4e061490f98821065]))) else 0
def zi7 (i : Nat) : Nat := if i<1 then (natLimbs [0x49c8cac,0x5d101878d0000004b000,0x40274483004c00864f1,0x20000ce0035000]) else 0
def zr8 (i : Nat) : Nat := if i<21 then (if i<10 then (if i<5 then (if i<2 then (if i<1 then (natLimbs [0x36410520,0xd8c4148272105205d441,0x481731052054c4148174,0xc5205503148363d8910,0x90f6244143d891018f62,0x44043d8910d973244364,0xcc9109533244174cc910,0x5973244164cc91055332,0x44064cc91018b3244243,0x9891050e624404398910,0x9ca534417494d109ce52,0x44243949105ce5244143,0x9491010e524436590d10,0x5d243443758c910dd232,0x443658c910d923244363,0x8c91095232441748c910,0x59232441548c91019232,0x440638c910dd15344072,0x54d10dcd524424354910,0x10d524437550d10dc943,0x4436550d109d94344175,0x50d101d9434407250d10,0xdd532443744c910d9532,0x443644c9109513244164,0x4c91055132440764c910,0x191324436418d1019063,0x44363189109cc6244243,0x189105cc624414318910,0x18c624404318910d9443,0x4436310d109d84344272,0x10d1059443443650c910,0xd9032443630c910d8832,0x442760c9109c83244254,0xc9105d032441650c910,0x59032441540c91019032,0x440620c9105c73210165,0xcc8409cb3110165cc440,0x58f311017194c405c652,0x10332944408ca5110132,0x944400ca51101718c840,0x59632102528c4405d631,0x101658c44054a3110332,0x584408c9611013258440,0xc9611037154c401c953,0x10332544408c95110132,0x544401c9511003254440,0xdd532103714c84094931,0x101524c4401c93110176,0xc8405c432101650c840,0x94831101760c44059431,0x1017195032dc1540c971,0xd0830597420c272d0430,0x94b410c165d04309ca54,0xc171950305d2520c171,0x94830d0a510c27294430,0x5d2510c04294430dd642,0xc165908309ca410c175,0x90430596410c27459430,0x9c5650c174594305c565,0xc07255030dd1520c374,0x54430591510c15454430,0x1c9510c37550830dc542,0xc37050830595420c373,0x50430989410c16550430,0x1c9410c272108305d842,0xc17110830594420c262,0x10430948410c16510430,0x5c74308165d0c2094f41,0x8165d042054f4108174,0xcc4205973108164cc420,0x58f3108171950205d253,0x817194c20d0e5108174,0x9442058e510804394420,0x5c6430816590c205d641,0x81659042058e4108254,0x8c4205d631081748c420,0x59631081618c42055231,0x83435842090d6108143,0x5842010d610837454c20,0xdc553083745442059151,0x815454420dd54308165,0x50c20595410816350420,0xdd131081644c42055131,0x817610c205c44308165,0x10c2094c410817510420,0x59441081631042054c41,0x82540c4205d83108174,0xc42059431081540c420,0x9533204165cc81059332,0x4163cc8105533204272,0x94c10596530416594810,0x10e520427290c1059643,0x41658c8105923204373,0x59410dc9650427359410,0x9c96504173594105c965,0x4073594101c96504165,0x54c101c9530416554810,0x10d520437550c1059543,0x407250c10dd53204371,0x4c81059532041644c810,0x9c8430417610c1059443,0x42540c8105d83204165,0xc81059032041540c810]) else (natLimbs [0xdd53284,0x3744ca1095132841644c,0xa10551328427210e1059,0x4438427210a1094c4284,0x16510a1058c428415310,0xa1095032841760ca105d,0x32841650ca105903284,0x1540ca10d936254173d8,0x95018f6254362d8550d0,0xb6154153d855010b6154,0x32d8550d8f4254173d0,0x95054f4254364cc950d8,0xe42541739095054e4254,0x3648c95018d535437354,0x550dc1515436254550cc,0x95154243545508c95154,0x132545501cd515406354,0x5501895154043545500c,0x9515437350950d8d4254,0x15350950d91325436418,0xd50d0c6254243189505c,0xc62541531895050c6254,0x631895010c625434218,0x55054c61540631855018,0x8615404218550d8c4254,0x1731095054c42543640c,0x9509cb6550c70d9543d9,0x76250f65d8143d8b6050,0xc62d8143d946250d7018,0x943d946050c621814318,0x46050f63d894018f6250,0x362d854018b6150165cc,0x940d973150272cc54094,0xb3150165cc54018b3150,0x173949405c6525023294,0x5405ce5150132945405c,0x632501658c94094a3150,0x1758c54054a31500628c,0x540dc5535007254d40dc,0xd525037354540cc95150,0x232545404c9515007654,0x5401c9515003254540dd,0x532503654c9405953250,0x764c940d9531502764c,0x54094931501654c54054,0x931500764c5401893150,0x6318940d8c615027218,0x5408c861501321854018,0xc615006218540d943250,0x2720c9405c432501650c,0x9409d3654ca70d95321d,0x3654c871d95321c3654c,0x97195132dc1544cb64d8,0x9305c7624c064d8930d8,0xb614c342d853090b614c,0x142d853018b614c042d8,0x530d97424c171d093059,0x7424c365d0530d8b414c,0x272d053094b414c152d0,0x53018b414c272951305c,0x6544c174949305c6524c,0x342945309ca514c24294,0x5305d2514c1429453010,0xa514c171909305d6414c,0x62905301c9544c37454,0x930dd1514c36454530d0,0x9514c24254530551514c,0x142545301c9514c04254,0x530dd5424c37150930d9,0x5424c07650930d95414c,0x362505309d9414c25250,0x530549414c0765053018,0x9414c17118930190624c,0x342185309c8614c24218,0x530508614c0641853018,0x8614c04218530d94424c,0x364109309d8424c27210,0x9305c4424c1651093090,0xf6148043d8520d974348,0x171d0d20d974148173d0,0x52054f4148365cc520d9,0x33148174cc5205ce5448,0x171951205d2534836394,0x520d0e5148174945205c,0xe5148143945205d24348,0x363905205d6414817490,0x5205ce414815390520d9,0x631482548c5205d63148,0x1748c5205ce31481548c,0x520dcd544837454d20dc,0x5534836454d20dd15148,0x37354520d91514834354,0x52090d51481545452050,0xd51480765452010d5148,0x37550d20d95434817550,0xd201d9434837350520d9,0x541483635052094d4148,0x1755052054d414807650,0x5201cd41483744c520d9,0x531483644c5209513148,0x1754c5205d131481544c,0x5201d9314836510d20d9,0x434817110d20d944148])) else (if i<3 then (natLimbs [0x3735474,0xcc951d0232547404c95,0x1d0072547400c951d037,0x54cb4059532d02720cb4,0x5c432d01650cb405c65,0x4ccb705533259742cc25,0x2d07305db41cc3429473,0x90a51cc1429473010a5,0x1cc16590b30d0961cc24,0x25873050961cc0425873,0xd0951cc242547305915,0x1cc1545473050951cc04,0x2547305d842cc165d0f2,0x94f41c8176d072054f4,0x1c8365cc720d9331c825,0x4cc72059331c83439472,0x58e51c8143947205964,0x3c81639072054e41c825,0x48c72055231c83435872,0x90d61c81435872010d6,0x1c837354720d0d51c824,0x35472059151c81545472,0x50d51c8043547201c54,0x3c837350720dc141c836,0x35072094d41c81655072,0x58d41c8153507201cd4,0x1c807050720d9131c825,0x44c72059531c81644c72,0x55131c836510f205d44,0x1c81651072058c41c815,0x31072095031c81650c72,0x55031c83435825290d6,0x949435825210d609497,0x610e5258f4294164cca5,0x58e42941648ca50d0d6,0x19434258650cc9619424,0x35865090961942325865,0x50d6194142586504c96,0x19404358650109619403,0x25865058d42943754ca5,0x591329416310a505903,0x294165cca40593329027,0x2cc64094b3190165cc64,0x593319017194a40cca5,0x190232946404ca519003,0x2946405c632901658ca4,0x94a31901658c64054a3,0x190271596401cd659007,0x259640dc5539016554e4,0x1c95390332546408c95,0x190132546401c9519003,0x254640dd532901654ca4,0x59132901710ca405943,0x2901640ca40992618ca6,0x498232986608c9719823,0x2592608c961982325c65,0x48cb7058632991618c96,0x458632991608c9645823,0x2dc1548c971d0a305974,0x28c163d0a309cb418c25,0x2d063054b418c1719523,0x5d2528c17194a305d25,0x18c17190a30596428c17,0x690630596418c3425863,0x909618c142586301096,0x18c07255230dd1528c37,0x454630591518c0725463,0xdd5428c37150a305954,0x28c16350a309c8428c17,0x110a30594428c16310a3,0x5c74388165d0e2054f4,0x188174cc620597318816,0x4cc6205c6548817494e2,0xd0e51881749462058e5,0x18804394620596438817,0x59062059641881639062,0x95231881758c6205d23,0x1881658c620552318827,0x4596209c565880745962,0x1cd658815458e20dd15,0x38837154e20595538837,0x454620591518837550e2,0x59543881655062058d4,0x1883744c620595318816,0x44c620551318817110e2,0x5944388175106205c04,0x1881651062058c418815,0x3106205d031881650c62,0x5503188253d0a1058f4,0x284153d0a10953328417,0x4cca105973284164cca1,0x553328417494e10d0e5,0x28417494a105ce528404,0x394a105da438416590e1,0xdd6428417690a1058e4,0x2842548ca105d2328416,0x48ca10552328415458e1,0xcc96184243586104c96,0x184043586100c9618407,0x255210dd1538407254e1,0xdd1528434354a1010d5,0x28437550e101c9438437,0x550a10595428416350a1]) else (if i<4 then (natLimbs [0x1219170,0x5854541e1d1455754516,0x5d51304864481e1d1155,0x7544565d510058743d8d,0x8d0e568643412190c048,0x64287a09081e8241575c,0xd05557540c161d020486,0x4001e1cff17843fc1e1c,0xfe13853f8161cfa07873,0xe4161cf857653dc1218f,0x604863cd55d4f006863b,0x81a18ed55753b0161ceb,0x4863a01e1ce7068638c,0x1a18e206863841a18de5,0x775370121cdc068636c1,0x218da06863601a18d706,0x863595dd4d504873541a,0x1cd40487348660cce198,0x3334161cca078732175c,0xcc705873181e1cc59f64,0x3117d8cc206863081e1c,0xc11c823041e1cc005872,0xfe9d8cbd06862ec1218b,0x907872e05e10b807872d,0xc4e14b7a7632d1758cb3,0x55752c81618b155752c1,0x75d4af5d632b81e18ad0,0x7862a155d4a707862955,0x5d4a406872881a1ca104,0x872801a1c9f058627816,0x189d0586264161897626,0x225816189307852481e1,0x89155752401e148e5575,0x2341e188c55652301618,0x8b5964229561c8955752,0x241618885565221561c8,0x65575219559485078621,0x1e18830786209559480,0x7861fc16187d55871f1,0x55d47c55651ec1e187a5,0x5871e555d47912821e04,0xa087710821d955d07510,0x821d416187455651d016,0x187305861c8121c71577,0x61c016186f55651bc161,0x86e62621b55dd46b5687,0x1ac1a1c6b5d651a97dcc,0x6957751a15a1c6806871,0xa0161867556519c16186,0x60786191561c63058718,0xd55d4635575189561c60,0x58718155d460078617d,0x65905f557517955d45c0,0x786168161c5955751641,0xe1c585d7515d75d05707,0x86159659056078615575,0x8c540786149758c4f557,0x51381e184d55751301e1,0xc4b07861241e18480587,0x11d55d44765741181a1c,0x44068710c121c4206871,0x416184005860fc16183,0xe04870f55dd83c05860e,0xc1a1c3a06870e4121c38,0x5860dc121c3607860cc,0x161c3255750c95618300,0x5870bd55d42f07870b81,0xe142b07860a955d42957,0x870981e1c26558709955,0xd4260787095559422978,0x208252082055650795e1,0xc1d0787075561c1d5575,0x755e1c1c0787071561c,0x1c55750701e1c1b12820,0x684a0818977205d8dc81,0x7128205c420816138505,0x44a0814917305175cc14,0x967204e55c813617204e,0x420c1205860455594115,0x68704252081005860395,0xdd40d56870341a1c0d54,0x87034121c0d058603155,0x940c058602d5dd409568,0x70241a1c095487024121,0xc0904870201618075565,0x1d5e1c050787015561c,0x5058701555d40557870,0x81e1c025587008161c0,0x255750081e1c01457544,0x145946c49651a8061c60,0x4d6502bfefeff7f7fd7e,0xffbdeefb7ecfafe9f9fe,0x6f97dff7edef77dbf5fd,0x7b57cff3ecf73bcdf2fc,0x7f1ec7717c3effbf6fbb,0xdeefb7ebfafabdaeeb7a,0xbe9f9fe5f8fe1f59732d,0x262cc74059731d02729,0x4f405ce52d017194b405,0xce51d03758cb405c632d,0x1658cb40cc961d02325,0x87404c961d003258740d,0xc553d007254f40dcd52d]) else (natLimbs [0x70587a9d,0x55d6a70787a988606a55,0x974a949602a45974a909,0x602a36571a8c9e02a127,0x80a801e1a9f5b74a7416,0x1a990787a5c1e1e96058,0x6a541e1a920786a441e1,0xa900786a3c1e1e8d0785,0xa301e1e8b5575a2c1a1e,0x8a0687a24121e880687a,0x1c161a860586a14161a8,0x40487a0c161a820586a0,0x55dd67f04879fc121e7e,0x5869f41e1a7c07879ed,0x55d67b07879e81e1a790,0x7879e01e1a7607879d41,0x61e7555759d41e1e7407,0x869cc1e1a7207869c01e,0x1e6d55759b41e1a6c078,0x79ad55d66b07879a81e1,0xa68078699c1e1e660587,0x99955d66611859919dc6,0x63597498975ce6157759,0x80161a5f058697a420e5,0xd0586970121e5b058696,0x95dd6590687964121e59,0x57759601a1e580487960,0x121e570586958121e550,0x4879501e1a5207879441,0x61e515575945561a5069,0x6393c1e1e4e058793955,0xd64e07879341e1a4b078,0x792955d64a078791c1e1,0xa44557590c1e1e420786,0x9001e1a3e07858ed55d6,0x3a05868e41e163807878,0xdc1e1a3507878d15dd63,0x206878c41a1e3004878b,0xc1a1e2e06878b4161a2c,0x5868ac161a2a05868a4,0x161a260586894161a245,0x77588c121e2205868841,0x61a200487878161a1c55,0x7586c161a1a55758601e,0x1e1707858501e1a13557,0x58481e1e115d73834461,0x608058781c121a065676,0x814161e04058780c121a,0x25676804161e0090647,0xfc2a19fe77737f42a1df,0xb0a877e84219f873737d,0x82a1df612867d02a1df3,0x12867cc1a19f206877c4,0x1a1def19837b8161ded0,0x5877b01e1de95d737a01,0x61de7118579d75cde405,0x877841219e005877798d,0xc9dd69707707a09db557,0x575c9601d52580750960,0x1d31e827487a09d15d73,0x7441e1dce55757341a19,0xcc0787728161dc904867,0x201219c704867141219c,0x307877081219c005876f,0x81a19bd06866f01a19bb,0x6866e95615b606866d4,0x1a19b357756c8121db10,0x5856c15dd5af06866b81,0x21dac05856a81a1da95d,0x736a08605a7557569c86,0x5a3557568d75cda3218,0x168955d5a255756841a1,0x9a0048667c1e1d9e5b74,0x675adc19c118566d95c5,0x9a1185665a5c19957656,0x60121998068665c7a099,0x61e8265165d194557563,0x41e1d8b55756281a1988,0x5b646101219830486608,0x12198157655fc12197d0,0x4865e4161d7857655dc1,0xa197706865d81a197506,0x875d151d97106865bc1a,0x196d57755ac121d6b577,0x55a4121d69068659c1a1,0xd63597458486055c5974,0x57086055b078756555d5,0x5959755601a195604865,0x541e1d541e8254955d55,0x1048654155d54f048653,0x81e1d4c5575530161d4b,0x4865281219490486520,0x12194704865101219430,0x486504161d4004864fc1,0x2193e04864f41e1d3b55,0x754ec12193904864e012,0x193706864d41a1934068,0x64cc46153206864c41a1,0x93006874bd51d92c0686,0x4a15dd527048749c1219,0x2606864915dd52304874,0x8c1a1d2204864801a191,0xc577546c1a1d1a048646])))) else (if i<7 then (if i<6 then (natLimbs [0xd0a218f3,0xf873c8be14f26e763c8,0xa218f29b653c4aa18f10,0xd873c4b614f10f853bc3,0x218ef6e763aead90ea0d,0x873a5f5d0e90f853a032,0x18e86e76399e5d4e60d8,0x7395f5d0e5ab64390aa1,0x8e02d85382ad8cdf2a86,0x37db614d92a863603a18,0xd60d85359b1d8d47b753,0x4c3a1cd32a8634cea08d,0x36c7634db1d8d16f8534,0x1be10d06e84341b614d0,0x6d84341b210d07f7433c,0x3a1ccf3a8233db1d8cf2,0xa82339b5d0cc2a863283,0x61cca817332a8190ca0f,0x87320a218c8a97331ead,0x8cc62a86318361cc66f8,0x230db208c36e762fead9,0xbea9542faa190beaf64,0x2f5be10bc6c842f26d94,0xba6e762e8361cba79752,0xe83e14b90c862e5b9d8b,0x66e762d4361cb5ac642d,0xa618aca9632b0a618ab,0x2b862a8a618a92986299,0xb5d8a66d7628dbdd89c7,0xf742703a1c9c29862726,0x5949c6f7626dfdd09b29,0x8626cae189a6f76269fd,0xd09a0c87269bdd8987f7,0x42603a1c982986262659,0x4986f76254a618956f76,0x251ba04926d85249b604,0x926d7623db6148e9a812,0x25b5d887996521e6a088,0x6298620665948129861f,0xa65947e6d851966a0463,0x6d76185b5d85d6d7616e,0x65945ba16416ca618536,0xd74144a618502986129b,0x5d84a6d76115bdd8356d,0x850d1b5d8316d760b5b5,0xd82c6f850adbe102b6e8,0x40adb6142b6d840adb21,0x2b6d760a0361c276d76,0x9e6594279b8409a6a10,0x26998409a621026a9540,0x91b5d823996508e6e082,0x19882084361c1f298607,0xe65941f9b8207662081d,0x9b8407262101c9a73066,0x65cc196d730666a0c139,0xa7304db9cc13998304e6,0x5cc139b8204a62081229,0x8603e65940f9b8203662,0x80d9b840266210096e8,0x2019b614066d8201a6e0,0x8059a820166608059882,0x14361c046d760126594,0x46e8400db614036d840,0xe6e10029a8400a66100,0x29884009b5d800996500,0x155d7430587d08161f41,0x5565d001e1b3f0786cf8,0x1e1b3d0586cf01e1b3b5,0x575ce81a1f390687ce01,0x21f370687cd856133605,0x86cd4161b340586ccc16,0x1b320586cb955972e058,0x6cb15dd72b0687cac161,0xb2a0786ca4161f280786,0xc9c161b265575c941e17,0x235575c781a1f1d0687c,0x70121f1b0687c68121f1,0x70785c4d55d7120785c4,0x161f0e0587c341e1f0b,0x5575c1c1e1f060687c08,0x1a1f010487c001a1eff0,0x487bec1a1ef45775bc81,0x21ef10687bb55dd6eb04,0x87ba8161ee85586b9d55,0xd6e60787b9555d6e2068,0x7b801a1edf0487b781a1,0xedd0787b6c1e1eda0787,0xb641e1ed80687b5c1a1e,0xd60687b541a1ed40687b,0x4c1a1ed20487b44121ed,0x1385b3c121ecf0687b3,0x81a1ecd0687b30121ecb,0x7580b28121ec90787b20,0x1e1ec70787b1955d6c60,0x787b14161ac40787b081,0x61ec25575b081e1ec107,0x86b001e1abb0787ae81e,0x1eb80587ae155d6b8677,0x1ad975ceb56172ad0161,0xab39083ac8161ab15565,0xac4161aad5565ab4161a,0xab5775aa81a1eaa0487a,0xa8121ea90786aa01e1ea]) else (natLimbs [0xec2986bb,0x1bddae97983b9db5dae4,0x7975b91b5dae36d76b85,0xe5d6e16f80b71b202dc2,0x984b54a612d22b84b3ca,0x612cc0d87b0ca61abf29,0x86af8ae1abd2986af0a6,0x1ab96d76ae5b5dab76f7,0x6ac03a1eb02986ac2659,0x6b06f76abc3a1eaf2986,0xabcae1aae6f76ab8321e,0xae6f76ab03a1eac2986a,0xb26596ac6d64a89b5929,0xe2b80a70a6069b2b81a6,0x9b58e980d87a51b5da94,0x6d76a4db58e8e6d63a01,0xb58e7c6d769de6596772,0x9869c5b5d26f29869b83,0x61e6929869a5b5da696d,0x76995bdda536d76931b5,0xda490d87920c612486d7,0x691a6596460d87915b5d,0xa456d76904361e3f2986,0x8fdf5d23f2b868f4361e,0x3c29868f0361e366d768,0xcca61a28298689dbdda1,0xf0e8787cea0a1f298687,0xdbdda1d0d87865b5da16,0x9965858361e156d76855,0xb5da10298383dbd920e9,0x9538326d920abb63815e,0x9da05b863814be06019b,0x647f9edcdfc9b647ee6d,0x91f99b647e26d91f77b7,0x37d66d91f32f817c0361,0xded6f647ae6d91ea0d87,0x79c361de69864796654d,0xe30d8778aed8ddf7a767,0x7ee18ddf2981768a605d,0x92981760a60dd0298373,0xc361dcb2a86718a219c4,0x2a86705b9d9c10d87705,0xb9d9bf6c766e5b1d9b86,0xc766ddb1d9b46d856c1b,0x1d9ad6c766adba09aa6d,0x856a9b609aa6c6369836,0x1da579756943e1da4867,0x2691e5d5a42a8268ca60,0x5966f64654a605942984,0x64caa1992a364644aa19,0x91a064644a2199029846,0x3e8d918e2a8663832198,0xc6e766266d95876e7661,0xc361d876e76619b9d985,0xd87614c611859b65600,0xaa19802a865f8a2197c9,0xb655ecaa197b0c865e8a,0xa19736c765ccaa19726c,0x765c8a219706c765c28d,0x916e2a865b9b1d96e0e8,0x65b1be156a6f815a9ba0,0x56a6d855a9b6056a6c81,0x5a9b9d9686c765a0aa19,0x666c76599b1d9656f855,0x91be09646e82591b6156,0x46d82591b209640e8758,0xdb1d9636f6458a85d161,0x2a86580361d603d81581,0xf5d1606c6457caa195e0,0xd8757a81915e0f87574f,0xe055d8672574a2195d2a,0x82572c6055b2a8656836,0x1d5a6f8155db205570c8,0x6554a611536e76535b5d,0x1462a86514a219426d74,0x501b9d93c2a864e9b9d9,0x3a0d874e83e15386e764,0xd9e5d5366f644c0aa192,0xe2d854b9b1d92e2a864b,0x5b1d92d98764b0a2192b,0x6c764adba112a6e834a9,0xb6112a6d834aa8d91292,0xa864a4b615296c764a5b,0xa05256d85495b605250d,0x85491b1d9242a8748aa1,0xcd2283734843a1d212a8,0x6485b1d9217b7547db1d,0x91f6f85479be0d1e6e83,0x479b6151e6d83479b20d,0x1e2a86474ea091d6c764,0x7436151ca364464aa191,0x96c76465b1d9166e8445,0x5b615156d84455e60d0d,0xa36442db9d90b797542d,0xb9d9097975424a611086,0xd744228d91072a8641ca,0xa1906ab63410aa19046e,0x7640a6d95016e7640436,0x1d0135834043e15000c8,0x6401b9d8fd79753f5b9d,0x8fc0d873f0d60cfc7d74,0x3f2bd90fb85873eeb190,0xfb2a863d0361cf481733])) else (if i<8 then (natLimbs [0xba2c5cb8,0x2e2e17068b74c5afc2d4,0x168e8b3b459742c8316,0x258b06457a82bb215b80,0xad2056202abf15420a90,0xc541429d914d28a5c452,0x7e290d146b0a28c50cc2,0x83f140789f9c4f7c2785,0x13a209bcc4d9c2698132,0xd098d44c1e25e612de09,0x6704aea25481290893bc,0x495e2487122d090bc480,0x223c511c888da4468223,0x19117908b10452c22571,0x1170881843b621a910c1,0x853c423c20f0105d082,0x1840aa202f100107f543,0xf5c1f790fa487c6c3dd6,0x1ebf0f45879643c541df,0xb0ee58765c3ad21d340e,0x7c0731c392c1c640e198,0x6ff437901b970db486cd,0x436141ae00d5b069e434,0x881a100cf4066f8331a1,0x95c0c8c863b031741889,0xc2a860442fce17a30bb,0xc05d442e4216e40b5985,0xa142cb016270afa85724,0x2b3c15710aa38541c298,0xe14910a2b8504427ac13,0xa909bc84d24263412ef0,0x96204a5c24aa122808f9,0x846f022f6113c0887843,0x74216010830828840901,0xfe80fc107c903d981e50,0xef2075a839b01c6c0df,0xb06dc836481ac40d3906,0x7e032f4190c0c4e060b8,0x2f8417700b9605b782d3,0x8164a0af6056082a9015,0xe0a5105198285413be0,0x9b504ca825d4129a0921,0x473822e0111a086c042,0x58208c0fe807c103c101,0xd7c0e6c0716037e81b74,0xd86068d0329818880c0,0x805dd02cb815700a4a05,0x40271812cc08f004540,0x20980f84074e038a01b6,0x80ce4062602e1015f80a,0x6c04d40241010e007e00,0x39e01ab00b7004e00208,0xcf004e0016c005e000,0xb776cc6dddb2db76382,0xef54e0bb46382edd8e09,0xbd53826d18e09bf747ee,0xf1d1fbbf747cef1d1f3b,0x76379af54de6b46379ad,0xd8de2bd5378ad18de243,0x8175a35c5d6b4766e6d1,0xd9b442875a2d1d968b78,0x2592d20964c77258d0a1,0xd63408758ed1d963c472,0x58d0e1162b46458ade0d,0x1eb4834790611078f874,0x1b120906c6843ef1610f,0xb8e743d639d0f38d743c,0xd061cf18e823790a08de,0x8d8237a3dd4dd4286376,0x31d8dd8f823663a08d94,0x2823663608d98c823663,0xdd4d8b6863610a18d8b5,0x863632600d88c763623e,0x10d08e843423610d08c8,0x434239d0cb418432d061,0xcca418432b05ccca4384,0x32639d0c98d74326d218,0xc98f873210e1cc8c7823,0x2309ccc8418732305ccc,0x88c87322d218c8c48232,0x2d9d0c7b57431d061cc6,0xb78409ad21026b782016,0xd20805b78400ad210026,0xf76cc66597316f76cc1b,0xddb2f6f76cb665972d6d,0x76c90a61b222986c84ae,0x1b202f85c80a61b1f358,0x3c7dbddb192986c64b61,0x7196f76c60a61b189b76,0xc58ae1b156f76c55bddb,0x142986c50b617146d76c,0x45b5db0f7975c30a61b0,0xa6d74c24ae1b086d74c1,0x9b5db052986c11b5db04,0x6d76c0de5d7032984c05,0xb592fe6f76bf4a61afd2,0xd85bf5bddafc2986bf26,0xddafa2b86be5bddaf96f,0x76be0a61af82d85be0a6,0x1af76f76bda2dcef56f7,0x6bcca61af32887bc6a1c,0xef16f76bc1edd6f06f76,0xbbca61aef8873bb9bdda]) else (if i<9 then (natLimbs [0xbd145cd2,0x2dc516a08b22457a22b2,0x515228a4d450aa277913,0x4e89684492a23a9114c8,0x85a4414a1fa90f5c8775,0x43a1a1c610db686a9433,0xda19290c3e85e342dca1,0x6190ab4852f42812135d,0x942846f42172101107a,0xa839641af20c5d05c882,0x9c4130a08dd03f281c84,0xcda05c9027681124073,0xa02f101208066401c200,0x20ffb67f923fac1fcbcf,0xdc67eb73f3f9f934fc36,0x7dea3edc1f5d4faa07d2,0x43e701f2ecf9247c483e,0xb9ef58f73e7b673d9f1,0xec24f5b07aa83d3b9e94,0xf45479ff3ce61e678f2,0xe879473c8f9e3ccf18a7,0x89f3c399e124f03c77f3,0x3be39de54eea4772e3b7,0xf9db50ed4a76683b1f9d,0x868ebe075c03abe1d530,0xea4874f83a651d210e89,0x8741539f11ced0e71a73,0x69399f1cc2ce59672973,0x92c1c8a0e3f871c838c5,0x9c564e252710038691c2,0x4ce0ce703738081bfa4d,0xf7c6f9337b49bcfcde1e,0x6ede37571ba08dc946e2,0x236fc9b73cdb4a6d7836,0xa59b484d9b06c9836299,0xb09cd7f26bcb35ce9adb,0xcd6846b1135719aae0d5,0x166a5b35141a78cd3566,0x97b34a89a498d1ec68c8,0x34509a1dcd076680d33e,0x699e58ceb86730338599,0xb80cd4c667f332119820,0xcbc465b232ba194d8c9f,0x864c7324699194c88264,0x1631f518ebcc71063583,0x19a18c2cc5a0629f313b,0x18918c41061dd30cc185,0x9cc25e60f9305d181f0c,0xb46038300897fb8bf6c,0x5f8f2fb297ca8bde45ec,0x12f4997974bc685e002e,0xe617680bad85d402e849,0x732cb9365c662e1116fc,0xcb7745b7d2da016c5cb5,0xe45ac62d4e969c4b47e5,0xa132cf0166c0b2f2594d,0x2c8d1638cb162587a2c2,0x116024afca57ba2bc515,0xd50ae3856dd2b52159cc,0xac7455ff2ae715690aae,0xa55482a90953c8a97454,0x7c2a249508ca7dc53c22,0x9d194da4a664530c2973,0x14b24a54a527f2925948,0x70a3da51cb28cb945b0a,0x28650ff28629424ca0b0,0x502a27fb13f1c9f324f6,0xd279b93c289dd64eb527,0x3f139349c344def26e39,0x366c9ae84d48268d133c,0x99884c9e263a1311c98,0x24bd425d592e0896b84,0xb33257f12b48953c4a6e,0x25229280c93b649b624c,0x512514923048e2245c12,0x26890e8483f240a11fa8,0x8f5a477d23ae11cd88e2,0x246de2359119f48cb446,0x2122fa9171c8b2645552,0x292113c8898e449b223a,0x11120884643f021df90d,0xb0866a430b215e109dc8,0x496421e20f6106e0830c,0x4158208d903a48184409,0x1202d100ac7fca3fb31f,0xc40fd487e4e3ef91f678,0xfa447cc23e321eff8f76,0x47b5c3d7c1ea88f4a879,0xf23ccd1e4a8f178784a3,0xbe31ddd8ee3c76bc3b13,0x1d700ea9474e23a2f1cf,0xe8e710730039591c970e,0x3b4717438861c2a8e06c,0x6fc237b31bc08dd506e3,0x836e71b5e8da2c6c9836,0xf1aec8d6606ac2351b1,0xa708d2ec690234521a15,0x8cfb46772339319b68cd,0x28661432d319568c9e46,0x480320218e78c66062cc,0x313218818c33c60fa304,0x7180f0bfe05faa2fb217,0xc20bd6c5e622f06176b0]) else (natLimbs [0x1760028f,0xfd17fc73fd01fe12fec1,0x7f3ebf8a5fbcafdb47eb,0xe3f4f1f9ccfcaf7e2fbf,0x6df78cfb837d9d3eb9d,0xf552fa697d05be6b1f2e,0x2f93e7c7fbe2f9f11cf8,0x567c13bdfb1ef76f7847,0xba43dc3dedbaf69a7b2e,0x3d861ebc6f5a97ab73d4,0xcde9f4f4bc7a41bd105e,0x818f3c579cc3cd55e62e,0xf2d679503c9a9e462f1f,0x678da3c5f1e264f0e878,0x4f3c155e038efd877c93,0xbd1dde08eec1773dbb8d,0x9dbe4edbb76be3b4e1d9,0xb8ec86761e3affdd7a8e,0xb9c75c13acc5d5eeeacf,0x754bba94dd434e9d074d,0x3a5d1d26ee8ed745fba,0x221d0c4e83d740139f29,0xcf1ae7497388b9bbdcd3,0xee66a731bb97c9cb8ae5,0x82729cb93c5c924e4487,0x20838f71c728e354717c,0x38a71c4cae23770f5386,0x55c2c0e12b707d38329c,0xf2e02d6ff7b7eb9beb4,0xdf276f74b7b01bd16de5,0x86f16b77bdbb74dd8f6e,0xa7b7429b99adc976e34b,0x70f9b81adbd06dc8b6d5,0x5b63adaec6d52369c9b4,0x5ed9e86cce365a9b250d,0x8e76c52b61a5b04cd7e9,0x6bd0b5d7dae34d6e66b5,0x5359e5ac4cd5de6ac5b5,0x559a9f4d4986a38350bd,0xa7c0d39f69a5b4c35a56,0x2d26d6915b4741a2ced1,0x19686a34295a0d8d0406,0x803b3f519f48cf7567a3,0x33c459daace976730b38,0xa59bdacdba66cab35a99,0xa66ccfd66613324198aa,0xcc0865e532dfd9652cae,0xe65513295d941cc9cc64,0xb9b248d91d2c8a964353,0x20cd8fdec7a263a7b1c7,0x18db0c68a6325318218b,0x8ec59162aeb14b189d6c,0x4a16231310c987dcc39a,0x61af30c9985c8c28b611,0xb307dd8354c161609230,0x3998126c0435ffbafebd,0x7eb8bf1b5f6e2fa997ca,0xcbe115ee5af5d57a36bc,0xea5e5c2f21978a4bc175,0xdeeaee5176a4bb0f5d6a,0x2ea6974eaba315d052e7,0x817372b97f5ca9ae40d7,0x188b8925c29ae0956f9e,0xb7915bb2adcb96df8b6c,0xb5b522d9b16c70b5e65a,0xd0ad5896a60b4e45a542,0xd1796840b3f359dcacdc,0x1667eb2f1595daca0164,0x84b1f458d4ac5756246b,0xd258442c1316028afeb,0x57c82bd515e30aee2575,0x82b9615c4eadda56d32b,0x5895a3aacce56452b151,0x584aabea55d62ad79565,0xaad9553d2a9155420a9,0xd054c62a5655252a8e45,0x4532a1a55084a7fc53dc,0xa9e1d4ec0a723537d29b,0x2d4d42a6625312297294,0xb22a56d529da940d49a8,0xa48d5221290394784a39,0x251a5a8c7945c8a2bf51,0x48a894d4438a1e450d52,0x85a14268a105506aa828,0x940d8a03a5004a7f553f,0x449f684f9327b913d549,0xe764f22a78593bb29d92,0x4eada747d39ae9c9e4e3,0x2a709d37d29bbc4dcc26,0xd8d36649afe4d6526a6d,0x34d69a324d01a6765332,0xe99544c8fa638d315698,0x644c1725fdd2f7c977a4,0xba0a5c1d2d8096964b29,0xa58212b8095784a9da54,0x11297c947f4a1a24fc12,0x76a938049a224c3925a6,0x92a149302489923ce919,0xd48aba444521ac90a648,0x37240fd1ff28fb947ba2,0x3cbd1ddc8eb1473e238c,0x91be48db846b9a346919,0x9e8c97463623121181e8]))))) else (if i<15 then (if i<12 then (if i<11 then (natLimbs [0xc31e2605,0xe357f344a4866d7f713,0x32cee33923f7e4231899,0xf2bea449983fffaf21c0,0x8c4d3a7f155c30c1538b,0xff8ed096543dbfc70c50,0xe021d4fad82402a5369f,0xce1a71510812a15fbf2a,0x70a1a9ddec364443040c,0xbb00018f0412098488f,0xa2698b83548868482c41,0x102aa10b86092041c872,0x86c1203584584303fa91,0x84831a03b986a0fb0c8a,0x682111201ec10585409a,0x1241183201f0a220ef06,0x2481660c90b18098883,0x142820c04784940d10ea,0x87839839381292192045,0x46606483033821e85a8,0x7484b08c8b80a84a0439,0xe402187e84109a1010b,0x81350770498303281083,0x402ec04037d829813072,0xb20060009910f307c03,0x838900a0a02b101042a0,0xce8558408828011083b0,0x3e020507814480486b00,0x81188e82e110013d85d0,0xcc0901204440700f814d,0xa80a0a882e08a88902,0x83da06884c0c815c0883,0x4d01031890c1a83802d0,0x9120108088104001702b,0x908a09022809800a8102,0xf89183702580f04690ca,0x8304204881788c80300e,0xa19012d0000901900c11,0x1382a1a81101c02783f2,0x758601000b18001a047,0x3c60580e185182c0520,0x1807c19a0b82d80b8001,0x1d8082f20790680111a,0x203b82024027019a1a02,0x991a90c00ce056040290,0x1820320200483303d103,0xd8101502684b81d30810,0x2090601807082219e020,0x2a488899c0781ae03881,0x823209b0440483c84a91,0x988ba06302e080088280,0x6c06408502103383822,0x487a08b05b0650188390,0x750820282610781da05d,0x6405802505e02830204,0x820b0508720802390581,0xcb02301b805051840888,0x1f0050401f905106086,0xf0181e185986036a0438,0x1e04904087c865028039,0x83a05108036285c85104,0xa81d82482483f02481a8,0x6085485b03f03c84482a,0x84603780583d81884285,0x504885d0388600580280,0x4702806282182282a83b,0x481b981e8181b580303,0x5683e82680682d0370,0x348b1e45272251911948,0x7f2437f219490af484da,0x422f20dd9059481c6407,0xd1ffc8fe447e423ea91f,0x2d8f7dc7b0a3d091e588,0xf18478363bb51db18ebf,0xc750e3a2d1ce98e5f472,0x6238f51c478e0d46f9e3,0x7751b988db1c6cb635f7,0x1ac58d45c6972344519f,0x68ce24665232f1195d8c,0x9b4643a31a9189c8c27c,0x60b22ff717c68bcec5d9,0xe2e8b17248b7245a662c,0xed16518b17c57ee2bab1,0x5b48ac1c55122a611509,0x8a74452fe292d14648a1,0xec4fee278d139889b644,0xd1e263512e3895c44a0e,0x248d120f88f0446b622e,0x7113d887c442e620ff10,0x43880b43f6a1f470f728,0x79dc3bb21d650e7f8729,0xc37ee1b690d8186a3c34,0xe199f0c94862ec30461,0x7830b8e85a0c2c0e1585,0xa82851d427c21349095,0xc8491c238e1125085984,0xc41f860f47075f83964,0x1bd60d7306878329c185,0xe0bbf05a282b0c148209,0xb1049882294103607890,0x38c81acc0caa05d502a4,0x8129408520399018880a,0xd404ca01e900c18047c0]) else (natLimbs [0xffc6a6ab,0x86012251e2762d10b6fe,0xb2e5d0b184b9d0919cbf,0x86ad4062686ae16e54cc,0x8fba9a9530a1c3e652d5,0x3c4d08fdbc0181434ba8,0xd27d00cd0fd7235b3082,0x34d0d30cd95868767ca0,0xdba16bf4da11c4cfd87b,0xda11267ac385f08cc5ff,0x3e51728468afe3518c02,0x680f2fa8b4099c1ff628,0x14ba1a5fc23831a1bdff,0xd680011a1d9eac1a0846,0x8787ff140a5d0d8ff375,0x831a199ffb30003219bf,0xe53601989a53e1c5b012,0x672ff9c61d8173473ff6,0x446ea4474437fc2c1838,0x9a1bfe160c1c4d086029,0xd4d0b5325a9d6f285a9a,0x1fcfe2dc93587000c207,0x5e97d375594eb78069a7,0xf7f338264887fbb00748,0xe87e72fa010d0d6c22f0,0x63434bd0b75050c0b793,0xf5e364248827f72744c0,0x243c3fdcc55a8243a3c0,0xceba42971c1c69ccedfe,0x2d060e2686ff16830713,0x403feaf268000902896f,0xd157a4233c1faac40805,0x4c5d33e26c12686ff951,0x60c026907f77d6192001,0x448aac3abd2119d9fff6,0x5d88402412279aa6f406,0x43407d372a66afe34da6,0x6268a7fdf16b0040544f,0x612fa69589a133c3e7ae,0x267afe25847133f7fc5e,0x28309a23b17842112681,0x7064e4888672bde2c5d0,0xcd84baf342678e5d61c0,0x99a10ffe672298412259,0xc1f938400e612279ff6b,0x7884028717f805a0d2e1,0x2206ff398f06430002a9,0xff1e76860e04d3ce2e4,0xf0c686aaff2947666765,0x3e38808687af5fcd8ecc,0xcf2e1edc31a19daab371,0x743363e6218499c5fe0c,0x99a2b588e89cf843c071,0x339bf9644d1a8a1f0f85,0x584174453c09ffe21129,0x822225907e4c52280c14,0x4e7c21ea1099d2fd480c,0x242a617876991b430bcb,0xa4c4d6185e1829313587,0x17479bc8b43325ebc404,0x34383e4cda1006870fb9,0xfd72ccceda77a9524ce0,0xb793c0efc2124416dfed,0xe52818d0effc9b940110,0x289033ffc9a08b000a24,0x5ebc89a0c0c0511afe8f,0x12298222233fff08e30d,0x9d246a17d482dd0a3f5c,0xfb421492d87bcbd266e7,0xf9a8f9142274433ff0cb,0x4c5018289e3cab220ad0,0x54eefff4268f6850e0fe,0x970bd070a21dffe2223b,0xce87242dc3a1432cfc53,0x48d9f8212499b2bd224c,0xa18e1f8e266a5dff1593,0x90c8fb38a455ae8786f8,0x932407dc990de3da0c88,0x8e888fc249923f092641,0x7fc6788680a223e7b50e,0x2670e3c62650e3c62659,0x5de7ae2476f2aef84267,0x17f8b0a16502222ad8c4,0x5b06b456218fb0d67364,0x141c21b20a0e10717ef8,0x6d1ea920f4636b435fe4,0x909101a667ff56923e30,0x2d13f7ea66293dff5f60,0xd0ba84507085b7163f58,0x2838417a0a0e5b64e489,0x68847d9d1212d22221,0x5ffa252e050c501f9322,0xbfbac8e85affffb41c4d,0x82109acbffe8389b5213,0x4dbf463401882885efd0,0xd22af7e86915bf816dd1,0x219dbe3f9699922434f1,0x7f3a4328aaffd5095082,0xa27af98509602a616cf,0xfcc00620a21bc924c8de,0x49264a5dff144e4887b7,0xc105ba14dc3c8a650e87,0x1f78a691b57f0669185f])) else (if i<13 then (natLimbs [0x849022ab,0xbe554e419e34f5c0ed2c,0xe5efd634b23344575fe3,0xe22034217edaf0a80d15,0xd5bdae683402dfc57ff5,0x410220b9c3d7790468ee,0xa3d0a0cd9e120e0c0568,0x4ffefc790058d1d46c25,0x99a5a03fffd6214500a2,0x6b97e925bc4461ebbfd,0xef1033d3269e4e329510,0x986dfdb359934fe99ccd,0x67241370e7a181ffc311,0x62010089a87a10965a68,0x8f861e4700cf15e7f31f,0x281a03eabe80668efb62,0x414ce0fc14f11404387a,0x41c298670f40ec30cd87,0xdeb84a84a61f355fa504,0x8f63fc8a0398488a7fc1,0xd3045490f67f64610c70,0x4a7060ffccc550510227,0x7fbecc811d33ed90c419,0xcbfdbf78880cea83ffea,0xe4a02122022a9f364a24,0x4043976d7ede8bca069c,0x7ca2e813a08727fe4c92,0x5a0490226d97a3e43008,0x796df92a14920441367f,0x644a800c604521ee3511,0x47d14f894354a0e9ff80,0x84a78c08997c06c94601,0xfafff9cc21010e1fc7f,0xbc440670bf8d90848402,0x9c05a039fa5c80a7ed7f,0x9095019d9e6c94488087,0xccbe4456833dbe9ff968,0x16043d7fe9f791a81a10,0xf71881148b7f092c4122,0x1f5ffd8427204a044c5e,0xee42a211202a05fff99a,0x7b5487078bfc02161820,0x44ebe1e06269c4887bfe,0xd34269220e02a55fa3c0,0xaa78c088cc83d6e199df,0xa314c43444882797f6b2,0x210d1ed22c4199517fd8,0x4a820c08997faa43388c,0x870f53e1759a1bcb0306,0x6ae8de20ca4e3fe68858,0x38112017fecfa987a1e,0x1bc83906657e4e814380,0x870bff260913005393ff,0x47a911340111ec7f6911,0xc021c1b7ed252580444b,0xd3b2dc92d0fa9717c311,0x2d0eaf07a301721bdfe0,0xe87d4721d5f0793fdc8d,0xc113408b779aadacac0,0x223b64fda82cc11e7a04,0x330065e996500ebe10ca,0x4fbb46700c313e4d9ed6,0x149f266d168528cb4aeb,0x6ceda4bc28a80d16ffec,0xae4a021c22022f83a703,0x14b4636f6a04a10fdc9,0x93065f7f04950b5e2220,0x1ecb7f713e1219a01811,0xb6fe4e6671b480448075,0xf086546e5e14540688ed,0x4f4c2a0cd1afb2b81122,0x2202f4fc09090529c39,0x72a1088694fffaeb5a0,0x807035b2533c6cb6fff,0xce222028e04485f3c6b8,0x23e1e9dcc01384539bfe,0x6eef968638dc3022c1ff,0x845aa108444637ff2ff0,0x1a0381aa1fe548b64491,0x118ff0028e4886579bb0,0xb338587579b177294a87,0xd63e6764f021f40ff5e9,0x12087f6a83f0e851511a,0x7eec88a021edfaae940,0x27021120d0114de142df,0xa66d441a1bc51bc41983,0xc97a042cdafece02108c,0x88f5bf4f40038045450,0x3d96fee2624305640232,0xd15c0e90bafb79581180,0x445bf9ba99c6d20113db,0x373d365460469a215b80,0x79f34cd2fc00f3442c2d,0xa7a422bf1336e8547f1b,0x71814346168f846647f1,0x6f1600a1fafe91d85858,0xaa3b5e1bd999bbdfc7,0x244ccecde8dc8219fdfb,0x95648286f7ff77c6d608,0x88877f1604208287066e,0x8f8185070c9c0385070e,0x88838507ad3f030b1ff4,0xb8a0333f7972a040cd1c]) else (if i<14 then (natLimbs [0x5c0c4910,0xff89401190f6ffc3c4a1,0x844144f4bfb50e26702b,0xffe082b000a24573fc99,0x1500a1ad4ff0302e00a2,0xdfa3c0a74888737fbaa,0x915a1005138fdf14c434,0x40144d746afccb6f5582,0xc22fcda10a480a7f38ac,0xa27c8f426011d4e4f398,0x84e168e96ab02a5f7fea,0x898a0305104ffd9a7053,0x850f07b7950682a6c7f6,0x92113a18dfe0ea00b428,0x70b7f0d713313fab1d91,0x8143abf9aadad674391e,0x815b0152e3fa99d844e4,0x3b692f06b333bbfddec0,0x44687d7f4452764070a,0x275ff6fda80a1bbf41fe,0x18a5cd04ebfa28e2c031,0x85140ea2e3f78a195fc9,0xccd6b095118ff8a445b6,0x8088997809dbf9252944,0x7515b4f4d9a81b97c6cb,0x450a793a6ce891cbd836,0x6eae24fb5367e7262ec4,0x31a1d1b97835999c1f26,0x6d080343a7d67f46b333,0x8feb75e061414a6e05b7,0x44867a8f18d0205cd20f,0xff094c070a1ddfc01301,0xc287dafe33c0c082958f,0x87cd96b111118fea445b,0x2248886f142fe65d3c68,0xaf054a9f4dd3d1bccfa7,0x9f13db0c153e3f55315b,0x4614413a7c1c01818c28,0x957f37535ac254430d7c,0x9d860a9adfd4ce801595,0x11e77bf27e7017220557,0xfb1d410e5afc675033c,0x3fe2f1b8c865aa7adfce,0x52d53f64ec66c70d68e2,0x810f8fe74646a2151184,0x9854fcc71005417d73ea,0x7008682bda7bc6908fcd,0xf62ca094c16a7c77094a,0x4791828eee5e9f506580,0xa7abc7ddc108b54e97fd,0x8195225ff6941492fd16,0x8373b16a0a4e6c57a061,0x41d3fe4d43321fa1ee9e,0x3363417d734fe2867a71,0x6696129fe8257c5021ca,0x92afcd033e3157e6819f,0xcef7e6e6cdd0a2a2a2eb,0x7a9148280a7c009f8d3f,0x21ddefc9e5a200f4417,0x3f232100d14ffaa46e01,0x50e5f5cfea4299cafe3a,0xf52a5dbd88daa9a5971,0x79befa5421dd88d27ee5,0xde247070fee94b340c7,0xca7fbe15cd015954f4f4,0xf6cb73c87568d19e18b9,0xe057e000721a3e7f28b,0x198318cf61d19c2162f9,0x3347aa7c6d233a27cf0,0x860cf3fd7a70b23c79d,0xa219333f5b0c06ccdcdd,0x2b83033f3e8cb8132199,0xffa3b78da640c08a44e1,0xe69c833f7205f4199fb9,0x73240cce9cb6ca33376b,0x380c119e4294bfbbd810,0xf1d6dd2608cf9d5b87d8,0x4c0d29f245e1110d05a1,0x7ca2c67b7fea32806c41,0x22293ec947e19ba8dac4,0x6cdefe994da10c0ffd4b,0x7acaa20c08b44fdf5910,0x33cb06bdd004951019f4,0xebbeb346fac986077b20,0xf428b9793f9ce021c00f,0xa200f4300d9b873d0d46,0x50b37c1c71ea80f17259,0x65a688c73ce32d70d7d0,0xccf7bd590a49bb9fe04,0x50d4dabc275aa98aac3c,0xb26107287ca8aaa74801,0x8d7c275aa9a7dbc275aa,0x9a5a3ecdc8c56965f5fb,0x580cae1e1ffc7ae8f708,0x688a7e7155bce43d3fb8,0x4e992d0e9c7ff02359aa,0x1e8538659e1bfe516336,0x7d08683a3386833c819a,0xb5ff0232a03474bda11e,0x441a09fe3f4ebb2d2600,0x440467739d1838e806a8,0xd3d7013d9812fff8bd9d,0x423244045abffec56769]) else (natLimbs [0xe8e19731,0x40886ae1afa019c5f47d,0x8ce0080a8997533f30b3,0x4307d3ea59199dd843b6,0x810c6e0d9b5548022298,0x3af4810d8eb54ba021b1,0xd78831043632cca47043,0x63afbdd010c5fab7ae68,0x33f7ff556a0533b612f3,0xad819d5d937a99b48c68,0x8116687fca6ca0a24437,0x8db2e51981fdde226830,0x21c1022db1f35e9419f1,0xf2c89a11282205e1a198,0x680871796664df021c5f,0x5ea0cc410e2fad935140,0x43d7e5927841930206bc,0x97c7f232d74bebd28338,0xbfffe9726422e244da8d,0x311216b0f9d6c0cd1fef,0xf2ae30c159103633f494,0xd01321c2ee7cc440d032,0x5518ffa99874e021d5fd,0x9a114e02209097a7010,0xc8fd3898738c8837a246,0xf9c6439bf8cc79c643a3,0xf46f889321ca9fe74133,0x107ec9d8cd8e04fc40a1,0xbbe51f538043427f1431,0x6c6cfd4d38cb9b333c04,0xa3a2618a5936d8d98992,0x69b2661a5f01a6e8986c,0x4936d8d99039634ccd9c,0x8c513401a5c853d1aa6c,0xe9e5d6d60d9bbd4ef2ec,0xd9d1e203b15898777ffc,0x3d25863205131fd05f0c,0xbdf28d3f8a19cb9edc83,0x133f7ca3fa90a6787ff4,0xe3311c8144405a4344a1,0x93aec9d8cd5f0b47c233,0x41ff9433c1528bfe9b52,0xc2380a24506319e5e013,0x4753bc4ca33c67da2193,0x33c76f46e410cf0ffe90,0x7d6e000414521f22a818,0x88153dbf46340188288a,0xe03e975084d257a3ce7a,0x4d281e84ee0a463f9801,0xa4ef902fa0cce17c81a2,0x30a9b1fd1da0e80201a,0x271fbb912d2221f1fed0,0x8b2f0c024493fe2c5a82,0x436b67568b4430650eb8,0xc42134f3f4836d802122,0x250fe8f0d602a62fd324,0xfe2867c7585a25431bc3,0xfc05950c6ffec6700403,0xa243c50feda99cbf4cb,0xea4299d5a3ba6b42ab47,0xb8d685f24cac1ad4b265,0x48d65a97cf2695e3a5f2,0x695a27697c932bc05ea9,0xa6f9d512bc74d8f18fc4,0x6cd0cac1e6b4090c0fd3,0xf274310d0e6fedbf790b,0xda7d7cec66cf870be119,0x93f124c3666afed2c813,0x33f65ec1c4999d3eda50,0x366677fffd8996a18061,0x456bf8445676a409453b,0xffe6ec2350880a27be41,0xe03899fde6f4923686f7,0xf3c840d61bdf2e549038,0x6f7ea0e48da183edf12c,0x8ccf15d7f4f0466742fd,0xb5c5999ebab6be4933f6,0x1db2e4119fbeeb1a5031,0xa13e2518b07134bbfffe,0xc44b0c640a271f4f4258,0x6332222bcfe53c319eb8,0x7d372a66eedfcd5c6cd5,0x870f6cc4d1da796dc85,0x3387a0574866d3c6aac0,0xa949f3fe6629d41221af,0xf286782a567c7f914070,0x14489a7fe1c9c60050ee,0xe2fe623380144665f906,0x9b3337ed411999987a00,0x934323fff10cc3205111,0xf3da815989ff932496b1,0x1d102fe4fe131101440f,0x7188d48e044f2c36054c,0x8fff26027a844443b6ff,0xf0108e911106ff761512,0x841440b67fe60820a1fd,0xfedc3052082887688818,0x385f3ab749a487bbc7b8,0xd0a67eebcc0d4a025f13,0xcd2cc069e3fda8233307,0xcbc1ba8333d1fed81527,0x6bfce5999abfefe84058,0x134abe4fa840321c63c])))) else (if i<18 then (if i<16 then (natLimbs [0x27f9393d,0xb26012209851fb142024,0x41ba33744aa024447c71,0xb9342c08d41b7e5df2aa,0x821235d3d38a5d0c8439,0x28ffdf19086e60d50160,0x6872ffca864e80d1afc2,0x3340020444be7ae6510d,0xf77631141bca64db87d,0x78b1682ffca864e80d0,0x9e73fdf2ed2334f397cc,0xdd138510d15deb0dc3e8,0x3c50b35e3057f8964e80,0xd51fc40be8280d0e9368,0x35538876d7f9505e0ce9,0xf4feaedcc1406a87f9e1,0x968ac6510d17cc3e6f81,0x284e1f9da9c4cd1ab422,0x6dfd3717b12b841122c9,0xb61ecd0656111cfd9d4d,0x80c288d7fcfe96d7530,0xa200f27f7a1b2182a837,0xdba18074333e9831420d,0xe27cb2060a999c00f2b0,0x1d0e77f5a8e021d4c77f,0x5acd88054c6e6cdee012,0x199fed8154121b9e6d1b,0x4508091167836a88129a,0x6c0a5e8aa5423789c4ec,0x2060aa2dffe007e92140,0x844e47fda11f439a098b,0x1f6545a03a278fac90dd,0x843a9ebf6e3d0a5cc5e8,0x73673857273700910ee6,0x93cc3610a205f85724bc,0x9105d83cbd1bd28c48,0xd6cfc59314419088278a,0x6e417c04223bb61edfa7,0x789450b5d1cad0c2b4ba,0xff07c96041164227df93,0xb792d2d3140845dbff8b,0x22acb09807452b8bf575,0x405e7089c55df9424223,0x88faa09b3ffec6011439,0x357faa02f3080c5144f0,0x452f0171a8a251f32ffd,0x45a91304c58bf73720b,0x502007456bf7ede2511c,0x88c78b17da00743c70a,0x77fe1a30434e309717b6,0x11111d85bfc27f021a6,0xcc0c9c0102a617fdf122,0x9b004144b5fdca9c1230,0x54e57da07cc04003aa25,0x964eef17a0388088a67f,0xd5fefd880820a26cfab8,0x8c42008102a9f7f932c8,0x87101110e42f0318d0fe,0x789b85541154eafd62ee,0x20a180fbf831ea14e102,0xa9d7ab971528b0088936,0xbfdf1215458044509f5a,0x253d8202062a61159e6b,0x440c1b1146d3d78ea035,0x46894a17c8ff4cc5313f,0xfb0b6fc6224071158fed,0x3838da43651297fced71,0x68cc53872dbfa5b2348b,0x45ad5ac7cbd9d750a660,0x41051d597f6fed0ab3c2,0x109b35f9aba0c211a21b,0xfe475953315e58215251,0xff78240940a9f5e8e456,0xfac6ca8917fb712118d5,0xf857ca63d86c72c67c2,0x615f298a230f1fc57952,0x133c7f01e61266068a3a,0x1b202880f8e3f80d322,0xa426baec1e12a44806aa,0x72ab8cd009510ac96f68,0x24422201f4f1e1363061,0x4483e9829f05eeb028aa,0x60e74a4d298513af403b,0x7d61160111507e401da4,0x5541801155057824c882,0x87effe5101c78084d56d,0x86e0e9000951247e2a40,0x14a4ea747f1b416d021e,0xa3fc0218330bfee9611c,0x512248fc642a600a6cf,0xd7b00901a3bdfc43c480,0xd0ddbae15019d5ff4733,0x902502219bd2be0867f7,0xee540a9810e0f5a91f81,0xc0f5eb9a82181c34291,0xc10c0f5f53f02181f642,0xd06bc0888ffa5e04101a,0x15ff760b9820101139f5,0xf622033b7a6f85020688,0x7fe3596120081128fff3,0x415a0810fd7f8476038c,0x8602a4947eae108443e,0x3f2fed1edb00424452bf]) else (if i<17 then (natLimbs [0x3a1fc3fb,0xb8ae9978d738118a7ca1,0xbce438e12a18bc3ffa93,0x11573440db8f9a29944c,0x2bc3208b30350bf1734a,0x244d1f505e835550951e,0xffd15c7cdc40a0890231,0x597fd1577ee4084a822c,0xaf8152ef4518b8202a93,0x5c7ff4f41047881b25ff,0x4541ff1021330204667a,0x7f6fcb122481abdfffee,0x88a9c204473ecc5da960,0x111e6458be7f65c87484,0x119eff58c94648b4448a,0xe7fa37632ca8c11228df,0xa3c5e9c27181308408d3,0x7e28337d4a42648c2102,0x386f67d711014d9691dc,0x2e40530decc6c9c814d2,0x702eff02134d77ff0b88,0x2800a9c593a7dd821828,0x827f99443512ca9c045e,0x3c8337d6208305148ee8,0x7921ee54e022b9abf980,0x5059544009e3859e2bb9,0x11c9b466b8557f805b32,0x4328a8a4c13de74cc1d,0x73e7dd33267eec9a6697,0xe5c5568027221b0c2bec,0x219c3ff57e85ebc5b52b,0x9b7de9f26b78a8a044e,0x3cbd4e52010feff33613,0xc38502241f80d312086f,0x7e1f40f98d51808a60a3,0x71edf0f41ea34089e7b4,0x5579c86c7f7888442811,0x18f2f53948043b7fd891,0x2281a39822f3442f76fa,0x5bc24d034b3d3fb08734,0x43ebd6fcd120569b6360,0xd1a8ffa54504b249408a,0x4e698c3d293a0d657ca,0x9ebd35353e4374ad994,0xe70a04633fe9293cc7a9,0x445621fa5a6a5ea7244d,0xa12fcb1bb784db3556a8,0x59d55da01ff0b7d330ca,0x88a554f364cb2210a045,0x829c7e2764a1dd17fc0e,0xedd0e6588c8bcef6ff14,0xa4c1a0de318b2b0d2444,0xfdfc1118011739509ff9,0x27b17a73f40403625b51,0xd803c3d099306de7ebf9,0x9b09f0c01008ba87ff46,0xb54181a51211dc331af5,0xf0ac84df8e4dd80da012,0xa89045f7f0c3faf40403,0x497fd2b7400303541ed0,0x453696bd7d7fb65011db,0x4ac493379bc507319b48,0x448654d0e329d9335b3,0x579a8cdd150eb7f88b55,0x595337ff87c769edc048,0x7530370bf470dc3021d5,0x2ff33d6109eac281185f,0xcb2fb18b0d04ffdd8b0a,0xa6a22512cfc99b1ab072,0x1408a67f1ff4733ca842,0x11166f1130756082501,0x145fbe9964d7034f17fc,0x76ae067b7e677c1034c1,0x10d9f90718d6a3035836,0xfcde1832198d18119c7d,0x2120745953d7ff6ff614,0x5a32a3606d0eb5ffdbbc,0x30e32b00a8c0e05f9768,0x48260692feb832413034,0x9dffe1840860c0540bfe,0x2b28630a1244505f9768,0x5c08a61345d819a1a637,0xf1402d99510c0c5065e9,0x97950a100d4197c7e094,0x89806a0af85edacdd853,0x9af2fa58840366bf145c,0x33c611118a8beaa5f79c,0x69b9f5cb3ac2d3ff179f,0x4c852a21d9bf42950a47,0x43efaea2988e87df31a5,0x97e5c5748d400b1347ea,0x4111c45ce5453a66ffd5,0xf0189284b1d1a37f622,0x300e1ca70cbecf8658bf,0x7b079a2a9a2fdec1e018,0x2a9db6c056dc4343bfb3,0xe572ada01328a97fe26d,0x5cac4a428116dfec96b0,0x4cad06f87f12b09fccb1,0x1917a970e161550eefe6,0x83b5d55b922629b97c56,0x4a6ce8fecd3e014a5442,0x38629a214dd1ebe00486]) else (natLimbs [0xfc80762f,0x8878be6a3ce8a963b53f,0x94a3e4d21440da09c23f,0x6e51a40603a206fcf5f5,0x9713923467cf9594bc91,0xa2beb2e27a48d08f9d89,0x47270d2ffff38701430b,0x13808b860c7d3cdfcc8f,0x39e8a6bf14293458a02a,0x39ffccc119daf0112ec1,0x8f27ba5fad9ae73d1937,0x9d53eda129a977938ab8,0x54a89e44f80e9b352ef,0x27dc152a1d8fe4e12726,0x5371e709d55a52b77d49,0x924be5aa38eb4ca75d5d,0x4e8799771b2971effa39,0x5b0a0b2251bbff241b49,0x84b7134e3fee21b295b8,0x8c7fdc477beda1c5f800,0x2660868af1a6168cfc7e,0xc38ec14a6f7f6706096c,0xc1440bb26b61c512a089,0xb70e22c1e55828986de8,0xd504c24888fd9a90d903,0x423ff3a39ac242220457,0x5258df04e8d1405d6783,0xe38f811b0be5736335fc,0x2d823654bfd6723f4021,0xad336f52581b74e8d0cf,0xc12ae1be72524563f47f,0x44342840225bf9f0f8d3,0x8466ae7fa401e04080,0x896cfb62bf9d3d88cd7c,0x6793e00f02c089a642ff,0x2b409028868be33c9f00,0x78102022835f3fe5e722,0x65ccd70d9ff9cf2990e4,0xf33bd25e0581128fe004,0xc6408795dea93f808583,0xd2301192ebe4ffd52543,0x281159fdfe7f81c2c098,0xda81b5597e6d512c10ee,0xfafdbd73230359c2a199,0x1caffdb67809191a8ec1,0xa047d749481bb317ff,0xaf1041288d1aa9fdccaa,0xcd45349ce246375c3e1f,0x45a3781a839300fb53fa,0x20e66881bc2fd8f3c994,0x700a8f7f8be0516e5510,0xa938408e2fe31ffd0885,0xe206b17e6e7e51703982,0x27dfe2f8a4daa08e7125,0x204757ff97f12d39f132,0x62a212081cbdfa651438,0xa4eb38408ced7fb75e20,0xba85a35f227c706d968f,0x34b86237a8b53b371352,0x724335f4b99420a029f3,0xfa503c64834032fb31dc,0x43fbf665329386b1b4d,0x754490f050f87b7ab068,0x93c8f94ea2b96a8d7fe8,0xe8e19e502223f2a50b99,0x906947f88d4c6b8088c7,0xe8e56c2f09589c3e2790,0x68094db6d03eaa4e4eef,0x1ec8cfeeb860ecea5a20,0x9c7fd96890087271ff65,0xa00201104fc0236a8043,0xf397926c28f7688d7ff9,0x3143f0e410c1457bcb34,0x5f42858d13affed5338c,0x334e0122f9fe5d4aaacc,0x390c54048df7de59b6cd,0x143105f93f3ebe92c031,0x84d9cff46ec659508611,0x22edf905c10298131051,0x66fad967a7458e044c38,0xb76cf7b2e431404c8239,0xbf87e63c315e041909b5,0x1457f21c3a3e8807f679,0x1d90040894bf6720001,0x20d51a47aaa6d0d8221,0x9dbfde27781020228dff,0x5fab0f100a2009172e1e,0x8d1a84ef02001023421d,0x31b79683412df57b5048,0x1443454b87ab9aa13bc0,0x8101195f8f0e0bcaa9a0,0xd5aabaf40b10a5604539,0xe46d5ab969602a2a2393,0xa34580a727f082e46268,0x7a3f40c50c25373ecfd0,0x4b50df0225dfa3ea13bc,0x800408b7767645a042a,0x8112458f15901d4d878c,0x16b45504155530eee5cd,0xa5879282d4011a6c5f8b,0xb40860112cffd9c5a708,0x10ecffd9c4a129c2044f,0xbc9166e28c542505c702]))) else (if i<19 then (natLimbs [0x403e2bc9,0x8264a11937f3c3e05a18,0x5475bcecffb4b5c280b,0x613fcca21bcca9c0450b,0xc5f613210da8befc210b,0x8f0f243dca9c044f5bc8,0x59c6b1a6ebc32f11ac69,0x8df60a48f8187849ff2f,0x611c0e51b456dfd55380,0x4a8a16a927f83e460b9f,0x22d12ee1f541eb1c5020,0xe04662690dfce00488aa,0x64da557f6c87046c4f5a,0x7fc944eb046b27ffe4c,0x6da1b96818048c2704dc,0xdd5a010448a333dbd000,0x743db27dda402074453f,0x5410ea80b0344815fffe,0xa6e006cd00081198e156,0x7cca21a2350ff67859a4,0xa18134a329f924043aa0,0xe962289fff049c26e55b,0x681011954ca35b7fcf69,0x19ae3c7331fd54e2888c,0xda9fff69a017e741e285,0x9b513f9102ef41406b27,0xdd24808755388957fffc,0xe1ae53a6508d02023add,0xbffece036f38c4308434,0x72374bd2d4c6c56acbd6,0xd60bd494c8ffdbec2f5e,0x27a230cef02275744195,0xcd02307ed0c0cd023c,0x55d6d118fafca052e199,0xb967f4b2af0357deced5,0x803a9adc3893f2a07446,0x8c8ebb2ec009c4aacf5d,0x972052e221d7e58a0138,0x7287d1ffd6166a1cd68f,0xffd6a420357446bff168,0xc9d18c0244ebf8bfa161,0xa1eb847fe38660469b7,0xf61ba262381112a397e5,0x86112279fd3770c081d,0x116e0f1dc4b2407449b8,0x3b7919094223df93a7e1,0xc6281089b707cf820074,0x3d1fd4d1d04382280a96,0xffb2724033a3d1d17175,0x77508aa7063ff5da412,0xa225fe6b789441281122,0xf70ba96d0844701dbaa3,0x421119b7a65fe844069,0x345e16a29838d13cda6e,0x387c377203651ec8180b,0xc35392df9b265910821,0x1164ffc854526418423,0x4593e8cc2e5b88202011,0x7ac0807cc6b6e4a508c3,0x55e8d06d423447bc7e2a,0x3941842345163f4e2fa9,0x3960c2d8cfc99802f838,0x825022c3f24fcff0c227,0x3537e9a8f80e944086b,0x2c07e63dd253c285b13e,0x5ed92c29c4100d86f778,0x207709c36115a5afd24d,0x843a9f2ff87f8d2c4042,0x613f0f28ba0520074573,0xfe0f8396517920380074,0x6ebfc95ed6e4ee02baa9,0x518046cf007ff1d4219c,0x50babc540bcc6d221ea3,0x9cc5dd2e337f93910424,0x3857e9c4047e8c9fefe0,0x4220848b13d7a216438c,0x69eee9662f2964fe4002,0x2e129e1f93ece4e0340,0xa274fe9644a80054f2d,0xbffb3e8c08a0014552ce,0x4e038043a5e87309a52b,0xbd2ce4f45000a26dfe8c,0xbd1751cb52a8a81e9109,0x85b17ef5b594250e53db,0x8b68b90ab7f128aa407f,0xf7c2ad91ad1182dd1f4b,0x22094f26295e945ad04a,0x8f60fc72631448d68a77,0xec179391c487d5ba3961,0x8ff1d3b21fc0847122,0xe4fa26646aab4de7e882,0x63356990cdfc1341525b,0x3d522e0e74e6c8647f17,0x1ba52528b12ef9fca1a,0xd61100208b2f95b46797,0x2eb046c77ffaa4b4133,0x91025500811c9c3f9d79,0xdf6aab12364333383a6c,0xc14477a75eef4c834037,0xec7d7e12b01e13659c6f,0xe0778b0344b43f87f40,0x68fe83c1029037d7fff4,0x66f0e83c100810379b2]) else (if i<20 then (natLimbs [0x5f935b19,0x8e88d68af9e31d878ffc,0x42f506743d3f229db1b9,0x17a27cfd8dc2752a2eff,0x885ec1d0fab9a3131894,0xf3262104ff235911698a,0x7074f3202d0cdfe0257c,0xf0b34d6b8ae44bbd0034,0xd2faf56b6717c8b44e02,0x57cf0b25b48df8c6f410,0x9d53e5f28b5b313d0545,0x4de058ac4d3a44a3e476,0x98ef2ea25029094eef67,0xf33529f224433359e414,0xc351b7b6c252c1feb84a,0x474de0cda6090ecfe001,0x1d8533cc27000d29adae,0x6f028be0a622df458544,0x90dacd57011d86cba31a,0xa954bcb16c23626d1789,0x46ac3c9ab0c121d82f08,0xd16f0c4e40604311e1f9,0xa320988f0d2e706dc20b,0xf2e7d125161faf28997d,0xb49a70b725e0ed26990f,0xabcdcc216a6db4c37394,0x7526a21a8566df94371f,0xbae4243d714f4c94f026,0x50dc149ae8f4d43d210f,0xc912d4386559b273cb18,0x3e6af09630b2f9b21530,0xacff972a4904ec46bfe7,0x7916927440787f847483,0x9125b89b4dfc1dcc225e,0x7299b06a9b0ff6639cb4,0x94c8fb6cb7985cffd4a9,0x3a8c9a26e6b00a48b379,0x832bbe2ee54c2899044b,0x3fbbf222357549808aa6,0x1fcd7095ed9f3a6597d3,0xa2a1380bc7c678eda25f,0xcda8a856ced4d32ca1aa,0x8b0061d397ffb942c24,0x6b5261b1435c06f18596,0x2cd5422bf472876151ff,0x243550b3776968805533,0xbd1cb2a85b7fc1218830,0x22de251f37bc61439100,0xf468662ec343f822305c,0x32648b5b59a997d34295,0xd44ef9c51ce229e4e1c,0xa8ac5283e2e062b1521e,0x9e03f07c410a9122623b,0xe55f6629e1fd5630bc43,0x470fc8601406833e963d,0xc8160a9c1b87e7820d06,0x96f06f9c92dc12a03609,0xf81b01f80580a833edf5,0xbe18e0a9f3f0ee1d2a43,0x9aadebcb70090cdf6f6,0xf28c3608d36cdcb614d0,0x122398be5094490f6cd9,0xbe02e01222dff688d072,0x8605c024664bf8fb074a,0x80d32fe181040121eafb,0xcd28a6955fffe4369768,0x30288c02319fdfe3458f,0x2880245d31a32972c088,0xf7fa56c5440122739a7e,0xf1604c1501b38cd38d1e,0xc0223bfedf9e8420234a,0xbfffa1ed1a18762e67fb,0xea002b3dc26e2973b3fb,0xeab32418c26f88a714c4,0x2e0d21f28cf5d361a75e,0x46dd4bc309e754b1a2a,0x9387cff4e93608d42fea,0x5e184c26d3138dd4751f,0xa0a06321161f28e7597c,0xf4a31236575d413ffe13,0x2c5c0b62aae806f3d042,0x41845d15fcf544d7fa23,0x5f72b35d023dda275fe8,0xa2837532a19101182e5a,0x34e844a688a72cbdbb70,0x904345691eaa9b436088,0x2fc7d8fa884e59aa1a9d,0xfab099440122821d31b7,0x968342bdbbab8a886882,0xfb796dd442536963ba3d,0x1129a1d9ff301040121f,0x9f67eeb50df02239e3e2,0x3fee5221c5e85f4cb405,0x411357f63b42600a82a8,0x249b68e61229c84563fe,0xb933ee9894e2455bfa79,0x13979c2044b3ff913938,0x4a708115c9ef3c3f9424,0x2a16bc7cd14ca2615e19,0x458bf7d227699044132,0x7cf129c487669ef27545,0xc58fd13f88860c2d41f,0x28e7597cf4e123593ff2]) else 0x3299e9e881629b299e9c6c5629a))))) else 0
def zi8 (i : Nat) : Nat := if i<1 then (natLimbs [0x15ff4e60,0x792400140cd24b92324d,0xa0b8ccfbf4766316d29e,0x54469c2d8161e00053e0,0x31a08b00096d580a600,0x373e7294535d59417,0x21d80030e90106a,0xab00180a163cb001e280,0xc0dd00009c11a93c8b94,0x64f62b001b986384a000,0x1d00069d43a00022279d,0xa9325358b380dad00000,0xc9b890f52300521a362,0x2ea0009ee6d000535871,0x26000e6518021000001f,0xb0002200000481acae00,0x9aa47e310000022f6b1,0x21c0a4ddc002728,0x121c00262c5c0000,0x2d8c180002480082800,0x31f048097a85f7000455,0xb90480000011661bc43c,0x9dc880047d001b3878a7,0xad72257560009da00000,0x4e9000000,0x2251d8e500000059aa,0x50194260019f37000051,0x59d8412df0000f62a4be,0x3e001044c8000b0e328,0x4219e246a5a8083470,0x98330000000002200005,0x7c084700000000000c6c,0x5c39052e0030d8008,0x74003ac800906003f580,0xc8c0000040a0000033b,0x8000000016d8b79d199c,0x17c9190c000000005e1b,0x660d00000094a57c6f18,0x171800c3d824000a9,0x9301ff38cba4fcb3f398,0x5d584af701ecb5b80a10,0x8a55000002712cc0016e,0x4006b500197d7780039a,0x1cac50002832b0001,0x8c000004de0000004c86,0x400000151ad50000012b,0xa0e00000029800d00003,0xc8000008b5108001090,0x3d36caa49e0053768800,0x1224004d60d9904006c1,0x4ea00000000000003280,0x10b2b7698a57122ee4,0xb461fda001000bc5a196,0x670dd72ffe62e187f,0xb280020044a840052002,0xc8cf5085985308180780,0x504c0ca68c00c00018,0x76410c000000b0c86405,0x44090000005084000005]) else 0
def zr9 (i : Nat) : Nat := if i<22 then (if i<11 then (if i<5 then (if i<2 then (if i<1 then (natLimbs [0xa8618b28,0x598b28549bb0518b2850,0x9bb04d5b804c9bb0495b,0x80489bb0448bb0408bb0,0x3caba83c8bb0388bb035,0x8b2835cb18348bb02d8b,0x282c8bb0298b28288bb0,0x258b2825cb18248bb021,0x8b28219b981d9b901d93,0x981d93901d8b981d8b90,0x1d83981d83901c9ba819,0x8b28158b28109bb00d8b,0x280c9bb0093b8809f310,0x98b28088bb0058b2804,0x8bb0018b28005b994463,0x91441ba9403ba1406391,0x43fffefdfdfdfdfef75f,0x7fbdddedf5f9fbfdfafb,0x7bbbdbebf3f9dcde5f1f,0xccb40cc74094f4094b40,0x947408cb4058f4058740,0x54f4054b40547404cb40,0xcb40953325933255332,0xd0b30d07309533094b30,0x9473090b305933058730,0x5533054b305473050b30,0x10b30d0f20d0720cc720,0x9932098f209872095320,0x94f209472090f2090720,0x8c7205932058f2058720,0x5532054f205472050f20,0x507204c72010f2010720,0xc72098e529825290e52,0x58e525825250e5210e52,0xd0e50d0a50cca5098a50,0x90a508ca505865050a50,0x4ca5010a500ca5059243,0xcca40cc64094e4094a40,0x946408ca408c64059640,0x58e405864054e4054a40,0x546404ca400ca4099232,0x98632982329523259232,0x586325823255232d0a30,0xd06309523094a3094630,0x90a30906305963059230,0x586305523054a3054630,0x50a3010a30d0e20d0620,0xcc6209522094e2094620,0x90e20906208c62059620,0x5922058e205862055220,0x54e205462050e2050620,0x4c62010e20106200c620,0xd0e10d0a10cca1098a10,0x9521094e1094a1090e10,0x90a108ca105921058e10,0x586105521054e1054a10,0x50e1050a104ca1010e10,0x10a100ca10d815290d52,0x50d52d9150d8d50d8950,0xd8550d0d50d0950cc950,0x90d50909508c95054d50,0x5455050d50509504c950,0x18d50189501855010d50,0x109500c950d9543d8943,0xd81431894318143d8d40,0xd8940d8540cc940cc540,0x94d4094940945408c940,0x8c54054d405494054540,0x4c9404c54018d4018940,0x185400c940d9532d9132,0x9513255132d9130d8930,0xd8530d0930d053095130,0x94930945309093090530,0x55130549305453050930,0x50530191301893018530,0x10930d9120d8d20d8520,0xd0d20d0520cc52095120,0x94d209452090d2090520,0x8c5205512054d2054520,0x50d20505204c52010d20,0x105200c520d8d10d8910,0xcc9109891094d1094910,0x90d108c9105951058d10,0x54d105491050d104c910,0x18d101891010d100c910,0xcc840cc44094c4094840,0x944408c8408c44058c40,0x5844054c405484054440,0x4c8404c4400c8400c440,0x950325903255032d0830,0xd0430950309483094430,0x90830904305943059030,0x58430550305483054430,0x50830504301083010430,0xd0c20d0420cc42098820,0x9502094c209442090c20,0x904208c4205902058c20,0x584205502054c2054420,0x50c20504204c42010c20,0x104200c420cc81098810,0x94c109481090c108c810,0x5941058c1054c1054810,0x50c104c81010c100c810]) else (natLimbs [0x2b28222b,0x20223b981e3b901e3398,0x1e33901e2b981e2b901e,0x23981e23901e2b201563,0x90162b18117ba80e2b28,0xd63900d7ba80a2b280a,0x2b20097390056ba8062b,0x28056ba8022b28022b20,0x8bb53c8bb5388bb535,0x8b2d348bb5318b2d308b,0xb5289bad249bb5158b2d,0x149bb5108bb50ccba50c,0x8bb508eb9d089bad058b,0x2d008bb4fc8bb4f88bb4,0xf48bb4f08bb4e89bace4,0x9bb4d49bb4d08bb4cceb,0x9ccc8bb4c88bb4c48bb4,0xc08bb4b08bb4ac8bb4a4,0x8bb4a08bb49c9bac989b,0xac949bb4849bb4809bb4,0x7c9bb4788bb4748bb470,0xabac708bb46c8bb461cb,0x1c609bb454bbac548bb4,0x50abac50abac4cabac48,0xbbac2c9bac208bb41c8b,0xb4188bb4148bb4118b2c,0x108bb4088bb4049babfd,0x8b2bf49bb3ed8b2bec9b,0xb3e88bb3e48bb3d5ab23,0xd49babd18b2bc48bb3c0,0x8bb3bc8bb3b88bb3b48b,0xb3ac8bb3a89baba09bb3,0x918b2b909bb38c8bb388,0x8bb3848bb3808bb37c8b,0xb3798b2b788bb3748bb3,0x6c8bb3688bb3649bab5c,0x9bab598b2b4c9bb3498b,0x2b490393489bb3449bb3,0x410393409bb33d03933c,0x8bb3388bb334abab354b,0x83348bb3314b83308bb3,0x2c8bb3288bb3248bb31c,0x8bb319cb1b188bb3148b,0xb3108bb30c8bb3089bab,0x49bab018b2af49bb2ec,0x9bb2e89bb2e48bb2e14b,0x82e08bb2dd4b82dc8bb2,0xd94b82d8abaad093b2b8,0x93b2b493b2b0abaab093,0xb2acabaaac93b2a893b2,0xa4bb8aa25b1aa2431aa0,0xbb9a9e7b829c83b298bb,0xaa9483b29483b29093b2,0x80abaa8093b27cabaa7c,0x93b278abaa788baa6093,0xb25493b25093b24c93b2,0x499b2a4493b24093b23d,0x8b2a3083b23083b22c83,0xb228abaa1c93b2188baa,0x119b2a0c93b20d13920c,0x8baa0493b1f893b1f5bb,0x21f093b1f19b29ec93b1,0xed9b29e893b1e493b1e1,0x9b29dc83b1d483b1d083,0xb1cdbb21bc93b1bc8ba9,0xb88ba9b493b1ac93b1a8,0x93b1a5bb21a093b1a19b,0x299c93b19d9b299893b1,0x9493b19093b18d9b2988,0x83b18083b17c83b17883,0xb175bb217093b1711391,0x71bb216c93b16d13916c,0xaba96ddb196a1b096893,0xb1691391688ba96493b1,0x5de3115d9b295493b155,0x9b295093b15093b14c93,0xb14883b13483b131db19,0x2493b125db192093b120,0x8bb11dcb191c8bb119cb,0x19188bb115cb19148bb1,0x108bb1088bb1060b0904,0x9ba9018b28f98b28f49b,0xb0f0dba0f18b28f09bb0,0xecdba0ed5b80edf310ec,0x9bb0e8dba0e88bb0e48b,0xb0e08bb0dd8b28dc9ba8,0xd88bb0d18b28d1ab20d0,0x8bb0cd8b28cdab20cc8b,0xb0c98b28c88bb0c58b28,0xc58b28c08bb0bd8b28bc,0x8bb0b98b28ba0b08b993,0xa0b59390b59388b58ba0,0xb58b90b58b88b49ba8b1,0x8b28a98b28a49bb0a0fb,0x98a18b28a09bb09d5b80,0x9df3109d8b289c9bb098,0xfb98998b28988bb0958b,0x28948bb0918b28908bb0,0x8dab208c8bb089ab2088,0x8bb085cb18848bb07dab,0x207c8bb079cb18788bb0,0x71cb18708bb06e0b086c,0x8bb06a0b08689ba8649b])) else (if i<3 then (natLimbs [0xc23b29be,0xbb21bd73b1bd7391bd6b,0xa9bd6b89be2b29be2aa1,0xb63a19b23219b22a19b2,0x2219b23b29ad6ba9ad6b,0x89ae3b29aa3b19a96ba9,0xa96b99aa3b29a63b21a5,0x6ba9a56ba1a56b99a16b,0x89a16ba19d6b899e3b19,0x996ba1996b999a3b2995,0x6ba9956ba1956b89963b,0x29923b19916ba9916ba1,0x916b99923b298d6ba98d,0x6ba18d6b998d7b99897b,0x89897ba1857b89863b21,0x857ba1817b99823b2182,0x8aa18223b1817ba97d7b,0x897e3b297d6ba97e23b1,0x7d7ba9797b997a3b297a,0x3b19796ba97a23b1797b,0xa9757ba1763b29763b21,0x756ba9756ba17623b176,0x3b29716ba9716b89723b,0x296e3b196d6ba96d6b99,0x6e3b29696ba9696ba16a,0x3b21657391656ba1663b,0x19616b99622319623b29,0x5e3b215d73b15d6ba95d,0x6ba15e2b295e2b215ee3,0x115e32195a2a195a2219,0x597391556ba15633b151,0x6b99523b294ebb214d73,0xb14d73914d6ba94d6ba1,0x4ea3214d7ba9497ba14a,0x3b294a3b214adb194a33,0xb14973b14a2bb1496ba9,0x496ba14a2b214963b14a,0xc319497ba13e3b213d63,0x913d7b993a3b193a3bb1,0x357ba9363b293573b135,0x6ba93623b13563b13563,0x91357ba9317ba1323b29,0x323b21322b213163b132,0x3b212d73912d6ba12e23,0x212e3b192a3219296b99,0x2a2a192a23192a22192a,0x3b2926db192573b12573,0x91256ba9262b29263b29,0x223b2122db1922fb1121,0x73b1217391216ba9216b,0xa1222b29222b2122e311,0x216ba91d6b891e2b291d,0x73911a3311196ba91a2b,0x29197391156b89162bb1,0x116b891173910e2b190d,0x6ba9096b890a2b290973,0x91063311056ba9062b29,0x63990fe3190fe2990fe,0x2190fd7b88f96390f97b,0x88f62b18f56390f17ba8,0xed7b88ee2b28ed7ba8ea,0x3310ea2b28e96390e96b,0xa8e56b88e62b28e63310,0xe22b28e16b88dd6b80dd,0x7b88d57b80d56ba8d16b,0x88d22b28d17390ce3310,0xcd6ba8ce2b28cd7390c9,0x6b88ca2bb0c56ba0c56b,0x88c57390c16ba0c17ba8,0xbe2bb0bd6ba8bd6b88be,0x2b28bd7390ba3310b96b,0xa8ba2b28ba3a10ae3210,0xae2a10ae2210ad7b88a9,0x6390a97ba0a57b88a62b,0x20a57ba0a22b20a28aa0,0xa16390a17ba89d7b889e,0x2b289d7ba89a33109a2b,0x28996390997390956ba8,0x956b88962b2896331092,0x2b28916ba88d6b888e2b,0x288e3310896ba88a2b28,0x8a2b188a3310856ba885,0x6ba0862b28862b20863a,0x18823218822a18822218,0x816b887d6ba0796b8879,0x6ba0762b18756ba8716b,0x88722b287233106d6ba8,0x6e2b286e2b186e331069,0x6ba8696ba06a2b286a2a,0xa0623a185e32185e2a18,0x5e22185d7b88597ba055,0x7b88562b20557ba0522b,0x20528aa0517ba84d7b88,0x4e2b284d7ba84a33104a,0x2b284a2b18497ba8457b,0xa0463310462b28462b20,0x456ba8416b88422b2842,0x33103d6ba83e2b283e2b,0x183e3310396ba8396ba0,0x3a2b28396ba8362b2836,0x2b20363218322a183222,0x183173902e2bb0297390,0x256ba8262b28256ba822]) else (if i<4 then (natLimbs [0x2b262b23,0x263a1b22321b222a1b22,0x221b2173931d7393196b,0xa31a2bb3156ba3157393,0x116bab122b2b117bab0e,0x2bb30d6bab0e2b2b0e2b,0x1b0d6bab096ba30a2b2b,0xa2b230a2aa3023992fe,0x321afe2992fe221afe21,0x92fd6392f97ba2f62b22,0xf56392f57ba2f22b22f2,0x2b1af17baaee2b2aed63,0x92ed7baaea2b2aea2b1a,0xe97baae57ba2e62b2ae6,0x2b22e57392e16baae22b,0x2ae17392dd6baade2b2a,0xde2b1add6baad96ba2da,0x2b2ada2b22da3a1ad632,0x1ad62a1ad6221ad56ba2,0xd223b2cd6b9aca3b22c6,0x2322c63b22c23b1ac16b,0x9ac28a9ac22322c2231a,0xc23b22be3b1abe3b12be,0x3a1abe3a12be3992be32,0x1abe3212be3192be8a9a,0xbe2a1abe2a12be2992be,0x2322be231abe2312be22,0x1abe2212be2192bd73b2,0xba3b1ab573b2b56b9ab6,0x8a9ab63b22b173b2b23b,0x1aa96b9aaa8a9aaa3b22,0xa573b2a69b22a28322a2,0x9b9a9e9b1a9e9b129e99,0x929e921a9e91929e8a1a,0x9e89929e83b29e839a9e,0x831a9e83129e821a9e81,0x929d7b9a963b1a968a9a,0x963b229163b2923b228e,0x23228e3b228a3b1a8a3a,0x1a8a321a896b9a8a8a9a,0x8a2a1a8a23228a231a8a,0x221a8a3b1a856b9a868a,0x9a86232286231a862312,0x8573b2823b1a7d73b27d,0x6b9a7e8a9a7e3b227973,0xb27a3b92763b82763392,0x757392763382762b9276,0x2b82756b827623927623,0x82763b2a716b82723b2a,0x6e3b126e3b0a6e23126e,0x3b2a696baa696b826a3b,0x2a663b0a657392656b8a,0x66231266230a65739261,0x6b8a623b1a5d6b9a5d6b,0x8a5e231a5e3b1a5a3b12,0x5a39925a31925a29925a,0x231a5a23125a21925a3b,0x2a5573b2556baa556b8a,0x562b2a563b2a5173b251,0x7392516baa522b2a5223,0x125173924d6b8a4d6b9a,0x496b8a4a3b1a45739245,0x6b9a463b2a4233b24173,0xb2422bb2416baa416b8a,0x422b2a4163b2423b2a3d,0x73923d6baa3d6b9a3e23,0x123d7b8a396392397b9a,0x357b8a363b1a357b9a32,0x23b2316392317baa2d7b,0x8a2e3b2a2e2b2a2d63b2,0x2e3b2a2973b22a2b2a2a,0x23b22a2312297392256b,0x8a263b1a216b9a216b8a,0x22231a223b1a1d73921d,0x6b9a1e231a1e23121e3b,0x2a1973b2197392196baa,0x196b8a1a2b2a1a3ba216,0x3b8a163b821633a21633,0x8a163382162ba2162b8a,0x162b821623a216238a16,0x2382156b8a0d6b820d7b,0x8a097b82097392056b8a,0x63b22016ba2016b8a02,0x2322023b21fe3b11fe3a,0x11fe3211fe2a11fe2321,0xfe2311fe2211fe3b29f9,0x73b1f96ba9f96b89fa2b,0x29fa3b29f573b1f57391,0xf56ba9f62b29f62311f5,0x7391f16b89f16ba1ed6b,0x89ed7391e96ba1ea3b29,0xe6bb21e633b1e573b1e6,0x2bb1e56ba9e56b89e563,0xb1e6a321e63b29e17391,0xe16ba9e16ba1e22311e1,0x7b89dd6391dd7ba1d97b,0x89da3b21d97ba1d63b21,0xd68aa1d56391d57ba9d1,0x7b89d23b29d163b1d23b,0x29cd73b1ce23b1ce2311,0xcd7391c96b89ca3b21c5,0x6ba1c56b89c62321c573,0x91c16ba1c22321c22311]) else (natLimbs [0x2b2ccd6b,0xacc96b8cca2b2cca3b2c,0xc63b1cc56bacc56b9cc6,0x2b2cc62b1cc63b2cc23b,0x24c16bacc16ba4c22b2c,0xc22b24c16b9cbd6b8cbd,0x6ba4b96b8cb96ba4b56b,0x9cb56b9cb16b8cb16ba4,0xad6b8cad6ba4a96b9caa,0x2b1ca96baca56b8ca62b,0x2ca56baca16b9ca22b2c,0xa22b1ca16bac9d6ba49e,0x2b2c9d7b9c997b8c997b,0xa4957b8c962aa4957ba4,0x917b9c923a1c92321c92,0x2a1c92221c917b9c8d7b,0x8c8d7ba4897b8c8a2b24,0x8a3bb4857ba4857b9c86,0x2b24868aa4863bb4817b,0xac817b8c831b84816bac,0x822b2c8223b483038482,0x3bb47d7bac7d7b9c7f1b,0x847e3b1c7d6bac7e2b2c,0x7e2b1c7e23b47f03847e,0x3bb4797bac797ba47a3b,0x24796bac796ba47a2b2c,0x7a2b247a23b47a3b2c75,0x6bac756b8c762b2c756b,0xac716b9c722b2c722b1c,0x716bac6d6ba46e2b2c6e,0x33246a332466331c6633,0xc662b246633245e2b24,0x5e3a1c5a33245a331c5a,0x330c5a321c5a2b245a2b,0x1c5a2b0c5a2a1c5a221c,0x596bb4522b1c496ba446,0x2b24463a1c42321c422a,0x1c42221c422b1c3d6ba4,0x3a2b243a3a1c363a1436,0x399436321c3632143631,0x94362a1c362a14362994,0x36221c36221436219436,0x2b1c317ba42e2b242e2b,0x1c296ba4262b24256bac,0x1d6b8c1e2b2c1e2b241d,0x73941a3314196bac1a2b,0x2c1a2b24197394156b8c,0x156b8c1173940e2b1c0d,0x6bac096b8c0a2b2c0a33,0x14062b2c063b9c023b94,0x23b8c02339c02339402,0x338c022b9c022b94022b,0x8c02239c02239402238c,0x23993fa3193fa2993fa,0x2193f97b8bf56393f57b,0x8bf22b1bf16393ed7bab,0xe97b8bea2b2bea2b23e9,0x6babe56b8be62b2be62b,0x23e56b8be16b83e23323,0xdd6ba3dd6b83de3323da,0x330bd96ba3d96b8bda2b,0x23da2b0bd96b8bd56b83,0xd57b8bd17b83d17ba3cd,0x7b83ce3323ce2b23ce33,0x23ca330bca2b23ca2b0b,0xc97b8bc57b83c56babc1,0x6b8bc22b2bc22b1bc173,0x93be3313bd6babbe2b2b,0xbe2b1bbd7393b96b8bb9,0x6ba3b56b8bb57393b16b,0xa3b22bb3ad6babad6b8b,0xae2b2bae3313aa2b2baa,0x3ba3a63b93a63b8ba623,0xa3a62393a6238ba63a13,0x9e32139e2a139e22139d,0x7b8b996393997ba3957b,0x8b962b23957ba3922b23,0x928aa3916393917bab8d,0x7b8b8e2b2b8e2b1b8d73,0x93896bab896b8b8a2b2b,0x8a2b1b896bab856b8b86,0x2b2b856bab822b2b822b,0x1b816bab7d6ba37e2b2b,0x7e2b237d6b8b796ba375,0x6b8b756ba3722b1b716b,0xab6d6b8b6e2b2b6d6bab,0x6a2b2b6a2b1b696bab65,0x6ba3662b2b663ba3623b,0x9b623b8b6233a362339b,0x62338b622ba3622b9b62,0x2b8b6223a362239b6223,0x8b622aa35a3a1b56321b,0x562a1b56221b557b8b51,0x7ba34d7b8b4e2b234d7b,0xa34a2b234a8aa3497bab,0x457b8b462b2b457bab42,0x2b2b422b1b417bab3d7b,0xa33e2b2b3e2b233d6bab,0x396b8b3a2b2b396bab36,0x2b2b362b1b356bab316b,0xa3322b2b3173932d6bab,0x2e2b2b2d6bab2a2b2b2a,0x2b1b296bab256ba3262b])))) else (if i<8 then (if i<6 then (natLimbs [0x17319517,0x2995172195173294fb3a,0x14ef3214ef2a14ef2214,0xef3a14d73214d72a14d7,0x2214d7331cc7329cc72b,0x1cc72a9cc73324c332a4,0xc32b24c32aa4c33a1cb7,0x2a1cb73a1cab2a1cab2a,0x9ca333249f32a49f2b24,0x9f2aa49f3a1c932a1c93,0x3a1c87321c872a1c8722,0x1c873b8c83238c833b9c,0x7f331c7f329c7f2b1c7f,0x2a9c7f239c7f33247b32,0xa47b2b247b2aa47b2a9c,0x7333246f32a46f2b246f,0x2aa46f32941b2a941b39,0x940f31940f29940f2194,0xf3294072a94073993ef,0x3193ef2993ef2193ef32,0x93bf2a93bf3a13b32213,0xb3338baf2b8baf2a9b83,0x2aa37f3a1b73221b7332,0xa3672aa3672aa33f2a9b,0x372aa333329b2b2a9b2b,0x32a3272aa3273a1b1733,0x9b172b9b17221b17339b,0xf2b9b0f32a30b2aa30b,0x3a1af3221af332a2e72a,0xa2e7329adf2a9adf32a2,0xdb2aa2db3a1ac3221ac3,0x3a12bf2212bf3b1ab723,0x1ab73b22b32322b33b22,0xa72322a73b2293232293,0x3a1a8b221a8b3a128722,0x12873b1a7f231a7f3b22,0x7b23227b2b826b31925b,0x29925b3292532a925331,0x9247299247338a432b8a,0x4332923f2a923f399233,0x31923329923321923332,0x922b2a922b339a232b9a,0x2331921f29921f3a11ff,0x3211ff2a11ff2211ff3b,0x11f73291f72a91f72311,0xf73a11eb3211eb2a11eb,0x2211eb3389e72b89e73a,0x11d73211d72a11d72211,0xd73b11cf3291cf2a91cf,0x23b1cf2311cf33a1c72b,0xa1c72b89c73a11c33211,0xc32a11c32211c32a99ab,0x2aa1a73a199b2a199b2a,0x999332a18f2aa18f3a19,0x833219832a1983221983,0x3b997b32997b2a997b23,0x997b32a1772aa1772a99,0x6f2aa16b3219632a1963,0x2219633b215f32a15f2a,0xa15f23215f3399533219,0x532b99532a1953221953,0x3b214b33a14b32a14b2b,0xa14b2aa14b23214b3219,0x3b2a193b22193b3ba937,0x3b913723b1372391373b,0x213332a1332aa1332321,0x3333992b32192b2b992b,0x2a192b22192b3b212332,0xa1232aa1232321233291,0x1b39910f31910f29910f,0x21910f3291072a910739,0x90f33190f32990f32190,0xf33290eb2a90eb3290e3,0x3290cf3a10c32210c332,0x909332988b2a988b2aa0,0x873a187722187732a06b,0x2aa06b2aa04732983f2a,0x983f32a03b2aa03b32a0,0x372aa03722182b221813,0x32a0032aa0016bad3d6b,0x8d3e2b2d3e33153a2b2d,0x397395356b8d362bb531,0x6b9d316b8d3173952d6b,0x9d2e2b1d2d7bad2a2bb5,0x296bad296b8d2a2b2d2a,0x39952231952229952221,0x95217b8d1d63951d7b9d,0x197b8d1a2b1d1a3bb515,0x7b9d156395157bad117b,0x8d122b2d1173950d6bad,0xd6b8d0e2b2d0d6b8d09,0x6b85097b8d017b85016b,0xacfd6b8cfe2b2cfe3314,0xfa2b2cf97394f56b8cf6,0x2bb4f16ba4f16b8cf173,0x94ed6ba4ed7bacea2bb4,0xe96bace96b8cea2b2cea,0x3a14e23214e22a14e222,0x14e17b8cdd6394dd7ba4,0xd97b8cda2b24da3bb4d5,0x7ba4d62b24d68aa4d563,0x94d57bacd17b8cd22b2c,0xd17394cd6baccd6b8cce]) else (if i<7 then (natLimbs [0x530c22c6,0xe530601825cc0d26040,0x300a97f5cbf325f602f9,0x197ba0bd785e892f3597,0x8fcbc225dd72ed0975c0,0xba8a5d0c2e6c1727cb8c,0x65c342e0596f78b7405b,0x602d9296ba8b5765a802,0xd2696860b3b059ac2cbc,0x96530b23c58d82c48161,0x28b00057ba2bc615d08a,0xdf656be2b4515938ac22,0x55e32ad115580aa3a54e,0x62a5b9523ca8d2543c2a,0x914f44a74a537e29a71,0x4c68a5dc52be2949949a,0xa43051f028e71467ca2,0xf0513d288894378a15c5,0x782822940289f904f90,0x27a893c689de64ec3274,0xe939d89c744def26de13,0x62c9ab24d2e268993360,0x993a4c77262a930bc97d,0xe4bc325c212d5496424a,0xea255a12a1094864a0e2,0x4e212638929e49232470,0x122b890f44847241491f,0xc88f7a478e23b191cb88,0xdf446ca2346119808c6e,0x460c22f2116e08b14455,0xc2296913d08988449322,0x329108887be43b321c41,0xd68865442fd216790a3,0x884c6422b20fd106e482,0xfa414320869036081524,0x832024900707fae3fa2,0x1fb60fce07e043edb1f5,0x10f9a07c643dfe1eeb8f,0x6447ab23d291e780f2f8,0x791a3c5a1e120efac775,0x3b6a1d9b0ebf075863a,0x901d298e85073ca39af1,0xcbe0e524721e38d41c51,0xe1e0707837fe1be40de,0x446eae372d1b808db286,0xd44366e1b230d8406bbc,0x35af1ac80d5906a82351,0x31a728d2e068f4343d1a,0x58cf3c671a3354198e8,0xcb686520326b191a0c7f,0x8639a318a18b10c48061,0xea30b218438c14c60322,0xfdf17d68bde85e922f15,0x176e8ba845cda2e44170,0x88b7945b742d8316a30b,0x45059b22ca9163f0b110,0x58102bd415d08ad90564,0xa2add15550a9b454902a,0x714e98a68852b0291b1,0x46a0a26c50c4282813f9,0x89ee04f24275c138d09b,0xac4d6a267813218981c4,0xbbe259912ad094c049fe,0x24d0124e89184483623d,0xb11ce08d70464a22e111,0x57889d4448e221210f38,0x869442d6213d10860833,0x441182058100887fb43f,0x641f8c0fae07cbc3e121,0xed10f5387a043ca21e26,0xef1876803aec1d500e8,0x98736c39321c510e0586,0xf5037441b760d9a86bd8,0x35601a890d308686c33c,0x619aa0cb9864d8321818,0xe40c5b861e4309418170,0xbf185f142f2a176c0ba1,0x5c782de816c30b4a859,0x642c5815e70adc055bc2,0xa8415100a76052ec290a,0x144d0a0b84f902752136,0xd099e84bf82584128b09,0x2a0489c23e811b708c48,0x4568223e10ed085b8421,0x2092101107f003ea41e,0xfa0f55079603be81d860,0xe960731838b01be00db5,0x6c1035401a340ce6065,0xd8320418980c1505ea02,0xe5c16c00b1e057602aa8,0x14f40a51051202790134,0x4096f04a00241c11ac08,0xa80437820d00ff607c50,0x3c681d680e3206eb0361,0x1a7c0cea063c0305817,0x340b1a055e02a0014580,0x9b804a80239810fc081e,0x3d101d000dc0067002f,0xf016100a3c04ca023801,0xb807a4037c019000b78,0x4dc022e00d800518020,0x800ba003e000f8000332,0x953b31952f29952f3995]) else (natLimbs [0x1f6270b1,0x2c588e0c42361f630f31,0x8732c36e619fb0c4185b,0xc2a261293084d83b0c1,0xb060c0b052581f8c0bb6,0x39b00e17fecbfb45fc3,0xafd697e52bef75f5b2fa,0x97ca2be255efeaf73d7,0xb3ebd765e992f41d79ae,0xbcae5e45af15d7842bbf,0xe5de4aeeb57706bb345d,0x82aeb39753aba7e5d2ba,0xe88973a6b9a65cc3ae57,0xd7278b9125c742e32571,0x2ab8695c1dadfe96f8ab,0x78c5bad2dca96de6b6c7,0x5b4dad98d6c7ab6065ae,0xb2d6916ae8b54a5a8d2d,0x36d693eb4605a112cf8d,0x674ab36c599e2cc19659,0xcb2a1592fac88963ccb1,0xba58bdac5356212b0d85,0x8542c1a16042afe457d3,0xabddd5e6caef25756ab9,0xb55c8cae1756f52b6b55,0xadcad4256852b3395930,0xac6d5624ab05957beabb,0x555baaad09561caae355,0x5eaa9dd5480aa0954e62,0xa67552c0a93454752a30,0x95122a864541729fe54f,0x7aa79853b3a9c714de8a,0x6c75344299154bfca5b7,0x52c3a95654a4ca4fc526,0x32926948b8a42d51fd28,0xee546fea34e519228ba9,0x4572a28e5132a88dd441,0xa1dd50d7285f1427ea1,0x165073a82a140e4a02b4,0xff8a7eb93eda9f364f80,0xa7b0d3d309e634f0ca77,0xad3b7c9d974ead2746d3,0x9b49c9d4e37270c937e0,0x9bb74dbda6d0d36109ac,0x94d4226909340a99d34c,0xd8265d132a4992b4c742,0x62d1311898644c172600,0xd2f90978a4bae25cb12e,0xa96c04b4ba597d2c569,0x5f14ae42566d2ad89531,0x4a8125349293894704a2,0x22502527b693af49bda4,0xcd9261492ec496024a1d,0x2496921948f4246d522e,0xe913f4887a4379216290,0x6e481ea40391fa68f9a4,0x7a023c411dce8eb34737,0xa38d11c248dd946d2a35,0xc11a648cf546602322d1,0x8928bfc45e1a2df11694,0x8b28457a22ad114e28a4,0x34510a27551326895444,0x8922351114e8857440ca,0x1fc90f6e878a43ab21cb,0x50e1286ce434c219c90c,0x82860442e8216110aa08,0x5204274212d909268457,0x421420ff10780837c419,0xea0c1d05d482b7414120,0x965042a81df40d0a0599,0x26e810a406ca025900b,0x480103ff31feacff007f,0x4e3f871fb5cfd2c7e673,0xf189f7b8fb427d603e94,0x9f3fcf98a7c6f3e141ef,0xa8f75c7b823d991ebe4f,0x5927a943d329e8e4f3ee,0x79b23cb49e51cf20c78c,0xa3c551e1b4f07c78083b,0xf31deaceed877353b779,0xdaa4ed06765a3b171d80,0x8eba075993aaf9d49ce9,0xee74c13a4d9d198e84e7,0x3e539ce9cd6ce63c72f2,0x39631ca7ce4d27244390,0x99c790e3607176389f1c,0x43ce1a0709c38309c0a0,0xdfe46fc437cc9bde4de7,0x66f08376f1bab0dd166e,0x57370a1b7b8db5a6d813,0x6aa1b440d9b86cae3636,0x9b100d8206bf435e21ae,0x6cd6ca6b4035899ab5cd,0x52e6a5a351b9a830d3ba,0x69a834c21a538d23668e,0x734561a1bcd086680a33,0xe519e58cec2672d337e9,0x9b04cd0866503313197c,0xccb6a657b32a919480c9,0xdc64c4324199170c8506,0x3ea31e298e38c6c8631c,0x317518ae0c4fc6251311,0x3187d0c39061ac30bb18]))) else (if i<9 then (natLimbs [0xe6517b28,0x9294284a09e4fdd27bd9,0x3c7c9da24e8127199372,0x49ace4cff264f9306497,0x464b3b25629299c93c24,0x97d248c9231c90ae47e1,0x23c491c348d32464122d,0xb9154c89b2447521ff90,0xf3486b242f1213c90884,0x83a64185209a903c4814,0x2405b1ff78fe347e423e,0xa91f228f78c7ad63cf71,0xe4f8f0c4775e3b491d60,0x8e92c737639531c668e2,0xc707237ef1bd38dbe46,0xd5e36671b058d6b46a66,0x34cd1a328cffc6732331,0xf19558c8ec63a2316518,0x6d8c15c5fb22f5517688,0xba445c462da516a18b40,0x4595a2c2115d28ad0455,0xda2a6114ec8a4e451962,0x881140a89e444e22269f,0x130c897144a7e249b121,0xc88f3c46da231d116188,0x94443be216310708819c,0x3fe21f710f7887a5c3c7,0xa1dd30eb0873ec38ba1b,0xdb0dc286ccc35921a590,0xcf3865dc321a188b0c0b,0x85e6c2e6216cf0b3a858,0x2c2b26151b0a57850f42,0x79a135d0971849bc2416,0x11970893842ac206e0fb,0xf07a583b641cde0e0506,0xc78349419620c5d05f78,0x2e6c16620aeb0540828b,0xc13a2097f0486822f410,0xce07e303b181b640cae0,0x5e302ae814040902043f,0x1df80d74060202bf013,0x48087403a6019300a280,0x37c013e0054fffa7fe83,0xfe89fef4ff497f82bfb0,0xdfd04fe4d7f063f725fb,0x44fd737ea4bf43df9c6f,0xcb17e38bf0e5f802fbcb,0x7dd3bedbdf670fb007d6,0xf3eaa1f4d6fa447d00be,0x705f312f9547c97be3d9,0xf1a0f88e7c343e129f03,0x4f7fc7bdc3dde1ee80f7,0x167b723daf1ed1af6577,0xb0d3d7a5eb58f56a7a98,0xbd3d5e972f47d7a233d0,0x55e7b0f3b579c0bcd29e,0x60cf2d9795cbca4de4e4,0xf251790ebc7e1e37ef19,0x178b43c4a9e1dcf0b578,0x3abc10de010efcf77bfb,0xbd0dde04eed4774fbb9a,0x9dc64edf676e3bb645da,0xbeed30768c3b391d94ae,0xc6b761e3b045d7c2ebac,0x75c43ad39d650eaf0756,0x8baa75d4daea4c750b3a,0x755d31ce953748cba3a5,0xd14ee8787423ba099cfd,0xe7be73cb39db5ce8ee7,0x1a737c39b5dcd4ce6577,0x319b9811cbb0e5b172c0,0xb9569ca38e4e5725bb91,0xfdc874e40371f038e95c,0x6f6e340717e38b05c51c,0xe24f7109387adc38ee19,0x470b6384c9c1fae0d270,0x55381a9c05edff26fe0b,0x7e1dbe9cdf246f75b7af,0x1bd08de5c6f1db7845bb,0xd6ddc56ec137501ba14d,0xce56e56371c5b866dbf8,0x6ddb36e19b690db1d6d7,0x5b6ab5b500da416cffb6,0x6bdb2f4d94b6c8d36369,0xb114d84f6c0ab5f19af1,0x4d74d6b8c35b9dad3ed6,0x646b1735785ab6cd5786,0xa98353f9a97ed4996a35,0x350c9a802d3d169cab4d,0x6da650d2ea695ab49f5a,0x494d20968e83463da2b2,0xd1256884342e5a0fcd05,0x7681633fd19f52cf6667,0xa3b3c659dc4ceb467433,0x39359c20cdd366c9b355,0x19a26cce16650b317d98,0x34cbeb65dc32e299692c,0xb046561b2a9194e6ca47,0x650a327419330c96b649,0x7323a9914ac873642a32,0x558fb6c7ab63b9b1cfd,0x8e02c6c36344b192d8c0,0x8c5d562d2315f58a90c5]) else (if i<10 then (natLimbs [0x1e4a33e8,0xddf991b387c251c9155a,0x57fcc1114bffb9712ca0,0x663557fe1e0f1011a125,0x860eca392c63f4627246,0x3096c08c61138e23b241,0x50c70d58782d23a16c34,0x85f0e20ae1a235444854,0x910750ca17a8782c0774,0x91030d86618427d0e0d,0xc0a82ea3305c1340d03a,0xc21064470004694442bd,0x109084b040020720780,0xc1208e1108830682ec2,0x28312082613880a19602,0x8041e04c266419000460,0x6e0368403822e4250103,0xf0821ce0005304205581,0x10201c0740a30b03e1e0,0x3b836c1806c3b4038084,0x1068700234280320ea1,0x942c0b06f0a804d86018,0xc164383a40880e08c3cb,0x58180900960a0a00400,0xe4050644340786610808,0x82902012e25401804c00,0x84605a046001f83d0074,0x602704c060c10240b80,0x540a8200403403302903,0x86d0d80d505c1181e030,0x57004180cd0800b820c,0x1d0550041ec1083a0921,0xe4148260320642103303,0x22381302e0721541c859,0xca0741282e06b89e5c4,0x22e1a97099b82edc076d,0xfcf6fafb7c5dbd8ede75,0x6f17b776dbafadd116e6,0x3b717db7d6db856d81b6,0xa8db456d9bb6c99b62ed,0xb096d7b96b9cb5a85ac6,0x2d5af6a96b525da85ed3,0xb7699fb4b8da4bad2096,0x8e2b4595a1bad06567f9,0xb3de59dd6ce7166fcb35,0xdd99facc6765eeb2df59,0x606ca916503b25dd920e,0xc891640bb1e4d8e4ec69,0x5630bb162d89dec43961,0xd4b0cdd85b6c26960feb,0x5e58202c08b600bafe4,0xd7e92bee95f2caf7357a,0x7abcb95e1faeea5766eb,0xaab5d10ae6b57282b8c7,0x5c33ae0256ef2b6df5b2,0x9ad78d6aa2b4af5a17ac,0xe7d664eb2a15921ac76d,0x62ceb0f35834abf755ee,0x2af0b5755ab92d5bd6ad,0x8b569bab365587eabad5,0x590aaa6d546ea9d754c1,0xaa4455132a81553d2a9c,0xb54d6aa63352d8a94ad4,0x942a43751dca8cad4582,0xa23550dda85cd4266a0b,0xb5020a7f853eb69eed4f,0x42a78953b669d574e74a,0x7215381e9b9d4d98a6ab,0x5348699cf4ca3a633530,0xa697e14ba9a5b6d2cde9,0x5d94ab5a53f528f69431,0x49daa4d2d259a924b48e,0x1a44a5211e8feb47b0a3,0xaed1c768dcf46a0a338d,0x18fe8c1f45c3a2cc5158,0xe8a3344c9a23d5112288,0x1943daa1d4d0dce86614,0x312a166509f6845b41d4,0xa0c7d0552822d40d1a04,0x95011680053fc99fcc4f,0xda27e3b3ed09f534f99a,0x7c5d3de69ece4f5967a5,0xf3cfc9e634f20278b13c,0x1f9df0cee5a76c93b259,0xd7a4eb2675113a659d12,0x4e78a734b395c9c844e3,0x2a711138459c04cdf3a6,0xf5137849ba1cdc466daf,0x369e9b2ecd8e66bf735b,0x9ab2cd4ca69e134c09a,0x414d13a682333e199dec,0xce3266ab332399804cb1,0xe6543327b991fcc80a63,0xa531a198b14c4c2621b3,0xd19852cc1da60773012,0x97ef4bed25ef52f45978,0xdcbbda5d9f2eab973d4b,0x9125c132dd996cbcb5ae,0x5a892d1596764b322594,0x72c6d961a4afe657712b,0x9295b1cace256012ad69,0x54f4a99a54812a1494f1,0x4a6c252fd29589495ca3]) else (natLimbs [0xb4fb6271,0x6ec101a973fadcf10488,0xda1fb58013457f86794c,0xd1a006b8fff05c0dc811,0x358fa1ed1e0402597ff,0x7ef09b1240006c9496bd,0x47a53ea658ef0bd12db,0x7b2c83307f09a5800342,0x703b74641a1b6e699066,0x67ec0b322050881f8f6c,0xf011f5d11440855eeceb,0x707849dfb9ec0f08fdfa,0x72d128541f11afb9f0a6,0x72c66e083677e134040c,0xf5f9ed02334276852908,0x6715af3faf0af51011a6,0xb8750ed69032106ccd7f,0x5d249cee80406ddfeb89,0xd0ba9df441383d3f399f,0xa0416ef3a9c27a2097bf,0xf419ac0914a7d1a1ae12,0xa008acfd7ec909c8880d,0x7cd3f6e60e2208a045ce,0xb13af478d06d9cc6777,0xf6c8121538653a2cbd25,0x9b25b209a9bf00c46871,0xaad4ce6e2a4d463222bf,0xe0e6618a198d7222217e,0xca405a155e7a3c27e3e3,0x1919c6ff8d0d04daff4b,0xedbd9f5f98cfdf71e9a5,0xf31a2bf014360e89a563,0xd4045efdd9f0f82679c1,0x627f2240ff53de208e1f,0xe1288ca1cb2fe4a3307c,0xb941e89a07fa1fa8004,0x8afff20a1940cc6a0170,0xeb8cba4eb770d4a16210,0x6422f13cbc57c333a7fe,0x2a31e1254ae19b1697a6,0x7ee905ef28fe2113417,0x6c1e63317a026241d5a3,0x25de8dfc42269ee54cc8,0x32c826a8fba0723421da,0x42dfe57e2113447286d4,0x250cc6ba85be74a7c42,0x26a8f2fa7c42267887f3,0x8dc816198d7994badb4f,0x8844d4c9fe32629959a4,0x30cf0d7e21134b6797e3,0x1199e12caa043ac44730,0x945a829ad622898b5b6b,0x588784a2d410d30e12e4,0x1e0135ac5aab46f65d6b,0x168ac879025a99da42df,0x3976e413405b87a4a7c4,0x226a9fa14a735cfa4aae,0x10f0d98034568decb087,0x46699dc1303fe480fe90,0x806662f1cfe2b3314bad,0xb4f904d05fe32621d889,0xa47fac3f9009192ef6cb,0xd089a3b9172018066356,0x652eb28fe2113513c390,0x14c689e894fbc35f8844,0xd1d94ba003c0b4f7b6b5,0xb25148d55cba9144a02d,0x2df52c94059f7e277b02,0x7c234b6f2caac9680b4a,0x7a29461ba16a07ec76d,0x632a88845479064d00e3,0x405aedc5251178884447,0xff51328865a02d69c756,0x4b44334b7f7d10bab162,0x2d6d1ff37110cd13f72,0x5d634786fdbc4523387f,0xa007f484dc33577fd6f0,0x4ea086c2d692f041f695,0x9a23d0834a7ab3cfd05d,0xed76f292e3422961ae4d,0x1375a237c72493e0f410,0x1220bf42eacd83113,0x513e0f4008010a23b853,0x798bbc26a2f294432450,0x16a8fcbab15302d0d4ff,0xb4abf482e06ade6d2e30,0x8d27133965aace3c7cc1,0x11b3f2459cc678cae414,0xa4a9ab507f2e0f1011a2,0xbd7000e34c9cc6b4e9ff,0x383c4046b4d298945a,0xad0b1f3a22ef9f4f4cc9,0x1f87142c45f63557ffc,0x1dda02345797f0e662c5,0xa13ff75e662c5a23ed2e,0x662c5a0bffdb403998b1,0x6a279b138dac43efec0d,0xd963a4d7c7dc42cc58b4,0xe53ff75e662c5a7bfcaf,0x46c8aa8ed48fec139d21,0xa1e40d1f304490398e87,0xce240c7cc1118637cd4f,0x9c482ffe12840cc1cb86]))))) else (if i<16 then (if i<13 then (if i<12 then (natLimbs [0xd83cdb60,0x6699757050b1e17a269f,0x434222e1088eb7fc4fa2,0x10347bdb59aa20879cf1,0x9c411c3e12020e42676a,0xdfa602e07a46bf6ca980,0x680453a2d397e46871aa,0xd3dfd7730c50ab4e6cde,0xcdc3e63427f9600325d8,0xd331d0fd911d3e68c088,0xdce8d5ced06589264d44,0xd7e4d51b8344d5181af8,0x66724d3a604f391223f8,0x7faf201540cc6bcb6da2,0x8843816a1f1cca314349,0xec93c24a95c335443857,0x56e52d0a3af4e03f749a,0xf4f4164912d31c4b9398,0x21eb537020ea012855a9,0x3fd20277640b0ab647fd,0x254c6b0950d53fa0a7b9,0xbe6933f52a7b16b8d25c,0x605396951849a974f826,0x17e7254ea3ae780f0265,0x31bffd9720197223557c,0xe848b35686e019dc24eb,0x9a903d173a183b4969f4,0x5204f6684c7907500e35,0x5abbfd34f21962b34a7f,0x93bb64acd05ce49f2233,0x87fa1376e90a3b4c7d31,0xfc6ea0ce8d50decf2827,0x2b34a720a0f29b326a6b,0x7860018dc89a83168730,0x679bcc103fe482fd330,0xb46c44d25fe80400cddc,0x283462ce4d25fe48000c,0xd18cb9c1922ab547f9d0,0xb153ad0d2afd20b81a2d,0xc8c84217bb2596ab47bb,0x210850e9cac2d15a173,0xbf7a2f748ec652cee2b4,0x4681f921a0068ad63fe8,0x7398c4ecb4bb746cc963,0x4a1c7f417f581632d2cb,0xff54a62c9ccc56bda426,0x2fe9f08a637de4d8b130,0x56a0ff4ae89444a74cd7,0xdf965851b10aa932b6a1,0xc2f4ea1574244e56775a,0x5af458c6f4f5c97b8fad,0x4efa4498f6f4874c7388,0xaad651fc898accde92e7,0x7642806636167f0064c6,0x70b7ffdce59c8198d651,0xfd019319f13cb97c1819,0xa27c9d9b1c57104c2fc6,0x19cc65641aab459a8358,0xb698f82e94da5cd15ece,0x422f4b692ff2e2f00c06,0x88c283a0b1d596b9e005,0x1ab81e754cce14f15f24,0x468169c1fc5428b0985b,0x3d18777eb1180086c5b,0xe15e1d0d3e4ec4b1e791,0x2f3fe25ad204500d5186,0x60b1811b4cf0a75c6c4f,0x104caf67237a5d69f439,0x45c9d0c5f8c339888763,0x575bf8e7b2004035568b,0x350ea763517cba7b2c0c,0x682f45a413343aa35dbf,0x8ac4b8291858a6b7e525,0x4c41285a26d51d6cda99,0x5e941f3d51730cd596bc,0xefd9c9330e310ab9c01f,0x89135bd3122e5081a79b,0x3e61e4c6d19ffdc90146,0x660d00372ff5ce02c69c,0x41333f70a62098920003,0x6abeac1c647d26233512,0xe402a9d8d694f794468d,0xe3354a4fe46a961a22b4,0xf6d2342184b546c18612,0xcc9d3a54352b834f70f6,0xb4b026a0a0d93b452c45,0x6129bfe8d4d1050694ed,0x9791a168c835e7e50f90,0xbe09a37e80f5c0f2ae12,0xd3d1138499a2dfa87629,0x82ba606d66fca98b4b40,0x80d69fa9b909338e74d7,0x8750128ee87cbec215ce,0xd1dae40804ceffe84458,0x86a06a4b7ffb6962c19a,0x81acbcbeb853484dc1ab,0xbf0ca5a7a833a3537fcb,0xf20d82a103527fce848b,0x9b069cfe90ef09a85a00,0x6cefe35344481a4bc3f7,0x30cd1906a8eb882bc09a,0x13d50798010ed38dc8a3,0xc099fbff39a343310406]) else (natLimbs [0x631e0900,0x580d445efb02633e7f4e,0x2080d40d25f4b7a2e226,0x8ec652913307fdeb1199,0xb88b9f564468afbb5210,0x33a7fa52e2267c97eb0c,0xc294009af3fc3a791426,0x6a2ffe7cc2970234c4,0xa3d3e925a309af3bd359,0xc5280135f143fc0d133e,0x659cf25a0069a72a1210,0x397dc94059fb03932671,0x681ec8fd5a0eb1d2c3d9,0x92d244b16aec0f8b2258,0xb4adaf43108499fc2f03,0xc6a9825e73e580723034,0xf7c130c320181a9bda10,0xc71a2089adaa5cfac033,0x467c6b01019ebe194820,0x4ce5e7f682a5280135a7,0xce70fec7400335a79c34,0xe52e046a2c3cb22d2d1,0xcd5de9ace6c89a03ce5,0xfc824812356659ceb142,0x696e9a072970234843f,0x15e6175d60b5f65c8ba6,0xb3c37d4aad4c16982fc,0xaa560b3b7f7a9a982d19,0x24ff588e21002036971e,0x5e185091011036e50baf,0xf1a1c40440da9fe1e0be,0xda46c613607f51d4bb8,0x840800dadedecced2343,0x46a584320ce98c24da27,0xfaf7ea22348011382bf3,0xc93540080d79e3f4a5c0,0x4d3ddb3ca5a14080d79,0x4cfa2d65b0026b2edc32,0x90519c3f2fcb40c7b044,0xd51287f6c6450110366e,0x7e43fe30fa8004dcef4d,0x6736004d49de7e94b99a,0x36a944f8d1c8b9f5c566,0x1c6b7eb4c244f7d6b404,0x900ffe50352900028a69,0x7f1c50670db94a08cc5,0xf7d78d184d1de98f14a0,0x4d3c5ccbc106ce5fc1b,0xe8060cf3d2fd6b111faa,0x1d78e83397fd06df0b7a,0x1e2023697e299663366,0x1c766ca1fcc38e2c59c3,0x30e258b347d13f800101,0x6a6f89730cc67a7f89c,0x801010ec9edf2c080d13,0xfd8103eb3a2547d3ee89,0x42068a853ff06027acd5,0x9fffe7c19810b23557c7,0xda1164c8b4b7835fe404,0x58b16b2e3ed2691236d2,0x19b41b6d9a3e6e4d286d,0xa3bc808a766578ec0770,0xa1fe5d68459322d5d8fc,0x6df3082a32731b57ffd0,0x7048252ef572b39992b,0x77ea5600104b1c50e6b3,0x2917d0209e3ff2538481,0x1035176fb7b803c466a9,0x140fe51d7d251846cdb,0xd078199bfed0826eb101,0x1adb4d3cba819eb34ffd,0xc09a2823597cb1932cc6,0x85820e67135f4a9a9016,0x3ec79097ddb00c46843b,0x4fb1d5c8a204387f5fc3,0x998666c1a832dfd7eac4,0xd11f3d729b7320da0d3,0x68672c8391a5ed29e7ff,0x143666c1abdcf245102,0x1a3dfb732090ca10362e,0xdcce279b2945ed24cb29,0xd8d3587eab210f5a1787,0x23454c517e2344ecd391,0xad332f7b2694ff2c026b,0xacf04c74bde123bf0e4c,0x8087ad39c3a5600972d3,0xb1110bf50c9551e920a2,0x46878358e73963d52408,0x8898f19236b103c6ca44,0xe6a3c6ca3efd303d7224,0x2f5d2d19d092908ca592,0xf3407eb26183d684f541,0x93403d0b54fe0b138e32,0x4ae77ef2d71927b194ab,0x144686ff0af20c0437c0,0xd7dff525943401e91ac6,0xf5ae1ea9230589f80224,0xef13c3f0249307d687ea,0x49359b24325d685cefd,0xe5cdd21a9ff6a47e905c,0xd5d8ca5502d9f3a3068,0xa3d085a9bc3e2a430cd0,0x3fc0406a871f8e4cec3f])) else (if i<14 then (natLimbs [0x6a5ac7fc,0xc018060995f4b515191a,0x3a5fb15248cfcfcc6648,0x6872fe3c7c2a5d0080d,0x7967ffaa911840999f6f,0xd53396d0524036d79c31,0x628cfde50fc4a18181aa,0xbf52b03033f7fb15a8b4,0xcd107f3fce822b3209b5,0xf7ffb724099a0bffe0ee,0xa00b840d6bfbfcb58512,0xbffe0eea01b6884f287,0xca98c0440d89ffc3e695,0x384002206d087ffb1aa4,0xc9b235dbabd003480888,0xadb8275599c7fbf56444,0x904cec7e36fdc15101a,0x29281c07d6bf3ab30070,0x482787b61f5014c0c0d6,0xde5f68909c940d7cfa2c,0x63550c9e1fba7f459008,0x8ddbfff588ab9044a,0xcffecd8108679ffeaa44,0x4182568f919e4104adfe,0xd23004495f1faceaebc0,0x4136b0fbe35fd18c048,0xd89ffc3e695ad602206c,0xcbdbc991e4fff890a22b,0x3209a5ff396a9326c8d5,0x6dde5050af836c0ca40c,0x489afcecc8930d1ce8fc,0x51892444573b8e2cb1c3,0xf6c634059a8bffd8154,0x14083583ff2c0700088,0x84fe15ec0aa00a041b7b,0xf5e187b5201a466bd91d,0x70611c77957208938fc2,0x6654d0c2fcc631390c15,0xfd522a0834c83ffaad04,0x684b5e38cac103c1132b,0xff693516811a6b3f0c27,0x81a323fd3d9302668de,0xfb2f111f3ffedc41c50d,0x1385ffc468051c132b95,0x303f12842606c4ffe1f3,0x4bd4842606cce3c716a2,0x407411b0bfe69a902162,0x8d59f9e03a08ce5b507e,0x30acf5fb0424198bfb16,0xd28602695f406a023e7d,0x3592a409a0b8ede70513,0x477d29dd143234e7fdb4,0x50580d55fd28c05418,0xd59ffd5a43319d7fd21,0xf90b400426ceffd40584,0x42527c430d1c6c826b1f,0xcfdf0a528825effa9fa5,0x1620955fd9ba22933f7e,0x49420674d66b2659fc7,0xdf7a892c913333fddd14,0x3234f7fd2b326ccdf4f0,0x8acc9b42bc52a613bfcc,0x2e2664da66ffffce8294,0x28826dfba3a30553fd6f,0x8fe60b1084cef3629c82,0x681fc85a2c0252ff0b9b,0xcf314a522777cfe30454,0x34d7f62e5104ceb1fff,0xf142a49104ccfa6b3181,0x33f267edd1463437fac0,0x39654d39426340e3c282,0xa120bfb175441026998f,0xae612357e55eb1919fa0,0xbffe0361301aa03f21f0,0xd200b9afb3ffc206880,0x80d41a79c19948b83e90,0x2b3a7d7f4c05067aed49,0x79421134afe18a023e4b,0xf5f0b8a44d3bff953905,0x1293e9ea68a119a73ff,0x6d20301603567f6a5281,0x88301adbe35a43319e7f,0x3f6bb0416099bff3f3fa,0x68160982bffaa032e09,0x53fdf39365b04bdf07ff,0xb05304a6ffc6baacc678,0xfe9f0e0240406accbf96,0xb20502035e6597e3a229,0x3477e1d4080ce5e7f632,0x9489a2bf16f246626066,0xb2c3bfde8a1089ab8cfe,0x96b10d9af61f4b58b466,0xbd87d2d62d1c560f9dc4,0x34ffffc564e4208132fd,0xda442152fffb93429825,0x227a7e901088c0d6efc0,0xa7a859ffe72721200965,0x20e585e33c6b560a619d,0x3196136afffa06920094,0xb8bff342832510787e34,0xc14c0d55d7a72882671f,0xffb0b0c8f94cfec6d913,0x4557f1d14633bfdb203c]) else (if i<15 then (natLimbs [0xf10b4250,0x348fdff855390501307,0x4ac68cc93bfcca0b9812,0x7be7e10a03016035f7fd,0x540c4180d4bff7ff918f,0x6082c1347e7ff30340b0,0x4b2fec27c2400d4c0d85,0xfdfeea46626606ceffa2,0x7178024d3dfff02a1242,0x684cff0a6d800941a8bf,0xc94a0333e7f96d4d806d,0xa271e3fefc563428204e,0x9f4bc190812b7f958138,0x2905f48ad49993efd78b,0xc0c844d750f8dba08681,0x1acb1ff11448d4c0cd9,0x9ebef7a0402e06bdfe4e,0x2e50093bffe316721040,0x983d73e2940f60a4276f,0xf9e359a14c12ebef7ea0,0x211181afbf3b86221a81,0xab7fefd59c848026778d,0x20b8d018006cce5872c0,0x5c539e1360facf8e2606,0x92009c9ffccbc8124066,0xa1f5fcac2881266af185,0x23b7ffff727220334cd5,0xe8d28fdfbb31219fdfe8,0x3030028800456dfc9a0b,0x94025f273827733f17d5,0x6733a70c3da6b2bad33,0xfc1e9085223ff97d5060,0x1434c696f87b0f0358d4,0xbcf7cc498a43752fa462,0xc3417e55a82664f3f0c3,0xf258109135af72e89492,0x6abfb7c0cc909a4bfff2,0x503031a36b9f7ce20818,0x4b6e65cc263381f8e20c,0xa1246b8311ba92567e3c,0xf6930d06a687af515a0,0xd0d0f52695a0d1b5f2ba,0x555ec25343d6a5683387,0xc8a5f1133eec6bf88c05,0x104c9e77fd24412774a4,0x2fd11273ff21727401a7,0x3fe364f22404c00d900f,0xa3f54910da924207cd2,0x58c833e8ff2ff3a24012,0xd7fc04b98fe4012cff0f,0xd9b08c2bb7e7cf1c4615,0xde70fd970342c9c7f5f3,0x90244c133bf56ac60c80,0x1a97b3512a0c12eff3bb,0x83928571f0496102675f,0xa71efe6b810409ae9783,0x8503879f7c759840929,0xf7ca452f8009abbe5228,0x686400d45fd3c407f558,0xef1200203837ff930125,0x33f70aed8199f3e904d2,0xf811a53d1e359b4b9009,0x1b77fd2e6bae04825eae,0x34c28e73fc3f6784042d,0xb7e7673c4042d8ff0fd9,0xe11416eff5dcf4484120,0x9b5cbf4154911906badf,0x9f39e20816caf9e89084,0x1317ff3c4ca708e004d,0xcf4d086405c531970373,0x7fe106c1c689a747f5c5,0x9fe301002274fbf3e400,0x209492d7ad23455fc460,0x218259777fe41c8ca103,0x5b7ff62ed02400406b1f,0xbbe20492405af1c464f,0xf2ff8110ac952006daff,0xe98bc4808181af5fe498,0x183080044e6df8879088,0x440d9bfe973df082002,0x657e4452f999dbfd3871,0xe460c4001ba3fd443c,0xe020606b97e420110b6f,0xf52a4200002257fde5f4,0x491b1afe23409095bef,0xf5a68475a5afc446dfd0,0x5e1dc3d0099b1f97f1d5,0x4255160d942cc3e12ad,0xafc449afd1d8bc173303,0x5d7b15352b3034c50ba1,0x65be104120e3747fb322,0x281234c7f9ac08123477,0x5f1f84c5233483ff14a9,0x110f18669cd963f8769,0x3751011ab3f0c4525034,0x73f3195444357e26e7f4,0x643035a7ff0f9a56b743,0x35d7fd49a89154046b6,0xfff52044d91a3699888c,0x9ff3d80d2c5a13fff605,0x5162d1b21540c7482a79,0x53e500088606c1fefd5d,0x46c12dbf6f6ce0d5010]) else (natLimbs [0xfa21c016,0x68c3e8ddef03d84bec53,0xf0f612044521137c63f0,0x6ec901e1e9a83cb4ea77,0x1937d089b2718343d9f5,0xc1262aff1a1e8e05acc9,0xbbfc5b43de8630126f7b,0xf8210659ef0bccdfc055,0xd0ff420e0a689142ff8d,0x21292289f31dfc4400d,0x83d78cab1c0095d0ff42,0xe28684b061f10367f7d,0x4e43385b752ba28de199,0x97f3039721a1b0b4f6d0,0xc9877d57a6a830dad7c5,0xa4baf0d9a34ccb3fa799,0xf6e1b7fde8fcfa9d6e11,0x2bd3a866ef1a6bffaa1e,0x689e6823d2433490fd22,0x8a11a9884ef6764b7faf,0x8c4e1532ff9413a8e4a4,0x363763fa2a48cd86b2b,0xf19a6601910ce4c5ac13,0x687b5d273098f3621361,0x63ff83a8711ad1987f47,0xfa14ac5168adb41f4b95,0x4070d656b36107eab239,0x11dbae94e32f77e91254,0xce187aa66d33b6dfdc64,0x6d785bd19b36817c6431,0x99860fad335741a1b3f8,0x7d6889aba0d6bcf5d52c,0xbb84ad7f81b218de6442,0xa2f8c863330f5ac56bab,0xa0d31f7930621809a89f,0xb88093a18a39ad36959e,0x3f8db8b04241a69b5a87,0xc66afc148a910c8d49ff,0xfcc9944cf5f99200d003,0x4917e9ac85134215cc68,0xe892bff050cba092c9ff,0x8400a0b01aeb5ffa980,0xa8301ad3fe1091410040,0x35d7faca04c80100d73f,0xd7c72cecb10131bf03e1,0x268806b6fff5211524,0x3547fc4548293427fff,0x6a013a0d1ec9ff180010,0x9104ffca400d869ebf8f,0xf58529441313fe996490,0x840d59fffb912038a4d,0x56fc00a0950cabff8ad2,0xe08e09307f7e72710488,0xfa43e9a246a4446cde7c,0x782934252ffc19970024,0xf7f6f541501210362fff,0xbe2a4690a5104e4ffb0d,0x216114035b797ae98290,0xa01ae67fcd816a1253f0,0xfd505404c00d8d9fed28,0x2a583400d8bffefb32b0,0xb45804e8fd7ad3c81224,0x46b0e3cb488cd1ff1462,0x209a37baa2311493ec9f,0xb910110408913ffc5697,0x4704989fffd9854ccdf,0xc1521d0c04d48fe8950c,0x890011223fe0a1970025,0xd53d9c00b670f54c9966,0xaf6e21d0316d1afc3cc0,0xce02a207eaba685480fc,0x17e1ef3c19c6a6afe66d,0xa538d01fe0f9c01b4d10,0xdc6b6aaa19bfcdd82664,0xf5b57c3d3604c09ae3ef,0x26a48081357ba5df6230,0xc88ee54fc8006160359,0x37ad3984c682ff826181,0x24503533f909206c3578,0x47af45cbc9b492d8d4cc,0x31dacc2fa60c35b187b7,0xd54aa2a43035c9da05e1,0x710ef6b5194c14886fcf,0xea1be00969963133a42,0xbbbb440add21c03b674d,0xa010cad24b6a3730d74b,0x3001f2ca90e1bb3fbfe4,0xc106035d7867e09a480,0xe6cecfefe112a40808,0xdb9f9f826a10001019b,0x767be626c192b67f8b33,0x64988f96fd4438d152f,0xa44a433e7fea5f55c90d,0x1edb17f2990d09cb216f,0x82ad635dbc6816a0687c,0x7a6a5a1481115ac7f4d4,0xbaa4506b8ff9352ea914,0x1abdb703681530f6e06d,0x1ec4347fc05af748a0d5,0x3ebdcb8d124a97dce251,0xd0cdd9979a5678cbe530,0x141a36b7623189250e90,0xbd1a64a2fffdd9944cf5])))) else (if i<19 then (if i<17 then (natLimbs [0x813434a,0xbfe20b327ffc540eca08,0xd33fd787672d24ae2e79,0xcb82cf459aeac0ce9fa7,0xc5c012ca08d79ffafd5a,0x99081a738547eaa08840,0xd69c522bac46692f0151,0xfe48041aa3fa716f7880,0x8d2dff46b263357c009f,0xf46041abbff882c1833f,0x7d3ac25e20234e7e16b2,0x6332d27e2d1b56836b8b,0x495a0dae2d23548eb8b4,0x74fb43e9840c0d00d89e,0x54ef4c000808360fffb2,0x68236097e67d8d285d8f,0xfe4cc20182667febf52e,0x804069ac209fd5418101,0xacb4e2915d62023587fb,0x435f2c0c0c0d76f66ca5,0x1a50f9c1b9e508402035,0xa710c7494674ffd23591,0x19a338143e54c64206b2,0xf8fef02233e70d3ac2da,0xc4046bcffff386506519,0x1a8bf8b7804f0b0bdc19,0x5b83e67ca03162d21d54,0xf406cda03e57f20562d0,0x38d8bff020658e985fc2,0xf1b4e421003162dfb5e7,0xf26618081347ffd92444,0x904cec7e36fdc151012,0xc98dcbde7f3401c1209b,0x1e3f446c060606b1d7c2,0xa89e9a25b797dd35931a,0x27f03fbfd4888004138b,0x4e2915d6202358fc7d75,0xe0020941f9c236cbc906,0x406e4e214f8c8ce1fd,0xb94673322335ecfe07e7,0xcf4670482777ff107a84,0xd19c34eb0b6b1011ac0,0x50bbc9480afac8a820d1,0x9c2a3f55c1c0d49f62ba,0xc40469affe92c88067ce,0x1559f9604a06b8fe9c5a,0x5d1411a5bcf8f4e662b4,0x5610287e250940d61ff3,0xc514ea069efa7585b450,0x469dffce1ad692931d3a,0x20da006cb16c92071b50,0x37cfa5c74e8836801b2c,0x5b268e36ab7ac74ae0ff,0x99b7ce06853c12d187af,0x871104c34010066e1d7f,0xfb2a2a1e8960dd7d1f19,0x9b5e3c0b233e76d7cd44,0x52335543a78e458837ae,0x2a6daf783532df1be8cd,0x66bb56e135b6a8ca0687,0x6f961a9c2a76d29e2b0a,0x898b41633c2d5a0d0157,0x8e27793d84b5faf5313b,0xe5ec258722e381d62b41,0xac42af1c4ef02f61357d,0xef989de05ec267072cf8,0x1d402b41b34ef041747a,0x8710abc713bc0bd84d5f,0x6bd4c4ef02f613747e97,0x8f237817b09a58696544,0xc5a27f395c0303a4961a,0x9c8a62d15c28b8f7500a,0xd06c4d25db4862605683,0x6470e59f01302b41af5b,0xbc0426eb1315e2012bbf,0x82116019c632d7c8aa42,0x5c7142fc247e2100364f,0x46bc567e0025f7bf8212,0x619f7ffac058af10096d,0xfe56a0ed040100d85e35,0xdb42970d6006c5fc6515,0xf0012b5c2e64227f88b6,0x36d68b46af7c5a8b1ae9,0x1224187c1456a61e35f6,0xc65ebb29a69f44e30a76,0x221a9a5a5e23f58e6acc,0xba371ab66801ae5ca437,0x54d000898d665d1b4e1c,0x1a93ccbe758d1545003,0x6d31c60270e872cb2c03,0xc95345383c4ba85a7b08,0x9c12ec442147bd4799db,0x5da5d093fe8e6a4f44a4,0xd7da68dffbac058c9c40,0x26c16914cf8114bc1801,0xba4fc65111e00266b151,0x420ff1e8e68f4496e21,0xe8ec8ce187e885451a03,0xfd5680b3465f06e46f5,0xec25e1f46cc6f5f09518,0x78f857106f41c010dd5e,0xf8a65b9c7959ab2f8372,0x3781ec260375f07a3317]) else (if i<18 then (natLimbs [0xd6c874d3,0xb3a1180de132b845b8db,0x396190db6cd015b64185,0x66a037842c1b1286cc1a,0xfd866c40da79d70ee101,0x372dd30b1915e5e636d1,0x9fb4cd41b3d7e1533506,0xd11f2a6286cd9f30a99a,0x836913ffffd905285104,0xd9ffff8e2a429441337f,0xafd7e4c1621099be96aa,0x3648a4b5fffd7e485a2c,0x262c7f5c5ff6294a44d,0xe3cb488cdbdd51c4229,0x2a68c7a78a482a4b287c,0x4a131aa6638f90652032,0xfd754452684ffa705a19,0x36026bb6e1792535ce88,0x4f8ff4cc34ee68c11557,0xc7ea0a232bc2d619933f,0xa1786a261a6d403e98fd,0x41444b07d298bd034441,0xd5e1149e9792535c4444,0x577ec29cfa8d49aadfe7,0x784c2f67a78f80d820c0,0x6caf0cfc0348000e6be8,0xf7e5e33406698ff2f0d4,0xa03342f8f9c89190bfcb,0x869c884d3d81e0a9b337,0xc2da7b0651124d74e84f,0x99c2f53b9ec88f0a13e9,0x710fd4ee7b2767f7f081,0x9020203667e7e01f0002,0x335af12c7fecc0c2567,0xf2980a0ce9d349794413,0x40ebf4f8923a7e1684a0,0x68effb26153089a5783,0xffaa9c8280985fe129a2,0x8c68ce69d61219a1135f,0x7cfc29480c0580d9bfff,0xb228c8484b9fff1c5d82,0xb04c1f9ffcd0340b04c,0xdc67ff15019704cdfffd,0x926cb6096427f6528948,0x75e71feb1a14102657e4,0xb04295fe66d5501a4a0f,0xfe224a9844d32bebf11d,0x275434c9c4f0b11e3686,0x25deeb84903080de17d4,0x6a27084b91878424c2e3,0x7f31b690f4b524b327fc,0x3812ea925a747badd553,0x49e0f4ba24b3efff8c92,0x7210409b3ffe38bb0504,0x993ffe392685304bafb,0xdf4480844606cef2e56b,0x51b1a37fff649c848026,0x777dc35655a09ae352c2,0x51220ce98cb09bc7e7ff,0x340d240131715c5fc4cd,0xa0c9d9fc285020342fd,0xccded0c292db4e25b268,0x44d3b5afff10429094b5,0xe258ff9f092963e78e20,0xca12493a696f4452694e,0x31804ac89a788b1f8222,0x343b6d034fed52fb5a92,0x567f874db2026006aaf9,0x7f0c0cb811a639ff9036,0x933f17bfe0a267dff671,0x8900496c3f0c25973344,0x2cd01d42c7f0f8504050,0xd57ecb81a14e4bfe006,0x2303558789428efd5ab,0x12522696a963f0606683,0xfb34213cff6a27da1849,0x49ebf16e3e240066bed3,0xefe2a02465c08da5f7ca,0x45099489abbf18ed2e40,0x246adff575c09049cf9f,0xc500a64b811b2183adda,0xb43cb26d8c14da1c52c,0x6f081fc027c58a458b5,0x738282f330d89dda1dec,0xd09e0d4f166b4dd04ce1,0x71a41e0ddace2ddda1c2,0x136f0ee122093f184e6d,0x1e1c5bd2764b13393db,0x9b1e5dc595b9d489a58b,0x4363c89a58b3b73ed4b1,0x663ff673c4042bbf6784,0x5055187ff06010110358,0x782fd451ad2691fcca08,0x4012b8bd340acac09a9a,0x35ab0534fc6584d8b83f,0xf18080112cff92041477,0xb688235e0026bcebc098,0x199dbc3fc083b20a3487,0xe597fc091ca9135e61ff,0xb84402206adff77c2080,0x9598523f00e2cb99ae3,0xfff800665604d2458ff0,0x5996fd69a11cb5e92f2]) else (natLimbs [0x7f2a7085,0x3447fe0de40f010350,0x72fa56f033ac63e6a547,0x58d7ad4a8eb18f0b828e,0x35eb60a32c63c6c0a38c,0x7c5814691e81f1404213,0x299f7fc71185607dc3fc,0xb81a16ce3faf5e048982,0x5818c789506096318ed0,0x98304bef84358cd82006,0xbd38e7fd7020812c627e,0xb3081267ff2f50630025,0x774fe0188f89201af3f2,0x972b02034769e7cf540f,0x3677e30a1ad82006,0xb0d2dd3806ad2e6606d4,0xfe52e5442068cf5f8379,0x3c0000d831f3406471a,0xf5a03238c7cd0511c7bf,0x50511c3c38b786ec9043,0x38bf0380d7ad0891c7bf,0x50891ebebd456e068afa,0x934adc0d01dbd7d49a56,0xe06a697868a95a0d27dc,0x3fcf0808596fccfcf101,0xb0fb87f9e114166ff18,0xe7890824132b97c29a90,0xde06a6eff84d2ed0e69a,0x99f7f9e20816c8c73c48,0x420098bff5d6403c32a0,0x4ecf4d086419fcb81ac,0xb9747fe89c8cd354fffa,0x6bf181040989fff287a,0x200010355bb5d5426818,0xf88c04304c9fff02f507,0xa00099af9091138a8737,0x24b8c20730c38c0cedff,0xda23681200203607f45e,0xb6080400d68f3ff20044,0x43eff2707a48e9ffc1a2,0x389010303627f3f79540,0xf00003627f97e9488564,0xc1003777bff72a91486,0x9cf43964331adfc39485,0x1119b7e21e422011036,0x17f0294b812000358bfc,0x44410500a20bfc02c1e7,0x1030360c0ff9060919c,0x2bf6f20780001b1bfd38,0x7d41c8c1ca0006fb7f4c,0x3898743afd81f11e8092,0xa6d78f88d5a93a27eb4d,0x9127a83d0004a1993f1,0xf1d5042587f401e95338,0x1a8bffde550300006a13,0xfc468ee831402757e8ec,0x5e0b9981acbf8004bd00,0xf03517ebe9bc81800035,0xb7fe00801f432a3532ee,0x8c498a191ed35a4c50da,0xd9654b59a488ccbf5dc5,0xe3a934a022f18e79a4a2,0xffc8010030e114aa4ddb,0xfda38dc8debc34c77463,0x9450d69ad84a2864fc6,0xf43f0da346d9a1b91bd7,0x1a5b4bf5a7816d49a65d,0xbca9612f0a24bede93e1,0xba8d1bfda38dc8debc34,0xcd2071bdddaf0d323e7f,0x4c2c72ee6a9fdd627b9,0x89254ebff8354c127798,0xaee70492ddd005e2af16,0xa1dba217ab7ac74c1dba,0x217ab7ac74cda385eade,0xb1d2b7ffac05ee624953,0x8fff8500120973ffe632,0xee704955c3304a675131,0x6b4b7c8299d62c5a83b6,0x92f58b16811bf393bc0b,0x1d2ebdc299d402c5ab83,0xa6d2d4900b16b11bf393,0xbc0b1d2eb5c8299d402c,0x5af83b692f500b16a1bf,0x35aea0ca3a5d7c298983,0x545a43e72d601aa2d3bf,0xf7580bdcc492e75ffc1a,0x4120953ff798cbb9c125,0xde17dedf4533e8ff8828,0x2c12e632ad4c2498cb6a,0xfe8c2b4871ed4d650e3,0x8eb6944134cd5fa7e092,0x23f9200d003428ad9930,0x924a92d3f59c144d46c1,0x651f50a1f090cd919d93,0xfe14a00282c06cad7fe4,0x4602a0c06c03fffafc90,0xb400426b7e07d28009a2,0x1b13eb86ace4c826bc3,0xffc7fac294a20989f6fa,0x40223385bf3eeaa44229,0x362cecce91a7ff445707,0x221d136de22a60a6d0f0]))) else (if i<20 then (natLimbs [0x48a13e3,0xa74bf68d1123527f906f,0xf88c0c0d5bfff3c5eca6,0x41104e097f877db88d00,0xd4ba1fa8ebfa5ae00904,0xf0fe9d65c99834c8d731,0xe76524c8b04e1afec325,0x50a519ef136136167791,0xff3b6895040606dc0dbe,0x9d83a04c3030376fe0de,0x8909ff8e425130446d,0x71d32fda34448d39ffd0,0xad450880840dbb8fd475,0xfd2d700482727df26e8a,0x446a8f1fe6d32829a49,0x3fcc0615634c78ff3605,0x958d39d3fcc031015004,0x368ce3a02ca477ea779b,0x47891a905efac7cb3250,0x4ddd7ce4beb9a5ac5209,0xf2788fac3ae24d7ee9b6,0xca481206bdfeb4945602,0x4d2fa49dd02b11e7c2e4,0xa415c027af20ac0478fe,0x7718c07288035affd68f,0xe682b0009b9fe9f3a44c,0x41e6acff4f2051640209,0x536c7f92561691224020,0x953807ebb576d0083cd4,0x1f4b75dc07244835cfe3,0xdf8f34158004daf1f16c,0xa4d0006aae5fb6da8188,0xd576be078148f900602,0x3d7ee3d0db5b0801b22b,0x4fe09e40684f963fab68,0x901a7b9f93f9b8440d55,0xffe011c50a6006b0fef2,0xf027297f3e24290001af,0x743fa9af7eed420027ae,0x97cd4ffddda84004f8ee,0x1f826400d09f2971d6a5,0x910035f65fe9280033f7,0x3946df264000d727e3eb,0xf932093dcf9e6eb42220,0x6beacbe52aa0689a9322,0x8480ebfbe261034773a7,0xda58220694d283fa30b9,0xa438f6a6b2c7c75c0618,0x1aabdd0b206667ac51,0x214b9ff08400a0b9ab2,0x3affd4c0541cd60eaf01,0x33410dbe31a428054ac8,0xffaca04c8014d723ff18,0xb0aa4decd59b284f886,0x1a2d58006b1ff3485254,0x8c69f2602410d1f87940,0xb08911aa77ff04488e52,0xff4c38a00d12fa919504,0x35797f80f13560d39e9d,0x78998b069cf4eb5ac19a,0xf675912531cfa3a24a8f,0xb31eaca17ebeb82c4a92,0xbd52f632e2025b67fc61,0x4471c06a1fea8a50b24a,0x6fff66140990989b0177,0x1d72121838f2d223317f,0xa61880067ce98161733e,0x69f97632e07d123198bf,0xd701c100069ecfff40c1,0x6034d7f7eda48000e6a,0xe6fff44a90202035d67f,0xac0ccdb47fecd0b52630,0xfa602833d7ceb80c2100,0x3506be20680cf5fc24a1,0xd0880d59ff84280c05cd,0x26f7658b94b7c6b8aa83,0x39ff1e7da44657bfce60,0x6810a50cffc680ca2926,0xf66da994ef8e7b050524,0x96f2680120878fe1e50e,0x24066adfde0c8409398,0x37f5c07421003643ea5a,0xb021a387f809755a0d35,0xe9d4baad068af4da5db4,0x19ccd9ec1295479f6912,0x9547d9b91329afefd404,0x22434f7c635c5681a1bf,0xf09b11c79a07cd59c848,0x92f7f5ae22478462026d,0x3439220cfe416a1fe4e6,0x69224beffd853c0480c,0xd51879428101a00fff23,0x1c468c4026ae7f9e2085,0xa93bdf1cf6084a54f3e2,0xca1223f0c603b8801ab,0x7635fc460288260c0ffa,0x48824ef3ff2f507a0009,0x85ffac3850f0234c7ff9,0x881b3367fc6c9e448098,0x1b33f2c7c0a00682ffe,0x7cc40f0103517f8a15b8,0xd19c7ce8d487811aa6,0x2f8895fa03e3c0a21352]) else (if i<21 then (natLimbs [0x2237f64,0xda2604a5ef8185b00602,0x62f7c0f640180972f8d9,0xc178108604547f203f8a,0xd303527cb1f97442406,0x9ee7e4f6d18881aabffc,0x1a450446006bbf5e1381,0x42d9ff12400256f3fa9a,0xdfef90200276f3f8daff,0xbe408009a9f2b6a3d58e,0x84400dbd4ec516f9b100,0x360ffd8f1f41e4812f3,0xb4b9c38e6ea0120372fe,0x3f0f0f26412c723f59f7,0xeb7c4904d6ffabf92029,0x22503625bfe3df1d0d4d,0x34203f0ef089446ae63f,0x9d05a32532dafb89a402,0x1f98e5fd042c32ffeba7,0x1f6532088278e47ea3af,0xe96b802413dbffaffce2,0x8c44c6bdff3a8293228,0x4cdff3a1e3e543208827,0xee3fc8743e696b802414,0x78be478b2216901b13e5,0x6b7c735158901b734b7c,0x5ab13081afa1c993e452,0xc110365b863cad4c876f,0x84ab93fac68efbf2f928,0x56cda7befcbc04f43369,0xafbb1f817a9662336578,0xff0cc82a5988cd8d422f,0xeb83fe3467f5cdb53ac6,0x8b1058fcf11872ffcf99,0x3d167b1058faf4c872ff,0xcda9eac67c68fb8ce21b,0x1c946f50c43e5b87d258,0x91629409bb2ddbf00e4,0xe814a04db5f76bfcd022,0x41a03657affcc8022585,0x66bb1042ea366e1f3fa6,0xfcc9c59e5b3f270c8567,0xb2320380ccc4343d83f4,0x6cd13523edcd5509624,0x9143e7fa93411a097bf,0xf83869057009bbff8386,0x9057009bae3fc0c04809,0x8ace9e9e2bfa44c035,0x7e3fd0490a51006bdf5,0xf5fd49a0ac0027277c7b,0x902f41a4348ffa8de4c8,0x35d2513cbe90340bd06,0xd4ef8f4a34e83487fb62,0xdc92149120d8bebfa934,0x158004de6e910a66e6e9,0x1c65687b47e4181b26a0,0xf68fb90686b135c7f2f0,0xac513393fe88c70b0690,0xe8a8f52cbc2b144d29f2,0xc03f3144d09f0f0f266c,0xcf0f8b824b11c688dfd9,0x3689812b9a3ee2219434,0x46f8185c01809567f21e,0x1ce1640b87c418990160,0x9a27c2cd90060264be3,0x57c0c105181144c76b70,0x3a40888feff46856289a,0x63e3af8a58332289b23e,0x34ff2199144d51f5f968,0xdec8a26a46c3c3c95811,0x3527fffe80a8d4c0226b,0x5fdfd936850804d07fe4,0x24840021d3fd2bf7e48a,0x281136cbc5d39628488,0x8978ba622629911efe9c,0x75311314c8a4f2154933,0x26bfe9e42118a2d55ff4,0xf21c898684d7fc0b6a05,0x524d49f2c7f6ad442406,0xbde7fdde7ec1cc904d1f,0xffffce09a5a24c02707f,0xf4a02488a811201ba7fe,0xae77d775f720080505ff,0xd0f7ccd12400272ea7f1,0xd689fb0720400520e3fa,0x712d60a006bcfb625954,0x289a438c3cd38922b060,0x3687f25e550e6787f7f2,0x843221ef3fc8f3480ad3,0xe5cafdab51000801bb9f,0xa10804432e73f9892001,0x2f79ff7e7bb07204004f,0x4f943ad0146b9422006f,0xdd0fe26654fd9bc800a3,0x1af3982d634e701af39,0x82d143587bc6602158d2,0x5ffed1a22467de7f1f0f,0x26412ba1e80be4da1110,0x362c3ae88c96ff2e76c5,0x143403627fd787c4a248,0x190106d2f4a07fb71b52,0x448106d9f1ff5ffe6e50,0x5052018296af43e33a9a]) else (natLimbs [0x578e0d8685240,0xa35afe063482b925afe0,0x63482b925a73e1f20d41,0xa26a0f3e1d1bc81a26aa,0x4d7843a340a1e6bcf87c,0xc220689a6b97e1a35031,0x9a4f2fc0f89ce8738598,0xa8e87b02cc563d900691,0xfbfce1d4e66cf87cc294,0x4cf9f0f908a25134bbc3,0x5852173f0f95020d9a22,0xbf4e04148406aa59fac0,0x88d0e9f2c7f6ad44240,0x6b2e1e3c9c5468ef3ea7,0x4e04a206bc7f0a247384,0x488de7fdde7ec1cc904d,0xcf3e9d1644a926acf3e9,0xd0625ca690fff1008970,0x2230036d7ff807434005,0x535a7cb95fb56a200100,0x372170f1e4e281356fff,0x9cfe689200133bff1c3c,0x69dc404d5bcfe3ce7ec1,0xc810013fd870fb2850a1,0xfd87ee1e2482222438fe,0x9ccd82801ab3e1f239a2,0x670e34ff3a0210884d9d,0xf8751cf337534cc9481d,0x3f63d95cd05fe7fdc865,0x28cc0d74d9f9c8050085,0x125f3e7409c0226aa59f,0x4628002144a7cb99f3d,0x4da00226dcffeb534a20,0x303577f97afe4e20134e,0xfff9cfe68920013282ff,0x5e8a0100513bcfe3ce7e,0xc1c810013d3e542fed72,0x84400d89fc7938a04d1d,0x947a74e6a0006b57fa24,0x738401446ebc7df9fb37,0x9001363fdb2fa6db6a04,0x81ac7cff526823412e7b,0xfc70494560262ffe070d,0x20ae01377ebc0e09482b,0x804f9ffc70c82b01283f,0xd31e8c9214a200dabeb7,0xea4d05600139bd0387f2,0x4541a26cdff07e3ff9b,0x1a41ac93b7fc1fce1e3c,0xdc12810d2a9b7a1669af,0x98440d136c3e2e6d88e2])))))) else 0
def zi9 (i : Nat) : Nat := if i<7 then (if i<3 then (if i<1 then (natLimbs [0xa99,0x1a0e80010b,0xf8000000000000067f99,0xc983fa00000000000947,0x8f9a2180000000000487,0x1130281506829dfd6315,0xcc000000180a00000000,0x269c000,0x63a0001962a3,0xe21ea000000000000009,0xc64a4c00000000000000,0x113b66400060ae01f222,0x8000000000005f3904c5,0xb4a2a75c400000000000,0x0,0x161040465f98e000000,0x92c00000,0xeab00000000000,0x51fc0000000000000,0xa3d8001940aa,0x1981e868f80f25b20b6a,0x96c94782e60000000000,0x41e866000102c000000,0x6300000000121700000,0x788000074f5ca,0x93580000000000000067,0x60000001019000000025,0x58000000000009c00000,0xa128000e320000000,0x63e2000496e0002a8000,0x156f800000000000,0x66f28141a5254e7b0,0x418a000000004a58a,0x22169a3000082680,0x108d229315180459c48,0x1a2447ae00046a699f,0x9050000000000000,0x7a2200000010b2789c0,0x193c590e,0x0,0x888000000085700,0xf80cec3c60fb8,0x0,0x600800021c187,0x10000000000000000000,0x12ab2338,0xa960004337879ca1,0x200027e000001f081200,0x80800be,0x53a67b91e00000004dc,0x1004e9780000001a1,0x4856986380018ca03ba0,0x645e00000019840001,0x26bf58e9768000000000,0x2480000000021400004,0x519790000000632a0007,0x7b91f8a2f20006976000,0x89341be00000018e,0xb0000000000000000008,0x970000068800000068ca,0x8f78001e27800,0x971e0dc000453e00066,0xb409a043600000000000,0x11fb8001a78,0x188,0x729b0000636a00002132,0x63e4218db686e0000000,0x29420000000000000,0x0,0x2,0x2312b00000000000000,0x69dc8bb8000000000000,0x27720,0x48ce0c60000,0x603194526a0000682,0x800000000d0000000023,0x8600041ec00000000006,0x49b05b80000000000000,0x0,0x18410806000406,0x11c0002020c1c8100400,0x19000088000040200420,0x11c1284236808000420,0xb8404a9411006300041,0x21c01300013000011c4e,0x20398000844320006,0xbca5004101884318403,0x60c002842210ce200060,0x10def3000700c412880d,0xa1390020000140042,0x402200000000020c00,0x18008000620004620408,0x18c00000a00090642421,0x522214000800230803,0x8403204290144100003,0x20c20110201840608c40,0x8881000200006608001,0x8c04080072908000c43,0x23100210940001400,0x842000810152000803,0x40528440000a118020,0x8c000840100422084a1,0x8004000201000200c84]) else (if i<2 then (natLimbs [0xe000000,0x9,0xe600000000000000a2c0,0x0,0x480e000000000,0x184880010,0x578000000000000008c6,0x0,0x15a5800008000,0x6187e9c0,0x9dc03e09b2,0x34e39200000009b,0x140cc000000000000000,0x625489980000000000,0x69ac000044a0004a5,0x60,0x3f921d652000253c0002,0x6df01c8000000000126d,0x3a01d3000000001c618,0x10000000000000000000,0x67b49c70a9b833a4f4,0xa998001a3f692f9cce97,0x116ba3ea8b7a0e600000,0x3b800069500000,0x60d80000000000,0xa26000448587a0191a0,0x886ac000000000064460,0x0,0x15d0e3c,0x40004026000000000000,0x186d8,0x124d,0x10e98000000000000,0x9870000dad00000,0x24e00066c782d8000,0xa3204be000000,0x18240001570800000000,0x45d60000001150e,0x56a000000190900009c7,0x800000076aa000000024,0x18001a35800000049e49,0xbae0ec00049ec8fa2a8d,0x1f3e0be26e01f8961293,0x219ac7fc044c03b0aac6,0x5000061c306d00000000,0x532023234501e60a70ff,0x433200000000b6000000,0x95c00000000,0x157204ba0004092,0x6ab6e2e0000000691,0xa0000000000450800000,0x18c500000000,0xa100000000060000,0x445200,0xc7e00000,0x92407900000000000,0x185a2cda144460000000,0x62a31e1000027880,0x4a6800000000000,0x605082d,0x23bc0000a5c8a,0x50000000000000000000,0x1c100000000000,0xa5d0000000496,0xa0000000000000000000,0x7a6e0000001dcd8,0x27440000000000,0x11b4800000,0x6462378001a76a905a,0x4e000000000000002618,0x9a400011f9c6b6000797,0x61f5c29c000000000000,0x1008000a4f00000000,0x8fda11600000001bd,0x44fc00,0x25180,0x48a5,0x59695e96c2242133c1b,0x200000019b8000024600,0xe87800009e80000000,0x21560000000000,0x55cf0650000a0f000000,0x53370674872000689e0,0x69960000000,0x87e0000000000000,0x8f40001e5e000121500,0xa396f000000009fd1ed8,0x82a000,0x202878200,0x0,0x23340004121dfd8001,0xc10000000000000068d,0x41f09762000488200000,0x11e7e3b58c08,0x10fe643116e,0x8000098800000002f800,0xc800000,0x3a060006251,0x63000000002132a23800,0x2aa677ada4800109646,0xbba70e33023900eb2abe,0x12e00043540000000000,0x693e0000000889800000]) else (natLimbs [0x5e800000,0x280c00001f600025060,0x19868000,0x102546c0aa1034,0xb92bca6e18d2a228fd00,0x9c580000000001d700,0x19e84708000,0x0,0x0,0x4a0000000010074632,0x0,0x1982800027d000000000,0x647e0b700000004,0x47d9db39a40000001593,0x662d9058000a7500009f,0x50398948096000000002,0x21800000048c01c18628,0x44a91db8000000000,0x4620006a6a0740a,0x36aa79bfc6680001856,0x3d8a066a871d083c2a90,0xca980000000000000000,0x1b8000477e0,0xac00000000000a488000,0x98c5aaa00046ec000000,0x18d800,0x19ee8be00000000000,0x10b480000000000000,0x4700000000000000000,0x66d815008bc1a7ea369,0x72800000029360000000,0x217400000000002a4,0x59388379a08413000000,0x650de5b00012842,0x8aa09c415514e8000cdb,0xa0bc0000000a6c800000,0x1a2800008,0x35000000005bf0ae8000,0x185fa999160800,0x2039e7c000000000,0x271000000000000000,0x8380000000000,0x9,0xd000000021c800000012,0x61000000005ec0006534,0x3400012a4000,0x417ba0703,0x84000000110b00008170,0x3af16b46129220000a10,0x800184400002688001a3,0xa8000000000000000000,0x192000000109c8000,0x9e30000000000000060a,0xda93800069a800000000,0x61a600003420000,0x102580000000000000,0x8be8000000088c20,0x5800000000005cf00000,0x63b60000000a87a73c,0x27e80000000096a0b,0x20000230000000000064,0x90a7c800013d8001049e,0x1ac0a9c5cc0000000000,0x0,0x2,0x9c000000000000000000,0x608800049f0000000,0x100d00,0x38c2265289710f1,0x9d000000009710000194,0x800000000000002aa399,0xb000000007159d900000,0x69a808b8000,0x10a8000153a3e4000000,0x10600001256c6b200060,0x5f1da800000008e20000,0x20d6000,0x45a40000001159000000,0x18de80008,0x5f00000000000000054c,0x0,0x128a00,0x240b5df853906c4,0x2c39b76694dbee962242,0x81620000000000618800,0x92789de69a0,0x7788000472e,0x68b,0x68f2601e000328726d80,0x83f8146a3400000000,0xa9e80000ec,0x11f1000000800010c,0x3a0580004868910c4ca2,0x1d000000000000000000,0x0,0x58bb29480,0x11eec19600000000000,0x1468000000,0x159a00028d800061e000,0x0,0x7ec0004948,0x114da43,0xe0000000213462e00029]))) else (if i<5 then (if i<4 then (natLimbs [0x30600000,0x0,0x119e0000000,0x498c0000240077800000,0x0,0x9f280000000001,0x1bf8000d7b000121a800,0x1,0xd71aa00018730000e798,0x12648000000,0x64,0x4045a90303cc00000000,0x224000000062faabc,0x18c88000000000,0x1929ba82000000000000,0xa9b000000000000000,0x218000000044d8000,0x451c0000000a2b000000,0x1e38000000690c0,0xd8ea9400047b8143c724,0x44e0000597,0xa00056b804d000095f00,0x106780000000,0x95482a614800002a8000,0x1c023d6000000000,0x25b80,0x1,0x89261ba0000001180000,0x123c800011580000005a,0x1600066da00000000000,0x1161e244000,0x35d8f50000000000000,0xa81800000000000,0x44a40000000,0x47c80000000000000,0x2c0000000000063,0xd20006ab999900008980,0x6bd91bc7ac0000000cd8,0x80000000000000000000,0xa628b9439e65483501,0x96000000000000000001,0x8af000185ae58c00049c,0xe00000000000001a53a8,0x3e00060c388280000002,0x5a8000000084f0000000,0x65700000000000623e00,0x0,0x68000000000,0xe03000000000002ac000,0x44,0x7600042e0818b5c6881c,0x7f6d7523bee3ec2781c6,0xe6f9a918001d780524da,0xc85c89ca000000000008,0x60841826867d000004c6,0x13629f800000067d,0xf4658000000045400000,0x1a1e285600000000000,0x6a76000,0x1fd4602574a75c00,0x1e75a5aa0,0x0,0xd80000000000000459,0x80006a38000000000000,0x476800000009d58,0x181a80000000000000,0x212c00,0x5a2d9930,0x42000000000018dca3b2,0x69ca0000000a92800,0x8c48000000000000024,0x6000255600000000000,0x0,0x19550000e7b49fb18,0x80000000000000000000,0x2eb95780000000000,0x46840000000832800,0x1083000098a80,0x11c8000000022e80006,0x9688a3222b91956a2000,0x60b986a80009c,0x2845da83c6979a8e4780,0x66be8e300011e60001,0x20d21cb13c82d568501d,0xc0000000000000113326,0xf20000000000000091b0,0x20e122b,0x8a09a9600071ef61d493,0x96a890218000d96c75b0,0xe6e5f485480000000000,0x9a60000000000610,0xf891800193225e618fe7,0x470bf60c996785c20000,0x0,0x66540000000000000000,0x0,0x169599000010df011d,0x1cb000000041ee000000,0x11648000000609f8e280,0x29a40000,0x1a900000000,0x679c000000000,0x9900002]) else (natLimbs [0x61fb9b2a074000000,0x191a80,0x1beca2a0c28,0x201000046b8988,0xe6060000000000000000,0x80c80010,0xfc091d9cd44660000680,0x1189000,0x55b0de0000000000,0x376600000009ac2,0x59a000064e9580000000,0xf000026af12cd9b5de,0xd80008f280018dc00000,0x67da0006236000485e,0x246,0x800000009e4800000000,0x2a8f2896,0x33e000000128b0000000,0x5d0187874804,0x900001fc800000000000,0x2394,0xa580000004002000000,0x69be000222200000,0x28e8000000411923d7,0xaa6000242200004dc000,0x527c6fe7be000000084,0x6d5ea0000000000204a9,0x57000013a00000000000,0x0,0x279594463,0x5a000000000000000000,0xa098001dcc0000000,0x9820000191000000,0x9fe37f252c01a0,0x28072b136c02ca270001,0x1250001a2e80018cba87,0xb9fec024000000000024,0x4000000000045229002,0x50083f458800000010c7,0xa93778245800000,0x9a200000,0x75e4000060ee25c82d,0x90e000015b632600004c,0x58ffc5d4000413a00000,0x10e0000000000000000,0x6378d4,0x8000000000000000019e,0x1262000000000000,0x0,0x65810ab828,0x6dc6800000325d200000,0x1a628,0xa1100000a38000000,0x4080019dd800000,0x610600000001e900000,0xaa900000000000,0x664a000000,0x2656000000000000,0x2317056000197bb,0x8fe00046660000000000,0x204e000000000,0x475200000000,0x459c00061a8,0x1934e26,0xbaae8000000000000000,0x27540002,0xa3c00049e80006544000,0x69288dd800000,0x40da00000018aca0e49,0xa0c67ea95b36d0c7ca0c,0x4a9c0005985a872a9,0x203c800000045df11e80,0x0,0x41a000000117e,0x80000000000983000002,0x38000000000000047cc0,0x28803023dd8a28000,0xa82a0a4218c74f0d7c2c,0x428b857295e2a3400000,0x2,0x5dd01d800099085a6261,0xa4920000000266a42f83,0x18000a2496e288e26e29,0xbc28e000000008630001,0x805800000028c4000000,0x15940000000683224b44,0x340000001a1b29d80000,0x17938ae1364a51,0x5e099365a0000000015,0x20001229e92ae234a780,0x63f39d003900000000,0x8e800028fe58,0xb9f662ca000000000000,0x19ba57b32330,0x19c38000000,0x108b794a00,0x1e840000000248a0,0x0,0x11a1800,0x115b800000000,0x108080000002])) else (if i<6 then (natLimbs [0x46d60000,0x0,0x45160000000000000000,0x8c6800000000000,0x1237688a8270001,0x1d880011270000000000,0x1a3fc9f8000000000000,0x1564800000000015c88,0x425e000,0x287600049fe00,0xe2a7a8000000649e0,0x1a8c470c,0x64d099c07ff996c53,0x1a0c0000000000000000,0x188847601e5e913a3c6,0x6e600000000006660211,0x800022126d4000617200,0x35bc00000000,0x48e600000000000308,0x21511ea0000000000,0x607e00066,0x4807380000000001956c,0x9f69c4000000045eba40,0x80000000000000000128,0x50000000000000000005,0x6ec97c000000014ba042,0x12a9d6d,0x998800009280f41e285,0x7600067d200381fd8ad2,0x2e293b41bd1de0000000,0xa010000000673600,0x1b0a0c51,0x4b0001a2e614a000620e,0x9580000000001a36800,0x67382424a,0x20000000000005500000,0x2a600000000000,0x2ac800080,0x2800000000008fb0359e,0x83e910d9880000004375,0x46f2563a1665f78b1c39,0xd9e1c4eb09f614e97a42,0x102ad6941887a9ef8432,0x9d6a59241da3a0000000,0x1126000102103db1e,0xa8000000000000000000,0x9bd80000000000,0x37520000001a095a4,0x60006368000000005d80,0x9aa0003,0x5e71448000a450000000,0x63100000000000000000,0x2458000000004e00000,0x8010001,0x656800056200011cf800,0x4806a86800000059,0x9fa6700019aa8001a250,0x0,0x454b95d0000000000114,0xaa06e00000008060000a,0x4782b6000202a0000000,0xa08000000000,0x1a72000000000,0x467400000000005,0x9815c7800043d03c0a2d,0x1903c5d800,0x1,0xf05a2e0004a82973e168,0x69001d600018d9800,0x269991d034600000,0x0,0x911677c0428000000,0x788000000000000009f,0x90001dd1005600029820,0x23a800056ce0000001,0x97028fa1e68aaa00046c,0xc0000000000000000000,0x0,0x48e0000426000,0x382168a0e800,0x46260000001a198001a,0x3b00011bbc4c20000000,0x9b3800000006f,0xc000000190c800198f00,0x28580000006,0xba1fa80000130000000,0x23aa07d004064d000000,0x0,0x0,0x10dbd98,0xc9258000000000022600,0x8d20000000000115f8,0x0,0x29e000613e00044de00,0x2a7d01180000af87306,0x32e89a9a480016408000,0x19cb7480000000000000,0x129d21141d7800000002,0xd78410000d7a27220000,0x104780000006966904,0x25f8000000000,0x182ac16c271a74a0,0x4082]) else (natLimbs [0x48419b9288025300,0x10a400000000,0x64d4000,0x22f7ea24a54000000000,0x3a200000000,0x4364000000109b6069,0xa64000000025ffd64000,0x876000000000,0x2482a1380000002,0x2f58cf00000004a5a000,0x0,0x10a6000000000000,0x1,0x85c00006310000000656,0x6000465c00023a50e587,0x66dd322d19e9a1da0000,0x55ee000,0x0,0x942800000000002,0x740000000000000009cc,0x5b6000000184a800,0x129ce9819ecb69183e80,0x0,0x364ba078000000,0x4552000681005142089f,0x1800000000000000001a,0x4c405b19a00000000066,0x0,0xa5e00022ac00042,0x6f08f0001e11800197c0,0xa5655ae000,0x2ce0000000000650559,0xe6a8b094e85a00000000,0x5946,0x1a34800124e800,0x9280001a6f000000000,0x980006440000635626ec,0xa9e000495792a80008e2,0x30c0000000a30800000,0x192000000,0x92e44bc0000001,0x82280019c0caa08f3800,0x2a4800000,0x11650,0x82000000000000000,0x140000000193,0xfe6d000000018bc00000,0x105e00000006972,0x14a21f30378000000080,0x2000420592d000000004,0x3aa7480018e3c0140000,0x1ea380018150000000,0x183d8813a1,0x9279105305901fc234fc,0x6b800000000000000000,0x1859800006b800,0x45,0x7a000244c00000000006,0x34c1f70000939e7a2000,0x6d06685e2000000000,0x35d000044080,0x68b29a280700000000,0x32c88cc59,0x71dd6142861000000000,0x415a2068,0x112300000000000000,0x487ca0d8000deb000000,0x1e392a3200015de0,0x1e02800000028ee,0x62a00000000000000,0x6a520b800108680,0x484800024a20000,0x196380000000000000,0x75dc00,0x325a2880019,0x7f02ec000297e000473a,0x644813e00000a6e4b,0x66824472000000000000,0x10a41fe0004,0x75183bc4fb13be280000])))) else 0
def zr10 (i : Nat) : Nat := if i<5 then (if i<2 then (if i<1 then (natLimbs [0xe1b6435c,0x68d0cce192431586010,0xba616c82c105570a6e14,0x3c26e04a909121178215,0x40d07bc0ed81cb03790,0x6a40cd018b82ee05900a,0xa81450261047208640fc,0x81dc036a06280b6814f0,0x25003d006080a1010801,0x6401500120001e65bf31,0xdf29ef94b7ca3be32dea,0x9ef54b7aa3bd32de196f,0x9535aa9af42cfa0e7953,0x3ca59e51cf21675533aa,0x59d51cea16710b3e878f,0x41c798e39931cc78e61c,0x72a6394f1ca38e43c720,0xe38c71ac98d63c6b0e35,0x531aa78d51c6a1e35071,0xa638c43c620e30c71cc7,0x6e60b721db58edac16d4,0x3b621dbd0ebe855f32af,0x21d790abc655d43aea15,0x74cab8875c42ae1957cc,0xa7e633e539f294f9467c,0x653e319ea9cf54a7aa33,0xd329e194f9925cc32e60,0x972a4b5925ac32d6096a,0xa4bd0a3e831e548f2947,0x9463c851e418eaa4754a,0x3aa31d428e2147d0e1e8,0x30f31872a4394e1ca30e,0x438720c38c61aa90d538,0x6a8c350e1a830d318621,0xc310618630f437fa13fc,0xc9fca8fe537f293f90df,0xc84fe327eaa3f54dfaa4,0xfd437ea13f4c9f886fc4,0x27e193f90dba86dc436f,0xb233d8d9ec4cf6167a1b,0x3d099e64ce436721338c,0x99a86cd4266993319198,0xc6cc626630b310d9884c,0xc3267b2afd897ec0bc62,0x5e302fd8d5ec4af61579,0x92bcc55ca6ae525728ab,0x8c95c62ad5356a92b545,0x5a64ad315631ab18958c,0x2ac32572a275513ec88f,0x6247b0a3d091e828e544,0x729239451c848e4146aa,0x235491aa28d4246a0a31,0x9118c48c61462123d0cf,0xe827f313f2a1f94cfca2,0x7e433f209f8c4faa87d5,0x33ea89f50cfa827d313e,0x219f104f8627f6337b11,0xbcc8dca66e5237219b8c,0x8daa66d5236a19b4c8d8,0xc66c6236219b0c8de644,0xf312729939489ca24e32,0x27189354c9aa44d51269,0x9134c498644c31272a0f,0x5507e842f41172a0b948,0x5ca22e4217208b5505aa,0x42d5116a10b50458842c,0x4117a187d043e621e540,0xf29879443c861e410f18,0x875503aa61d510ea1875,0x43a621c430e20870c43,0xe640e5307290390c1c64,0xd5306a90350c1a640c4,0x306190198b6acbb563da,0xb0ed5974ac9a561d2b06,0x998b2acb9564cab0e5d9,0x70ec98763c2b2e15930a,0xc78561c3315d592eac37,0x560bab1d9582ccc55564,0xaab1d5586acc54565a2b,0x2515868ac146629ab2cd,0x5926ac735619bb2c9d92,0x4acb256492b0c95824cc,0x515658ab24558e2ac315,0x6582b24158e0ac306627,0xab2bd591eac6f5617bb2,0x39d85cec0e46273b1b5d,0x81aec8c76363b0b254d9,0x2a2c46263b2add816aca,0xb4625bb2a9d8d4ec2a56,0x5523129d952ec897614b,0xb025d950ec8876142b2a,0x159108c487653bb21dd8,0xceec2776533b199988ca,0xca6563323119988aaca5,0x5602b31115948ac64561,0x23310d5946ac835611ab,0xd9884aca256412b089,0x9882aca15640ab185584,0x2cc4056502b18059442c,0xa0ffdfbf9fd0332cc320,0x94e5294243902328c220,0x841535495050d404c930,0x4811010c400c83008010]) else (natLimbs [0xc12a7e14,0xc86a51f41070a4ffcad,0x40b951d89502e575650b,0x9456b02e517ff60c0b94,0x9fe981403858bf1c7e09,0xb9fdcb0b172b5ffc80a1,0xa917a803852abf92a1a9,0x3fc410b21212c7e3421,0x64242595c30e142afe82,0x82549bffef1c588c2c2f,0xa8b93d9fae1cb172b9fa,0xd050d482fa88c292da8f,0x93efc580d3482b067c9c,0xb6d1e4e27eb0143482f4,0x40e3ca8a38cf27286a37,0x295bf80d04a4bcf61d9f,0x8594c2c3941706439416,0xd8dc9d2fac066a41fc31,0x3372a28ebb9396da2e5,0xbbfb2435207f81800a0,0x252c7e3d001404a594e3,0x39416da5c9d47c2c246,0xa4aff528048d4a8e2363,0xc3d085211c5d1041c1d8,0x4c140731e0794050e0c8,0x6f40a0f4441509023434,0x1443e0804c1200001036,0xb4180e0d00283210089,0xa4220a1f89542c8405c,0x200647a4320925c33010,0x340007800060d410c00,0x5020090440f80c0a810,0xb032078150741103416,0x68f311dbe39ec7058db,0xf1ab2339464e8c2917ae,0x2e0c5948ab714ea288c4,0xec8969124a22f4426880,0x50f321d3437e868d0c42,0x16d42b7852509b611d42,0x383b306860b3c12c821,0x3038e05f408480910035,0xfe63f897e9efc59f6c3e,0x9e7ce6f8e1f023dcc7b2,0xef565e903cf37990f2a9,0xe423c5e7864f015defbb,0xb2770ced71da0bb1975d,0xceafdd493a637468e859,0xce9b9a472d6e509c8c38,0xfe71bae2e1c42b858705,0x4e02dbe837a66ef0dd29,0xb8e36e86d66d9fdb1fb6,0x126bb4d6b5ac0355d6a5,0x8d409a65b49568e2d139,0xa0e33fe678ace619b2b3,0x446622cb8995e329764e,0x6c939913b2016394c649,0x8b0b1376208c34d84b30,0x656072c0397f2afbd5f2,0xcbdb57a22f135dbcbabd,0x73dae415c16b7816d9ad,0x8e5ac8b4e968aace8597,0x6b24d6332c3e580eaf5d,0x5cdab70567eac3156baa,0xa154f6a93150e29ef538,0xaa69d4bd294c523aa3cd,0x462a88850b4a0693f6a7,0xad4f009d3d396a70b4dc,0x9ac533ea63f4c2497a5,0x2e225964ace94d9282a4,0xd5492a9179210a3f1479,0x8e611afa33946288ba5,0x15ca29244d088ed10221,0xca433e85d10a4a11f41c,0x88295033a03c40107f48,0xfd61f853ebc7cd0f8d1e,0xef3d727a18f2a9e173bb,0x676ccec21d573a7c7474,0xe779cbc394471e4e291c,0x1537ea6f1cdd71b8036b,0x26c90d819ace354e6a14,0xd2b9a1f33f26720cce19,0x5f3276640cc68989630d,0xe60f4c0c97e02f705e50,0xbb397352e065b40b4f96,0x7b2c925854af515b42b1,0x5548a8e14dc294051cc,0xa22941827ee4f049c813,0x6f26744c2896f12b2251,0x449b0921122423f24748,0x8d9118c22ce452889691,0xe21c842dc84b9066208,0xe40747f90fbc1f0c3d90,0x7a18f201dfe3b7875e8e,0x9b1cf4395c71b8e161be,0xe37386d20d851acc351c,0x68d0cf919a432cc6430c,0x66187a30545fa0bd3176,0xa2df85a90b25160e2b70,0x5560a7c14bc290050b89,0xe5136626504b88950125,0xe243847688cd11542224,0x4338844103c1ff03ee07,0xbd0f341df43a987290e0])) else (if i<3 then (natLimbs [0x8f3fefb2,0x49202779bec10169f3f,0x1984820175de3e6d9986,0xa0633cff357944815ff,0xc9ca23affd6e511acffe,0xf84802ab8ff9ccd00577,0xeff3090802cbe36fcd59,0x116dffdcc2340165fcf7,0x791de7440185ff67337c,0xa82db9f909f30c04018,0xdfbfcc2a40161cff6168,0x8aacfd7be1200b0fecfa,0x3fe15005cbff588a2347,0x1958919a7ff756412459,0xbfb7c240161cf9f20029,0xbe3f72400aaf8f865200,0x597ffe3bc24800b4fffa,0x73c032002e7d6ff8b601,0xaf7bf6fc4031ef7ede98,0x61e2f662005977bfe1d,0xe18280bcbfe7ce778182,0x178ff223300480009c6,0x7cf8800b37f02389000,0x12d7e2639140004cb3e7,0xc800a57b6ded8062bedb,0x7b00c8f0fa80119c9d81,0x26a7fde18105573fbff6,0x1804165f177e6d4082ea,0x78c9f2004176e3e8b672,0x400209e5ffb93fec3050,0x5d7feca810554d6e7e80,0x20ba9afde1810597a812,0x61fd5022353fcb5a0105,0xacfffe38cf0841f7c407,0xbcfd6710153f7fc7840b,0x3f7e73c36aa10183be2d,0x205efe26ca0249559c62,0x63ffdb03018adfbbe2e2,0x61f9efa680628b8cac9,0xc537fffea4ca8a2cbff,0x5d840527f67101461fc4,0x4d0009577aff3e61aa05,0xb7fb7a4014eeb1ed8900,0x12ce7bc24200b0ffbf5f,0xb7aa9005e6ff8b50181f,0xfe542ee9005e7fff76f1,0x4015ddb7feef0c0102f6,0xeff8b90197fbe9f00d11,0x636efea40599fff923b2,0x288babfdbd200a8f5b9a,0xa878f0a620492971f5,0xb2000259ff7fd6520056,0x3ebd44c80012f7f5c054,0x947ef8be0167ffef5,0xe10015c7ffef5e080166,0xfe52c38249b6ffdf61a8,0xba7ea8124092abfb66,0x4d02c22f3fff148f0208,0xb8e3ffe420864108c8e7,0xfdf824a5108c07ef9840,0x933fe5b2000256fc6a,0x3000124edd81053bf893,0x200082646986db5020c,0x3a7e08507fef215b601,0x2d3fe1a70c112c3c34e5,0x4082dbc0d3c2082dbcb5,0x64912b77fe0820fceaec,0x82b2f5570a04fd40cb4,0x24978c0b5c2b2381dc28,0x4beb2d3520c312a6e545,0x5977272b59b9397a89c2,0x84bea0692124fe130293,0x856470b38515df2e70b1,0x72c0faa2e51bff52486a,0x42efd24848493fffcb81,0x60b0b0fff3ce0582c2c3,0xfc78f824250a6e52638e,0xdfc2880ca6e524185372,0x9631d1f859bc747e1412,0x87172931cf4fe15050e2,0xe52406717293b406e51b,0xeb0104d491ea90ebfc38,0xc615b941b1437283b422,0xe513f0b0c10d4a0ac1c7,0x9497c429172b31d12e50,0x6ff210b172bb0d51729b,0xffda80b94bdf61c1f863,0xbc70fc25f4f07e136d80,0xb942fe3e160200d4b3fd,0x8818172b9fe164066a4d,0x1d42e50a3e165435247f,0x88a05435287e34a05435,0x28a3997272de8aca157d,0xa11a90bf78a21412a5d,0xfff7a31c5656560e5ca1,0xc71c3f85a3ce1fc293c7,0xfe14ce387f0a435d3f8,0x510758b9499e3a7e0b4f,0x1d3f0513e74fc14339dd,0xe11809ef70f47378e9f8,0x28b8c1fc2dd383f84b26,0x3a7f0b7503f84eff2182,0x1a927fde193f0637e2cf]) else (if i<4 then (natLimbs [0x516dfcc2,0x314557fce3bdb080b06f,0x98f10220224dbe6150a2,0xa5f399d401104934f724,0xd8405667f93610156f88,0xe820012aef5ff66760a0,0x5c7ef48028be3f734015,0x5f309088a87f43f12582,0x932e611a22a3ffc0ef7,0x4802c5ddf311100224db,0xe615222a1fd7d4011209,0x2cfedbdc80b3e7ef4802,0x91eb9a67420004d1e3b9,0x91900013078ee660c000,0x4c1fe38048d35fc20247,0x9afa90123aff38902000,0x4b3ffecfe064005971f8,0x4480160f9c5b3a100026,0xad998ec8c80009d79ef3,0xc6726400bb71e301232c,0xc75848e2abf0c447bbd,0xff0fe18280b86f9cce04,0x42001387f91dc0120002,0x6dfffbf8b98b8800c371,0xbae86ae120002817fbca,0xff262005c7f9fbe59720,0x2dae73e7c2c32400c2f,0x39ff52e99002e9f1d359,0x1c90a3d473580580934f,0x77f64c7280b578a3a684,0x53093567c7b512c04967,0x3f4e0931810019ae57f2,0x2908001343f80658445b,0x7f83b4000b1bd7c00a7f,0x4f3e0035ff3cdc00c0ff,0x30b0002c7efe1e78087b,0xfa79b801a7ffdbc7c00d,0xbf932c0002cbfc30d800,0xade3e804dfff76101413,0xfface202abfe66060405,0x91cfb6b4202dbff4308c,0x405bbdfb6c80492ec8be,0x3270fce6bbe660602065,0x7fe8615080b6f273ca58,0x1114627fcebb0629b7fe,0xbb080a8f43226a73d591,0x40fdd65091c3f7f4c242,0x16f7d331a809a37fae7,0x394248bc3de44d78f9a7,0xcc30100c27bf7040049d,0xd9fd8900128fff7bcc88,0xe8d3b7ab200b8ffc266,0x11a00b83dfcedfd1005b,0xb7cef42480099769fd36,0x661802064ff77bc4c80e,0x33f7d1d402a2313ffbef,0x440151f5ffbd200a97a9,0x88123eeb9ad900012ef3,0xf599002a3ff39edd2400,0x5a7ffe6df1900161bbea,0xd8065ebc2002a1ff56a1,0x12cf59d227bb6ffdd,0xbb050179ffb6e3048aef,0xf6edb812116debc208a4,0x47fd96840125efafb468,0x24abfe7c800a0f6b920,0x554fb3200533d4e0144,0x83ff5e810527ff760414,0x5ff3fd2c90082d3ff3f4,0xec30082d8b3b436a0418,0x1fbd78010567f9fb6fa0,0x20b07cfb60200897773e,0x7dd2cc00430b9fb4b0a0,0x8971fb4b2a04169fbc72,0x12b3f7af404159ff83,0xc8949ff9f008280ffd7,0xa041507febb020aaffac,0x9964005a7ecac9962003,0xbffc99640057be8e232,0x68c97b71f96140d0226,0xc1c7d6a00c0896275279,0x5d248dfbf1f0022fdf9,0xdc00b379cac000b0de70,0xb0202c37e06d01515bff,0xe1f003cedfbf1d0020df,0x9f3b881856fdf87c010e,0xc65cc8467dc7d6140d80,0x899b8f8f40188937cff8,0x999756045efff7e3e003,0xfff7e06c00567f93fc0,0xb800b37fc01a6988297b,0xf600ca5220a6016caf26,0x54be00cd31052abe053c,0xd84cb27fa1ece0c91bf9,0xecd83246ead8c8c5cfce,0x6c202b0eff784880b0fb,0xf9818101647bf35a1456,0x7dfcc2310166fb0147e4,0x8020138e794e4d042c2f,0xf9acff303010303ffcc2,0xa1015dff7839fec03101,0x807bf39b080ac383fbc2,0x4405d3d588323a9ece0c]) else 0x59fbb080a6f8fd9c40547fdbe60605161fdf3df9aa8))) else 0
def zi10 (i : Nat) : Nat := if i<7 then (if i<3 then (if i<1 then (natLimbs [0x42ca5438,0xd97321f20d0001aa343b,0xc67bb8a6a15000327028,0xfe5b70000e7ef8a357a0,0x3fb000143843f653a,0x516c0008216df0000000,0x1cf2137a0ce8ebc0,0x884e110f032a810000,0x9280000000134b000,0x32f8cf0800000,0x42c605500029c7e,0x7fba78c15f1360001e58,0x366,0xa0002c194db8000ca300,0x81280000001,0x64900032ff1b0c000000,0x30a97b1c00000,0xc8baea714e54c60,0x1731f200005e50000000,0x47ec8960000000c96256,0xd3a55684cf663db15040,0x9aeed362f25d3f10f6,0x113ccf321b0597e03000,0x30ca8ce800000,0x31d3da635e600650240,0x66400019409550000000,0xf2c330c0003ac50003d1,0x6000000010f359000000,0x2b005176150000,0x21a05cd1710b3e642000,0x31a7ce44000000301686,0x38562829b243c055352d,0x1192b612e413a8c423f8,0xd6e4333c78c00097f30b,0x516cd5bb8e36d328cf73,0xf6b6c0636ceec0000490,0x9f592c00000000005b2,0x15d044a800087bc626a7,0x74a483605237c4800005,0x14ca52000352499e5279,0x196ee9d8ca7a05000358,0x8ab40006e2c9aec1b40,0xfab12950b3b,0x26a00035a33470eafb81,0xe023c9f04804d5800000,0x3489d48ca887528000d,0x6cc9b40d0845c85f407,0x30f75b800055c840,0x277a80000002345f50be,0x9198866a40c3a07bca10,0x8290200000141,0x800006080964c1c78330,0x810d12a438a006c78b0,0x30484200022a00080,0x3c50a00580800a2819,0x31c0c309000838602080,0x5380808200380800210,0x9040e388080200181380,0x4110181448b0f8038022,0x9074a1411302ac0000,0x804081082c082160441a,0xc8a0a00084b65470,0x6022820b00909050a004,0x27001cc1504040040410,0x38a000c2001800600861,0x42a90040805020000302,0x1840514142933c040990,0xa2030104080023a10f00,0x110834180040c21,0x9021443b02340832c080,0xc1e140810c145a40220,0x6051400e850a5448b000,0x40031620483041400d06,0x80b1c04010061c1000,0x26c0800f200981200100,0xa045901220203001c10,0x20411d0244388020cc,0x2b0400a00000408b0a10,0x8000c041800008101480,0x48850c0c5810a0899338,0x8858a000c21108244000,0x201101c2800000300,0x52010e6018e163c11,0x60230001144010000400,0x8a0e0c70206480010200,0x300044050000016063,0xc0011a08000000008400,0x50c021c00332001860,0x24603042c0050400003,0x95000004001000090,0x126141800c0010012181,0x801808002020010e0008,0x8426080070444083040,0x104001480c04300003a,0x4c083002800300200010,0xe180020c001830008011,0x240058000b0308001080,0xa0830303003048006081,0x83100400802100110808,0x6000c2810210b00063,0x1830048285140000e08,0x102020a2000506081800,0xe0800682041c100]) else (if i<2 then (natLimbs [0xb36540d3,0xeca0000e3bd324000059,0x866ad11a978615416a06,0x2000151e0a07e2a0001,0x90b42aa68c943d3a5801,0x16dd00031cfe1455a600,0x12dec150000bb0c0000,0x1d9816fc000,0xd6c0009b6400066091e,0x54b5840fd5142f30001d,0xac88322c500016137a4f,0xd28933f6600288000000,0xf72d3380000000aa,0xa156a000249b00000005,0x4f0e1ad29c00047dc000,0xa724000000000087a749,0x5b0f4216d3c400000000,0xede6d10001164889f,0x16217d70fae80307c92c,0x9430cd383fcd4d831e05,0x5c490e9973e1c3fbe828,0x66c000d00e3b0c10de02,0x9a6f38a35b750deba362,0xedaf0000b7f36d4ce6cc,0x8940dd03c90872e50001,0x604c185d2df7bb29d763,0x4d6400031a8000000016,0x6fdaa000000000022310,0x44800058a46ae345d022,0x5492c0000057b4fbf30,0x54b08000185917a9958c,0x412f1e0c302c3c6930e8,0x2daf40346fb6416353c,0x940000000,0x325b42911c298f4000c,0x2b24dc0000000129853e,0x84059cece69d8e41bc61,0xc48a02f714995ba42862,0xb8971635c842fc888537,0x3c676a71584159e45e84,0x92a136131284ff625d58,0xf4d1fb8000049b5e195,0x1844cb53b914216229a2,0x90c400019944e6000000,0x6babe48ed280,0x1bca00000008d1c,0x27d0000000aa1b4ab4f1,0x40000000000000003f9a,0x721386414aeba65c0005,0x5ba5f2075c05e8202b26,0x487364f054d0d61a0400,0x884bd7243119a497310,0x2e0002ac7b2381890e2c,0x369bb38a620809641461,0x310d8c772242f3e44d00,0x87901a000002c64,0x9dc000d8d400067a1b48,0x4c4f569000128e0001c1,0x2124764852a42bf00035,0xcf00033b600000009033,0x137a5ed37c11c000000,0x1122cbd8bc6000002967,0x6c00049c719ac38bb0c0,0xba7c8dd54800000033a0,0xc9b813c8c8c143c2f000,0xea3916ad4f531689103,0x640000e8aa6180000000,0xa33a9aa9d13090afd3f,0xc00086600000000d836c,0x1c00005f40004dde5010,0x9ded4c9a459744000,0x5ae8def52fc000c02400,0x2304d3dc065bb162,0x9c000306849d507388ce,0xa778dd43dd876f239cee,0x11a2850000032ba17000,0x335fdb6814400000000,0x36570000c90d9b92d1,0xd8f91fe0000585d1150a,0x70000c0d4380000cbb65,0xbdc01b44e849c0000000,0xcbcc0a00001749429d68,0x4d9f54516d5d868000cf,0x58000d430000409b5ea9,0x9642b5e374436814a36f,0x9832ecc0000000810400,0x259c99ac000db304,0xd813163da056647226a0,0xc860000000478209086c,0x80000002468afe815a00,0x938bc10003516b,0x618000000141975f1a87,0x82b40000000d4806784d,0x5b773b8ada770a800000,0x7a70000000000089bc,0x5e72027497000000071f,0x497146340000000c7800,0x115e0,0x30a5000322a0000000,0x5a1d340ba6c000000129,0x5014000170400000000,0x2050000112e0000,0x12086ca4000d5c]) else (natLimbs [0x4850000824400072,0xac0000000000530c2e00,0x2a709a5565f4166b93,0x56480000002197b74c00,0xf00947b09a10bf635f5,0x4a00020e600000000002,0xb140002af800002970d6,0x82fa0000000d8e804e6b,0x3c000d28d3b3c4874d70,0x16961b3c0008e9d0db,0xf7e3a542b222854213a0,0xc8c06ca93a6b8041a3a3,0x3e110a12c08f617e0003,0xaa5d2f36b7b0ec1e6000,0x47cd6a0135000055,0x45ea0000000036b40000,0x2e61d9150ea0000000,0x3f9b6be4c1cc6c00,0xaf23d8000002509841,0x35047b1a30000000d751,0x67212b22200000287abb,0x80000000d68f79400042,0x7440e8b65ca3522e3cb0,0x4ca2990002c82d270000,0x845b2ba305e19,0xc661f0768fb218b47fd0,0xc180800005affc6c6e1f,0xe4bd3eb3aa8f1c1fc000,0x3c9e98a8e4900014b1ab,0xbd05d565f15d95d2ea81,0x489c0100000009b836d0,0xa8dbd87d7cc000b535c4,0xf46e80000000000031d3,0xfa092800064f054b9937,0xeaa0003130d88b335000,0x297c6f5129ec9683629a,0x4b653f2880ed4ebb2c70,0xcf88db90000000,0x2c7ed58c000d1cce3,0x1000226c1b26e8fc015a,0x99000000000000005028,0x801c0000000286000,0x2e1c000356f56e049840,0x6c000000000093f94bb0,0x303d00004140000a9f,0xc5b4000523e6d3000339,0xd07b91f5ae63035b7866,0xe10002ede0000a304e93,0x9b0000680f5fb4a8777,0xb232d66b02ba8dd1dfc4,0xbce3b1b1a5671b600000,0x33c85883b4b,0x53866588f736ac10b152,0x143c79aa37f859663654,0xdb00039c412dbb6f014f,0x3000002c107a80000dc,0xd3660002e0f83dc43455,0xe653501b132f0000000f,0x5040000003d35053dd90,0x120693b000069d800,0x14177a34418eb2c0,0x5570000268ede0bb7c,0x6928334f4ec000000,0x67853640814264ac173,0x441b7c4602d400003c90,0x2ebe19c44119ac436a,0x5564dbdf88c00,0x32360001d,0xf90000e4cc0075a00003,0x4eb2a9c0000000000000,0x3504000048e4c6b34354,0x2f108c923ea154540000,0x3aa2b8812df0000000,0xc63e179af1543fd7d352,0x70001528823cd8f00002,0x8ffaa618500000000000,0x15c60000070981,0x9ed753a1a9c0000000e7,0xe80006c051b10000000d,0x7e028b0003ab74530000,0x22e7f2bd1d6000253,0x4991c0000000000b5572,0xabca6dc040ace4ef0003,0x9ae64800089ec000886,0x4400cb8e26070c00093,0x4c000000135e8a0b4009,0x569b0ed8340004b57d96,0x3141faf6c38000302,0x1000000029b89a700000,0x17800007154517c5fe,0x553b4f06080003ea5c67,0x40000000349c6b800085,0x83339000000000035fa0,0x219f0000000734d0be,0xd13c5c7000000011b031,0xc0000000000000000000,0x111f05380000000,0x67d00019e10000000000,0x1af7000000000,0xd77515697623090,0x125f000000045e0000,0x4188039fb5131904d311]))) else (if i<5 then (if i<4 then (natLimbs [0x2d00004c,0xe0dd25cdc885ea4c9810,0x8c03c0005a2844144ee,0x6748c565f75af648a84f,0x9ab17a491c40001ca7a3,0x7d4e0c35402fd7913e5b,0x53c993404a5ca0f3d44b,0xd67e2e35ad4a19b69400,0x54453d235f400093d02,0x11cfaee2b000018ceae0,0xf818892fb7257896b,0xed1f052d07e4e2545a5a,0xa26186c5742a0000de3c,0xf8c0008a9c0004ed318a,0xed44000682c581e94000,0x665944c00000002a142,0x500000000000000f22e,0xb9d01ac9800000000933,0x6df3440b58a4ab8000b7,0xea2380000000b7340003,0x608000d1bc67c8788000,0x1241c45045de0571d,0x109653584622e85f2040,0x46f400017595eed027,0x49f0001e5bc5c80009af,0xabc8798c000d9dbc7b98,0x423e8bb4e2033a52257a,0xefe5aa89f80008258000,0x1a64000000247e000230,0x71ad86cdfab9e2ec8ad5,0x49c51800048954650001,0x47037495488be4000d8f,0xd2662424027e66c000f8,0x60000aa34533a6e86dcd,0x4ac0000002df72628000,0xa4fa4c0001d8bd20800,0x3830000a,0x1b3732513000354f041e,0x6a200039440000387798,0x303819a70da856ce9f06,0xb4000000054d0001abd0,0x290600023d5caa051d,0x2ee0003b55000267,0xa1471518751a6a64e40e,0xb3c03631100000000000,0xafb00015680003ac0000,0xd6a40008ad1ed600,0x7ee90ead556000016738,0xb0c9760003ced0000000,0x81000000000a9,0x1e9fa689894187842825,0xfdce100c600014d00002,0x1681828060a766512000,0x15318720000d74e810ad,0x24961495855f8df033f4,0x3200008f796c41020000,0x253c0eaaf1d76c00,0x12b6da400026a90001c,0xecd8c252a000000093db,0x6404adf0d90000000915,0xbd8a8b6813d17e400009,0x1d272a805b024e54cb1d,0x5dc5ec379ca09c71c344,0x12ab49ad7b606703a0d9,0xec05e0ec6acf496d1422,0x8a4a624c800000008e05,0x64e953042b13763d4000,0x15b627ed16700012350b,0x3700b00030c900001fa0,0x10cb589000097bf15f,0x1154000d991634000000,0x3d5600024,0x431094190537c0006bc0,0x4e003c3ab1a392db5,0xcda3178c0000001ca4b9,0x1c4f5000123090813140,0x11b39a5c0000000000,0xeb90000000206717,0x457c5e330692ba200000,0x18678e0cf300003479,0xeb6e8f5e040003d25839,0xc00030a70f933d0000ee,0xe800000020cd00000008,0x978ed5000000000001d9,0x65028dda8de9853a430,0xb0000af6000000000000,0x0,0x34c0000b76c000000,0xad9820fe88e1bc9b,0x78e12895400000003b20,0x5ac0008950000000333b,0x1d4000904e00e3b7400,0xd693c444b7793b85841,0xa9d6f80005850000ad6c,0x107fbb2bb92000,0x78bc000854400000,0x9d6000000000010fb0,0x227a8ed55fb0000000,0x6f0c0004abf64a05739c,0xf000008b92c0e427a58a,0xe8838c830001d2c1348,0x4d040006bd71f6a01,0x6424c11a34d13a800000]) else (natLimbs [0x61800038,0x9f1690001447db2c0005,0xa68000052653fd6b6069,0x1b6c00067b4000864c07,0x790d64bd00035cb00036,0xb2ec2838e17fc0000000,0x68d0fb6426d99bbbd28a,0xba95d0720c09ae40c5d8,0x6f330060a6b84b90000c,0x93b4183cb24000,0x24930001e0141e400,0xc2c80,0x8a03b67000000040c8,0x62b0000000000105fd1a,0x400000025ce107b36cf9,0x100000001e32181c0008,0x98c000d77800000021ec,0x8bc000006946850e6230,0x34fc99e3b69f12695b14,0x8500333550001555d2bc,0x825c000cb2,0xe10c0000a904fa6416d6,0x8aec64c9be41c1200008,0x734000d4bd13184136a7,0xdb3bdeb69019d8c19230,0x754000000000,0x3e810003a320001,0x42e81e2df50003439452,0x1b099e400,0x4f887869be443fb100,0x8fa86c0000043b,0x3146ada4c63242000004,0xfcee91960baab7000002,0xd74da0000797400056c8,0x3cac7e4000d2f962c0b9,0x8000d89c0000a0c000d1,0xab37d0000000cb875bc5,0x63510e000055b0000000,0x8d2339908fc2a5d2859d,0x700004f2fac4000b86c3,0xe421289ac8ca00000000,0x12d1eb1a7c000000,0x15b500010f44c,0x95ddd00024b40ef4000b,0x918670cd3cb0fcefb100,0x93f4000504800094241d,0x8eae4000885400030940,0x21b057c121f0000,0x2510000427000246bb4b,0xe988d2cc000410b1b800,0x100a8ab0000d5595190,0xae6582caa8000ee8503b,0x6aab16f0000000c1d000,0x3649c43db1f4,0x3a52180eb541c08216ad,0x361a08276551a11dcdc,0x6ad0818fb098748327c7,0x244f32b64462cf3b984d,0x62c89e6bf0d89d1f6e21,0x2a6d13ec6d2890345,0x4000266dd4bb2fd491b0,0x4937c80006c033ff9b2b,0x4575b7c000da23505492,0x5599000000000000000a,0x590f300032ef00000004,0xa820d7000211c0000000,0x2652000000000002d,0xcf968000d6d0000cc340,0x14ec000f7b25ac0001,0x60e00021870001b086e5,0xc00000004940000000c1,0xa90f00001dd84704e878,0xcd80000f340000d44000,0x257d5146ed0000000,0x946e80a98755a73998c,0x54cdc0004ea44440002,0x50ad20c00000035ae000,0x3e7d0003a602834000f5,0x8d4e386d236b00000000,0x0,0x2273790c00000009f,0x839880000002a98d35a3,0xa3000168f5508000c043,0x2dbcb6000000014e500b,0x8e7b05b2a,0x24000ec9c00000000007,0x2945df92b800012dc691,0xb1a1a38000230a073800,0x636c1348947852104,0xb8000000000000006f55,0xe2cb83a6c51441181964,0x53ee00000000e9857047,0xb4000000005803845b04,0xd2a49d170f66f19189b2,0x14e7746b5ebafdd08,0x827b008a585c00000014,0xa5ec4e89376eb51f0000,0x10350661a0,0xc00000000009a844fc00,0x10740008f9c0001,0x8ec000000000000022f2,0x266c0000000000120,0x1bb0431f421f22311994])) else (if i<6 then (natLimbs [0x57600001,0xac422400046f80000003,0x3d1000000087c0b6e000,0x2ab4c134000c37400007,0x73e058e7c0000000a669,0x2e9644839000015d4000,0xcc800008b0000000210,0x60000000378a97e00000,0xc54000028200001006,0xe146b5c88ad40d29f138,0x80000000554882c00000,0x1a79600161805a0,0x23b58fc38c0005587109,0x899e1471975e2d86ef5c,0x2000337900a800000016,0x280000000087637ab5ec,0x3600008d8121eec2,0xc092a09066800000008c,0xab59e00021235630bc00,0x153847c40770ab,0x13724bc626,0x5576622fd9fc58471dd2,0xa4d31c56543b8ca677f4,0x6b404b65500fdc000d01,0xa320000281347522fb00,0x20ff54c1edbb8fc0000,0x828000f0b42b1,0x89e3db1b28404411829d,0x3400f24cf7900f200000,0x90bc0000001aacd221,0x51a00000000002294f4a,0x400098cc0009aa80b460,0xaed3990a000000000000,0x8e200004d84000,0x626c0cf524ac3e000301,0xa0000c1bd278000c4a40,0x6039f30001c480000,0x5abc26b01301da0f4,0xc0000000a25000257c00,0x10f855cd45e4c2123e0,0x23df00000000003677,0x5088000eb30000000000,0x80c48cc42f45088e3f3,0x960000245c2cd474ed70,0xc3a601cd06a1f4000,0x594a9fc4e4000182703,0xf112b00000000f10df6c,0x88b47605dc0009969b8c,0x4ff8000a07523c8d7400,0x4d5d537c649ddfc2e00,0x19e6437daf34528,0x2b47000,0x2e9e000000000,0xc6980005814000b,0xa18000027123b54b4b95,0x820e5439a4c000104025,0x20001ad895122fc58780,0x8ac800057221051638,0x2f44342ae98647667000,0x2cf09120000000000000,0x32b823000000026310,0x10de4f5d3f1a2681f1,0xf4c697089723544b3207,0x10e186b34a9aa80c6a82,0x74cf822bd151ee229368,0xd210ba048c4bd5871976,0xa583000024ff89400000,0x2ce6306800038749e58,0xfd400007f63b10000000,0x5a95d4358c9e1713e617,0x50000011575f0bb97d84,0x7900002690b48000555e,0xebb571132165dc000182,0x63f31329264fae2b9a11,0x9e0e583d8b5315ac0008,0x6bf4cc312c000121eda1,0x8700589000000,0x14c000000,0x168b51700000001,0x72cbb1e8e50cb23a8d4,0xddf4e6479ebee3f155d6,0x9400000000004dec000f,0x7c59030000000030b587,0x384000043506018237c0,0xf000347a0001a5300000,0x3,0x36300000003972654000,0x16d60000415d7a000000,0xaac8000b,0x96412514191030002094,0xa88000932400010f82a,0x9000000006fc0000000c,0xe70003bf8cd9c9ea0000,0x1abd49607df7ec481a8a,0xc3a8f5c4093a67c000ba,0xe800087a1bbcd29259dc,0x37262dc7572c4964c3e6,0x31298e00000000a7,0x1c6e6ed258bc0004f000,0x501255db1d3,0x437c455b690000000000,0xde60d300000001a0751,0x4b1c500011de1ab40004]) else (natLimbs [0x7b63,0xa030001529ee451ca000,0x3c4d0003397b2,0x7c000f1c4000c0780000,0x9fe1190002612188f5e2,0x51613a10001d38442b24,0xb998b0b6077730600000,0x4b2000078c0000f59f,0x37007180000000000000,0x31e7708e3ad000000000,0x2ab4c470,0x24a2,0x89369fd3ad000227d400,0x4de00000000000e7734,0x6e000203e517c0000001,0x16600025d50000000000,0x2538ce885e90000000c8,0x1c0008db499eb23d57f2,0x7dc000cd0a0450002322,0x76a0000987f17c19d400,0x965400006d75400a4ae,0x2484fc000000000081eb,0x65c40cc81a00000000a4,0x440b872c0000000000c4,0x45c1645b800000000000,0x3da2c864302d2d6200,0x292ddd7ccb0000916746,0x4159213300000004a8c9,0xfc605c0000003c9c0000,0x65e434821051270519a4,0x1cc0e524770eadcbdb5,0xd89432d000122d5,0x93282100006119560000,0x1a948f04000d773eb,0xc00034994b4f5c0daac0,0xf4165136b8,0x860a240009234117000,0x1385112b20400036434a,0x236610000000cefc0009,0xac117b0000de80000000,0x98800,0x54803bc81b8000ce080,0xcaf80004ddaa3b44e4,0x42791b69724000089,0xa0ba82e438c00016378d,0x423b9cd6400053100000,0xfc152c00033650002d4b,0x41f000000000019b,0x9d6c4000d8f250217f85,0x7e8b41098cdfa0ccd98d,0x694d1c51d0713937f630,0xd0f582de3f4d82e29a4c,0xc560f000113788a72fe0,0x3e4000032e2,0xd9f8393000000,0x7e12094baf39cd1d61,0x95e1383ac45d80000003,0x16cc8d00008aec00058e,0x40d1559ae9950cc65568,0x28000000000000000004,0x2540000003014557a686,0x20aed1b4000108e46,0x300011a1d1fca5f00000,0x1317643a])))) else 0
def zr11 (i : Nat) : Nat := if i<1 then (natLimbs [0xc0070019800,0xef500420067400e8019c,0x77001df20084007001,0x9f800efc80210032801d,0x40085a00840077200860,0x39e80200060019e0038,0x77800e001c1c0f0504,0x100c0482c0100038180,0x80302f6b99bbd2e5b077,0x4b1542752a8e41de0e16,0x82f9549a431d4c052220,0xc4440f0068199661904a,0x7294a121c81194611042,0xa9aa4a8286a02649824,0x880862006418040087f]) else 0
def zi11 (i : Nat) : Nat := if i<2 then (if i<1 then (natLimbs [0x6749721,0x41a3ef9a5c8d40213249,0x3b323f82bba6269953ba,0x5a9044c0006092c6c5fc,0x33035eb90a9879800669,0x4ba17d11a96b599a4358,0x467476a43de14a0a197c,0x36766854e9c055e7b2b2,0xc8c80000024a2438409b,0x189668b9cbec70000928,0x5ea589650b16b9c30000,0x2374c4660e13e65ec000,0x37df33206ea7f6936f8,0x1c0944010a9791000633,0x800607c15e2821504e74,0xd281231764e5c0852610,0xd04bf143ec643cba520e,0xa7564601916d544e3888,0x847c67e87c8326c5f682,0x1f9a4ad0e0c942496952,0x82e95343858fa84b5575,0x24648b1841ad127f89ef,0xc6697170000637ec0e9a,0xdbaa0208664d80022516,0x63128318000a3c270c50,0x550994b30bff65e9f486,0xe212c9e498aee5788975,0x140469a27a7578a14450,0x17750a2d81865cd8e851,0x795059444034a6d0cf3b,0xd80000072b5c8589697c,0xa1a0b19859314ec099b3,0xc9818b6c180043b80075,0xbd91cca1a35a6885aafc,0x63bc5154f5cf0ba5ba5e,0x402818ba0dace9bf8790,0x10927b8077a242af48a7,0x9b3740000a4a71e0d000,0x5c5823fcea5820e22340,0xf80000001a0000000000,0x12abc6683493544d2278,0x8bb63e06d829e6efc977,0x707844f1384114a0a080,0x41079667ab7800000034,0x2cae1e21ec8ee4774434,0x78ad75966a63b0000004,0x1d781281c647502c93b2,0x30f648f42c59c733730a,0x31c7050e8b280f964ce6,0x46bb9b4c60c332ac1000,0x212293e668b3a1f64a97,0xb06ac00e6fb5ee30e5de,0x5729b7c6e8a8004b7363,0xe94a01b640520d1ab206,0x520de05b738006661728,0x19f602164cc576cb0863,0x54cc5479f84b28327166,0xe0007c7c56e220002a50,0x65f4804a0062272f90,0x63d6c7c90800210d6cfa,0xf000171a2af5a04595a8,0x1b229000252a4204ebc0,0x9a2e2f16b8b4e42ba921,0xdc5600064b87d66b0000,0xcec44db6061fac1a01ce,0x4ac05d0144762c228f62,0xe64871ec402738004260,0x828a5e178cba7e288971,0x27de9fcc3a83cb5fb01b,0xa0a4420acf80079cc9cc,0x21e89a3f0000532bd232,0xc2b0006602bea36a8fa6,0xf1974228cb3a416722d0,0xa7151eb854be2cac84bb,0xcc2b4a851f62624a6726,0xc2bc82a574e0b8ae3474,0x9db4f026a62e1bdc311f,0xc48acc87768da1d8841,0x1bc2603f609a73bd37a8,0x3900033f08d847a0a807,0xaa8b079aca83926adda,0xed45f5699f37eb62c350,0x27dbbcccccda721cc899,0x8064a8f84c2887bf9e34,0x98be0844b60003c116c7,0xcaa7727f1a20385c6906,0x54ea213a01c46702a2e,0x44e103900082080d0380,0x42000001c210c054043,0x14004dc030283920390,0x40b81c0b11000162e360,0x38024009120a49611800,0x16040485ccc2a09808ac,0x9030082e023b9620c01,0x487c003501880049106,0xbc0c270b04c16000003,0x40001008ec006c03bd40,0xa65089c81e0b0884c000,0x30d81d323d0081800010,0x60381e000781806240c0,0x601c09030000a1001808,0xc050215424000000c02,0x1f00054420114094080f]) else (natLimbs [0x1bb00074e2a224f89,0x31a10cd17c1454259488,0xc37994b6c75bb8b5e382,0x26cf4fd9d608fb95c9eb,0xa8052aa000604c5b0007,0xca216c3a25a59c1bee8e,0xb880069d24d4a68004b,0xdb17c2c4912204988002,0x68e8200010dd585989b4,0xb46891aab80000341cbb,0xce10770ea2870c39f38c,0xa60b45b6fd024cc702c8,0xe0045adcc41ac53c6b8a,0xb03a88c40f2769d09461,0xbc69e78aa95a9523c08d,0x59427acb522fc87b6165])) else 0
def zr12 (i : Nat) : Nat := if i<1 then 0x403f else 0
def zi12 (i : Nat) : Nat := if i<1 then (natLimbs [0x3b0,0xa8b5e484ef3915cd745,0x2004371611433eee3009,0x700e90000004e5800370,0xacc98700d0cb32a20,0x78bacf6a009a410a0,0x85600300000009b93009,0x90000e7c280064511cc0,0x1c1c01a040a2000c780]) else 0
def triL : Nat → Packing
  | 6 => (18,6,8,983054,68,8,1028,zr6)
  | 7 => (242,5,8,2818220,104,13,1307,zr7)
  | 8 => (1375,4,8,3343172,106,17,1419,zr8)
  | 9 => (1762,3,8,1704272,89,17,1233,zr9)
  | 10 => (421,2,8,262172,37,15,1103,zr10)
  | 11 => (28,1,8,65537,0,9,1039,zr11)
  | 12 => (1,0,8,65537,0,0,1025,zr12)
  | _ => emptyPacking
def triI : Nat → Nat → Option (Nat×Nat)
  | 7 => lookupShort 4 31 5 8 5 1 zi7
  | 8 => lookupShort 65 389 6 11 8 1 zi8
  | 9 => lookupShort 383 3833 5 14 11 1 zi9
  | 10 => lookupShort 602 3571 7 14 11 1 zi10
  | 11 => lookupShort 155 673 9 12 9 1 zi11
  | 12 => lookupShort 12 71 7 8 5 1 zi12
  | _ => fun _=>none
def tri : Forest := ⟨63,12,fun i => triY[i]?.getD (0,0),triC,[],triL,triI⟩

theorem currentOrbit : OrbitSound tri := by
  intro k i p _ bad
  by_cases hp : p=1
  · subst p
    have eq : triMove 1 = movedWord [swapRows 16,swapRows 67].reverse := by rfl
    rw [eq]
    exact rotate_excluded bad [swapRows 16,swapRows 67] (by decide +kernel)
  · have eq : triMove p = id := by
      funext a
      simp only [triMove,if_neg hp,id_eq]
    rw [eq]
    simpa using bad
theorem triSamples : properPairs (targetOf tri) (asRow fun j => (tri.samples j).1) (asRow fun j => (tri.samples j).2) := by
  apply chart_pairs <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri6at0 : block tri 6 0 1 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri6at1 : block tri 6 1 17 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB6 : block tri 6 0 18 = true := (@block_merge tri 6 0 1 17 tri6at0 tri6at1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at0 : block tri 7 0 3 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at3 : block tri 7 3 84 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at87 : block tri 7 87 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri7at215 : block tri 7 215 27 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB7 : block tri 7 0 242 = true := (@block_merge tri 7 0 87 155 (@block_merge tri 7 0 3 84 tri7at0 tri7at3) (@block_merge tri 7 87 128 27 tri7at87 tri7at215))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at0 : block tri 8 0 5 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at5 : block tri 8 5 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at133 : block tri 8 133 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at261 : block tri 8 261 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at389 : block tri 8 389 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at517 : block tri 8 517 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at645 : block tri 8 645 63 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at708 : block tri 8 708 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at836 : block tri 8 836 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at964 : block tri 8 964 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1092 : block tri 8 1092 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1220 : block tri 8 1220 63 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri8at1283 : block tri 8 1283 92 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB8 : block tri 8 0 1375 = true := (@block_merge tri 8 0 645 730 (@block_merge tri 8 0 261 384 (@block_merge tri 8 0 5 256 tri8at0 (@block_merge tri 8 5 128 128 tri8at5 tri8at133)) (@block_merge tri 8 261 128 256 tri8at261 (@block_merge tri 8 389 128 128 tri8at389 tri8at517))) (@block_merge tri 8 645 319 411 (@block_merge tri 8 645 63 256 tri8at645 (@block_merge tri 8 708 128 128 tri8at708 tri8at836)) (@block_merge tri 8 964 256 155 (@block_merge tri 8 964 128 128 tri8at964 tri8at1092) (@block_merge tri 8 1220 63 92 tri8at1220 tri8at1283))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at0 : block tri 9 0 5 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at5 : block tri 9 5 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at133 : block tri 9 133 128 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at261 : block tri 9 261 107 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at368 : block tri 9 368 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at496 : block tri 9 496 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at624 : block tri 9 624 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at752 : block tri 9 752 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at880 : block tri 9 880 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1008 : block tri 9 1008 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1136 : block tri 9 1136 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1264 : block tri 9 1264 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1392 : block tri 9 1392 103 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1495 : block tri 9 1495 128 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1623 : block tri 9 1623 128 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri9at1751 : block tri 9 1751 11 = true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB9 : block tri 9 0 1762 = true := (@block_merge tri 9 0 880 882 (@block_merge tri 9 0 368 512 (@block_merge tri 9 0 133 235 (@block_merge tri 9 0 5 128 tri9at0 tri9at5) (@block_merge tri 9 133 128 107 tri9at133 tri9at261)) (@block_merge tri 9 368 256 256 (@block_merge tri 9 368 128 128 tri9at368 tri9at496) (@block_merge tri 9 624 128 128 tri9at624 tri9at752))) (@block_merge tri 9 880 512 370 (@block_merge tri 9 880 256 256 (@block_merge tri 9 880 128 128 tri9at880 tri9at1008) (@block_merge tri 9 1136 128 128 tri9at1136 tri9at1264)) (@block_merge tri 9 1392 231 139 (@block_merge tri 9 1392 103 128 tri9at1392 tri9at1495) (@block_merge tri 9 1623 128 11 tri9at1623 tri9at1751))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at0 : block tri 10 0 2 = true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at2 : block tri 10 2 124 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at126 : block tri 10 126 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at254 : block tri 10 254 128 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=5)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri10at382 : block tri 10 382 39 = true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB10 : block tri 10 0 421 = true := (@block_merge tri 10 0 126 295 (@block_merge tri 10 0 2 124 tri10at0 tri10at2) (@block_merge tri 10 126 128 167 tri10at126 (@block_merge tri 10 254 128 39 tri10at254 tri10at382)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem tri11at0 : block tri 11 0 28 = true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem triB11 : block tri 11 0 28 = true := tri11at0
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
end PEqualNP.Outside.L_meta_92630
