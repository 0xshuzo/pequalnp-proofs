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

def triY : Array (Bits × Bits) := #[((bitLimbs [0x407f03fe07fff8073f,0xe7c10fe80fe07fc0ffff]),(bitLimbs [0x4f00ec0266a8030a,0xa3d105a009e01d804cd5])),((bitLimbs [0xbf80fc1ff81ff818c6,0x18fff017f01f83ff03ff]),(bitLimbs [0x13004c16380b480846,0x67b002600982c70169])),((bitLimbs [0xc000ffe3ffe07fe0f8,0x1f01fff8001ffc7ffc0f]),(bitLimbs [0xc822b741d5b073a0b8,0x1d005ad90456e83ab60e])),((bitLimbs [0xffff0003ffff87ff00,0x1ffe001fffe0007ffff0]),(bitLimbs [0xedf42003e7dc05f600,0x1e9a0c1dbe84007cfb80])),((bitLimbs [0xfffffffc000007ffff,0xe000001fffffff800000]),(bitLimbs [0xfe38fb98810006ddf5,0x2020801fc71f73102000])),((bitLimbs [0x7ffff,0xffffffe0000000000000]),(bitLimbs [0x3040c2010600071ee7,0xd6fdef0608184020c000])),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def triC : List ColumnInfo := [(0xffffffff,0,0,0,10),(0xff00ff0000ff00ff,0,0,0,10),(0xffff00000000ffff,0,0,0,10),(0xffff0000ffff,0,0,0,9),(0xff00ff00ff00ff,0,0,0,9),(0x3333333333333333,0,0,0,9),(0x5555555555555555,0,0,0,9),(0xf0f0f0f0f0f0f0f0,0,0,0,9),(0xf0f0f0f0f0f0f0f,0,0,0,8),(0xaaaaaaaaaaaaaaaa,0,0,0,8),(0xcccccccccccccccc,0,0,0,8),(0xff00ff00ff00ff00,0,0,0,8),(0xffff0000ffff0000,0,0,0,8),(0xffff,0,0,0,7),(0xff00ff,0,0,0,7),(0xf0f0f0f,0,0,0,7),(0xaaaaaaaa,0,0,0,7),(0xcccccccc,0,0,0,7),(0x1111111122222222,0,0,0,7),(0x1111111144444444,0,0,0,7),(0x1111444411114444,0,0,0,7),(0x1122112211221122,0,0,0,7),(0x3300330000330033,0,0,0,7),(0x33003300cc00cc00,0,0,0,7),(0x5555000000005555,0,0,0,7),(0x55550000aaaa0000,0,0,0,7),(0x8888888822222222,0,0,0,7),(0x8888888844444444,0,0,0,7),(0xaa00aa0000aa00aa,0,0,0,7),(0xcccc00000000cccc,0,0,0,7),(0xf00000f0f00000f0,0,0,0,7),(0xf000f00000f000f0,0,0,0,7),(0xf000f0000f000f00,0,0,0,7),(0xf0f000000000f0f0,0,0,0,7),(0xf0f000000f0f0000,0,0,0,7),(0xff0000000000ff00,0,0,0,7),(0xff00000000ff0000,0,0,0,7),(0xa5a5a5a5,0,0,0,6),(0xaa55aa55,0,0,0,6),(0xaaaa5555,0,0,0,6),(0xcc33cc33,0,0,0,6),(0xcccc3333,0,0,0,6),(0xa5a50000a5a5,0,0,0,6),(0xcc330000cc33,0,0,0,6),(0xaa005500aa0055,0,0,0,6),(0xc300c300c300c3,0,0,0,6),(0xa0a05050a0a0505,0,0,0,6),(0xc030c030c030c03,0,0,0,6),(0x1111111188888888,0,0,0,6),(0x2211221188448844,0,0,0,6),(0x3030303030303030,0,0,0,6),(0x3333000033330000,0,0,0,6),(0x5050505050505050,0,0,0,6),(0x5500550055005500,0,0,0,6),(0x9999999900000000,0,0,0,6),(0x33333333,0,0,0,5),(0x55555555,0,0,0,5),(0xf0f0f0f0,0,0,0,5),(0xff00ff00,0,0,0,5),(0xffff0000,0,0,0,5),(0xff000000ff,0,0,0,5),(0xff000000ff0,0,0,0,5),(0x33330000cccc,0,0,0,5),(0x555500005555,0,0,0,5),(0x666600006666,0,0,0,5),(0xaaaa0000aaaa,0,0,0,5),(0xaaaaaaaa0000,0,0,0,5),(0xcccc00003333,0,0,0,5),(0xcccc0000cccc,0,0,0,5),(0xf0f000000f0f,0,0,0,5),(0xf0f00000f0f0,0,0,0,5),(0xff000000ff00,0,0,0,5),(0x33003300330033,0,0,0,5),(0x33003300cc00cc,0,0,0,5),(0x550055aa00aa00,0,0,0,5),(0x66006600660066,0,0,0,5),(0xaa00aa00aa00aa,0,0,0,5),(0xcc00cc00cc00cc,0,0,0,5),(0xf000f000f000f0,0,0,0,5),(0xff000000ff0000,0,0,0,5),(0xa0a0a0a0a0a0a0a,0,0,0,5),(0xaa00aa005500550,0,0,0,5),(0xc0c0c0c0c0c0c0c,0,0,0,5),(0xf000f000f000f00,0,0,0,5),(0xf0f00000f0f0000,0,0,0,5),(0x1111222244448888,0,0,0,5),(0x1144114411441144,0,0,0,5),(0x2222222222222222,0,0,0,5),(0x3003300330033003,0,0,0,5),(0x3030303003030303,0,0,0,5),(0x30303030c0c0c0c0,0,0,0,5),(0x3030c0c03030c0c0,0,0,0,5),(0x30c030c030c030c0,0,0,0,5),(0x3300330033003300,0,0,0,5),(0x3300cc003300cc00,0,0,0,5),(0x33330000cccc0000,0,0,0,5),(0x3333333300000000,0,0,0,5),(0x4444444444444444,0,0,0,5),(0x5050a0a05050a0a0,0,0,0,5),(0x50a050a050a050a0,0,0,0,5),(0x55005500aa00aa00,0,0,0,5),(0x5555000055550000,0,0,0,5),(0x5555555500000000,0,0,0,5),(0x55aa000055aa0000,0,0,0,5),(0x5a5a00005a5a0000,0,0,0,5),(0xf00ff00f00000000,0,0,0,5),(0xf0f00f0f00000000,0,0,0,5),(0xff0000ff00000000,0,0,0,5),(0xff00ff0000000000,0,0,0,5),(0xffff000000000000,0,0,0,5),(0xaaaa,0,0,0,4),(0xf0f0,0,0,0,4),(0xff00,0,0,0,4),(0xaa00aa,0,0,0,4),(0xcc00cc,0,0,0,4),(0xf000f0,0,0,0,4),(0xff0000,0,0,0,4),(0xa0a0a0a,0,0,0,4),(0xf000f00,0,0,0,4),(0xf0f0000,0,0,0,4),(0x22222222,0,0,0,4),(0x44444444,0,0,0,4),(0xf0000000f0,0,0,0,4),(0xa0a0000a0a0,0,0,0,4),(0xa0a0a0a0000,0,0,0,4),(0xc3000000c30,0,0,0,4),(0x444400004444,0,0,0,4),(0xaa0000005500,0,0,0,4),(0xaa5500000000,0,0,0,4),(0xf00000000f00,0,0,0,4),(0x300c0000300c0,0,0,0,4),(0xc000c00c000c0,0,0,0,4),(0x22002200220022,0,0,0,4),(0x88008800440044,0,0,0,4),(0xcc000000330000,0,0,0,4),(0xcc003300000000,0,0,0,4),(0xf00000000f0000,0,0,0,4),(0x202040402020404,0,0,0,4),(0xa000a0005000500,0,0,0,4),(0xc0c000003030000,0,0,0,4),(0x1010101020202020,0,0,0,4),(0x1010202010102020,0,0,0,4),(0x1020102010201020,0,0,0,4),(0x1040104010401040,0,0,0,4),(0x1111000044440000,0,0,0,4),(0x1212000012120000,0,0,0,4),(0x3000003030000030,0,0,0,4),(0x300c300c00000000,0,0,0,4),(0x3030000000003030,0,0,0,4),(0x3300330000000000,0,0,0,4),(0x5000050050000500,0,0,0,4),(0x5555000000000000,0,0,0,4)]
def triD6 : Array (Array Nat) := #[#[0x83bea5822087650530,0xd87651932096510c10,0x91f69e92a096510c10,0xa3b289856097610c10,0xc3de46916187255030,0xc3de46916187254c40,0xe27219745cd4318910,0xe2721a745cd4318910,0xd33e4c92610764c910,0xd1be5492610764c910,0xd17e5493610764c910,0xd3ce4790610764c910,0xd36e4f90610764c910,0xd1ee5790610764c910,0xd35e4f91610764c910,0xd1de5791610764c910,0xa3b28985608764c540,0xc2fe529421d3258610,0x0,0x0,0x0,0x0,0x24c1,0x2241,0x201,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x2081]]
private def triD7Page0 : Array Nat := #[0x10ef985c87259410,0x126f985c87259410,0x10fb985c070d9532,0x147f97611650c810,0x147d97a11650c810,0x187f87a11650c810,0x147d97e11650c810,0x187d87596540c810,0x147f97596540c810,0x187d872096510c10,0x147d972096510c10,0x147f976096510c10,0x147d97a096510c10,0x187f87a096510c10,0x147d97e096510c10,0x1c6f925967210c10,0x147e97e11654c810,0x1c6f925947250c10,0x187e872096550c10,0x147e972096550c10,0x147e97e096550c10,0x127f985cc7259410,0x10fd989cc7259410,0x127d989cc7259410,0x147d97e11658c810,0x147d972096590c10,0x187d87e096590c10,0x147d97e096590c10,0x187d875944394810,0x127f985944394810,0x10ff9661c4394810,0x147d972096594c10]
private def triD7Page1 : Array Nat := #[0x147d97e096594c10,0x147f9759554cc810,0x166c9261165cc810,0x187f8761165cc810,0x147f9761165cc810,0x147d97a1165cc810,0x147d97e1165cc810,0x187d8759654cc810,0x147d95211760c420,0x18bf84a11760c420,0x10fc985d16394420,0x187c9261d6510430,0x187e875943254440,0x18bd86dd03254440,0x18bf86dd13254440,0x187e875973254440,0x14ed97190620c910,0x14dd97193630c910,0x18dd87d8c4318910,0x10fd97a0b6418d10,0x18ec76a08644c910,0x147d95210764c910,0x147f95610764c910,0x18bf84a10764c910,0x18ec76a0a544c910,0x187e86dd6544c910,0x10fc9661c4394910,0x187e76e154394910,0x187d87d9654cc910,0x147c9660d7510520,0x18ec76a087350520,0x18dd8320c7650520]
private def triD7Page2 : Array Nat := #[0x10fd981d84354520,0x187c766144354520,0x147d95a107654520,0x187c766174354520,0x18ec869c94218530,0x18ed822087650530,0x147f956087650530,0x18ef82a087650530,0x147d952047650930,0x147f956047650930,0x18f781a047650930,0x187d87d9652d0530,0x187d75a086318540,0x127d98d903254550,0x127e98d913254550,0x187e87d933254550,0x10fc9858d7110a30,0x187e875943254640,0x187e875973254640,0x147d952017610e52,0x147f9660d7510720,0x187f766174354720,0x187f766174254730,0x18fe985d9540c810,0x18fd985da540c810,0x1e5d932096510c10,0x14fd972096510c10,0x1c7d972096510c10,0x167e92a096510c10,0x14fd97e096510c10,0x18fd856097610c10,0x14fc926157610c10]
private def triD7Page3 : Array Nat := #[0x18fd85a097610c10,0x18fe976184354810,0x18fc946187254c10,0x18fe946187254c10,0x1a7d8460c7259410,0x1a7e84a0c7259410,0x18fd976184394810,0x14fd95211760c420,0x14ff95611760c420,0x14fd95e11760c420,0x1cbd945da540c420,0x18fd985da540c420,0x18fc916187255030,0x18fd916187255030,0x18fe916187255030,0x18ff916187255030,0x18fd85605760c840,0x1cdf93605760c840,0x14ff95605760c840,0x14ff91615760c840,0x14fd95a05760c840,0x1a7d956183254440,0x18fe976183254440,0x18fc936187254440,0x18ff936187254440,0x18fc916187254c40,0x18fd916187254c40,0x18fe916187254c40,0x18ff916187254c40,0x18fd976183294440,0x18fe9661c640c910,0x1cdd745cc6318910]
private def triD7Page4 : Array Nat := #[0x1cde745cc6318910,0x16df935d06318910,0x12ff985d06318910,0x1aec862094318910,0x1aee922194318910,0x14fe9621d4318910,0x11fe9821d4318910,0x1adc865cd4318910,0x1d9d745cd4318910,0x1d9e745cd4318910,0x1adc869cd4318910,0x1d9e749cd4318910,0x1aec86e094318910,0x19bf849d17318910,0x12fe96e117318910,0x1abd871924318910,0x1e9c645ce4318910,0x1ade865ce4318910,0x12fc966124318910,0x12fc966127318910,0x15dd939d27318910,0x18ff981d8644c910,0x18fc96a1c644c910,0x14fe96210764c910,0x1cec92610764c910,0x1cdc93610764c910,0x1c7c95610764c910,0x1cbf84610764c910,0x1cfb90610764c910,0x1cf791610764c910,0x1cdf93610764c910,0x157f95610764c910]
private def triD7Page5 : Array Nat := #[0x1c7f95610764c910,0x14ff94614764c910,0x14fd98a10764c910,0x19bf84a10764c910,0x1cbf84a10764c910,0x14fe96e10764c910,0x14fd94e14764c910,0x18fc981d9544c910,0x18fe981d9544c910,0x18fd981da544c910,0x18ff981da544c910,0x1cbd941db644c910,0x1cbe941db644c910,0x18fe861d87250d10,0x1bf1816007250d10,0x18fe86dd47250d10,0x157d952087650d10,0x157f956087650d10,0x19ef82a087650d10,0x18fe861db7250d10,0x15ee921db7250d10,0x15ee92dd77250d10,0x14fc9660b7550d10,0x1ced8719062cc910,0x19ed8761062cc910,0x17cf9361062cc910,0x14ff95610764c520,0x14ff94614764c520,0x14fd95a10764c520,0x18ff981d87350520,0x14fe9720c7650520,0x14ff936147650520]
private def triD7Page6 : Array Nat := #[0x14fd93e147650520,0x18fc981d95350520,0x18fc932197550520,0x18ff981da5350520,0x1c7d931d95454520,0x1c7e931d95454520,0x12fe981917118930,0x1abf841917118930,0x1cec761c86250530,0x18fc871d86250530,0x18fe871d86250530,0x1cec76dc86250530,0x1cdd932087650530,0x1cde932087650530,0x18ff852087650530,0x14fc926147650530,0x18ff85a087650530,0x18fd85e087650530,0x14fe92e147650530,0x18fc981d95250530,0x18ff981da5250530,0x18ff92a1a7650530,0x18fe871db6250530,0x14fd91e147650930,0x18fc972194254530,0x18fd85608764c540,0x14ff95608764c540,0x14fc92614764c540,0x18fd85a08764c540,0x14fd95a08764c540,0x18fe981d9524c540,0x1c7d951da524c540]
private def triD7Page7 : Array Nat := #[0x18fd981da524c540,0x1c7d951d93254540,0x1c7d951da3254540,0x18fd8718c4218550,0x197d8754c4218550,0x197d9561c4218550,0x18fd87d8c4218550,0x18fd8718f4218550,0x197d8754f4218550,0x18fd87d8f4218550,0x167e961d03254550,0x1e3c74d903254550,0x167e97d903254550,0x167e961d33254550,0x1e3c74d933254550,0x167e97d933254550,0x18fc9421d3258610,0x18fe9421d3258610,0x1c0602c81b03,0x1c0602c81b03,0x28812b817e04e0381806,0x143340d703d0281b05,(natLimbs [0x50c2,0x84741ca07a0510c34107]),0x142340c50401bdc0c5,(natLimbs [0x50c2,0x845c0fa0fa06d02b4107]),(natLimbs [0x1218908e,0x8380dc4316056822c0c8]),0x2422c0c90401bec0c5,0xc0a08503980147c5,(natLimbs [0x2,0x84141f40da05682340c6]),0x340da050361c1c4,0x142340da05036340c5,0x141f40c50301b81b05]
private def triD7Page8 : Array Nat := #[(natLimbs [0x2,0x84141340da05383b40c6]),(natLimbs [0x4,0x8fa4212089033802c1c6]),(natLimbs [0x2,0x846818a19703d02b41c6]),0xc121890b4842c1c5,0x3028602283,(natLimbs [0xa10507d,0x36814a0850be82740c8]),(natLimbs [0x2,0x84141340c50bd029c1c6]),0x180c30607c0601b8c7c6,(natLimbs [0xc0,0x1f01b80a704e8000d87]),0xc30607c0601800dc5,(natLimbs [0x2,0x86140fa0fa0528408606]),(natLimbs [0x50bb,0x83942340da05e81b4107]),0x18143240a5049805c1c6,(natLimbs [0x2,0x85942340da05383b4106]),0x402c0d6050362c0c5,0x581883e90448180dc5,0x47401c0ce059824c0c6,(natLimbs [0x2,0x86140f40c03601b94806]),0x1430a07a0601b00dc5,0x5819208921006d8145,0x50c29074103,(natLimbs [0x12189,0x2940d200504290e8187]),(natLimbs [0x2,0x86140b40da05683b4106]),(natLimbs [0x2,0x86141f40da05381b4106]),(natLimbs [0x2,0x86140f40da05683b4106]),(natLimbs [0x4,0x8658180656056822c0c6]),(natLimbs [0x1a08f,0x380340db905c8201587]),0x7b09982343,(natLimbs [0x80,0x28010007d00d0314307]),(natLimbs [0xd,0x35415e0fa0401b540c6]),0x241c00d400006ac105,0x56c1dc0dd00a062c106]
private def triD7Page9 : Array Nat := #[0xae8050303,(natLimbs [0x4,0x83801a80b40058200346]),(natLimbs [0x4,0x84482a413f006821c0c6]),(natLimbs [0xc,0x83b423e0120a904811c6]),(natLimbs [0x9,0x85812fe0140a581d0246]),0x4c3360780ac048c3c5,0x3c0d104001c4204,(natLimbs [0x190bf,0x3741001a036381e41c7]),(natLimbs [0xcf,0x37816e06f0008be41c7]),0x2341,0x781a208003d8044205,0x1600710000d84,0x1800b30460801145,0x1800b20000d84,0x140106822c0c4,(natLimbs [0xb,0x80b827c0d905703c4346]),0x2240dd05002181c5,0x125e06382016c4,(natLimbs [0xe,0x800029608b03b04d81c6]),(natLimbs [0x1,0x4c414008c08f0344346]),0x1e0628694cc3,(natLimbs [0xb1,0x4f81a20b10060300347]),0x1e04002c4203,0x7d03381783,(natLimbs [0x1d037,0x806827c0dd05383885c7]),0x2f1c1c2,(natLimbs [0x6d90cf,0x37813a06037382e41c8]),(natLimbs [0x1e06b,0x82f813a0601100ce41c7]),0x23c1,0x16905008340c4,(natLimbs [0x6f0099,0x1f81a045304682cc208]),0xc18037e0009044]
private def triD7Page10 : Array Nat := #[0xbc00104a45c4,0x800b04f4143,0x17211604c8198405,0x6001a800908013ac106,(natLimbs [0xb,0x4801a80ab0401154006]),0x36006c8220344,(natLimbs [0x601c,0x82982cc10e09f03640c7]),0x2c412c07f0300345,0x82400fe06006b8105,0x301,0x81,0x6e504e8194204,0x2c007080340c4,0x508283b40c3,(natLimbs [0x6e0302,0x86142ca0e504284140c8]),0x2c008080340c4,0x70183c003,(natLimbs [0x50c2,0x85802000e104081dc007]),0x60008383bc004,0x1c1,0x1825c2,0x602582,0x6187033820c2c4,0x86a304219bc0c4,0x201,0x3036bc003,0xbbc002,0xc03dbc003,0x3b001ec083,0x81,(natLimbs [0x12600a0,0x840014c08d0368010608]),0x49802960e00530220806]
private def triD7Page11 : Array Nat := #[0x500142,0x500142,0xc802a209203382bc006,0x4208ac2,0xcbc002,0xa0305c003,0xc1870200cbc004,0xf02,0x281,0x19801610868001685,0x201682,(natLimbs [0x22521600a0,0x840015a0860368001989]),(natLimbs [0x1120664,0x85802800ac10583a0888]),0x500142,0x500142,0xc0c002900c3,0x25d4102,0x11d6185083818c105,0x54281cc103,0x508c839c0c3,0x8e008181ac104,0x21840a08590244,0x4341c2,0x204901c2,0x4841c2,0x444102,0x2616304e048c0c4,0x985840c2,0x3c08580203,0x2980f02,0x218408083842c4,0x3d186541c3]
private def triD7Page12 : Array Nat := #[0x7a10c0838c0c4,0x48424102,0x88444102,0x40c102,0x864412206008083842c6,0x7810c0838c0c4,0x1e0c2c2,0x6000c2,0x46841c2,0x60602d9c0c3,(natLimbs [0x822,0x878030415703104a41c7]),(natLimbs [0x10450e0,0x6042c415703104e41c8]),(natLimbs [0x1041230,0x8b8844019703108641c8]),0x1c0c1,0x10400c108641c4,0x10400c108e41c4,0x41048c22e00c282641c6,0xc83f8182,0x41045c019703380641c6,0xc03ddc003,(natLimbs [0xc1,0x5041ce06f00104845c7]),0x2341,0x2341,0xf421810b0839c0c5,(natLimbs [0xc1,0x49818a081170405c007]),0x904d8002543,0x301,0x20ad80045c3,0x81,0x2a0ef0058188284,0x6000c2,0x42260ea06502ac1c5]
private def triD7Page13 : Array Nat := #[0xc8580f02,0x4021130710000d85,0x642c1,0x642c1,0x2441,0x298431208903085ac1c6,0x583814c2,0x202f60003d014c4,0xb98202,0x48841ca08503046814c6,0x8d08381503,0x641c1,0x183c002,0x3b8001703,0x183c002,0x5ac102,0x50502d9c103,0x4b80016c3,0xb043dc003,0x2c1,0x2045c2,0x41,0x161850a01ba4344,0x375862c0c3,0x660081829c0c4,0x15074829c0c3,0x86082c2,0x4281920aa04481ac1c6,0x82260e905481ac1c5,0x20808384303,0x17405770730201785,0x1f405871e00418185]
private def triD7Page14 : Array Nat := #[0x1b0022c0d505383bc006,(natLimbs [0x170,0x86001cc08503b8001787]),0x3900b9c003,0x3c1,0x804a5c003,0x1c1,0x201,0x401782,0xa0a04105ac1c4,0x28c082170305c005,0x14c0660202384,0x70183c003,0x183c002,(natLimbs [0x20c0,0x85802000e504301dc007]),0x60008383bc004,0x183c002,0x1c1,0xfc2,0x201,0x110a02a80dc3,0x37111243c3,0x10206282210b00210586,0x216b0300710584,0x98180002,0x3d411082002c4,0x47411b0300104,0xb0324082,0x2ca08a4283,0x21910c09043,0x24111120dc3,0x3798188883,0x1bc4282]
private def triD7Page15 : Array Nat := #[0x41ba4282,0x1ba4282,(natLimbs [0x20883a00c6,0x3301560800378000bc9]),0x6000c2]
def triD7 : Array (Array Nat) := #[triD7Page0,triD7Page1,triD7Page2,triD7Page3,triD7Page4,triD7Page5,triD7Page6,triD7Page7,triD7Page8,triD7Page9,triD7Page10,triD7Page11,triD7Page12,triD7Page13,triD7Page14,triD7Page15]
def triH7 : Array (Array Nat) := #[#[0x302000003380035000,0xa0c005300061b4f04000,0x52c0000140c9e44,0x321cab16d1c0687e3400,0x349]]
private def triD8Page0 : Array Nat := #[0x31d597714c810,0x21f61d6510430,0x3175977350430,0x31e5977050830,0x30f5d76410520,0x23fe1d640c810,0x31f5d5650c810,0x23f61d650c810,0x31f61d650c810,0x23fe1d650c810,0x31fe1d650c810,0x31f5d56510c10,0x23f61d6510c10,0x31f61d6510c10,0x23fe1d6510c10,0x31fe1d6510c10,0x31f5967210c10,0x23f61a7210c10,0x23f21d644c810,0x23f21d654c810,0x31f21d654c810,0x23fa1d654c810,0x31fa1d654c810,0x31fdd5654c810,0x23f61b754c810,0x31f5947250c10,0x23f6187250c10,0x23f21d6550c10,0x31f21d6550c10,0x23fa1d6550c10,0x31fa1d6550c10,0x31fdd56550c10]
private def triD8Page1 : Array Nat := #[0x23f61b7550c10,0x39b2096554810,0x31fa1d6554810,0x31f5947254c10,0x23f6187254c10,0x39720d6554c10,0x33b5c87259410,0x39b5c87259410,0x39b9c87259410,0x3375cc7359410,0x3975cc7359410,0x29fa087359410,0x29fe157259410,0x29f2097359410,0x29fa0a7259410,0x33bdca7259410,0x39bdca7259410,0x29fa0a7359410,0x29fa0b7359410,0x23fe1d648c810,0x31f5d5658c810,0x31f61d658c810,0x23fe1d658c810,0x31fe1d658c810,0x31f5d56590c10,0x31f61d6590c10,0x23fe1d6590c10,0x31fe1d6590c10,0x31f5967290c10,0x39b2096594810,0x39be096594810,0x31f5967294c10]
private def triD8Page2 : Array Nat := #[0x23fe1d64cc810,0x31f5d565cc810,0x31f61d65cc810,0x23fe1d65cc810,0x31fe1d65cc810,0x31f5d5650c420,0x23fe19740c420,0x23fe15760c420,0x23fe1d6310420,0x31f5d56510420,0x23f61d6510420,0x31f6197510420,0x31f5d56510c20,0x23f61d6510c20,0x23fe197110c20,0x23f21d644c420,0x23f61b744c420,0x23f21d6350420,0x23fa1d6550420,0x23fa1d6550c20,0x23f61b7550c20,0x31fdd95454420,0x23f21d6454420,0x23f61b7454420,0x23f61b7154c20,0x23f61b7454c20,0x23fa1c4358420,0x23f21d4358420,0x23fa1e4358420,0x23fa1f4358420,0x33d5d1618c420,0x31f5d5658c420]
private def triD8Page3 : Array Nat := #[0x23f61d658c420,0x23fe19748c420,0x23fe19758c420,0x23fe1d6390420,0x31f5d56590420,0x23fe197590420,0x31f5d56590c20,0x33758d7190c20,0x23fe197494420,0x33758d7194c20,0x23fe197494c20,0x32f5917195020,0x23fe197195020,0x3375d163cc420,0x3375d563cc420,0x23fe1d64cc420,0x31f5d565cc420,0x23f61d65cc420,0x23fe1974cc420,0x31f5d565d0420,0x31f5d565d0c20,0x32f59171d0c20,0x23fe1971d0c20,0x31f5d56510430,0x23f61d6510430,0x31f61d6510430,0x31f5d66210430,0x31f5d56510830,0x23f61d6510830,0x31f61d6510830,0x23fe197110830,0x23f61a7210830]
private def triD8Page4 : Array Nat := #[0x31f5947250430,0x23f6187250430,0x23fa1d6550430,0x31fa1d6550430,0x31fdd56550430,0x337dce6250430,0x3375977350430,0x23fa1d6550830,0x31fa1d6550830,0x31fdd56550830,0x33b98b7150830,0x23f61b7550830,0x31f5947254430,0x23f6187254430,0x31fdd95454430,0x23f21d6454430,0x23f61b7454430,0x23f61b7454830,0x31f5947255030,0x23f6187255030,0x29f2097159430,0x31f5d17159430,0x29f2097459430,0x29fa0a7159430,0x29fa0a7459430,0x31f5d56590430,0x31f61d6590430,0x23fe197590430,0x31f5967290430,0x31f5d56590830,0x31f61d6590830,0x23f61b7590830]
private def triD8Page5 : Array Nat := #[0x23fe197494430,0x31f5967294430,0x23fe197194830,0x23fe197494830,0x23fe197195030,0x31f5967295030,0x31f5d565d0430,0x31f61d65d0430,0x31f59672d0430,0x23f61a72d0430,0x31f5d565d0830,0x31f61d65d0830,0x32f59171d0830,0x23f61b7055032,0x31f5957195032,0x23fe197195032,0x31f5d5650c440,0x23fe15760c440,0x31f5d5650c840,0x23fe19710c840,0x23fe15760c840,0x23f618724c440,0x33b98b714c840,0x23f61b754c840,0x23f6187254440,0x23f6187254c40,0x23f61b7154c40,0x23fa1c3258440,0x23f21d3258440,0x23fa1e3258440,0x23fa1f3258440,0x31f5d5658c440]
private def triD8Page6 : Array Nat := #[0x23fe19758c440,0x31f5d5658c840,0x23fe19718c840,0x23fe197194840,0x33758d7194c40,0x3375d563cc440,0x31f5d565cc440,0x23f61a72cc440,0x31f5d565cc840,0x33758d71cc840,0x3b3d8c620c910,0x29fe15640c910,0x23fe1d640c910,0x2afe11650c910,0x23fe1d650c910,0x23f219740c910,0x23fa1a720c910,0x3b3d8f620c910,0x23f61f640c910,0x23fe1f650c910,0x2bb2096510d10,0x23fe1d6510d10,0x23fa1a7210d10,0x337d8e7210d10,0x3a7d936310d10,0x23fe1f6510d10,0x23f61c4318910,0x3375cc6318910,0x23fe1d4318910,0x23f61e4318910,0x2b760c6418d10,0x2b760f6418d10]
private def triD8Page7 : Array Nat := #[0x23f21d644c910,0x23fa1f644c910,0x23f21f654c910,0x31fdd7654c910,0x23fa1b744c910,0x23fa1b754c910,0x23fa187250d10,0x23f2197550d10,0x23fa1a7650d10,0x23f21f6550d10,0x31fdd76550d10,0x23fa1b7550d10,0x23fa1b7354910,0x23fa187254d10,0x23fa1b7454d10,0x23fe1d648c910,0x23f219748c910,0x23f61f648c910,0x31f5d7658c910,0x23fa1b748c910,0x23fa1b758c910,0x31f5d76590d10,0x23f2197394910,0x23f2197494d10,0x31fd967294d10,0x23f61c4398910,0x23fe1d4398910,0x23f61e4398910,0x29fe1564cc910,0x23fe1d64cc910,0x2afe1165cc910,0x23fe1d65cc910]
private def triD8Page8 : Array Nat := #[0x23f21974cc910,0x23f61f64cc910,0x31f5d765cc910,0x3375cc63d8910,0x2bba0863d8910,0x2bba0b63d8910,0x23f219740c520,0x23f2197310520,0x31fa197510520,0x33bd8e7210520,0x23f61f6310520,0x32f5d76410520,0x31f5d76510520,0x23fe1f6510520,0x23f2197110d20,0x32f5d76410d20,0x31f5d76510d20,0x23fe1f6510d20,0x23f614764c520,0x23f219744c520,0x23f219754c520,0x23fa1f644c520,0x31fdd7654c520,0x23fa1b744c520,0x23f2197550520,0x23fa1f6350520,0x23f21f6550520,0x31fdd76550520,0x23fa1b7350520,0x23f2197550d20,0x23f21f6550d20,0x31fdd76550d20]
private def triD8Page9 : Array Nat := #[0x23fa1b7550d20,0x31f1d95454520,0x23fa1f6454520,0x23fa1b7354520,0x23fa1b7454520,0x29f6176454d20,0x23fa1b7154d20,0x23fa1b7454d20,0x23fa1b7355120,0x23f219738c520,0x23f219748c520,0x23f219758c520,0x31f5d7658c520,0x23fe1f658c520,0x23f2197390520,0x23f2197490520,0x23f2197590520,0x23f61f6390520,0x23f2197490d20,0x23f2197394520,0x23f2197494520,0x23f2197494d20,0x23f2197195120,0x23f2197395120,0x23f21974cc520,0x23f61f64cc520,0x31f5d765cc520,0x23fe1f65cc520,0x23f21973d0520,0x31f5d765d0520,0x23f21971d0d20,0x31f5d765d0d20]
private def triD8Page10 : Array Nat := #[0x2bba0843d8520,0x23fe1d6510930,0x23f2197110930,0x23fa1a7210930,0x32f5d76410930,0x31f5d76510930,0x23fe1f6510930,0x2bd6046218530,0x32f5d06418530,0x2bd6046418530,0x32f5d06418930,0x23fa1c6250530,0x23fa1a7650530,0x23f21f6550530,0x31fdd76550530,0x23f21f6550930,0x31fdd76550930,0x23fa1b7550930,0x23fa187254530,0x31f1d95454530,0x23fa1f6454530,0x23fa1b7454530,0x23fa1b7454930,0x23fa187255130,0x31fd947255130,0x23f61c6290530,0x23f2197590530,0x23f2197494530,0x31fd967294530,0x23f2197194930,0x23f2197494930,0x23f2197195130]
private def triD8Page11 : Array Nat := #[0x32fd927295130,0x23fa1a72d0530,0x31f5d765d0530,0x23fe1d65d0930,0x31f5d765d0930,0x32f5d064d8930,0x2bba0864d8930,0x2bba0b64d8930,0x23fa1b7055132,0x23f2197195132,0x31fd957195132,0x33e5c070d9532,0x29f61470d9532,0x33d5c471d9532,0x29f61474d9532,0x33edc270d9532,0x32fdd274d9532,0x23fe1d650c940,0x23f219710c940,0x23fa1a720c940,0x31f5d7650c940,0x31f5d46218540,0x2bd6046218540,0x3375cc6318540,0x31f5d46318540,0x2bd6046318540,0x31f5d76318540,0x2bd6076318540,0x3375cc6318940,0x23fa1c624c540,0x23f614764c540,0x23f21d654c540]
private def triD8Page12 : Array Nat := #[0x23fa1a764c540,0x31fdd7654c540,0x23f614764c940,0x23f21d654c940,0x31fdd7654c940,0x23fa1b754c940,0x23fa187254540,0x31f6147654540,0x23fa1b7354540,0x23fa1b7354940,0x23fa187254d40,0x23fa1b7154d40,0x23f61c628c540,0x23f219758c540,0x23fe1d658c940,0x23f219718c940,0x23f2197394540,0x23f2197194940,0x23f2197394940,0x23f61c62cc540,0x23fe1d65cc540,0x23fa1a72cc540,0x31f5d765cc540,0x23fe1d65cc940,0x3375cc63d8940,0x2bba0863d8940,0x2bba0b63d8940,0x2be6006118143,0x2be6006218143,0x2be6036518143,0x31f5d76518943,0x2bba0b65d8943]
private def triD8Page13 : Array Nat := #[0x33e5c070d9543,0x33bdca72d9543,0x23f61f640c950,0x23f2197310950,0x23f61f6310950,0x3375cc6318550,0x29f6144318950,0x23f61c4318950,0x3375cc6318950,0x23fe1d4318950,0x23f61e4318950,0x23f61f4318950,0x2b760f6418d50,0x23fa1f644c950,0x23fa1f6350950,0x23fa1b7350950,0x29fa183254550,0x25fa1c3254550,0x29fa184354550,0x25fa1c6354550,0x357dcc6354550,0x29f2193254550,0x25fa1e4354550,0x25fa1f3254550,0x35edcf7054550,0x25fa1b7354550,0x3971906354d50,0x23f61f648c950,0x31f9d95390950,0x23f2197390950,0x23f61f6390950,0x23f61f64cc950]
private def triD8Page14 : Array Nat := #[0x31f9d953d0950,0x23f21973d0950,0x23f61f63d0950,0x29f61432d8550,0x3375cc63d8950,0x23fe1d640ca10,0x31f5d5650ca10,0x23fe19740ca10,0x23fe15760ca10,0x23fe1d6310a10,0x31f5d56510a10,0x23f61a7210a10,0x31f5d56510e10,0x23f61a7210e10,0x23f21d644ca10,0x23f61b744ca10,0x23f61b754ca10,0x23f21d6350a10,0x31fdd56550a10,0x23f61b7550a10,0x23f6187250e10,0x23f61b7550e10,0x23f61b7454a10,0x23f6187254e10,0x23f61b7454e10,0x23f6187255210,0x23fa1c3258610,0x23fa1c4358610,0x23f21d3258610,0x23fa1e4358610,0x23fa1f3258610,0x31fdd55458e10]
private def triD8Page15 : Array Nat := #[0x23fe1d648ca10,0x23fe19748ca10,0x23fe1d6390a10,0x23fe157690a10,0x23f61b7590a10,0x31f5d56590e10,0x23fe157690e10,0x23fe197494a10,0x23fe197494e10,0x23fe1d64cca10,0x31f5d565cca10,0x23fe1974cca10,0x23fe1d63d0a10,0x31f5d5650c620,0x23fe1d650c620,0x23fe19740c620,0x23fe1d6310620,0x31f5d56510620,0x23f61d6510620,0x23fe1d6510620,0x33e58d7010620,0x31f6197510620,0x31f5d56510e20,0x23f61d6510e20,0x23fe1d6510e20,0x23fe197110e20,0x23f21d644c620,0x23f21d654c620,0x23f61b744c620,0x23f21d6350620,0x23f21d6550620,0x23fa1d6550620]
private def triD8Page16 : Array Nat := #[0x31fdd56550620,0x23f21d6550e20,0x23fa1d6550e20,0x31fdd56550e20,0x23f61b7550e20,0x23f21d6454620,0x23f61b7454620,0x39720d6554e20,0x23f61b7154e20,0x23f61b7454e20,0x31fdd55458e20,0x3375cc7359620,0x32f5d07459620,0x33ddc67159620,0x29f6167459620,0x31f5d5658c620,0x23f61d658c620,0x23fe1d658c620,0x23fe19748c620,0x23fe19758c620,0x23fe1d6390620,0x31f5d56590620,0x23fe1d6590620,0x23fe197590620,0x31f5d56590e20,0x23fe1d6590e20,0x23fe197494620,0x23fe197494e20,0x23fe197195220,0x23fe1d64cc620,0x31f5d565cc620,0x23f61d65cc620]
private def triD8Page17 : Array Nat := #[0x23fe1d65cc620,0x23fe1974cc620,0x23fe1d65d0e20,0x23fe1971d0e20,0x23fe1d6310a30,0x31f5d56510a30,0x23fe1d6510a30,0x23fe197110a30,0x23f61a7210a30,0x23f21d6350a30,0x23f21d6550a30,0x31fdd56550a30,0x23f61b7550a30,0x23f6187254630,0x23f21d6454630,0x23f61b7454630,0x23f61b7454a30,0x23f6187255230,0x23fa1c4258630,0x23f21d4258630,0x23fa1e4258630,0x23fa1f4258630,0x31f5d56590630,0x23fe1d6590630,0x23fe157690630,0x23fe1d6590a30,0x23fe197494630,0x23fe197194a30,0x23fe197494a30,0x23fe197195230,0x23f61a72d0630,0x23fe1d63d0a30]
private def triD8Page18 : Array Nat := #[0x23fe1d65d0a30,0x23f61b7055232,0x32fdd26458632,0x23fe197195232,0x2bee016198232,0x2bee016498232,0x33d5c66198232,0x2be6026198232,0x32f5d26498232,0x2be6026498232,0x32f5d26498632,0x2bd6066498632,0x23fe1d640ca40,0x31f5d5650ca40,0x23f61d650ca40,0x23fe1d650ca40,0x23fe19710ca40,0x23f21d644ca40,0x23f21d654ca40,0x23fa1d654ca40,0x31fdd5654ca40,0x23f61b754ca40,0x31f5947254640,0x23f6187254640,0x31f5947254e40,0x23f6187254e40,0x39720d6554e40,0x23f61b7154e40,0x33b5c87259640,0x3375cc7359640,0x33ddc67159640,0x31f5d5658c640]
private def triD8Page19 : Array Nat := #[0x23f61d658c640,0x23fe1d658c640,0x23fe1d658ca40,0x23fe19718ca40,0x23fe197194a40,0x23fe1d64cc640,0x31f5d565cc640,0x23f61d65cc640,0x23fe1d65cc640,0x23f61a72cc640,0x23fe1d64cca40,0x31f5d565cca40,0x23fe1d65cca40,0x23fe1d640ca50,0x23fe1d6310a50,0x23f21d644ca50,0x35e603754ca50,0x23f21d6350a50,0x23fa1c3258650,0x23fa1c4258650,0x23fa1c4358650,0x23f21d3258650,0x29fe153258650,0x23f21d4258650,0x23f21d4358650,0x23fa1e3258650,0x23fa1e4258650,0x23fa1e4358650,0x23fa1f3258650,0x23fa1f4258650,0x23fa1f4358650,0x23fe1d648ca50]
private def triD8Page20 : Array Nat := #[0x23fe1d6390a50,0x23fe1d64cca50,0x23fe1d63d0a50,0x23fa1c4358252,0x23f21d4358252,0x23fa1e4358252,0x23fa1f4358252,0x31f5d5650c720,0x23fe1d6310720,0x31f5d56510720,0x31f6197510720,0x23f61f6510f20,0x23f21d644c720,0x31fdd5654c720,0x23fa1f644c720,0x23f21d6350720,0x31fdd56550720,0x23fa1f6350720,0x23f21d6454720,0x23fa1c4358720,0x23f21d4358720,0x23fa1e4358720,0x23fa1f4358720,0x23fe1d6390720,0x31f5d56590f20,0x23fe1d64cc720,0x23f61f64cc720,0x23f61f65cc720,0x23fe1576d0720,0x31f5d565d0f20,0x23fe157610b30,0x23f21d6454730]
private def triD8Page21 : Array Nat := #[0x23fa1c4258730,0x23f21d4258730,0x23fa1e4258730,0x23fa1f4258730,0x31f5d56590b30,0x23fe1576d0730,0x31f5d565d0b30,0x23f61b7055332,0x23fe197195332,0x23f61d650cb40,0x23fe19710cb40,0x23f61a720cb40,0x23fa1d654cb40,0x31fdd5654cb40,0x23f61b754cb40,0x31f5947254740,0x23f6187254740,0x23f61b7354740,0x23f61b7354b40,0x23f6187254f40,0x23f61b7154f40,0x2af6103258740,0x23fa1c3258740,0x23f21d3258740,0x23fa1e3258740,0x23fa1f3258740,0x31f5d5658cb40,0x23fe19718cb40,0x23f61b758cb40,0x23fe197394740,0x23fe197194b40,0x23fe197394b40]
private def triD8Page22 : Array Nat := #[0x31f5967294f40,0x23f61d65cc740,0x23f61e62cc740,0x31f5d565ccb40,0x39f595540c810,0x33f5d9540c810,0x39f211650c810,0x39f611650c810,0x39fa11650c810,0x39fe11650c810,0x33f611760c810,0x33f615760c810,0x33fa11760c810,0x39f596540c810,0x33f5da540c810,0x27f61e540c810,0x39f2096510c10,0x39f6096510c10,0x39fa096510c10,0x39fe096510c10,0x33f6097610c10,0x33f6157610c10,0x33fa097610c10,0x39f211654c810,0x39fe11654c810,0x39f2096550c10,0x39fe096550c10,0x39f5944354810,0x2bf6184354810,0x39f2096554c10,0x39fe096554c10,0x39f5cc7259410]
private def triD8Page23 : Array Nat := #[0x39f60c7259410,0x33f9cc7259410,0x39f9cc7259410,0x39fa0c7259410,0x33f5cf7259410,0x39f5cf7259410,0x39f9cf7259410,0x39f211658c810,0x39fe11658c810,0x39f2096590c10,0x39fe096590c10,0x39f5944394810,0x2bf6184394810,0x27f61c4394810,0x39f2096594c10,0x39fe096594c10,0x39f59554cc810,0x33f5d954cc810,0x3b755163cc810,0x39f21165cc810,0x39f61165cc810,0x39fa1165cc810,0x39fe1165cc810,0x39f59654cc810,0x33f5da54cc810,0x27f61e54cc810,0x33f5d9540c420,0x33f211760c420,0x33f611760c420,0x33f615760c420,0x33fa11760c420,0x33fe11760c420]
private def triD8Page24 : Array Nat := #[0x33fe15760c420,0x33f5da540c420,0x33f5d95310420,0x33f5da5310420,0x33f6157610c20,0x33fdd9544c420,0x33f5d9548c420,0x33f5da548c420,0x2bf61a548c420,0x2bf6184394420,0x33f5d16394420,0x2bf61b4394420,0x3af59153d0420,0x39f59553d0420,0x33f5d953d0420,0x33f5da53d0420,0x33f5da5210430,0x39fa056510830,0x33f6157610830,0x39f5944294430,0x2bf6184294430,0x39f5974294430,0x2bf61b4294430,0x39fa0965d0430,0x39f59652d0430,0x33f5da52d0430,0x39fa0565d0830,0x33f615760c440,0x33f5da520c440,0x33f605760c840,0x33f615760c840,0x33fa05760c840]
private def triD8Page25 : Array Nat := #[0x33fdd9524c440,0x2bf61a524c440,0x33fdda524c440,0x39f5943254440,0x2bf6183254440,0x27fa1c3254440,0x36fdd03254440,0x33fdd83254440,0x27f21d3254440,0x36fdd13254440,0x33fdd93254440,0x2bfe193254440,0x2bf61a3254440,0x36fdd23254440,0x33fdda3254440,0x39f5973254440,0x2bf61b3254440,0x27fa1f3254440,0x36fdd33254440,0x33fddb3254440,0x33f5d9528c440,0x33f5da528c440,0x2bf61a528c440,0x2bf6183294440,0x2bfe193294440,0x2bf61a3294440,0x3b758f3294440,0x2bf61b3294440,0x3bb190620c910,0x27f61c640c910,0x33f9d8640c910,0x33f9d9540c910]
private def triD8Page26 : Array Nat := #[0x27f219740c910,0x27fe15740c910,0x35f5d6540c910,0x27f61e540c910,0x33f9da540c910,0x39fd96540c910,0x33f212760c910,0x33fe12760c910,0x3bbd93620c910,0x3b7193630c910,0x3b7553630c910,0x3b7d93630c910,0x33f9db640c910,0x33f20a7610d10,0x33fe0a7610d10,0x27f61c4318910,0x2bfa184318910,0x3b7d8c4318910,0x3b75cc6318910,0x2bf2194318910,0x27fe1d4318910,0x3af1924318910,0x3775ce4318910,0x27f61e4318910,0x2bfa1a4318910,0x33f5d36318910,0x2bfa0b6418d10,0x33f1d8644c910,0x2fba08644c910,0x27fa1c644c910,0x36fdd0644c910,0x33f210764c910]
private def triD8Page27 : Array Nat := #[0x33f610764c910,0x33f614764c910,0x33fa10764c910,0x33fe10764c910,0x33fe14764c910,0x33f1d9544c910,0x33f1da544c910,0x2fba0a544c910,0x2bfa1a544c910,0x27fa1e544c910,0x35fdd6544c910,0x33f1db644c910,0x27f617744c910,0x27fa1b744c910,0x2bfa187250d10,0x33f6147650d10,0x2bfa184354910,0x3b7d8c4354910,0x2df6164354910,0x2bfa1a4354910,0x3b7d90638c910,0x36f5d0648c910,0x27f61c648c910,0x35f5d5548c910,0x33f9d9548c910,0x27f219748c910,0x27fe15748c910,0x36f5d2548c910,0x27f61e548c910,0x3b7d93638c910,0x33f9db648c910,0x27f2197490d10]
private def triD8Page28 : Array Nat := #[0x27fe157490d10,0x2df6144394910,0x27f61c4394910,0x2bfa184394910,0x39fd944394910,0x2bf2194394910,0x33f9d94394910,0x2dfe154394910,0x27fe1d4394910,0x2bf2197394910,0x3775ce4394910,0x27f61e4394910,0x2bfa1a4394910,0x3bb19062cc910,0x37b61c62cc910,0x3bbd9062cc910,0x36f5d064cc910,0x2f760c64cc910,0x27f61c64cc910,0x33f9d864cc910,0x35f5d554cc910,0x33f9d954cc910,0x27f21974cc910,0x27fe1574cc910,0x2f760e54cc910,0x27f61e54cc910,0x33f9da54cc910,0x39fd9654cc910,0x33f9db64cc910,0x2bfa1843d8910,0x3b7d8c43d8910,0x2bfa1943d8910]
private def triD8Page29 : Array Nat := #[0x2bfa1a43d8910,0x3afd9243d8910,0x33f5d363d8910,0x2bf61363d8910,0x35f5d5540c520,0x33f9d9540c520,0x35f5d55310520,0x33f9d95310520,0x3afd915310520,0x35f60d7510520,0x33f610764c520,0x33f614764c520,0x33fa10764c520,0x33f1d9544c520,0x33f1da544c520,0x2bfa1a544c520,0x3afd92544c520,0x27f617744c520,0x33f1d87350520,0x2fba087350520,0x2bfa187350520,0x33f20c7650520,0x33f60c7650520,0x33f6147650520,0x33fa0c7650520,0x33fe0c7650520,0x33fe147650520,0x33f1d95350520,0x35fdd55350520,0x33f1da5350520,0x2bfa1a5350520,0x27fa1e5350520]
private def triD8Page30 : Array Nat := #[0x377dce5350520,0x3b71cf6350520,0x2bfa1f6350520,0x33f1db7350520,0x27f6177350520,0x33f6047650d20,0x33f6147650d20,0x33fa047650d20,0x33f1d84354520,0x2df6144354520,0x2bfa184354520,0x3afd904354520,0x33f60c7654520,0x33f6107654520,0x33fa0c7654520,0x33fa107654520,0x33f1d94354520,0x2bf2194354520,0x39f1d95454520,0x33f1da4354520,0x2bfa1a4354520,0x33f1db4354520,0x2df6174354520,0x2bfa1b4354520,0x33fd937354520,0x35f5d5548c520,0x33f9d9548c520,0x27fe15748c520,0x27f61e548c520,0x33f9da548c520,0x2bfa1a548c520,0x33f9d95390520]
private def triD8Page31 : Array Nat := #[0x33f5d36390520,0x2bf2194394520,0x2bfa1b4394520,0x33f5d36394520,0x33f9d953d0520,0x2bf61243d8520,0x27f2197110930,0x33f2067610930,0x33fe067610930,0x27f61c4218530,0x2bfa184218530,0x3bd6046218530,0x2bfa086418530,0x2bf2194218530,0x37b9c94218530,0x2fde054218530,0x27fe1d4218530,0x3af1924218530,0x27f61e4218530,0x2bfa1a4218530,0x33f1927218530,0x36f5d34218530,0x2fd6074218530,0x27f61f4218530,0x2bfa1b4218530,0x3af5d06418930,0x33fd917118930,0x33f1d86250530,0x27fa1c6250530,0x33f2087650530,0x33f6087650530,0x33f6147650530]
private def triD8Page32 : Array Nat := #[0x33fa087650530,0x33fe087650530,0x33fe147650530,0x33f1d95250530,0x33f1da5250530,0x2bfa1a5250530,0x33f1db6250530,0x33f9db6250530,0x33f2047650930,0x33f6047650930,0x33f6147650930,0x33fa047650930,0x33fe047650930,0x33fe147650930,0x27fa1b7150930,0x33f1d84254530,0x2bfa184254530,0x3afd904254530,0x33f1d94254530,0x2bf2194254530,0x33f1da4254530,0x2bfa1a4254530,0x33f1db4254530,0x2bfa1b4254530,0x27f2197190930,0x2bfa184294530,0x39fd944294530,0x2bf2194294530,0x2bfa1a4294530,0x2bfa1b4294530,0x39fd974294530,0x2ef61062d0530]
private def triD8Page33 : Array Nat := #[0x27f61c62d0530,0x33f9d862d0530,0x33f9d952d0530,0x27f61e52d0530,0x33f9da52d0530,0x39fd9652d0530,0x33f9db62d0530,0x27f21971d0930,0x2bfa1842d8530,0x3afd9042d8530,0x2bf61062d8530,0x2bf21942d8530,0x3af19242d8530,0x2bfa1a42d8530,0x3afd9242d8530,0x2bfa1b42d8530,0x2bf61362d8530,0x2bf60464d8930,0x33fd9171d8930,0x2bf60764d8930,0x2bfa086318540,0x35f5d53218540,0x37b9c93218540,0x27fe1d3218540,0x35f5d63218540,0x27f61e3218540,0x33f18e7218540,0x33f608764c540,0x33f614764c540,0x33fa08764c540,0x33f1d9524c540,0x33f1da524c540]
private def triD8Page34 : Array Nat := #[0x33f614764c940,0x33f1d83254540,0x33f1d93254540,0x33f1da3254540,0x33f1db3254540,0x33f9d9528c540,0x27f61e528c540,0x33f9da528c540,0x2bfa1a528c540,0x2bf2193294540,0x2bfa1a3294540,0x27f61e52cc540,0x2bf60c62d8540,0x2bf60f62d8540,0x2bf60462d8143,0x2bf60762d8143,0x2bf60765d8143,0x3d718d5310950,0x35f9d95310950,0x3d7d8d5310950,0x27f61c4218550,0x39f54c6218550,0x39f1915318550,0x27f61f4218550,0x27f61c4318950,0x39fd915318950,0x33fd917318950,0x27f61f4318950,0x2dfe055350950,0x39fd903254550,0x35fdcc6254550,0x39fd907354550]
private def triD8Page35 : Array Nat := #[0x39fd913254550,0x39fd923254550,0x39fd933254550,0x35fdcf6254550,0x39fd937354550,0x2dfe055390950,0x3d718d53d0950,0x35f9d953d0950,0x3d7d8d53d0950,0x39fd9153d8550,0x39f54f62d8550,0x33fd9173d8950,0x2bf60f64d8950,0x33f5d9540ca10,0x33f5da540ca10,0x27f61e540ca10,0x39f5955310a10,0x33f5d95310a10,0x27f61e5310a10,0x33fdd9544ca10,0x2bf61a544ca10,0x2fba0a544ca10,0x27fa1e544ca10,0x33fdda544ca10,0x2bf6184354a10,0x2bf61b4354a10,0x33f5d9548ca10,0x27f61e548ca10,0x2bf6184394a10,0x27f61c4394a10,0x2bfe197394a10,0x36f5d34394a10]
private def triD8Page36 : Array Nat := #[0x2bf61b4394a10,0x27f61f4394a10,0x33f5d954cca10,0x33f5da54cca10,0x27f61e54cca10,0x39f59553d0a10,0x33f5d953d0a10,0x2ef61253d0a10,0x27f61e53d0a10,0x33f5d9540c620,0x33f5d95310620,0x33fdd9544c620,0x33f5d9548c620,0x33f5da548c620,0x2bf61a548c620,0x27f61e548c620,0x2bf6184394620,0x33f5d16394620,0x2bf61b4394620,0x39f59553d0620,0x33f5d953d0620,0x33f58d7110a30,0x33f58f7150a30,0x33f58d7190a30,0x33f5d952d0630,0x33f5da52d0630,0x27f61e52d0630,0x33f58d71d0a30,0x2bfe056458232,0x2bf6066458232,0x2bfe016458632,0x33f5937058632]
private def triD8Page37 : Array Nat := #[0x33f5917198232,0x39f5943254640,0x2bf6183254640,0x27fa1c3254640,0x33fdd83254640,0x27f21d3254640,0x33fdd93254640,0x2bfe193254640,0x2bf61a3254640,0x27fa1e3254640,0x33fdda3254640,0x39f5973254640,0x2bf61b3254640,0x27fa1f3254640,0x33fddb3254640,0x33f5d9528c640,0x33f5da528c640,0x2bf61a528c640,0x2bf6183294640,0x2bfe193294640,0x2bf61a3294640,0x2bf61b3294640,0x27f61e52cc640,0x2bf6103258650,0x2bfe113258650,0x2bf6123258650,0x2bf6133258650,0x33f2017610e52,0x33fe017610e52,0x35f5d5540c720,0x33f5d9540c720,0x33f5da540c720]
private def triD8Page38 : Array Nat := #[0x35f5d55310720,0x33f5d95310720,0x35f60d7510720,0x33fdd9544c720,0x2bf61a544c720,0x33fdda544c720,0x37e1cc7050720,0x2bf6187350720,0x33fdd87350720,0x35fdd55350720,0x33fdd95350720,0x3b71cd6350720,0x2bf21d6350720,0x2bf61a5350720,0x33fdda5350720,0x37edcf7050720,0x33fddb7350720,0x2bf6187150f20,0x2df6144354720,0x2bf6184354720,0x33fdd84354720,0x33fdd94354720,0x2bfe194354720,0x39fdd95454720,0x2bf61a4354720,0x33fdda4354720,0x2df6174354720,0x2bf61b4354720,0x33fddb4354720,0x33f5937354720,0x2bf6124358720,0x35f5d5548c720]
private def triD8Page39 : Array Nat := #[0x33f5d9548c720,0x33f5da548c720,0x2bf61a548c720,0x33f5d95390720,0x33f5d16390720,0x2bfe194394720,0x33f5d16394720,0x2bf61b4394720,0x35f5d654cc720,0x33f5d953d0720,0x33f5da53d0720,0x2df6144254730,0x2bf6184254730,0x33fdd84254730,0x33fdd94254730,0x2bfe194254730,0x39fdd95454730,0x2bf61a4254730,0x33fdda4254730,0x2df6174254730,0x2bf61b4254730,0x33fddb4254730,0x2f760c4294730,0x2bf6184294730,0x2dfe154294730,0x2bfe194294730,0x2bf61a4294730,0x2bf61b4294730,0x33f5da52d0730,0x39f5943254740,0x33fdd83254740,0x33fdd93254740]
private def triD8Page40 : Array Nat := #[0x33fdda3254740,0x39f5973254740,0x33fddb3254740,0x3bf211650c810,0x3bfe11650c810,0x3bf2096510c10,0x3bfe096510c10,0x3bf21165cc810,0x3bfe1165cc810,0x2ff61c4318910,0x3bf5d06318910,0x3bf9d06318910,0x3fb2094318910,0x3bf2194318910,0x37f21d4318910,0x3f75cd4318910,0x2ff61d4318910,0x3f79cd4318910,0x3fbe094318910,0x2ffe1d4318910,0x37fe1d4318910,0x3bf2197318910,0x37f5d17318910,0x37f9d17318910,0x2ffe117318910,0x3f75ce4318910,0x2ff6124318910,0x2ff61e4318910,0x2ff6127318910,0x37f9d27318910,0x37f210764c910,0x37f610764c910]
private def triD8Page41 : Array Nat := #[0x37fa10764c910,0x37fe10764c910,0x37f1d87250d10,0x3fe6007250d10,0x3bf6187250d10,0x2ffa187250d10,0x3bfa187250d10,0x37fdd47250d10,0x37f2087650d10,0x37f6087650d10,0x2ffa087650d10,0x37fa087650d10,0x37fe087650d10,0x37f1db7250d10,0x2ffa1b7250d10,0x37fdd77250d10,0x37f60b7550d10,0x2ffa0b7550d10,0x37fa0b7550d10,0x2ff61c4394910,0x37f5d17394910,0x37f9d17394910,0x37f9d27394910,0x3fb61062cc910,0x3fba1062cc910,0x3fb20943d8910,0x37fe1d43d8910,0x2ff61243d8910,0x3bf20c7650520,0x3bfe0c7650520,0x3bf1917118930,0x2ffe117118930]
private def triD8Page42 : Array Nat := #[0x3fb1c86250530,0x3bf1d86250530,0x2ff21c6250530,0x2ffa1c6250530,0x3fbdc86250530,0x3bf2087650530,0x3bfe087650530,0x3bf1db6250530,0x2ffa1f6250530,0x3bf1d83254540,0x3bf1db3254540,0x37f5c57018943,0x2ffe057018943,0x3bf18c4218550,0x3df54c4218550,0x3bfd8c4218550,0x3bf18f4218550,0x3df54f4218550,0x3bfd8f4218550,0x3df1d03254550,0x3dfdd03254550,0x3df1d33254550,0x3dfdd33254550,0x3bf18c42d8550,0x3df54c42d8550,0x3bfd8c42d8550,0x3bf18f42d8550,0x3df54f42d8550,0x3bfd8f42d8550,0x3bfdd83254740,0x3bfddb3254740,0x202981b4101b241c1e46]
private def triD8Page43 : Array Nat := #[0x281140c0da8194141e86,(natLimbs [0x243242,0xb41740c83819181a02c8]),0x183b40e41c1b60258106,(natLimbs [0x282,0x781843417d41681e0307]),(natLimbs [0x2,0x341fc028148894100fc7]),(natLimbs [0x280,0xb41d42281a8140d84387]),(natLimbs [0x3000b41,0xd42281a816c014100d89]),0x142141e81a8141b54106,(natLimbs [0x3,0xd42341e8194100dc7]),(natLimbs [0x143,0x142140f41e8194100dc7]),0x282281a8144354100d86,(natLimbs [0x2001,0xe81a816c0140d4100d88]),(natLimbs [0x142,0x141e81a81541140c0c07]),0x2001e81941140c0dc6,0x142141d41140e8180dc6,(natLimbs [0xd,0xc0c241240d8198164207]),0x181981641240c43c5,(natLimbs [0x6,0x341142d41e8140fc7]),0x141e8180dc1b04,0x141e8180dc1b04,(natLimbs [0x3000,0xb41142ec028180c80d88]),0x142d40681a8141b541c6,(natLimbs [0x143280940,0xb41142e81a81541c0d89]),0x242f4118181800e45,(natLimbs [0xdc0c242,0xf41243340d8198164209]),(natLimbs [0x243,0x242f41340d81843d8147]),0x143340e8180dc1b05,0x143340e8180dc1b05,(natLimbs [0x2001,0xf41142ec028180cc0d88]),(natLimbs [0x142141d42,0xf41143340e81a8140c09]),(natLimbs [0x282142141f41142,0xd43340cc0281a8140d8b]),0x243340d8181800e85]
private def triD8Page44 : Array Nat := #[0x281a8141b043c4,0x143140941e81a8141b06,(natLimbs [0xca40,0xe42f4118181b58164208]),(natLimbs [0xe42,0xf41181b40181442025c8]),0x28181b40dc3,0x301b0141b043c4,0x30181b00dc3,0x301b0141b0c204,0xc134001b70180585,0x5b0181b40dc4,(natLimbs [0x1a4c30c1,0xcc0c0df018c13014c209]),0xc30c0b018c1f0141b06,(natLimbs [0xc2cc1,0xcc0ec130181b7014c208]),(natLimbs [0xc1,0xcc10c0c1b41b30180dc7]),0x3018c1c1b30144,0x301b0141b0c1c4,(natLimbs [0xc1,0xcc0f01b0141b4c20c107]),(natLimbs [0xc3301,0x4c0f01ac101b0c200dc8]),(natLimbs [0x142c88,0xb41281741fc000fc8308]),(natLimbs [0x283,0x341142e81a8140d843c7]),(natLimbs [0x141,0xd42341142e81a8141b47]),0x142341e8180dc1b05,0x142341e8180dc1b05,(natLimbs [0x281,0xf40d43281a8140d84387]),(natLimbs [0x143142,0x141f40e8168194100c08]),0x28194100dc1b44,0x28194100dc1b44,(natLimbs [0xdc0c,0x243340d81a4118164208]),0x281a8154201b04,0x281941c1b28144,(natLimbs [0xc,0xa40d8181b58164124207]),0x6000141d4128140fc6]
private def triD8Page45 : Array Nat := #[0x283281a81443941c0d86,0x141e8168181b54105,0x3000d41e8194100dc6,0x143141d40d4128180dc6,0x283143281941443883c6,(natLimbs [0x48,0x981a41781fc000f04307]),(natLimbs [0x3381,0xc00a82281a4164100d88]),(natLimbs [0x8,0xe82381fc0141411e8187]),(natLimbs [0x282,0xd42e80541681843483c7]),(natLimbs [0x2c00781,0xe822819416c0140c0d89]),(natLimbs [0x182d82,0x381d80581a4144340d88]),0x282942a81941043483c6,(natLimbs [0x2801781,0xe822c0281941140c0d89]),0x182181a41240c4445,(natLimbs [0x5a82381c02,0x3c0341142d42b4140fca]),(natLimbs [0x2048,0xb41242f81fc018181108]),(natLimbs [0x340fc0,0x282381d42a81882c25c8]),(natLimbs [0x2d42b41400543,0x340f81e822c0004c0d8b]),(natLimbs [0x2a82381,0xc01740d4328180d80809]),(natLimbs [0x2801,0x582381e43340d8180e88]),(natLimbs [0x240182,0x381ec3142b41643504c8]),(natLimbs [0x2,0xc01282381e8188300dc7]),(natLimbs [0x2,0xc01182381d81b4001107]),(natLimbs [0x3,0xe42f4134018181487]),(natLimbs [0x2,0xb81d8204cd81b40011c7]),0x302381cc10c0d0470186,(natLimbs [0xc3,0x2c0f02381cc2f0190447]),0xc32c0f02381f0190446,0x302381cc2cc0f0190446,0x381e82142e8194320446,(natLimbs [0x143,0x142f41141681883c0d87]),(natLimbs [0x3282381,0xc00ac028194140800d89])]
private def triD8Page46 : Array Nat := #[(natLimbs [0x2048b41,0x242e41781fc018180ac9]),(natLimbs [0x242,0xf41241582381c1980a07]),(natLimbs [0x7,0x682381fc0281882c1107]),(natLimbs [0x143,0x142f40e81941483c0d87]),(natLimbs [0x2c01182,0x381e43340e4158180a49]),(natLimbs [0x142,0xa81740d43281843883c7]),0x381d82243181a44502c6,0x2c01340181a4141506,(natLimbs [0x243,0x381d82340181902e4287]),(natLimbs [0x2,0xb81d8204cd81b4000f07]),(natLimbs [0x242,0xf81d8234018190324287]),0x2c01340181a40c1486,(natLimbs [0x19942b41,0x781e823c0202e8194309]),(natLimbs [0x208d43142,0xb41781e82281843a02c9]),(natLimbs [0x6341,0x542b81e823c014100fc8]),(natLimbs [0x143,0x341680942a81843883c7]),(natLimbs [0x3142b41,0x400b81e82004d4100d89]),(natLimbs [0x2048b41,0x642a41381fc018180ac9]),0x142f41542a81883c4346,(natLimbs [0x282,0x942b41142e81843483c7]),0x381d82242d81a4450306,0x242f41182181a40c4446,(natLimbs [0x282142,0x281d41e8194148384348]),(natLimbs [0x2001,0xe819416c0281140c0d88]),(natLimbs [0x142,0x141d41681940c8380d87]),(natLimbs [0xd,0x803681a81141540e8207]),(natLimbs [0x282942,0xb41d4154228188384348]),(natLimbs [0x2801540,0xec0341d4200628100d89]),(natLimbs [0x142942,0x341d41540e8188380d88]),0x242341d81981044640c6,0x2801581981043c1186,(natLimbs [0xda42b41,0x643340d81983a4218109])]
private def triD8Page47 : Array Nat := #[(natLimbs [0x243,0x242b41740d81843d8107]),(natLimbs [0x142802001f41,0x6c0143340c04e8100d8a]),(natLimbs [0x142942141,0xf41681943340c8380d89]),(natLimbs [0x282142,0x141f40d4328188384448]),0x340d43142a81902e83c6,(natLimbs [0x243,0x242b41740d8181b08387]),(natLimbs [0x2801681,0x2c0340d43281807c0d89]),(natLimbs [0x143142,0x941740d41e8188380d88]),(natLimbs [0x143142,0x941740d41e8188380d88]),(natLimbs [0x243,0x340fc0181a4298110207]),0x243340d8101980e45,(natLimbs [0x243,0x242a40f41581903a4207]),(natLimbs [0x341,0x58134001f842181825c7]),(natLimbs [0x2c3240,0x241542b41581243504c8]),0x2001e81a8108300dc6,0x2001f4018198101106,0x280174018198101186,(natLimbs [0x243,0x242a41740d81903a4207]),(natLimbs [0x2801,0x643340d81b4004218108]),0xc33018c141fa038c206,0x2c2ac14c0803a04d0906,(natLimbs [0xc3,0xc2ac0c183018c220387]),0xc30c0f018c16038c206,0xc28c17018c0e038c206,(natLimbs [0x143142,0x141f40e8194148380d88]),(natLimbs [0x143142,0x141f40e8194148380d88]),(natLimbs [0x2001,0xe43340e4158198100a48]),(natLimbs [0xd803,0xa43340d81a4158124208]),(natLimbs [0x142,0x941740d43281883843c7]),(natLimbs [0x142942141,0x741d43340e8188380d89]),0x28016c0181842013c6,0x2001f40181a41413c6]
private def triD8Page48 : Array Nat := #[0x243240d81a41503a4206,(natLimbs [0x3,0xe42341f4018181347]),(natLimbs [0x2,0x801642341d81b40013c7]),0x2001f40181a40c1346,0x242a41581a40d03a4206,(natLimbs [0x142,0x141f41542a8188384347]),(natLimbs [0x142942,0x141f41681940c8380d88]),(natLimbs [0xd803,0xa42b41581a40d8124208]),0x242b41581981043e40c6,(natLimbs [0x282,0x942941541e8188384347]),(natLimbs [0x142,0x941d41681940c8380d87]),0x103181981242a41c5,(natLimbs [0x182,0x381e43340f4001301987]),0x242781d82240d03a4286,(natLimbs [0x2,0x401982381f40240c1347]),0x281d41e8194144388346,(natLimbs [0x2001,0xe81a415c0241280c0d88]),(natLimbs [0x282,0x942b41d4228184388347]),0x242341d81980c4464106,(natLimbs [0x2b41,0xc01642281a41280c0d88]),(natLimbs [0x242,0xe42b41741181843d80c7]),0x242d81a42903d80c5,0x242f41180c1980e45,(natLimbs [0x2c01242,0xb41581980f4004201689]),(natLimbs [0x2801,0x642f41181b40042180c8]),(natLimbs [0x2,0x1e42f4134018181107]),0xc20c1301b00d0445,0xc2cc1f01b00d0445,0xc2ec1301b00d0445,0xc1cc1301b00d0445,(natLimbs [0x142,0xd41f4114168188340d87]),(natLimbs [0x2001,0xe42f41241581980c0a08])]
private def triD8Page49 : Array Nat := #[0x142b41142e81883443c6,(natLimbs [0x242,0xe42341f41181844580c7]),(natLimbs [0x2,0xc01242341f4018181107]),0x241f40181902e42980c6,(natLimbs [0x208142,0x941f41681a80c43a02c8]),(natLimbs [0x282,0x141f41542a8184388347]),0x242b41581980c43e4106,0x142a81541e8188344386,0x181980d02e44641c5,0x340c82a43c1304,0x5c8308288434105,0x2341c8408308281306,0x83341082882643c5,0x3000c82843c1305,(natLimbs [0x182846781,0x642341f81bc000f04309]),(natLimbs [0x3182,0x400f81982b81443c1388]),0x340e41c8408281305,(natLimbs [0x88a82781807781682,0x810341d423c01410830c]),(natLimbs [0x3000b81682,0x807341d421412c000d8a]),(natLimbs [0x2b41,0x7082381b816c0340c8]),0x2001ec014108281046,0x381982582a41240c43c6,(natLimbs [0x381982,0x582b81640fc0102e4208]),0x1408408281301045,(natLimbs [0x2001f81,0x6828071412c0140c0d89]),(natLimbs [0x302,0xb02781b814c1103cc0c7]),(natLimbs [0x15341,0xd40d42042e028c120408]),(natLimbs [0x302,0xb02781b816c12c0d03c7]),(natLimbs [0x302,0xb02781b814c30c1103c7]),(natLimbs [0x42,0xf41cc0cc2202a0414107]),(natLimbs [0x2c0,0xcc30c2141202842e0407]),0x34100bc83084141c8286]
private def triD8Page50 : Array Nat := #[(natLimbs [0x7542,0xf41381682bc0141c1048]),(natLimbs [0x3282b81400,0xa82781ac0141c05c0d8a]),(natLimbs [0x142f41,0x140b81682941c8400d88]),(natLimbs [0xf406582846781,0x642f413c0381a41c430b]),(natLimbs [0x1,0x801642f4138158281bc7]),(natLimbs [0x243,0x242f41340f81b81443c7]),(natLimbs [0x182802001,0xf81781ac0042c1f04309]),0x2001c8288400f05,(natLimbs [0x282802001f81682,0x781ac0143340c05c0d8b]),(natLimbs [0x142d42341,0x143340f8168288400d89]),(natLimbs [0x1,0x801643340d82b8141d87]),(natLimbs [0x3000,0xd82781982b8174001388]),(natLimbs [0x3000,0xd82b81642f4134001408]),(natLimbs [0x2001,0xd82781982b81740011c8]),0x341f4108308288405,(natLimbs [0x182846781,0x741e42381bc0011c4309]),(natLimbs [0x7542f41088a82781b81,0x682942341fc00100830d]),(natLimbs [0x283341,0x140942f81682884043c8]),0x381b81443042c43c5,(natLimbs [0x3,0xf81582ac0042c1407]),(natLimbs [0x142281,0xf40d4338168284388408]),(natLimbs [0x3182400f81982,0xb81642341f40042c220b]),(natLimbs [0x2001,0xd82781982b8174000f08]),(natLimbs [0x240,0xf8158281b64124210407]),0x1028c1102503cc0c5,0x2c12c0d02902503c5,0x2c0cc3102903cc110246,0x341c8308288434105,0x83141c8294108405,0x341c832c008288274106,0x3000ec0141c8281306,(natLimbs [0x6582,0x982781b817c0241c0f08])]
private def triD8Page51 : Array Nat := #[(natLimbs [0x89282781807781,0x682941c103c01410830b]),(natLimbs [0x283,0x381540a82941c4388407]),0x42d41d40e028c120406,(natLimbs [0x13,0xcc0e02a02443cc1141c7]),(natLimbs [0x2c1,0xc0cc2d41e02a02443c7]),(natLimbs [0x6400,0x381982581e4140f04308]),(natLimbs [0x5,0x800381982581e4140f07]),(natLimbs [0x182d82,0x781980641581c4340d88]),(natLimbs [0x182,0x781bc0241582e40e0207]),(natLimbs [0x7,0x381a827c0141411e81c7]),0x282781a81d4144341b46,(natLimbs [0x282,0xe80540541681c4348407]),(natLimbs [0x2e82781,0x8006c0140c04a81c0d89]),0x182781a41240c4445,0x282781a81d4104341b46,0x282941681d4104348406,(natLimbs [0x2,0x801541140e81c0d80707]),(natLimbs [0x3000b81,0xa82405a42f41281c0d89]),0x381982443042d81c4446,0x2c0182442c1f825d81c6,(natLimbs [0x5b41,0x142d42b417c0281c1048]),0x143341142e81c8404446,(natLimbs [0x2242,0xf41046781bc0181c1108]),(natLimbs [0x10b81801,0x182442ac0045d81c4309]),(natLimbs [0x5d43,0x142b41740fc0281c1308]),(natLimbs [0x2e82781,0x800542b41681c0640d89]),(natLimbs [0x282,0xf40d40543281c4448407]),(natLimbs [0x9182,0x781b40e433c0181c1348]),(natLimbs [0x2b81801,0x5826c0042d81c4302449]),(natLimbs [0x2,0x801542f41281c0640d87]),(natLimbs [0x142d41,0x741143340e81c8400d88]),(natLimbs [0x2801,0x582781a43340d81c0e88])]
private def triD8Page52 : Array Nat := #[(natLimbs [0x381,0x9826c3243542981c0dc7]),(natLimbs [0x2,0xc01282781a81c8300dc7]),(natLimbs [0x3,0xd82781b40181c1347]),(natLimbs [0x2,0xc01182781981f4001107]),(natLimbs [0x140,0x381a82742d4388308847]),(natLimbs [0x3,0xd82781b40181c1747]),(natLimbs [0x2,0xb8198244cd81f40011c7]),(natLimbs [0x2,0x801582781b40181c13c7]),(natLimbs [0x3,0x182781800d81c4441207]),(natLimbs [0x2242f41,0x46641781bc0181c0ac9]),0x198264141c181c5,(natLimbs [0x143,0x142f41141681c8400d87]),(natLimbs [0x3282781800,0xac0142f41281c0480d8a]),(natLimbs [0x5982,0x781b40e433c0181c1208]),(natLimbs [0x16,0xc02f8198241e844581c7]),(natLimbs [0x2c01182,0x781a43340e41581c0a49]),(natLimbs [0x7,0x381a827c0281c82c1107]),(natLimbs [0x6445c02,0xb819827c0181c4cc0f09]),(natLimbs [0x3,0xd82781b40181c1207]),(natLimbs [0x1a010c02c01,0x381982740181e414430a]),(natLimbs [0x2,0xb8198244cf40181c0f07]),(natLimbs [0x2,0xc01182781981e40c1807]),(natLimbs [0x2,0x801582781b40181c0f07]),(natLimbs [0x2242b41,0x446641381bc0181c0ac9]),(natLimbs [0x8,0x542b417c0141281c1047]),(natLimbs [0x143,0x341680942a81c4388407]),(natLimbs [0x3000,0x942b41407141281c0d88]),(natLimbs [0xd982,0x781a42b417c0181c0f08]),0x341540542a81c8404346,0x242f41182581e40c4446,(natLimbs [0x282,0x941741142e81c4348407]),(natLimbs [0x302,0x781bc00c13028c0c8207])]
private def triD8Page53 : Array Nat := #[(natLimbs [0x2,0x801741d422c0082c1047]),0x182781a42341e40c4446,(natLimbs [0x2982,0x781982f8104cc43c1188]),(natLimbs [0x203,0x381a82542341c4341b07]),(natLimbs [0x282941,0x781282f41d4204348408]),(natLimbs [0x2942341,0xc01781a82540c0d80809]),0x428c22c1d41602e0406,(natLimbs [0x43,0x2c1d41542202e040c0c7]),0xc21414c0e02c42a0406,(natLimbs [0x14b41,0xd41542043202cc0e0408]),(natLimbs [0x282,0x781a82f81341740c83c7]),(natLimbs [0x17,0x802001c43084042882c7]),(natLimbs [0x142802001f41682,0x781943340ec0005c0d8b]),(natLimbs [0x282142,0x340d43381282c4448408]),(natLimbs [0x2801,0x682f812c0006541c0d88]),(natLimbs [0x143141,0x740f81282d41c8400d88]),0x182781a43340c0e41b06,(natLimbs [0x3000,0xe42b41582f8134001408]),(natLimbs [0x240381,0x9826c3142b41643505c8]),(natLimbs [0x2001,0xe82781a82f8108300dc8]),(natLimbs [0x2001,0xd82781982f8134001108]),(natLimbs [0x2b81,0x982582f8104cf4001188]),(natLimbs [0x2801,0x582f81243340f4001408]),(natLimbs [0x243,0x241740f81182d0424207]),(natLimbs [0x282,0xe82781b81143141483c7]),(natLimbs [0x2001d82781,0x982f81243340e4140a4a]),(natLimbs [0x19c10d82c02001,0xd82781b813402414430b]),0x243381182e4150424206,(natLimbs [0x3182400f81,0x982f81341e420428180a]),(natLimbs [0x19c11582c02982642,0x341f81b8104cf400430c]),(natLimbs [0x2001,0xd82781982f81240c1808]),(natLimbs [0x381a41,0x582582f8134010324208])]
private def triD8Page54 : Array Nat := #[0x242b41781b81240c43c6,(natLimbs [0x142,0x381282f4154288404347]),0x28016c0141c82c1046,(natLimbs [0x282,0x941781282d41c4348407]),0x43141d41602cc0e0406,(natLimbs [0x11,0xc1602e02443cc0d41c7]),(natLimbs [0xc1,0x6c0cc3141e02e02443c7]),(natLimbs [0x2801,0x582f81181c1974001988]),(natLimbs [0x2,0x401982f81181e40c1807]),0x241981e40c05c1805,0x302f81301c4401805,(natLimbs [0x19,0x7810c0b02cc1818301c7]),0x301c19805c4444,(natLimbs [0x10,0x407702f81301c0d84347]),0x302f810c1818301c5,0x302f810c0c0d80874006,0x22c008302104,0x182781a42341e4104446,0x2801641043c0fc5,(natLimbs [0x282941,0x780e83341d4204388408]),(natLimbs [0x176c2,0x2c1ec1141417c1e00fc8]),0x428c22c1d4160320406,0x42ec1d416032040c106,(natLimbs [0x2c1,0xd41417f81ac101e20307]),0x428c120314160405,0x20301b02103,0x428c2ec114160320406,(natLimbs [0x14b41,0xd41542042e030c120408]),(natLimbs [0x282,0x781a83380f41741083c7]),(natLimbs [0x2001f81a82405,0xa42f41283380dc000d8b]),0x2001ec008308241206,0x2001c42c4288400fc6]
private def triD8Page55 : Array Nat := #[0x380e83341142c4448406,(natLimbs [0x283002801780,0xdc0242f41006241c0d8a]),(natLimbs [0x2,0x8016c0083082541c1b07]),(natLimbs [0x142d41,0x741380e83141c8400d88]),(natLimbs [0x2801582,0x781a42f41183380c0e49]),(natLimbs [0x2,0xc01242b4174004200fc7]),(natLimbs [0xc,0x888805b8182100dc8307]),(natLimbs [0x2,0x1e42b41740042c0fc7]),0x2801740241c42c0fc6,(natLimbs [0x2,0x801642f4134004200fc7]),(natLimbs [0x2,0x1e42f41042b4000fc7]),(natLimbs [0x283,0x282781b80d42d41483c7]),(natLimbs [0x2001d82781,0xa42f41183380e4140a0a]),0x28016c008308241386,(natLimbs [0x242,0x341e42f41381b80c4447]),0x2001f40241442c0fc6,(natLimbs [0x2,0xc01242341f4004280fc7]),(natLimbs [0x2,0x801642341f40042c0fc7]),(natLimbs [0x283,0x282781b80d42941083c7]),(natLimbs [0x2,0x1f41542ac008301307]),0x242b41781b80e41043c6,(natLimbs [0x282,0x380e8334154284388407]),0x28016c0141c8301306,0x42d41d416030c120406,(natLimbs [0x13,0x4c1603202443cc1141c7]),(natLimbs [0xc1,0x6c10c2d41e03202443c7]),(natLimbs [0xc2,0x341e030c1602c4414187]),(natLimbs [0x14,0xac1cc2203044141a02c7]),0x141a0301d83,0x14814203202c43c0d86,(natLimbs [0x42,0x2c020d60cd41e03202c7]),0x302f8100644401805]
private def triD8Page56 : Array Nat := #[0x303380c08043c0d85,(natLimbs [0x2,0xb41d4208cf8014101047]),(natLimbs [0x2,0x801642341e40c42c0e07]),(natLimbs [0x2801,0x542341e82781b80011c8]),(natLimbs [0x42ec1,0xd4160678001c0c120248]),(natLimbs [0x302,0xb027818180c130208347]),(natLimbs [0x2,0xb818c0f8002110202307]),(natLimbs [0x45f41d42206,0x41c204a024c1380042ca]),(natLimbs [0x2,0x801702781b8010200f07]),(natLimbs [0x2,0x801702781b80102011c7]),(natLimbs [0x2,0x801702781b80102013c7]),0x2c0cc3042c1e44,(natLimbs [0x2,0xb41142c8cf80141c1047]),(natLimbs [0x143002,0x801740c82f80141c1308]),(natLimbs [0x2,0x801643340c42c0e01387]),0x830c22c1cc101e45,0xc22c1cc101e04,0xc10c0c1e43,0x2864c101e68244,0x286682442c1e44,(natLimbs [0x83,0xe1827429048c1c1b07]),(natLimbs [0x53,0x78278194280dcc108647]),0xc1cc101e03,0x286741445c1fa8245,0x242b41586582442c0e06,0x1c1dc0e0381e44,(natLimbs [0x2b41,0xd42142f4108cf8001048]),(natLimbs [0x280142,0x341ec2d82781a8390648]),(natLimbs [0x1445,0xe42341e43340c0e042c8]),(natLimbs [0x2,0x801682781b80082c1187]),0x2801780141d4101046,0x2c2e83941d40c1e45]
private def triD8Page57 : Array Nat := #[0x2801442e41e40c0e06,(natLimbs [0x2,0x801682781b80141c11c7]),(natLimbs [0x302,0x781b00ec1cc2083b0287]),(natLimbs [0x42d41,0xe067802048c101c20248]),(natLimbs [0x2088,0xb81682b41fc014100fc8]),0x341e8094228184388446,(natLimbs [0x4a42,0x341fc0182b8158180f08]),(natLimbs [0x3341c00,0xa421c0281804a4100d89]),(natLimbs [0x8282,0xb81542341fc0281811c8]),(natLimbs [0x142,0xf41e8054228184348447]),(natLimbs [0x2,0xd82b81401181843c1187]),0x28228194104348445,0x182981a41240c43c5,(natLimbs [0x6142,0xf41381682bc0141c0fc8]),(natLimbs [0x4a42,0xf41182b817c018181188]),(natLimbs [0x3242f41000,0xf81582981a41ec000d8a]),(natLimbs [0xd,0x943340fc0141e8181347]),(natLimbs [0x143,0x142f40d41e8188440d87]),(natLimbs [0x2c01182,0xb81643340d81a41c0d89]),(natLimbs [0x243,0x242f41340d82981843c7]),(natLimbs [0x2001d82b81,0x642f41243340d8180d8a]),(natLimbs [0x2,0xc01182b8174018181187]),(natLimbs [0x3,0xe42f4134018181487]),(natLimbs [0x2,0x1d82b81740181811c7]),(natLimbs [0x2,0xc01243340f4018181487]),(natLimbs [0x3,0x2c1c00cc230150401307]),0x2001f015040c101046,(natLimbs [0x3,0x2c1000cc2f015040c1c7]),0x2001f01504011c5,0x3301400d040c1c1306,(natLimbs [0x8301,0xb02b816c32c0c08c0d88]),(natLimbs [0x1282b81,0x488942f41341fc000fc9])]
private def triD8Page58 : Array Nat := #[(natLimbs [0x4a42,0x341d82b817c0181811c8]),0x8000281811813482c6,(natLimbs [0x2f41c00642,0x243340dc0004a8180d8a]),(natLimbs [0x1182,0xb8158184804304200d88]),0x281f40d4328184388446,(natLimbs [0x2001f40,0xe431c0281804a4100d89]),(natLimbs [0x2,0xc01242341f40043015c7]),(natLimbs [0x2,0x1d82b8174018180f07]),(natLimbs [0x6,0x381682bc0141d4100fc7]),0x283141e8184388445,(natLimbs [0x4,0x982b817c0241d8180f07]),(natLimbs [0x8,0xa82b817c0281941c11c7]),0x283281941443a81c0d86,(natLimbs [0x3,0xe81e8194154100947]),0xd800181d81a4140f06,0x7c00281941411e81c6,(natLimbs [0x282,0xe80681941443681c0d87]),(natLimbs [0x2c00,0x6819416c0281d40c0d88]),0x281e81818140c0945,0x202641640d82d81c5,(natLimbs [0x182,0xd80581a41581c4340d87]),0x282a81d4104340d85,(natLimbs [0x2801,0x6c0281e81941140c0d88]),0x281d4101e540c4,0x181d81a41240c4445,(natLimbs [0x5b41142,0xd42b417c0281e8180a89]),(natLimbs [0x3000d42,0xb41542f41281e8180949]),(natLimbs [0x7,0x741242fc0181d8181107]),(natLimbs [0x5d43,0x142b41740fc028181388]),0x142b41681e8180941b46,(natLimbs [0x2d42b41400,0x6c0143340c04e81c0d8a]),(natLimbs [0x282,0xf40d43281e8180d84447])]
private def triD8Page59 : Array Nat := #[(natLimbs [0x2801542,0xf41143340e81e8180949]),(natLimbs [0x2,0x801543340e81c0d40d87]),(natLimbs [0x142b41,0x142d43340e81a81c0d88]),(natLimbs [0x2,0x801643340d81d8180e87]),(natLimbs [0x2d42b41,0x401001681e81b4000a89]),0x2c01340181d8181106,0x281e8180941804,(natLimbs [0x3,0xe42f4134004281407]),0x2801740181d81811c6,(natLimbs [0x102,0xb018c02c30c3502d07c7]),0x3018c1018340007c5,0xc0f40018301c0605,0x301c04c1b04444,0xf301f0181804345,(natLimbs [0x283341,0x140942e81941681c0d88]),(natLimbs [0x3,0xb41142e8180c80d87]),(natLimbs [0x3000,0xd42f41281e8194140948]),(natLimbs [0x8f41,0x241642fc0181d8180ac8]),(natLimbs [0x3000,0xe42f41241581d8180a08]),0x7400281e81882c1106,(natLimbs [0x142,0xd43340e81941681c0d87]),(natLimbs [0x2c01,0x143340e81e8194140948]),(natLimbs [0x2c01,0x243340e41581d8180a48]),0x281740d43281c0d84386,(natLimbs [0x2801,0x543340e81e8194100948]),0x2c0134004324141406,0x2801740181981c0f06,0x2c01340042a40c1406,(natLimbs [0x6142,0xb417c0281d4100aa8188]),(natLimbs [0x281,0xb41680942a81c4380d87]),(natLimbs [0x3142b41,0x400ac0281c04d4100d89]),0x1542a8181bd4105]
private def triD8Page60 : Array Nat := #[(natLimbs [0x7741,0x641242bc0181d8180ac8]),0x281e8181b140c0945,0x242f41181d81844640c6,(natLimbs [0x2,0x801741d4228108401047]),(natLimbs [0x282e82,0xb81341d4228184340d88]),0x2001e82f81140c1e46,0x242341d82d81a40c4446,(natLimbs [0x182,0xc02b8104cd81843c1187]),(natLimbs [0x2801,0x740d43281023884141c8]),(natLimbs [0x2801682,0xf81281943340d41c0989]),(natLimbs [0x142a81740,0xd43282f81141e8180d89]),(natLimbs [0x2801,0x582f81243340d8180e48]),(natLimbs [0x3,0xe42b4174004201307]),(natLimbs [0x2,0x1e82f8128188300dc7]),(natLimbs [0x2,0x1d82f8134018181107]),(natLimbs [0x2,0xb81182c4cf4018181187]),(natLimbs [0x2,0x801643340f4004201307]),0x302f810c20c0f0190446,0x302f810c30c1f0190446,0x302f812c1ec0f0190446,0x302f810c1cc0d0470186,(natLimbs [0x340,0xd43381282e8194140d87]),(natLimbs [0x2001e82,0xf81281943340d4140989]),(natLimbs [0x282c02001f81,0x1c0243340c0724140d8a]),(natLimbs [0x2801542341,0xe82f81143340e818098a]),0x2001f4004324141306,(natLimbs [0x3,0xe42341f4004281307]),(natLimbs [0x2,0x801642341c4334001307]),0x2001f40042a40c1306,0x242b41582d81a40c43c6,0x2801681141c8401046,0x282d41d40c1e45]
private def triD8Page61 : Array Nat := #[(natLimbs [0x2,0x801643340f4004241387]),0x43142b414c0e02e03c6,0x2401b40042a40c1386,0x424c2ac1541a02e03c6,0x424c32c0d41a02e03c6,0x42941a02cc1603c5,0x424c1602d41a03c5,0x43141a02cc0e03c5,0x424c0e02d41a03c5,0x43141602cc0e03c5,0x428c0e02d41603c5,(natLimbs [0x2,0x942341c8cd4108400fc7]),(natLimbs [0x282,0xa83380f41d4204380d87]),(natLimbs [0x2942341,0xc016c028180d94100889]),0x3000341d4201e54106,0x242341d83181a4104446,(natLimbs [0x142,0xc02b4108cd41c8400fc7]),0x283380e81941c1b009c6,(natLimbs [0x2801683,0x380f41142ec000d00d89]),(natLimbs [0x282942a83,0x380f41142e81941c0d89]),0x242f41183380c1980e46,0x34164281b24218180886,(natLimbs [0x2c01242,0xb41583380d81b4000b89]),(natLimbs [0x242,0xb41242c18181a4200887]),(natLimbs [0x2801642,0xf41183380d81b4000b89]),0x7e83380e8181804386,(natLimbs [0x2,0x1e42f4134004281047]),0x301818008843c4,0xc101800d40904,0x303380c04c4441b05,(natLimbs [0x282142380,0xe83341142e8194140d89]),(natLimbs [0x2001,0xf41142ec028180cc0d88])]
private def triD8Page62 : Array Nat := #[(natLimbs [0x283,0x380e81942f41018009c7]),(natLimbs [0x2801542341,0xd42f41283380e81809ca]),(natLimbs [0x242,0xe42341f4118318184447]),(natLimbs [0x2,0xc01242341f4004281047]),(natLimbs [0x142,0x802001f4154108400fc7]),(natLimbs [0x282281,0xb41542a83380c4380d88]),(natLimbs [0x142802001f41,0x6c0283380d41004c0d8a]),0x1542a8181dd4105,0x242b41583181a41043c6,0x2801541d4108400fc6,0x281683380d41c0d84386,(natLimbs [0x2801,0x683380e81941d41009c8]),(natLimbs [0x2,0xb41d4208cf8014100fc7]),(natLimbs [0x2,0x801542341f80281811c7]),(natLimbs [0x2,0xb41142c8cf80141c0fc7]),0x242f41241c8401805,(natLimbs [0x2801740,0xd43141f80281821482c9]),(natLimbs [0x3,0xcc22c1f8030181347]),(natLimbs [0x2,0xc010c22c1f8030181107]),0x2001f803018c101106,(natLimbs [0x3,0xcc2ec10c1f0181807]),0x300cc1f01805c1805,(natLimbs [0x2,0xc010c32c0cc1f0181807]),0x2001f8030190280f06,0x3000f8030190281386,0x2c0138030190281186,0x2001f80102b01811c6,0x3000f800c1f0181346,0x2c013800c1f0181106,(natLimbs [0x2,0x1cc2ec138030181107]),(natLimbs [0x2b41,0xd42142f4108cf8000fc8]),0x2801780281882c1186]
private def triD8Page63 : Array Nat := #[0x2801780141d4100fc6,0x2801780141e81811c6,(natLimbs [0x2,0x801702381f800c101047]),(natLimbs [0x2,0x801702381f8010240f07]),(natLimbs [0x2,0x801702381f80102411c7]),(natLimbs [0x2801,0x702381cc2ec138001048]),0x283381a82541443883c6,(natLimbs [0x7282,0x381f81a827c0141411c8]),(natLimbs [0x282,0xf81a80682541443483c7]),(natLimbs [0x182d82,0x58064158218d04340d88]),(natLimbs [0x2,0x8016c014108208240a87]),(natLimbs [0x5b81f81a82682000,0xd42b417413c0142c0a8c]),0x341142f81a82483c4446,0x341341483082483c5,(natLimbs [0x143085f40,0xf81e823417c0013082c9]),(natLimbs [0x282,0xf40d43381a82444483c7]),0x340f41482c82483c5,(natLimbs [0x2f81f81801282,0x682000f41542b4000a8b]),(natLimbs [0x302,0x702381f818c11044c0c7]),(natLimbs [0x302,0x381f02781ac12c0d0447]),(natLimbs [0x302,0x702381f818c30c110447]),(natLimbs [0x302,0x702381f818c2cc0d0447]),(natLimbs [0x7282,0x381f81a827c0082c1108]),(natLimbs [0x281,0x740d43381a82443883c7]),(natLimbs [0x9381f81a82682,0xd42b417c014100a8b]),0x341542883082541083c6,(natLimbs [0x341400,0xd429410866c008240bc8]),(natLimbs [0x2f81f81800682,0x682000a42b415c000a8b]),(natLimbs [0x282,0xb41142f81a82443483c7]),(natLimbs [0x2,0x801642341e40c0d40d87]),(natLimbs [0x2,0x1e82781a8108300dc7]),0x3027818c20c0f0110446]
private def triD8Page64 : Array Nat := #[0x3027818c30c1f0110446,0x302781ac1ec0f0110446,0x3027818c1cc0d0470106,0x340d43381a82483843c6,(natLimbs [0x2001,0xe827819c000ce8100d88]),0x282b81a82541c4348386,(natLimbs [0x2,0x801643340f40181c1307]),0x2401b40181e40c1346,(natLimbs [0x2801541,0x2c0341d42007280c0d89]),(natLimbs [0x381,0x982642341d80e4104447]),(natLimbs [0x2b81,0x801582580e41043c0b88]),(natLimbs [0x2802401801,0x542f412c0280c0840d8a]),(natLimbs [0x142,0x802542f41141c8340d87]),(natLimbs [0x24002801,0x642f41182781980c0e49]),(natLimbs [0x242,0xb4164138198250364207]),(natLimbs [0x2c01182,0x781a42b41580f4000b89]),(natLimbs [0x2001,0xd82781a42b41740011c8]),(natLimbs [0x2,0x801582781b40241c11c7]),(natLimbs [0x2801582,0x781a42f41180f4000b89]),(natLimbs [0x2001,0xd82781a42f4134001108]),(natLimbs [0x302781,0xac1cc23c00c130288308]),0x3027818c20c1300d0446,0x3027818c2cc1f00d0446,0x302781ac1ec1300d0446,0x3027818c1cc1104700c6,(natLimbs [0x142,0xb41142f81a82483443c7]),(natLimbs [0x242,0xe42341f41182580c4447]),(natLimbs [0x2b81,0x801582580ec0042c0b88]),(natLimbs [0x2,0x1d82781b40241411c7]),(natLimbs [0x2c01,0x242341d82781b4001108]),(natLimbs [0x2801,0x642341d82781b40011c8]),0x242b8198264110364206]
private def triD8Page65 : Array Nat := #[(natLimbs [0x2001f41,0x5428071412c0280c0d89]),0x282781942941280c83c6,(natLimbs [0x142,0xb81a81682541c4388347]),(natLimbs [0x243,0x80843581981443c1b07]),(natLimbs [0x12102042,0x341c03581ac014108cc9]),(natLimbs [0xdc8614201b,0x741c1b281a815c0f410a]),(natLimbs [0xd,0x542141c1b281b4108cc7]),(natLimbs [0xdc0c148d42,0x341c8cc862817411c0ca]),(natLimbs [0xde0d40c142,0x1c0d40f41c8634108cca]),(natLimbs [0x2541b400,0xe42341fc028188cc1209]),(natLimbs [0x2001b48cc42,0x141dc0dc02818120254a]),(natLimbs [0x25420003,0x242341fc02819c0c1209]),(natLimbs [0xdc0d,0x88cf41086181443ec0c8]),(natLimbs [0x12042,0xf41c0ed81ac002548]),(natLimbs [0xf00ed02042,0x341f81ac00c0d413814a]),(natLimbs [0xdc0d40cdc1c1b,0x142141e81b40e817410b]),(natLimbs [0xd40c,0xd41281a81740c1b1c1c8]),0x1421c1e81a8141b340c6,(natLimbs [0xd,0xc1b281b40e815c1f4107]),(natLimbs [0x25,0x4023c000fe816411c1c7]),0x1c1dc000fc2544,0x255c1fc028164100fc6,(natLimbs [0x1e,0x41b741e815c0c1b20d47]),(natLimbs [0xc086141,0x1c0d40f41c1e60d48cc9]),(natLimbs [0x141,0xd4201b28180de0cc2287]),0x1c1e8181b20cc4,0x43d819816c0c1b341c6,(natLimbs [0xfcc1,0x3d81740181b41cc0c8]),(natLimbs [0x20cc8cc88843942f40,0xdc0f41281a8140d843cc]),(natLimbs [0x20cc,0x8cc88407c43942f40dc0,0xe4034128180d9c1e814e]),(natLimbs [0x20cd0ccc2cc20c1,0xcc12c0dc0f0180c00dcb]),(natLimbs [0x1f,0xd0ccc11c0cc210d40dc7])]
private def triD8Page66 : Array Nat := #[(natLimbs [0x9008ac0,0xdc0dc1301b01643c0d89]),(natLimbs [0x10ccc90c20c1,0xec0dc0dc130180dc0c0a]),0x218c2f0180ddc102286,(natLimbs [0xda0cd0c,0xec0dc0f403016c1d0d49]),(natLimbs [0x20cd0ccc2cc1,0x2c0dc0ec1f0180c00dca]),(natLimbs [0x10cc0c0c9,0x2c0dc0ec1f019c100dc9]),(natLimbs [0xdc86142341,0x1b741c1a6815c0e0d4a]),(natLimbs [0xdc86142,0x3411c0c1b741e0d48cc9]),(natLimbs [0x1ac0c1c1,0xd40c0df41281a0cc22c9]),0xde81b411c1c1b60cc6,(natLimbs [0x242,0x140341d819816c0c1b07]),(natLimbs [0xf,0xc0234018180e4c0c2547]),(natLimbs [0x11502,0xe7818c13400c0f8148]),(natLimbs [0x20cd49340,0xdc0c43f4128180d80dc9]),(natLimbs [0x20cd49340,0xdc0dc1f4128180d80dc9]),(natLimbs [0x1080808c0043,0x643341d8198174101a4a]),(natLimbs [0x1082c0,0x8035818031412c010c88]),(natLimbs [0x143,0x1c0a02e81a815c0341c7]),(natLimbs [0xdc8601b,0x741c1a6816819c0f4109]),0xc341e81b4108cc1a46,(natLimbs [0xdc0d40c,0x341c8cc862817411c0c9]),(natLimbs [0xdc0d,0x5c0c1b741c8634108cc8]),(natLimbs [0xdc0d80d,0x48cf41c861817412c0c9]),(natLimbs [0xe,0xc0d581ac014110cac0c7]),(natLimbs [0xec08,0x3818c0ec014104878148]),(natLimbs [0x105d02082281,0xc03541003181ac00244a]),(natLimbs [0x3081bc002341e,0xdc00822411c0e414158b]),(natLimbs [0x1b40d423,0x6823c001ea4128184cc9]),(natLimbs [0x1ed81c1b5c0,0xc246822411c02416818a]),(natLimbs [0x3,0x28181efc01c0e4102447]),(natLimbs [0x1b781,0xc00e823c024104cc1588]),(natLimbs [0x2004cf81dc0,0xc1b6822411c02414158a])]
private def triD8Page67 : Array Nat := #[(natLimbs [0x1590208200e,0xf81d416c01412c0d818a]),(natLimbs [0x1020822c0403802,0xf81d4140dac0140d050b]),(natLimbs [0xe902082,0x381ec0141540ec110509]),0x181e821c024101f85,(natLimbs [0x3082281d01e41,0x6c0803502142ac010d4b]),(natLimbs [0xd803,0x482281d022c004cd0d48]),(natLimbs [0xed02,0x82281ec01416c0d0d48]),(natLimbs [0xee44402d02082,0x301f410c0c862c03414b]),(natLimbs [0x4502,0x82301f400c134141f88]),(natLimbs [0x101e81,0x282141740282d4328188]),(natLimbs [0x4502,0x82301f400c0f4148d48]),(natLimbs [0x242e42902082281e41,0x5016c0581ac0103140cc]),(natLimbs [0x242,0xc80443b40d81883c4447]),(natLimbs [0x82281ec0,0x403802d40d81ac010cc9]),(natLimbs [0xe882,0x281d81940ec02c110cc8]),(natLimbs [0xe40d941,0x4022c1d40ec018110509]),(natLimbs [0x1ca09,0x142341e818839c1740c8]),0x242341dc028101f85,0x44581ac0d03b41443c6,(natLimbs [0x4482,0x422c1f4018134141f88]),0x446c1d81903b416c0c6,0x45810c0f4034148d06,0x14201ce81883b40c1806,0x24201cd81883b40c1806,(natLimbs [0xe,0x4021819812c1ec010cc7]),0x1cb41e818839c1740c6,0x2819c024141e84,0xe4021819416c001e86,(natLimbs [0xd484,0xf41fc002124228180f08]),(natLimbs [0x18084,0xdc1642341dc028180f08]),(natLimbs [0x18002,0xa42341fc02819c140f08]),(natLimbs [0x3c42,0xa415012c0180ec1d0d48])]
private def triD8Page68 : Array Nat := #[(natLimbs [0x12011402c422c1,0xf4174100e581980e444b]),(natLimbs [0x42802241,0x50100e6c0180c4810d49]),(natLimbs [0x86,0x642a416c1104d03443c7]),(natLimbs [0xf086402882042,0x2c1c0dd80f400c1104cb]),(natLimbs [0x82042281c41,0xc0df80c137400c13818a]),(natLimbs [0x102,0x842a415032c1381a43c7]),(natLimbs [0x19,0x84280dd80ec1104e43c7]),(natLimbs [0x3102,0x80df818c1f40045f80c8]),(natLimbs [0x204243d02a41,0x6c1011103381b402c1ca]),(natLimbs [0x6604243c02c42,0x80dec1180d04f402c1cb]),(natLimbs [0x86442c02882,0x24100dd80f4008d104ca]),(natLimbs [0x2842081,0xdec1d80f4008d504c9]),(natLimbs [0x102842,0xac1e416c110334038188]),(natLimbs [0x2c42,0xac1c0dec1180d04e43c8]),0x242a416c1103504ec1c6,(natLimbs [0x2,0x80dcc1180f40104c8d07]),(natLimbs [0x381813,0x40dcc1f417400c1380c8]),(natLimbs [0x102842,0xac1e41503340381ac108]),(natLimbs [0x42,0x80dec1d80f40104ec107]),0x3d41580ec02c1d0d46,(natLimbs [0x2,0xe541580ec004810d47]),(natLimbs [0x244402c422c1f41,0x1980e580d81ac03414b]),(natLimbs [0xf0820422c1,0xc04581b400c1341580ca]),(natLimbs [0x42c82,0x241340004580f4148d08]),(natLimbs [0x4442,0x812c1f40180f4148d48]),(natLimbs [0x244488,0x181980f40341482ec1c8]),0x44c1180f4034148d06,0x3410825c0c82a43c5,(natLimbs [0x7803,0x142341d412828c0e8408]),(natLimbs [0x3,0x241d42084082ac0c1307]),(natLimbs [0x3042241d01,0xe816c080350218281c4a]),(natLimbs [0x341,0xe42241040d8284318407])]
private def triD8Page69 : Array Nat := #[(natLimbs [0x2a02042301c01,0x680c4080ee4100d9840b]),(natLimbs [0x282902,0x42301ec0c4388400d88]),(natLimbs [0xf00ec08c02b01,0xf81b814c0c43d412840b]),(natLimbs [0x82842241d01,0xe8140ec0d90201c6c0ca]),(natLimbs [0xd902,0x882b017412c0c84043c8]),(natLimbs [0x3,0x242341f816829c0c1c47]),0x242341f815c0e8281c46,0x10641c82b4108405,(natLimbs [0x241,0xd41f42082a41084011c7]),(natLimbs [0x2,0x2482542201d41d81981,0x5c0943682a02dc02410d]),(natLimbs [0x242e41,0xd41f4201048288401308]),(natLimbs [0x12c03241,0xec0d42040c8288414109]),0x1815c1e82a4101b85,0x2181682a411c1c1b86,0x341cc13028c0f0405,(natLimbs [0x10002,0xc1041f41d029040c0c8]),0x2c0d04102814c1305,0x150011c0e02543c2386,(natLimbs [0x432c12c0c02,0x41d02842c2440f1040a]),(natLimbs [0xc3002b41f81b816c1,0x2c0c14c40c41041f040c]),0x11d02a421040c0ec106,(natLimbs [0x11c42381b81,0x415341ec0c42cc13040a]),(natLimbs [0x15011c02b81,0xb814c32c0f41cc13040a]),(natLimbs [0x12c430c2c02,0x2c0c41c11d029040c10a]),0x7841202a04143014c6,0xc32c0e02b412024c3c6,(natLimbs [0x23442d42341,0x43241082884141ec0ca]),(natLimbs [0x342f81,0xb81741141cc0c43e8248]),(natLimbs [0x3002b81,0x942f81741141cc0e8409]),(natLimbs [0x2b81b81,0x741142d41cc0c4328409]),(natLimbs [0x234200032,0x42c42f819815413c0181,0x9c034102541ee41dc0d0]),(natLimbs [0x2,0x42c42c82b81b413c001b,0x5c0dc0025423482641cd])]
private def triD8Page70 : Array Nat := #[(natLimbs [0x1e,0xc1b442dc0e41c8402547]),(natLimbs [0x25420003082b81bc0,0x8241ee42f411c0e41cc]),(natLimbs [0x242f81b8158141b,0x7411c0fc0181825641cb]),(natLimbs [0x2001b,0x5815c0f819c0241c2548]),(natLimbs [0x3,0x82403781941ec002547]),(natLimbs [0xec42c82,0x641381941ec02c0c2549]),(natLimbs [0x381b81701041,0x28001b0c0d41c422840a]),(natLimbs [0xee43c02d02701,0x8817410c0c876c0341cb]),(natLimbs [0x2842381b01,0x1b00ef814c0c486840a]),(natLimbs [0x1bd02c42,0xe82b012c0d41c8400d89]),(natLimbs [0x3042,0xd42341040c82884141c8]),(natLimbs [0x6602c42c02b81b01,0x280c4078140ec485840c]),(natLimbs [0x381,0x642f81b41241c4318407]),(natLimbs [0x1b0,0x3182ac1f81b81741340,0xfc0014081481881e42ce]),0x82882543842c1e845c6,(natLimbs [0x3,0xd02881b014c101bb41c7]),(natLimbs [0x243d02882902482,0x701b01482f402c0f41cb]),(natLimbs [0x103c83043,0x381a80f81443b41d0409]),(natLimbs [0x12c11c,0x43082d02902701881b01,0x481740003ec0cc1341cf]),0x10482884013c1405,(natLimbs [0x2b41f81b81,0x741142d420c0c432840a]),(natLimbs [0x2b81942,0x341f81411c138c0e8409]),(natLimbs [0x283102c42d02b81,0xb81701040883443c840b]),(natLimbs [0x3042d,0x1e81901a815017412c0,0x8035010142c00139828f]),(natLimbs [0x341f81741,0x242e42381840c4318409]),(natLimbs [0x6402a02042381,0xa80f81741c0ec48d840b]),(natLimbs [0x6502c42d02042301f81,0xb8170100ec432c0a840d]),(natLimbs [0x1b002902381b01041,0xef41f814c0c48e840c]),(natLimbs [0x241d41,0xe41342010482884242c8]),(natLimbs [0x3042d41,0xf41040c8401388281409]),(natLimbs [0x1e842,0x41f81781842e40d8408]),(natLimbs [0x183c02842381c41,0xc01601240c0e80d9840b])]
private def triD8Page71 : Array Nat := #[(natLimbs [0x302,0xb02301cc104340d90407]),(natLimbs [0x11408808002902,0x38180e7814c10c0f040b]),(natLimbs [0x102802,0x341f0140e40d8c101b88]),(natLimbs [0x102882,0xa42241e8150401b2c0c8]),(natLimbs [0xe443042d02,0x902701b0174001e8480a]),(natLimbs [0x3082901e81901a81501,0x6c12c0c0e4143400480d]),(natLimbs [0x83301,0xe80c1d84304800d90408]),(natLimbs [0x1b083002902381841,0x280c40b8140e4483040c]),0x1182b8164210402206,(natLimbs [0x283102042301f81,0xb81440c11c42cc13040b]),(natLimbs [0x1b402902381,0xa80f8140e4c1048b040a]),(natLimbs [0x12c11d02902402301881,0xb0148174000e4c10488d]),(natLimbs [0x23,0x441c14c828843411c0c7]),(natLimbs [0x15002b81,0xb81540d41041c43e8249]),0x10482b4101508405,(natLimbs [0x2b81,0xb81541d410c0c4328408]),(natLimbs [0x14,0xf81b814c0c42f41e8407]),(natLimbs [0x2b81,0x8c0c14f81541d4128408]),0x14c84082ac0d41c1306,(natLimbs [0x283102b81,0x840883781541c4388409]),(natLimbs [0x12e81a815016c0803403,0x182941c87014ec01410d]),0x381781843241e4118406,(natLimbs [0x6402b81,0xa80f8140ee4104858409]),(natLimbs [0x42,0xf818c0c14f81741e8407]),(natLimbs [0x203c02b81,0x880f8140ed4104868409]),(natLimbs [0x14c12c82882681901a81,0x5016c000ed41d412c0cd]),(natLimbs [0x102,0x882b41f014842c0f4107]),(natLimbs [0x12c03,0x141c40ec0c8288414108]),0x20c1104341d0281046,0x142c0d02b41d0401306,0x420c3102904341cc2c6,(natLimbs [0x12c430c2c42,0x2c0c11d02904341cc10a])]
private def triD8Page72 : Array Nat := #[0x142c11028c310405,(natLimbs [0x12c07,0xa02802c41204141d4308]),(natLimbs [0xb842,0xc2ec1202a04341cc308]),(natLimbs [0x105c83e83282,0x781840883541443b81ca]),(natLimbs [0x105d02281ac0,0x8034824031412c010c8a]),(natLimbs [0x1b483e82502440,0x483b81a82d41443781cb]),(natLimbs [0x2e81,0xac0403982540ec010c88]),(natLimbs [0x281,0xa43982581ec034141b47]),0x17e41781c48c4360686,0x82400dc038181201706,0x1c0c00381a8241201706,0x30825c038181201706,(natLimbs [0x170,0x3042c825023412c0803,0x7417819428122c0181ce]),(natLimbs [0x1700ec42c42882502341,0x7413818122c0181ec0cd]),(natLimbs [0xec02d02482,0x301b417410c0c886444a]),(natLimbs [0x9102482701,0xb41741181c832c0a444a]),(natLimbs [0x183e02c42f01040408,0xb82781a80c475c0381cc]),(natLimbs [0x16c82,0xd827818432c1044581c8]),(natLimbs [0x382741,0x740f81981cc1083e4288]),(natLimbs [0x3002d82781,0xb41400d81cc1017a444a]),(natLimbs [0x16c02e82541540fc0,0x21f81825f41681dc10c]),(natLimbs [0x25c42b81b41740c1b,0x2825c13c0281c43016cc]),(natLimbs [0x1b0429c1020,0xe827417819c0016c464a]),(natLimbs [0x24802c42b81a82,0x7c0025c21e81dc1016cb]),(natLimbs [0x16f8194141b1c1140,0xfc0282740c25c24a81cc]),(natLimbs [0x1b1c1,0x140c21f415c0281c25c8]),(natLimbs [0x16c02c42,0x900c03b416c0181c25c9]),(natLimbs [0x83d03043282d02,0x700c40483b81844781cb]),(natLimbs [0x16c0e843042882502240,0xd00f81b416c0181ec10d]),(natLimbs [0x3341,0x441340c0e981c8724448]),(natLimbs [0x1b40ea83d02802701,0x440f818c10492c0381cc]),(natLimbs [0x1b0,0x8283d03043102842b01,0x700f81842ec02c0781ce])]
private def triD8Page73 : Array Nat := #[(natLimbs [0x3381b41,0x740e82681cc1082d4449]),(natLimbs [0x340,0xe82741781a81c82d4447]),(natLimbs [0x16c02ec1,0x182781881043044581c9]),(natLimbs [0x2,0x3043202802700c42b81,0x84040800d983c42f81cd]),(natLimbs [0x25c43082,0x481c015c000f042c1a09]),0x82581800281c0f02446,(natLimbs [0x25c18002,0xa827c0381a81dc140f09]),(natLimbs [0x1680de03c42982,0x781b416c1340181ec0cb]),(natLimbs [0x1b503f02,0x4827818c1047443781c9]),0xdc02981cc134141b86,(natLimbs [0x102,0x70181e181f402c101b47]),(natLimbs [0x25,0xdc0f8182104280dc1687]),(natLimbs [0x45dc3,0x1c1000e8278180dc1688]),(natLimbs [0x25c13c0f002,0xdc0e82781a81dc100dca]),(natLimbs [0x11c0f045c03,0x1c1282781a81c0ddc0ca]),(natLimbs [0x16842ac12c3381ac0,0xc0dd8240f181f40045cc]),(natLimbs [0x2b0180f086,0x58242440df40181c45ca]),(natLimbs [0x182c82,0x58100348338194280dc8]),(natLimbs [0x16811c45c42b416c3182,0x6c0f8180df40181ec10d]),(natLimbs [0xdc02b01880e40,0xcc31827417400c10878b]),(natLimbs [0x16813c42b81,0x98240dec0d81f40045ca]),(natLimbs [0x103f02,0x882701781845c43781c8]),(natLimbs [0x2b01,0x80dd824c0f40045c8788]),(natLimbs [0x7a42982,0x781b41740183242d81c9]),(natLimbs [0x283301,0x4081c141448f81c1988]),(natLimbs [0xd842d02902281ac0803,0x4827410031016c010c8d]),(natLimbs [0x88,0x6583e02c42c02701280,0xc40781a414431c0381ce]),(natLimbs [0x283c02480,0xf8180ed41448ec0381c9]),(natLimbs [0xec42d02882502,0x281b411016c02c0d0c8b]),(natLimbs [0xee44402d02482,0x301b410c0c886c03414b]),(natLimbs [0x43002d02a819016c0,0x403a40d00d826c010c8c]),(natLimbs [0x101a81,0x7a82540e82d44681c8])]
private def triD8Page74 : Array Nat := #[(natLimbs [0x4442d02482301881880,0xc1a2c134000f181f414d]),(natLimbs [0x4482c42d02482,0x301ac13400c0f414878b]),(natLimbs [0x7901a81,0x282541740282d43281c9]),(natLimbs [0x281ac0403982,0x581c02d08540ec010cca]),(natLimbs [0x81b01,0x40cb024c0cc2f04701c8]),(natLimbs [0x381,0x242381b41e40c4298407]),(natLimbs [0x2b81,0x981a42341f811c141b88]),(natLimbs [0x381,0xa42341dc178118181b87]),(natLimbs [0xcc02,0xec1f810c201fb040c0c8]),(natLimbs [0x2,0xa41cc2104102f4141047]),0x2401418c0bc4,0x11a02e024c0f414c3c6,(natLimbs [0x430c2001,0x640c42902d040c1c2389]),(natLimbs [0x2c3381,0xb812c0cc1d41443f0248]),(natLimbs [0x2f81b81,0x2c0cc30c1d41442b0409]),(natLimbs [0x2c02,0xb818c33812c0c4cb0408]),(natLimbs [0xc1c11,0xa42102d042c20c0c4cc8]),(natLimbs [0x2f81,0x8118c23812c1c4cf0408]),(natLimbs [0x43,0xc1c11904102f4141407]),0xc902d026415c0e43c6,(natLimbs [0x15,0x381b811414432c1f0407]),(natLimbs [0x2f81,0xb810c1cc0d41442b0408]),(natLimbs [0x2,0xc02b81b810c0c4cb0407]),0x15104102f414c1c1046,(natLimbs [0x14,0x802dc140b8c0c18d43c7]),(natLimbs [0x3141,0xe42010641d02d0424288]),(natLimbs [0x17843002240d40,0xc41f41482c428840238b]),(natLimbs [0x143002ec1f81b41781,0x340c14840c41441e840c]),(natLimbs [0x1f243282f81340c,0x255c1fc0181802141581,0x140f81b41642a8241792]),(natLimbs [0x254,0x82c02381b813c0043340,0xc251c00428825c1c178e]),(natLimbs [0x1c1c1f243,0x381882642805dc001789]),(natLimbs [0x254430022825c1,0xf81bc0340f414428178b])]
private def triD8Page75 : Array Nat := #[(natLimbs [0x254,0x250178022433813c0381,0xb40e82741642a82dc1ce]),(natLimbs [0x251c1,0xd41540e827819c002548]),(natLimbs [0x3c430,0x42882501901681101240,0xd00c17b81b416c02c1cf]),(natLimbs [0x17843082402,0x101240c0e781ac00254a]),(natLimbs [0x1b003102442301881,0xb41481340c0e4882444c]),(natLimbs [0x43240d40c42,0xb41442082c178842c1ca]),0x42143082c842c1d4286,(natLimbs [0x25c23e,0x43002981981340fc0018,0x431c0381140f818238f]),(natLimbs [0x25e,0x43002882401740fc0023,0xc214431c0082e41c238e]),(natLimbs [0x82,0xf81b810825c002384647]),(natLimbs [0x25c18082c02b81b81340,0xfc0243082641dc1418cd]),(natLimbs [0x21485c02801,0x643340fc03813818238a]),(natLimbs [0x21418085f81981340,0xc239c0181b81241c464c]),(natLimbs [0x381,0x243381b40e41c4298407]),(natLimbs [0x1b042a81,0xdd82781ac0d05e43c9]),(natLimbs [0x2,0x882042241c0dc1b905c7]),(natLimbs [0x1b242241c81f01,0x81e083182740105cc0cb]),(natLimbs [0x243c4280dec3,0x2c0d82781905f402c1ca]),(natLimbs [0x86402b01a40c23,0x80dd824c30c1f40105cb]),(natLimbs [0x42ac1c0d,0xec32c0d82781905e43c9]),(natLimbs [0x2b01881801480,0xd824118140c3340105cb]),(natLimbs [0x1b04280d,0xd82781ac1f40105ec0c9]),(natLimbs [0x15010402b01,0x98240dcc1f400c0d05ca]),(natLimbs [0x341f81340,0xe4324238184144298409]),(natLimbs [0x4502c42241,0xc81c81b0108234141b8a]),(natLimbs [0x44502,0xc82e812c0d04341443c8]),(natLimbs [0x4443102d02482301a40,0xc80c0d881b813400238d]),(natLimbs [0x43102c81f01881b01,0x81080f40014011b414c]),(natLimbs [0x15102f01881b01081,0x3400104c1c044c0f414c]),(natLimbs [0x44502,0xc82ec1e811043416c0c8]),(natLimbs [0xcf42842381,0xb812c1f41443140e840a]),(natLimbs [0x2f81,0x942ac1f41781140e8408])]
private def triD8Page76 : Array Nat := #[(natLimbs [0x142823,0x80cf41540c84082c1048]),(natLimbs [0x3c82c82,0x681a81140ec010cec1c9]),(natLimbs [0x2e81f81,0x840e80014b8104ce8409]),(natLimbs [0x82402,0x28180e540ec010cc8808]),0x242241f40c8408804446,(natLimbs [0x2,0x142b414842c1c82c1047]),0x381381842a41e40d8406,(natLimbs [0x241,0xcc20c0d04102d0541047]),(natLimbs [0xc3241,0xcc1d042c2102d0541048]),(natLimbs [0x241d40c05,0x7428c20c1e02e040c309]),(natLimbs [0x18c43002,0x8c2240d02d040c1d0549]),0x104002d0541101405,(natLimbs [0x43,0xc1c11904102c1410547]),(natLimbs [0x241cc1,0xcc0c056c2102d040c308]),0x1040c1d02d0541045,0x28054c1e02e040c306,(natLimbs [0xb,0xc420c0e02cc2b41e0407]),0x3010641d02d0424286,(natLimbs [0xbc42240,0xcc0cc3202e04341cc289]),0x13a032024c13414c3c6,(natLimbs [0x1e0156142032c2ec1,0x10601fb80d416c1f024c]),(natLimbs [0xfec2f81,0xac1380d41443cc1f0249]),(natLimbs [0x3002,0xb818c2ec1380c4cb0408]),(natLimbs [0x1e00fec2ec1,0xec1106208b80d416140a]),(natLimbs [0x160030c2f81b80,0xc138c22c1c429417040b]),0xc9031026415c1243c6,(natLimbs [0x2242,0xf413c03416429c1c0fc8]),(natLimbs [0x481c1,0xe42b41741242dc000fc8]),(natLimbs [0x48242,0x9c1fc0341341642c0fc8]),(natLimbs [0x3c830,0x42c42882781901641101,0x100d01b4140fec02c1cf]),(natLimbs [0xd883042882402101100,0xc0e781b4140fec00480d]),0x42d4100001f81885]
private def triD8Page77 : Array Nat := #[(natLimbs [0x280,0xd0080dc1b583243c2107]),(natLimbs [0x243c02c,0x42901680d0081b6c100d,0xf819827415832c1f400f]),(natLimbs [0x17c138,0x2c42ac1f41680d00b81,0x9825016c100dd83243cf]),(natLimbs [0x17c14e80,0xd00b4000dd832c1c2109]),(natLimbs [0x3c42d02882681a41,0x101100ec01016c1d0ccc]),(natLimbs [0x3082,0x38180e780d4144828408]),(natLimbs [0x82402,0x281900c0e6c010cc4808]),(natLimbs [0x244402d02442301881,0x880c0e7412c0088b414c]),(natLimbs [0x188,0x4503042d02482241081,0x381b80f4000fcc1f414e]),(natLimbs [0x103042e41c81c81a41,0x81080f4001400ff414c]),(natLimbs [0x3102842b81b01,0x44140e40bf80d412840b]),(natLimbs [0x241d4100c,0xf428c20c1e042030c2c9]),0x280ccc1e042030c2c6,(natLimbs [0x241d4140d,0x7424c20c1e03202cc449]),0x240d4c1e03202cc446,0xc20c1e0320d6440c286,(natLimbs [0xe085a04403842,0xf414c0740cc1182603cb]),0x42c4101b41e44,(natLimbs [0x204,0x403b41740d824c2e03c7]),(natLimbs [0x6042ec1c41,0xc23044c0f801417024a]),(natLimbs [0x206503,0xa41ec0e02583b41483c8]),(natLimbs [0x341,0xe802839065c0f4150247]),(natLimbs [0x42c41,0x3044c1cc0f0278014148]),0x341f800c0c2104,0x2410c1141c1b41e45,(natLimbs [0x7,0x941e4124210641e642c7]),0x302441cc0c2301b05,(natLimbs [0x302481a41280,0x341f018180c2cc2b064a]),(natLimbs [0x1e242a81,0x8c0ec1182741583203c9]),0x2866c0d42e8241e45,(natLimbs [0x203,0xec1f81982583242ac107]),(natLimbs [0x242a81a414c0,0xf001827416c1d83245ca])]
private def triD8Page78 : Array Nat := #[(natLimbs [0x242,0xa81982741583245e03c7]),(natLimbs [0x1e242ac1,0xe81b003415825832c109]),(natLimbs [0x286,0x6c0f41542942ec1e8247]),0x203ec1d8324281e05,(natLimbs [0x302,0x641084cc2e03cc2b0647]),(natLimbs [0x85a04403842f41,0xf414c0680182740cc10b]),0x1a81e42,(natLimbs [0xe,0x204741f414c2d82740c7]),0x1c1c83902504a0445,(natLimbs [0x206641,0x740c83903a026c1d0448]),(natLimbs [0x7a45d84642,0x904902641f80242d064a]),(natLimbs [0x13cc5f044c2a40cc0,0xe048c3202780341cc2cc]),(natLimbs [0x3102502042241ec0815,0xd1340340dac01819410d]),(natLimbs [0x102502042241,0xc15c136c01819412c0ca]),(natLimbs [0xf00ee84002902042,0x341f815410c0ec03818c]),(natLimbs [0x242,0xc80443b40d81884443c7]),(natLimbs [0x82902502042,0x241c0fc15ec0140c8d4a]),(natLimbs [0xf00ea84002902042,0x341f81540cc12c03818c]),(natLimbs [0x3042d02281501501,0x2c0803641182ac010d0c]),(natLimbs [0xee43c02d02882,0x7017410c0c862c0341cb]),(natLimbs [0x284302f81701,0x410c0c42141ec03818a]),(natLimbs [0xee84102c02842,0x3013814c0c486c03818b]),(natLimbs [0xec42c82902502281,0x5016411012c02c0d0d0c]),(natLimbs [0xfd02882740,0x15cc1003cc0d81b41ca]),(natLimbs [0x3d02,0x8827017400c0f41c8d48]),(natLimbs [0x3042241e81501501,0x2c0803582901ac010d4c]),(natLimbs [0xee84002902041,0x341f814c0ec0048f818b]),(natLimbs [0x102882741c15c0f,0xf400020c100e5818c0cb]),(natLimbs [0x15c11704002902,0xc100e7814c0f403818b]),(natLimbs [0x2,0x182b8148134002218187]),(natLimbs [0x304282d02042301f81,0x6810413400430c0f818c]),(natLimbs [0x102882402,0x30140e4c0f4008d44809])]
private def triD8Page79 : Array Nat := #[(natLimbs [0x304002902,0xe7814c0c4834038189]),(natLimbs [0x3281,0x6c08035829412c010d08]),(natLimbs [0xec82,0x9026816c01412c0d0d08]),(natLimbs [0xee84002,0xb815410c0ec038184849]),(natLimbs [0x104a42,0xf41c80443981884740c8]),(natLimbs [0x104882902681,0x6c0403802d40ec010d0a]),(natLimbs [0x284,0x430c1381741f81ac007]),(natLimbs [0xea84002,0xb81540cc12c0381847c9]),(natLimbs [0x3,0x2c08035819412c010c87]),(natLimbs [0xdac0403,0x940c02d81d416c010509]),(natLimbs [0x3241,0x6c0803581d42ac010d48]),(natLimbs [0x3042d02,0xac0803641181ac010c89]),(natLimbs [0xec42,0xd02a412c0181ac0d0c88]),(natLimbs [0xee44402,0xf41181cc0ec034148609]),(natLimbs [0x1800e,0xf81cc0d416c0048f8188]),(natLimbs [0x1400ab40,0xc1004581cc0d81b4149]),(natLimbs [0x7,0xa81941740282d43281c7]),(natLimbs [0x4482c42,0xe41181b400c0f4148789]),(natLimbs [0x242e41,0x240c80581d8184441808]),(natLimbs [0x102ac040cc0a842,0x981c02c03981ac0140cb]),(natLimbs [0x101,0xe41642181242984240c7]),(natLimbs [0x240d00,0xc0ca43181242984241c8]),(natLimbs [0xcd01d00,0xe4164218124324298409]),(natLimbs [0x3c82,0xe81181940ec02c1d0cc8]),0x200e581ac008810cc6,(natLimbs [0x13284002c82,0x281c40f812c038184cca]),0xc981240e42984241c6,(natLimbs [0x2640,0xcc300d4c0e03e02cc288]),0x240d4c0e03e02cc286,(natLimbs [0x2a40,0xcc0c174c3203c138c248]),(natLimbs [0x3141,0x642811e41503d02e4248]),0x3011e41903d02e4286]
private def triD8Page80 : Array Nat := #[(natLimbs [0xd883182641,0x680ec101e503104c43ca]),(natLimbs [0x904,0xd903002882042241c01,0x40b1830107400c1104ce]),(natLimbs [0x127,0x4003102882042281c41,0xf80c0dc107400c13818e]),(natLimbs [0x19842a80,0xd0080dd832c1104e43c9]),(natLimbs [0x1b30400310280d,0xc00cc1f80f40045f818b]),(natLimbs [0x19a43c83002c42a80d00,0x80dec1183104f402c1cd]),(natLimbs [0xd903042c02882241300,0xc0dd83380f4008d104cd]),(natLimbs [0x2842241c81300,0xc80c0dd8334008d504cb]),(natLimbs [0x304102882281c41c41,0xdf83380f40045f818c]),(natLimbs [0x2c42ac1e80,0xd0080dec1183104e43ca]),(natLimbs [0xd809c832429826c1,0xe41680d40103104ec10c]),(natLimbs [0x2b00,0xc0dd830c1340104c8d08]),(natLimbs [0x12410704102b41783,0x380c0dcc1cc13403818c]),(natLimbs [0x42a80d00,0x80dec1d83340104ec109]),(natLimbs [0x3c42,0xd02a412c0181ac1d0cc8]),(natLimbs [0xd,0x80200e581ac004810cc7]),(natLimbs [0x19a44402c42,0xe741181888ac03414a]),(natLimbs [0xb103082482042241,0xf400104045818c13414c]),(natLimbs [0x4503042c82482,0x241081380f4034148d0b]),(natLimbs [0x4503082442241c81,0x300c80f40081b4148d4c]),(natLimbs [0x4503,0x82700f400c134148d08]),(natLimbs [0x284003102842a81c41,0x40bf80c256c01413818c]),(natLimbs [0xf201cc0,0xcc2301b800c33028c109]),(natLimbs [0x11a010c0,0xcc2f01b800c33028c1c9]),(natLimbs [0x201e01011cc0,0xcc2301b800c2cc33028a]),(natLimbs [0xf,0xc1f01b800c33028c107]),0x1845c158424100e41146,0x1844019c164100e41146,(natLimbs [0x283282781,0xf81840883541443883c9]),0x35412c004cd0d05,0xed415412c02c0d0d06,(natLimbs [0x282e82502781,0xc40483b81941443483ca])]
private def triD8Page81 : Array Nat := #[(natLimbs [0x2c82381d01ac0403,0x94140a98240d2c0140cc]),(natLimbs [0x182381,0x981b81e41443448e0688]),(natLimbs [0x3042e415015012c0,0x8036411429082c010d0c]),(natLimbs [0xa802d02502081,0xc81b4174100d0c0e444b]),(natLimbs [0xec42c42a41,0x5016411012c010d2c0ca]),0x4440d0432819c101486,(natLimbs [0x3,0x341413340cc108d24447]),(natLimbs [0x82581,0xc0d0447818432c101488]),(natLimbs [0x103043282d02781,0xf00c40483b81844483cb]),(natLimbs [0x43042a416c0403,0x802d01640d00ec010d0b]),(natLimbs [0x3381f81b41,0x740e826820c1082d444a]),(natLimbs [0x381f81b40,0xe82682341481082d4449]),(natLimbs [0xe803102081,0xb41740c0d0c10872444a]),(natLimbs [0xe843042a41,0x501640d00ec010d2c10a]),(natLimbs [0x13681,0xd81e81b82043042a8408]),(natLimbs [0x2c82581,0xf8188104440d04301489]),(natLimbs [0x3,0x341340c15cc148d01d87]),(natLimbs [0x302482,0x781f818c1047443503c8]),(natLimbs [0x2,0x80dcc10c0f4174008d07]),(natLimbs [0x241,0x5016c1014b402c0d0d07]),(natLimbs [0xf003042,0xa416c11042c0d0d045c9]),(natLimbs [0x2a40,0xc80c0dcc334008d045c8]),(natLimbs [0x182c82,0x78198100348314280dc8]),(natLimbs [0xdc02880cc3,0x240f414864c134008d0a]),(natLimbs [0x11c45c03042,0xa415016c0f4010d2c10a]),(natLimbs [0x302882,0x781f01781845c43503c8]),(natLimbs [0xa802902081,0x80140d1827400c0c45ca]),(natLimbs [0x13c42,0xa41501445f4010d2c0c8]),(natLimbs [0xaa01d01641180e42,0x982582381b40183242cc]),(natLimbs [0xf081c81,0xb017027020c0f044c2c9]),(natLimbs [0x283301,0x280c40848d41483c1988]),(natLimbs [0x42d02882501d01,0xa4110100bec000d04ccb])]
private def triD8Page82 : Array Nat := #[(natLimbs [0x42d02882501d01a41,0x10100bc0d2c01416c0cc]),(natLimbs [0xaa44402d02502081,0xc81b4100d2c00c0f414c]),(natLimbs [0x43002d02900ec0,0x403a40d04ac014150d0b]),(natLimbs [0x101d01813,0x281282140e82682d4449]),(natLimbs [0x4443042e41,0x81240c80f4008d3414a]),(natLimbs [0x101d01813281,0x282141740282682d430a]),(natLimbs [0x82c42d02502081c81a41,0x8100ab4000d0c0f414d]),(natLimbs [0x102842a82,0x781f81b01682043ac0c9]),(natLimbs [0xa9028,0x42882281e819019016c0,0x40cec0002d82403940cf]),(natLimbs [0xa9,0x2842882482281d01e81,0x90190140cec0140ec10e]),(natLimbs [0x82,0x42281f8104744350407]),(natLimbs [0xdc02842,0x241d810c0f4174008d49]),(natLimbs [0x24140d,0x413582781ac0d81243c8]),(natLimbs [0x243c0308264140d6c0,0xc13582781b401812c1cc]),(natLimbs [0xdcc3002,0xa40cc1f4158134008d49]),(natLimbs [0x82582,0x181c0348338194280dc8]),(natLimbs [0xdc42241cc3240,0xc02b4148658134008d4b]),(natLimbs [0xd40c403042ac1e41,0x6c0d82781811981243cc]),0x3810c1c4744350405,(natLimbs [0xd,0xc028c1cc0f4174008d47]),(natLimbs [0xd6416c1,0xc13582781b401812c0c9]),(natLimbs [0x304702482042241f01,0x8818c0f40082f415810c]),(natLimbs [0x4442,0x241d810c0f4034148d48]),(natLimbs [0x83,0x43280f41419b810c1c7]),(natLimbs [0x4443,0x240cc1d8134034148d48]),(natLimbs [0x4443042,0x241e40d8134008d74149]),0x44c1cc0f4034148d46,(natLimbs [0xe482402281,0x940ec1c0d9812c010cca]),(natLimbs [0xd,0xa819826c1103507443c7]),(natLimbs [0xdc11,0x1827818196c1180e43c8]),(natLimbs [0x243c02c82641781ac1,0x11182425f40180ec1cc]),(natLimbs [0x2ec1c0d,0xec1011182781980e43c9])]
private def triD8Page83 : Array Nat := #[(natLimbs [0x1e,0x2c1e819825075036c107]),(natLimbs [0xdc11,0x182781ac1f40180ec108]),0x83140cc001b40dc1b06,(natLimbs [0x143,0x814808c000dc2008607]),(natLimbs [0xcd42141,0xc81d410c000dc1b340c9]),(natLimbs [0xd,0xc820c001b043dc1f40c7]),0x830c001b40dc1a45,(natLimbs [0x80,0x8c002000dc0d74108607]),0x15014cc1341cc0f0246,0xc30c0d421c0e41ec106,0x15143241d421c0ec106,0x43102901c41cc2f0246,(natLimbs [0x43002,0x502141ec12c0c0f042c8]),(natLimbs [0xf0480c2,0xd01901441140040f0249]),0x341c413024420c2c5,0x1f002b41cc0041f0246,0x14c42c42341f0245,0x43042101f024c2c5,0x42f41f02441c4,0x42041040c0f0c2c5,0xc124202,(natLimbs [0x15042c420c1,0x241d41c14c430c0f024a]),(natLimbs [0x42,0xcc1241c15202411dc0c7]),0x341cc10423024c305,0x15042341f024c105,(natLimbs [0x43042,0x301c41c41040f024c2c8]),0x15341cc130244,0x341c41c423024c305,0x152c1014dc0c4,(natLimbs [0x87443381981,0x440dc00235410141818a]),(natLimbs [0x23443042,0xc82b81840dc0082641c9]),0x43082781a41dc0c5]
private def triD8Page84 : Array Nat := #[0x43241f81840c4,(natLimbs [0x2c82,0x842281a8141e8c1c8248]),0x822c1c81a0cc0f05,0x5c032c1d80081e42c6,0x242c82041c8188158246,0x826c1e42c81c4,(natLimbs [0xe80da82a82042281e81,0xa81405cc1d826825c00d]),(natLimbs [0x42041,0xd81981541140dc002448]),(natLimbs [0x43082,0x8421c0024442c825c1c8]),0x8204201ea42e8245,0x82442041e42c1e85,0x242c42041c3,0x2c824422c1c4,(natLimbs [0x43,0x182442081c41040e42c7]),(natLimbs [0x5,0xe81c14c481825c000e87]),0x83c42181c0d80ea8406,(natLimbs [0x82,0x42041e80205c1ea8407]),0x182041cc001e80e80d86,(natLimbs [0x8841,0xc8114041b00e41170408]),0x430c0c204220c104806,0x300180c2201b040c4886,(natLimbs [0x1b,0x300008a81041180c4807]),(natLimbs [0x23,0x4152025411c0d40e41c7]),0x2024151c0e41c4,0x1e902902041cc2f0246,(natLimbs [0xc2,0xd02841d0190140f30247]),0x1eb02041c140c2f0246,(natLimbs [0x14,0x882e81f41541540c16c7]),0x341416c1e83,0x18e422c15c0c4,0x341f0241e8c3018c5,0x43082c81c41d42a8246]
private def triD8Page85 : Array Nat := #[0x2482341640cc1c4306,(natLimbs [0x18c16,0xd42881841481040e8248]),0x282442081c41440d4286,0x43042081e8254285,(natLimbs [0x282,0x481f41581140d4141787]),0x28248234141784,0x2482341417ac1c5,0x82d42882041c8128246,(natLimbs [0x19902,0x741680d0000dd01417c8]),(natLimbs [0xd,0xd02741500017d016c107]),0x424c180f302c428c146,0x4cb41cc290cc4,(natLimbs [0x301901,0x28001c0c101b10450588]),(natLimbs [0x103,0x8838c2f01a41505ac0c7]),(natLimbs [0x104701a41,0x5014c2c13240d02d4109]),(natLimbs [0x1b006701,0x9010c101c0c0d0450589]),0x103b01a40e0650580e06,(natLimbs [0x130065044c2f01,0xa41501640cc0d02d410b]),0x1e40df015414c0c1b46,(natLimbs [0x1e,0x40dd832824c330145107]),0x30141b40dd4144,0x18305100df0144,(natLimbs [0x181,0xa802429028c101b10487]),0x838c2d8180e20485,(natLimbs [0x102941680,0xc2e42818013102d4109]),(natLimbs [0x1b,0x1818c12429029048c0c7]),0x18180e20483,(natLimbs [0x130048c2e42,0x902941640cc0d02d410a]),0x10154090001b40dc0f86,0xdd0154090000fac106]
def triD8 : Array (Array Nat) := #[triD8Page0,triD8Page1,triD8Page2,triD8Page3,triD8Page4,triD8Page5,triD8Page6,triD8Page7,triD8Page8,triD8Page9,triD8Page10,triD8Page11,triD8Page12,triD8Page13,triD8Page14,triD8Page15,triD8Page16,triD8Page17,triD8Page18,triD8Page19,triD8Page20,triD8Page21,triD8Page22,triD8Page23,triD8Page24,triD8Page25,triD8Page26,triD8Page27,triD8Page28,triD8Page29,triD8Page30,triD8Page31,triD8Page32,triD8Page33,triD8Page34,triD8Page35,triD8Page36,triD8Page37,triD8Page38,triD8Page39,triD8Page40,triD8Page41,triD8Page42,triD8Page43,triD8Page44,triD8Page45,triD8Page46,triD8Page47,triD8Page48,triD8Page49,triD8Page50,triD8Page51,triD8Page52,triD8Page53,triD8Page54,triD8Page55,triD8Page56,triD8Page57,triD8Page58,triD8Page59,triD8Page60,triD8Page61,triD8Page62,triD8Page63,triD8Page64,triD8Page65,triD8Page66,triD8Page67,triD8Page68,triD8Page69,triD8Page70,triD8Page71,triD8Page72,triD8Page73,triD8Page74,triD8Page75,triD8Page76,triD8Page77,triD8Page78,triD8Page79,triD8Page80,triD8Page81,triD8Page82,triD8Page83,triD8Page84,triD8Page85]
def triH8 : Array (Array Nat) := #[#[0xc7185183017043008008,0xb2400800020091551820,0x4704204e9411c110018,0x211a0060011c0010002,0x1c4104c0422100040424,0xa974df08c6313,0x3f73ca8849d98e4d0,0xe9100034492db41a,0xa7b30054000000234800,0x98000000000000000065,0x74aa1757800000000000,0x14980000001f9720be,0x5289d956d80000000,0x1a08cc56bc4000000,0x200079fc0012cf000000,0x9adda2cbe4b30853da2e,0x2fb16f0cf93a0000004a,0x28560000004373c4cc,0x281170ba00022c0,0x79fb0e400076ff378000,0x3b54000000467,0xe3c800000,0x64000771b02b47a00000,0x18350289a32ae0ed0,0xdadeb531043450aedcd0,0x50f6375d166a90006a87,0x6d0809f644b92d577aa3,0xf4f6830105eb300060e,0x9c000f59939d863ca400,0xc9e6a531415e22cf0ad2,0x9df400428c11820c0018,0x79e35840000004],#[0x3589a0d000210c000,0x15b99d4000665000,0x9eadb4b601b24a000000,0x86a38e5f07b397a000b6,0x1480028a28eb4762123d,0x6ff26610b80000000007,0x31f400044ea1bf151,0xc9b3ce7a1d00020b446e,0x6212a2b810da360000aa,0x400179491f5b04000a0,0x79095ac491fc1945649,0x148000064000880010,0x2a380000000000,0x0,0x15e0e42000,0x2a640000003b5c00,0x95a02501ffbf82886700,0x12b4d61e3100000014,0x41e0007721256cb20000,0x0,0x48c306461a87ac000000,0x2730000987000404,0xb89d58da00000030f600,0x8a43580000014c0f0e80,0x397a9360,0x8ba0007320000444f438,0x71eb5482700000000000,0xc1f800251bec6000,0x67e24000000000000000,0x100006733ae4000000a3,0x3b294e0b8000726bb839,0xfdc00095c00000000004],#[0x8020b1f09200000063bb,0x6b21e01000097f1de2bf,0x384c00089c627a33,0x54db056c4899a403800,0xe5000109f412ca00004e,0x14142120ee747a640786,0xc47f70e2c9c8c000b554,0x705bd2f290a1827a80f8,0x8d020fa1d0d2421a535]]
private def triD9Page0 : Array Nat := #[0x4ec7258d10,0x4bf7458d10,0x47f7558d10,0x4ec7259510,0x4df7359510,0x67d650c810,0x4fd760c810,0x67d6510c10,0x4fd7610c10,0x67d654c810,0x6ee624c810,0x5f7714c810,0x4ff764c810,0x67d6550c10,0x4ff7650c10,0x67d6554810,0x67d6554c10,0x4ff7558c10,0x67c7259410,0x67c7359410,0x67d7259410,0x67d7359410,0x67e7259410,0x67e7359410,0x67f7259410,0x67f7359410,0x67d658c810,0x4fd768c810,0x6dd6390c10,0x67d6590c10,0x4fd7690c10,0x67d6594810]
private def triD9Page1 : Array Nat := #[0x4fd7694810,0x67d6594c10,0x4fd7694c10,0x6dd63cc810,0x67d65cc810,0x4fd76cc810,0x4fd760c420,0x57d7510420,0x4fd7610420,0x4fd7610c20,0x4ff764c420,0x5fb7050420,0x4ff7650420,0x5fb7050c20,0x4ff7650c20,0x67d6554420,0x4ff7654420,0x67d6554c20,0x67d6555020,0x4ff7558c20,0x4ff7559020,0x6f5618c420,0x4fd768c420,0x6f56190420,0x4fd7690420,0x6dd6390c20,0x4fd7690c20,0x6dd6394c20,0x4fd7694c20,0x6bd6495020,0x4fd7695020,0x6dd63cc420]
private def triD9Page2 : Array Nat := #[0x4fd76cc420,0x6bd64d0420,0x4fd76d0420,0x6bd64d0c20,0x4fd76d0c20,0x67d6510430,0x4fd7610430,0x67d6510830,0x4fd7610830,0x67d6550430,0x5df7350430,0x4ff7650430,0x67d6550830,0x6ee6250830,0x5fb7050830,0x4ff7650830,0x67d6554430,0x5df7354430,0x4ff7654430,0x67d6554830,0x67d6555030,0x4ff7559030,0x67d7159430,0x67d7259430,0x67d7459430,0x67e7159430,0x67e7259430,0x67e7459430,0x6f56190430,0x67d6590430,0x4fd7690430,0x67d6590830]
private def triD9Page3 : Array Nat := #[0x4fd7690830,0x67d6594430,0x67d6594830,0x4fd7694830,0x67d6595030,0x4fd7695030,0x6bd64d0430,0x67d65d0430,0x4fd76d0430,0x6bd64d0830,0x67d65d0830,0x4fd76d0830,0x4ff7559032,0x67d6595032,0x4fd7695032,0x4fd760c440,0x4fd760c840,0x5bf744c440,0x4ff764c440,0x6ee624c840,0x5fb704c840,0x5bf744c840,0x4ff764c840,0x67d6554440,0x5bf7454440,0x4ff7654440,0x67d6554840,0x67d6554c40,0x4ff7558c40,0x6f5618c440,0x4fd768c440,0x4fd768c840]
private def triD9Page4 : Array Nat := #[0x4fd7694840,0x6dd6394c40,0x4fd7694c40,0x6dd63cc440,0x4fd76cc440,0x6dd63cc840,0x4fd76cc840,0x4fe760c910,0x6df630c910,0x4fe7610d10,0x6df6310d10,0x4fc764c910,0x4fc7650d10,0x4fe768c910,0x4fe7690d10,0x4fe7694910,0x67f6594910,0x4fe7694d10,0x67f6594d10,0x6ec62cc910,0x4fe76cc910,0x4fd75d8d10,0x5ee720c520,0x4fe760c520,0x6f7610c520,0x6df630c520,0x57d7510520,0x5ee7210520,0x4fe7610520,0x6bf6410520,0x5ee7210d20,0x4fe7610d20]
private def triD9Page5 : Array Nat := #[0x6bf6410d20,0x4fc764c520,0x4fc7650520,0x4fc7650d20,0x4fc7654520,0x67f6555120,0x4fe768c520,0x4fe7690520,0x4fe7690d20,0x67f6594520,0x4fe7694d20,0x67f6594d20,0x4fe7695120,0x6bf6495120,0x4fe76cc520,0x4fe76d0520,0x4fe76d0d20,0x4fd75d8d20,0x4fd75d9120,0x4fe7610930,0x6bf6410930,0x4fc7650530,0x4fc7650930,0x4fc7654530,0x67f6555130,0x4fe7690530,0x4fe7690930,0x67f6594530,0x4fe7694930,0x67f6594930,0x4fe7695130,0x6bf6495130]
private def triD9Page6 : Array Nat := #[0x4fe76d0530,0x4fe76d0930,0x4fd75d9130,0x5ee7295132,0x4fe7695132,0x67f6595132,0x4fd75d9132,0x4fe760c940,0x57d7518540,0x4fc764c540,0x4fc764c940,0x4fc7654540,0x67d6554540,0x4fe768c540,0x4fe768c940,0x67f6594540,0x4fe7694940,0x4fe7694d40,0x4fe76cc540,0x4fe76cc940,0x4fd75d8d40,0x57d750c950,0x4fe760c950,0x57d7510950,0x4fe7610950,0x57d7510d50,0x4fe7610d50,0x4fc764c950,0x4fc7650950,0x57f7550950,0x4fc7650d50,0x77b7054550]
private def triD9Page7 : Array Nat := #[0x57f7354550,0x75c6354d50,0x75f6354d50,0x57f7154d50,0x4fe768c950,0x4fe7690950,0x57d7590d50,0x4fe7690d50,0x57d75cc950,0x4fe76cc950,0x4fe76d0950,0x4fe76d0d50,0x57d7590d52,0x5f9700ca10,0x4fd760ca10,0x5f97010a10,0x4fd7610a10,0x5f97010e10,0x4fd7610e10,0x4ff764ca10,0x4ff7650a10,0x4ff7650e10,0x67d6554e10,0x4ff7558e10,0x4ff7559210,0x4fd768ca10,0x4fd7690a10,0x4fd7690e10,0x4fd7694a10,0x6dd6394e10,0x4fd7694e10,0x4fd7695210]
private def triD9Page8 : Array Nat := #[0x4fd76cca10,0x4fd76d0a10,0x4fd76d0e10,0x5f9700c620,0x4fd760c620,0x5f97010620,0x57d7510620,0x4fd7610620,0x4fd7610e20,0x5ec724c620,0x4ff764c620,0x5ec7250620,0x4ff7650620,0x4ff7650e20,0x5ec7254620,0x67d6554620,0x4ff7654620,0x67d6554e20,0x4ff7558e20,0x4ff7559220,0x4fd768c620,0x4fd7690620,0x4fd7690e20,0x4fd7694e20,0x67d6595220,0x4fd7695220,0x4fd76cc620,0x4fd76d0620,0x4fd76d0e20,0x4fd7610a30,0x4ff7650a30,0x67d6554630]
private def triD9Page9 : Array Nat := #[0x4ff7654630,0x4ff7559230,0x4fd7690630,0x4fd7690a30,0x4fd7694a30,0x4fd7695230,0x4fd76d0630,0x4fd76d0a30,0x67d6555232,0x4ff7559232,0x6bd6495232,0x4fd7695232,0x4fd760ca40,0x4ff764ca40,0x67d6554640,0x4ff7654640,0x67d6554e40,0x4ff7558e40,0x4fd768c640,0x4fd768ca40,0x67d6594a40,0x4fd7694a40,0x4fd7694e40,0x4fd76cc640,0x4fd76cca40,0x4ff7559243,0x57f754ca50,0x57d75d0a50,0x57d75d0e50,0x57d7510e52,0x4fd7610e52,0x57f7550e52]
private def triD9Page10 : Array Nat := #[0x4ff7650e52,0x6dd6390e52,0x4fd7690e52,0x4fd760c720,0x57d7510720,0x4fd7610720,0x4fd7610f20,0x4ff764c720,0x4ff7650720,0x4ff7650f20,0x4ff7654720,0x4ff7558f20,0x4ff7559320,0x4fd768c720,0x4fd7690720,0x4fd7690f20,0x4fd7694f20,0x4fd7695320,0x4fd76cc720,0x4fd76d0720,0x4fd76d0f20,0x5dd7310b30,0x4fd7610b30,0x4ff7650b30,0x4ff7654730,0x4ff7559330,0x4fd7690b30,0x4fd7694b30,0x4fd7695330,0x4fd76d0730,0x4fd76d0b30,0x67d6555332]
private def triD9Page11 : Array Nat := #[0x4ff7559332,0x5dd7395332,0x4fd7695332,0x5bd740cb40,0x4fd760cb40,0x4ff764cb40,0x67d6554740,0x4ff7654740,0x4ff7558f40,0x4fd768cb40,0x67d6594b40,0x4fd7694b40,0x67d6594f40,0x4fd7694f40,0x4fd76cc740,0x4fd76ccb40,0x6fd640c810,0x6fd650c810,0x5fd750c810,0x6fd6510c10,0x5fd7510c10,0x5fe7210c10,0x6fd644c810,0x6fd654c810,0x5ff754c810,0x5fc7250c10,0x6fd6550c10,0x5ff7550c10,0x6fd6354810,0x5fc7254c10,0x6fd6454c10,0x6fc7259410]
private def triD9Page12 : Array Nat := #[0x6fc7359410,0x6fd7259410,0x6fd7359410,0x6fe7259410,0x6fe7359410,0x6ff7259410,0x6ff7359410,0x6fd648c810,0x6fd658c810,0x5fd758c810,0x6fd6590c10,0x5fd7590c10,0x5fe7290c10,0x6fd7694810,0x5fe7294c10,0x6fc4398810,0x6fd4398810,0x6fe4398810,0x6fd64cc810,0x6fd65cc810,0x5fd75cc810,0x6fd650c420,0x5fd740c420,0x5fd750c420,0x6fe620c420,0x6fd6310420,0x6fd6510420,0x5fd7510420,0x6fe6210420,0x6fd6510c20,0x5fd7110c20,0x5fd7510c20]
private def triD9Page13 : Array Nat := #[0x6fd644c420,0x6fd654c420,0x6fe624c420,0x5ff744c420,0x5ff754c420,0x6fd6350420,0x6fd6550420,0x6fe6250420,0x5ff7550420,0x6fd6550c20,0x5ff7150c20,0x5ff7550c20,0x77d5454420,0x6fd6454420,0x5ff7454420,0x6fd6454c20,0x5ff7154c20,0x5ff7454c20,0x5ff7155020,0x6fc4358420,0x6fd4358420,0x6fe4358420,0x6ff4358420,0x6fd5458c20,0x6fd658c420,0x5fd748c420,0x5fd758c420,0x6fe628c420,0x6fd6390420,0x6fd6590420,0x5fd7590420,0x6fe6290420]
private def triD9Page14 : Array Nat := #[0x6fd6590c20,0x5fd7190c20,0x5fd7590c20,0x6fd6394420,0x5fd7494420,0x5fd7194c20,0x5fd7494c20,0x5fd7195020,0x6fc4398820,0x6fd4398820,0x6fe4398820,0x6ff4398820,0x6fd64cc420,0x6fd65cc420,0x5fd74cc420,0x5fd75cc420,0x6fe62cc420,0x6fd63d0420,0x6fd65d0420,0x5fd75d0420,0x6fe62d0420,0x6fd65d0c20,0x5fd71d0c20,0x5fd75d0c20,0x6fd6510430,0x6fe6210430,0x6fd6510830,0x5fd7110830,0x5fd7510830,0x5fe7210830,0x5fc7250430,0x6fd6550430]
private def triD9Page15 : Array Nat := #[0x6fe6250430,0x5ff7550430,0x6fd6550830,0x5ff7150830,0x5ff7550830,0x5fc7254430,0x77d5454430,0x6fd6454430,0x5ff7454430,0x6fd6454830,0x5ff7154830,0x5ff7454830,0x5fc7255030,0x5ff7155030,0x6fc4258430,0x6fd4258430,0x6fe4258430,0x6ff4258430,0x6fd6590430,0x5fd7590430,0x6fe6290430,0x5fe7290430,0x6fd6590830,0x5fd7190830,0x5fd7590830,0x6fd7690830,0x5ff7590830,0x5fd7494430,0x5fe7294430,0x5fd7194830,0x5fd7494830,0x6fd7694830]
private def triD9Page16 : Array Nat := #[0x5fd7195030,0x5fe7295030,0x6fd65d0430,0x5fd75d0430,0x6fe62d0430,0x5fe72d0430,0x6fd65d0830,0x5fd71d0830,0x5fd75d0830,0x5ff7055032,0x5ff7155032,0x5fd7095032,0x5fd7195032,0x6fd650c440,0x6fe620c440,0x6fd650c840,0x5fd710c840,0x5fd750c840,0x5fc724c440,0x6fd654c440,0x6fe624c440,0x5ff754c440,0x6fd654c840,0x5ff714c840,0x5ff754c840,0x5fc7254440,0x6fd6354840,0x5ff7154840,0x5fc7254c40,0x5ff7154c40,0x6fc3258440,0x6fd3258440]
private def triD9Page17 : Array Nat := #[0x6fe3258440,0x6ff3258440,0x6fd658c440,0x5fd758c440,0x6fe628c440,0x5fe728c440,0x6fd658c840,0x5fd718c840,0x5fd758c840,0x6fd6394440,0x5fe7294440,0x5fd7194840,0x6fd7694840,0x5fd7194c40,0x5fe7294c40,0x6fd65cc440,0x5fd75cc440,0x6fe62cc440,0x5fe72cc440,0x6fd65cc840,0x5fd71cc840,0x5fd75cc840,0x7ec620c910,0x6fd640c910,0x6fd650c910,0x5fd740c910,0x5fd750c910,0x5fe720c910,0x5fe760c910,0x7ef620c910,0x7df630c910,0x6ff640c910]
private def triD9Page18 : Array Nat := #[0x6ff650c910,0x6fd6510d10,0x5fd7510d10,0x5fe7210d10,0x5fe7610d10,0x7df6310d10,0x6ff6510d10,0x6fc4318910,0x6fc6318910,0x6fd4318910,0x5fd7318910,0x6fe4318910,0x6ff6318910,0x6fc6418d10,0x5fd7418d10,0x5fe7218d10,0x6ff6418d10,0x5fc764c910,0x6fd644c910,0x6ff644c910,0x6ff654c910,0x5ff744c910,0x5ff754c910,0x5fc7250d10,0x5fc7650d10,0x6fc7650d10,0x5fd7550d10,0x5fe7650d10,0x6ff6550d10,0x5ff7550d10,0x6ff7650d10,0x6ff6354910]
private def triD9Page19 : Array Nat := #[0x5ff7354910,0x5fc7254d10,0x6ff6454d10,0x5ff7454d10,0x7dc638c910,0x5fc768c910,0x6fd648c910,0x5fd748c910,0x5fd758c910,0x6fd768c910,0x5fe768c910,0x6fe768c910,0x7df638c910,0x6ff648c910,0x6ff658c910,0x5ff748c910,0x5ff758c910,0x7bc6490d10,0x5fd7490d10,0x5fd7590d10,0x5fe7290d10,0x5fe7690d10,0x7bf6490d10,0x6ff6590d10,0x5fd7394910,0x6fe7694910,0x5fd7494d10,0x5fe7294d10,0x6fc4398910,0x6fd4398910,0x6fe4398910,0x7ec62cc910]
private def triD9Page20 : Array Nat := #[0x6fd64cc910,0x6fd65cc910,0x5fd74cc910,0x5fd75cc910,0x5fe76cc910,0x6ff64cc910,0x6ff65cc910,0x6fc63d8910,0x5fd73d8910,0x6ff63d8910,0x5fd74d8d10,0x5fe72d8d10,0x6ff64d8d10,0x5fd740c520,0x5fd750c520,0x6ff650c520,0x5fd7310520,0x5fd7510520,0x6ff6310520,0x6ff6510520,0x5fd7110d20,0x5fd7510d20,0x6ff6510d20,0x6fc764c520,0x5fd744c520,0x5fd754c520,0x6ff644c520,0x6ff654c520,0x5ff744c520,0x5ff754c520,0x6fc7650520,0x5fd7550520]
private def triD9Page21 : Array Nat := #[0x6ff6350520,0x6ff6550520,0x5ff7350520,0x5ff7550520,0x6fc7650d20,0x5fd7550d20,0x6ff6550d20,0x5ff7150d20,0x5ff7550d20,0x6fc7654520,0x77d5454520,0x6ff6454520,0x5ff7354520,0x5ff7454520,0x6ff6454d20,0x5ff7154d20,0x5ff7454d20,0x5ff7155120,0x5ff7355120,0x5fd738c520,0x5fd748c520,0x5fd758c520,0x6ff658c520,0x5fd7390520,0x5fd7490520,0x5fd7590520,0x6ff6390520,0x6ff6590520,0x5fd7190d20,0x5fd7490d20,0x5fd7590d20,0x6ff6590d20]
private def triD9Page22 : Array Nat := #[0x5fd7394520,0x5fd7494520,0x6ff6394520,0x5fd7194d20,0x5fd7494d20,0x5fd7195120,0x5fd7395120,0x5fd74cc520,0x5fd75cc520,0x6ff64cc520,0x6ff65cc520,0x5fd73d0520,0x5fd75d0520,0x6ff63d0520,0x6ff65d0520,0x5fd71d0d20,0x5fd75d0d20,0x6ff65d0d20,0x6fc43d8520,0x6fd43d8520,0x6fe43d8520,0x6ff43d8520,0x6fd54d8d20,0x6fd6510930,0x5fd7110930,0x5fd7510930,0x5fe7210930,0x5fe7610930,0x7bf6410930,0x6ff6510930,0x6fc6218530,0x6fc6418530]
private def triD9Page23 : Array Nat := #[0x5fd7418530,0x5fe7218530,0x6fc6418930,0x5fd7118930,0x5fd7418930,0x6ff6418930,0x5fd7119130,0x5fe7219130,0x6fc6250530,0x6fc7650530,0x5fe7650530,0x6ff6550530,0x5fc7650930,0x6ff6550930,0x5ff7150930,0x5ff7550930,0x5fc7254530,0x77d5454530,0x6ff6454530,0x5ff7454530,0x6ff6454930,0x5ff7154930,0x5ff7454930,0x5fc7255130,0x5ff7155130,0x6fc6290530,0x5fd7490530,0x5fd7590530,0x5fe7290530,0x6ff6590530,0x7bc6490930,0x5fc7690930]
private def triD9Page24 : Array Nat := #[0x5fd7190930,0x5fd7590930,0x6fd7690930,0x5fe7690930,0x6fe7690930,0x7bf6490930,0x6ff6590930,0x5fd7494530,0x5fe7294530,0x5fd7194930,0x5fd7494930,0x5fd7195130,0x5fe7295130,0x6fc62d0530,0x6fd65d0530,0x5fd75d0530,0x5fe72d0530,0x5fe76d0530,0x6ff65d0530,0x6fd65d0930,0x5fd71d0930,0x5fd75d0930,0x5fe76d0930,0x6ff65d0930,0x6fc42d8530,0x6fc62d8530,0x6fc64d8530,0x6fd42d8530,0x6fe42d8530,0x6ff42d8530,0x6ff62d8530,0x6ff64d8530]
private def triD9Page25 : Array Nat := #[0x6fc64d8930,0x5fd71d8930,0x5fd74d8930,0x6ff64d8930,0x5fd71d9130,0x5fe72d9130,0x5ff7055132,0x5ff7155132,0x5fd7095132,0x5fd7195132,0x6fc70d9532,0x6fc71d9532,0x6fc74d9532,0x6fd70d9532,0x6fd71d9532,0x6fd74d9532,0x6fe70d9532,0x6fe71d9532,0x6fe74d9532,0x6ff70d9532,0x6ff71d9532,0x6ff74d9532,0x6fd650c940,0x5fd710c940,0x5fd750c940,0x5fe720c940,0x5fe760c940,0x6ff650c940,0x6fc6218540,0x6fc6318540,0x5fd7318540,0x5fe7218540]
private def triD9Page26 : Array Nat := #[0x6ff6318540,0x6fc6318940,0x5fd7118940,0x5fd7318940,0x6ff6318940,0x5fd7118d40,0x5fe7218d40,0x6fc624c540,0x6fc764c540,0x6fd654c540,0x5fe764c540,0x6ff654c540,0x5fc764c940,0x6fd654c940,0x6ff654c940,0x5ff714c940,0x5ff754c940,0x5fc7254540,0x6fc7654540,0x5ff7354540,0x6ff6354940,0x5ff7154940,0x5ff7354940,0x5fc7254d40,0x5ff7154d40,0x6fc628c540,0x5fd738c540,0x5fd758c540,0x5fe728c540,0x6ff658c540,0x5fc768c940,0x6fd658c940]
private def triD9Page27 : Array Nat := #[0x5fd718c940,0x5fd758c940,0x6fd768c940,0x5fe768c940,0x6fe768c940,0x6ff658c940,0x5fd7394540,0x5fe7294540,0x6ff6394540,0x5fd7194940,0x5fd7394940,0x5fd7194d40,0x5fe7294d40,0x6fc62cc540,0x6fd65cc540,0x5fd75cc540,0x5fe72cc540,0x5fe76cc540,0x6ff65cc540,0x6fd65cc940,0x5fd71cc940,0x5fd75cc940,0x5fe76cc940,0x6ff65cc940,0x6fc32d8540,0x6fc62d8540,0x6fc63d8540,0x6fd32d8540,0x6fe32d8540,0x6ff32d8540,0x6ff62d8540,0x6ff63d8540]
private def triD9Page28 : Array Nat := #[0x6fc63d8940,0x5fd71d8940,0x5fd73d8940,0x6ff63d8940,0x5fd71d8d40,0x5fe72d8d40,0x6fc6118143,0x6fc6218143,0x5fd7118143,0x5fe7218143,0x6ff6118143,0x6ff6518143,0x5fd7018943,0x5fd7518943,0x6ff6518943,0x6fc62d8143,0x6ff61d8143,0x6ff62d8143,0x6ff65d8143,0x5fd70d8943,0x6ff65d8943,0x6fc70d9543,0x6fc72d9543,0x5fd70d9543,0x6fd70d9543,0x6fd72d9543,0x6fe70d9543,0x5fe72d9543,0x6fe72d9543,0x6ff70d9543,0x6ff72d9543,0x5fe760c950]
private def triD9Page29 : Array Nat := #[0x6ff640c950,0x77d5310950,0x5fd7310950,0x5fe7610950,0x6ff6310950,0x5fe7610d50,0x6fc6218550,0x6fc6318550,0x6fc6418550,0x77d5318550,0x5fd7318550,0x6ff6318550,0x6fc4318950,0x6fc6318950,0x6fc6418950,0x6fd4318950,0x77d5318950,0x5fd7318950,0x6fe4318950,0x6ff4318950,0x6ff6318950,0x6ff6418950,0x6fc6418d50,0x6ff6418d50,0x5fc764c950,0x6ff644c950,0x77d5350950,0x6ff6350950,0x5ff7350950,0x77c3254550,0x77c4354550,0x77c6254550]
private def triD9Page30 : Array Nat := #[0x77c6354550,0x77c7354550,0x77c7654550,0x77d3254550,0x77d4354550,0x77e3254550,0x77e4354550,0x77f3254550,0x77f6254550,0x77f6354550,0x77f7354550,0x77c6454d50,0x77f6454d50,0x5fe768c950,0x6ff648c950,0x77d5390950,0x5fd7390950,0x6ff6390950,0x5fe76cc950,0x6ff64cc950,0x77d53d0950,0x5fd73d0950,0x5fe76d0950,0x6ff63d0950,0x5fe76d0d50,0x6fc32d8550,0x6fc42d8550,0x6fc43d8550,0x6fc62d8550,0x6fc63d8550,0x6fc64d8550,0x6fd32d8550]
private def triD9Page31 : Array Nat := #[0x6fd42d8550,0x6fd43d8550,0x77d53d8550,0x6fe32d8550,0x6fe42d8550,0x6fe43d8550,0x6ff32d8550,0x6ff42d8550,0x6ff43d8550,0x6ff62d8550,0x6ff63d8550,0x6ff64d8550,0x6fc63d8950,0x6fc64d8950,0x77d53d8950,0x5fd73d8950,0x6ff63d8950,0x6ff64d8950,0x6fc64d8d50,0x6ff64d8d50,0x5fd73d9150,0x6fc7650d52,0x5fd7490d52,0x6fc43d8152,0x6fd43d8152,0x6fe43d8152,0x6ff43d8152,0x6fd640ca10,0x6fd650ca10,0x5fd740ca10,0x5fd750ca10,0x6fd6310a10]
private def triD9Page32 : Array Nat := #[0x6fd6510a10,0x5fd7510a10,0x5fe7210a10,0x6fd6510e10,0x5fd7510e10,0x5fe7210e10,0x6fd644ca10,0x6fd654ca10,0x5ff744ca10,0x5ff754ca10,0x6fd6350a10,0x6fd6550a10,0x5ff7550a10,0x5fc7250e10,0x6fd6550e10,0x5ff7550e10,0x6fd6354a10,0x6fd6454a10,0x5ff7454a10,0x5fc7254e10,0x6fd6454e10,0x5ff7454e10,0x5fc7255210,0x6fc3258610,0x6fc4358610,0x6fd3258610,0x6fe4358610,0x6ff3258610,0x6fd5458e10,0x6fd648ca10,0x6fd658ca10,0x5fd748ca10]
private def triD9Page33 : Array Nat := #[0x5fd758ca10,0x6fd6390a10,0x6fd6590a10,0x5fd7590a10,0x6fd7690a10,0x5ff7590a10,0x6fd6590e10,0x5fd7590e10,0x5fe7290e10,0x5fd7494a10,0x6fd7694a10,0x5fd7494e10,0x5fe7294e10,0x5fe7295210,0x6fc4398a10,0x6fd4398a10,0x6fe4398a10,0x6ff4398a10,0x6fd64cca10,0x6fd65cca10,0x5fd74cca10,0x5fd75cca10,0x6fd63d0a10,0x6fd65d0a10,0x5fd75d0a10,0x6fd65d0e10,0x5fd75d0e10,0x5fe72d0e10,0x6fd650c620,0x5fd740c620,0x5fd750c620,0x6fd6310620]
private def triD9Page34 : Array Nat := #[0x6fd6510620,0x5fd7510620,0x6fd6510e20,0x5fd7110e20,0x5fd7510e20,0x6fd644c620,0x6fd654c620,0x5ff744c620,0x5ff754c620,0x6fd6350620,0x6fd6550620,0x5ff7550620,0x6fd6550e20,0x5ff7150e20,0x5ff7550e20,0x77d5454620,0x6fd6454620,0x5ff7454620,0x6fd6454e20,0x5ff7154e20,0x5ff7454e20,0x5ff7155220,0x6fc4358620,0x6fd4358620,0x6fe4358620,0x6ff4358620,0x6fd5458e20,0x6fc7159620,0x6fc7359620,0x6fc7459620,0x6fd7159620,0x6fd7359620]
private def triD9Page35 : Array Nat := #[0x6fd7459620,0x6fe7159620,0x6fe7359620,0x6fe7459620,0x6ff7159620,0x6ff7359620,0x6ff7459620,0x6fd658c620,0x5fd748c620,0x5fd758c620,0x6fd6390620,0x6fd6590620,0x5fd7590620,0x6fd6590e20,0x5fd7190e20,0x5fd7590e20,0x6fd6394620,0x5fd7494620,0x5fd7194e20,0x5fd7494e20,0x5fd7195220,0x6fd64cc620,0x6fd65cc620,0x5fd74cc620,0x5fd75cc620,0x6fd63d0620,0x6fd65d0620,0x5fd75d0620,0x6fd65d0e20,0x5fd71d0e20,0x5fd75d0e20,0x6fd6310a30]
private def triD9Page36 : Array Nat := #[0x6fd6510a30,0x5fd7110a30,0x5fd7510a30,0x5fe7210a30,0x6fd6350a30,0x6fd6550a30,0x5ff7150a30,0x5ff7550a30,0x5fc7254630,0x77d5454630,0x6fd6454630,0x5ff7454630,0x6fd6454a30,0x5ff7154a30,0x5ff7454a30,0x5fc7255230,0x5ff7155230,0x6fc4258630,0x6fd4258630,0x6fe4258630,0x6ff4258630,0x6fc7159630,0x6fc7259630,0x6fc7459630,0x6ff7159630,0x6ff7259630,0x6ff7459630,0x6fd6590630,0x6fe6290630,0x6fd6590a30,0x5fd7190a30,0x5fd7590a30]
private def triD9Page37 : Array Nat := #[0x6fd7690a30,0x5fd7494630,0x5fe7294630,0x5fd7194a30,0x5fd7494a30,0x5fd7195230,0x5fe7295230,0x6fd63d0630,0x6fd65d0630,0x5fd75d0630,0x6fe62d0630,0x5fe72d0630,0x6fd63d0a30,0x6fd65d0a30,0x5fd71d0a30,0x5fd75d0a30,0x5ff7055232,0x5ff7155232,0x6fd6158232,0x6fd6458232,0x6fe6158232,0x6fe6458232,0x6fd6458632,0x6fe6458632,0x5ff7058632,0x5ff7458632,0x5ff7059232,0x5ff7159232,0x5fd7095232,0x5fd7195232,0x6fd6198232,0x6fd6498232]
private def triD9Page38 : Array Nat := #[0x5fd7198232,0x5fd7498232,0x6fe6198232,0x6fe6498232,0x5fd7098632,0x5fd7498632,0x6fe6498632,0x5fd7099232,0x5fd7199232,0x6fd640ca40,0x6fd650ca40,0x5fd710ca40,0x5fd750ca40,0x6fd644ca40,0x6fd654ca40,0x5ff714ca40,0x5ff754ca40,0x5fc7254640,0x6fd6354a40,0x5ff7154a40,0x5fc7254e40,0x5ff7154e40,0x6fc3258640,0x6fd3258640,0x6fe3258640,0x6ff3258640,0x6fc7159640,0x6fc7259640,0x6fc7359640,0x6fd7159640,0x6fd7259640,0x6fd7359640]
private def triD9Page39 : Array Nat := #[0x6fe7159640,0x6fe7259640,0x6fe7359640,0x6ff7159640,0x6ff7259640,0x6ff7359640,0x6fd658c640,0x6fe628c640,0x6fd658ca40,0x5fd718ca40,0x5fd758ca40,0x6fd6394640,0x5fe7294640,0x5fd7194a40,0x5fd7194e40,0x5fe7294e40,0x6fd64cc640,0x6fd65cc640,0x5fd75cc640,0x6fe62cc640,0x5fe72cc640,0x6fd64cca40,0x6fd65cca40,0x5fd71cca40,0x5fd75cca40,0x6fd640ca50,0x5fd740ca50,0x6fd6310a50,0x6fd644ca50,0x5ff744ca50,0x6fd6350a50,0x6fc3258650]
private def triD9Page40 : Array Nat := #[0x6fc4258650,0x6fc4358650,0x6fd3258650,0x6fd4258650,0x6fd4358650,0x6fe3258650,0x6fe4258650,0x6fe4358650,0x6ff3258650,0x6ff4258650,0x6ff4358650,0x6fd648ca50,0x5fd748ca50,0x6fd6390a50,0x6fc4398a50,0x6fd4398a50,0x6fe4398a50,0x6ff4398a50,0x6fd64cca50,0x5fd74cca50,0x6fd63d0a50,0x5fd7610e52,0x6fc4358252,0x6fd4358252,0x6fd6158252,0x6fd6358252,0x6fd6458252,0x6fe4358252,0x6fe6158252,0x6fe6358252,0x6fe6458252,0x6ff4358252]
private def triD9Page41 : Array Nat := #[0x6fd6458e52,0x6fe6458e52,0x6fd6498252,0x6fe6198252,0x6fe6398252,0x6fe6498252,0x6fe6498e52,0x6fd650c720,0x5fd740c720,0x5fd750c720,0x6fd6310720,0x6fd6510720,0x5fd7310720,0x5fd7510720,0x6fd6510f20,0x5fd7110f20,0x5fd7510f20,0x6ff6510f20,0x6fc764c720,0x6fd644c720,0x6fd654c720,0x5fd744c720,0x5fd754c720,0x6ff644c720,0x5ff744c720,0x5ff754c720,0x6ff764c720,0x7f87050720,0x6fc7650720,0x6fd6350720,0x6fd6550720,0x5fd7550720]
private def triD9Page42 : Array Nat := #[0x6ff6350720,0x7fb7050720,0x5ff7350720,0x5ff7550720,0x6ff7650720,0x7f87050f20,0x6fc7650f20,0x6fd6550f20,0x5fd7550f20,0x7fb7050f20,0x5ff7150f20,0x5ff7550f20,0x6ff7650f20,0x77d5454720,0x6fd6454720,0x5ff7354720,0x5ff7454720,0x6ff7654720,0x6fd6454f20,0x5ff7154f20,0x5ff7454f20,0x5ff7155320,0x5ff7355320,0x6fc4358720,0x6fd4358720,0x6fe4358720,0x6ff4358720,0x5ff7358720,0x5ff7458720,0x6fd5458f20,0x5ff7158f20,0x5ff7458f20]
private def triD9Page43 : Array Nat := #[0x5ff7159320,0x5ff7359320,0x6fd658c720,0x5fd748c720,0x5fd758c720,0x6fd6390720,0x6fd6590720,0x5fd7390720,0x5fd7590720,0x6fd6590f20,0x5fd7190f20,0x5fd7590f20,0x6fd6394720,0x5fd7394720,0x5fd7494720,0x5fd7194f20,0x5fd7494f20,0x5fd7195320,0x5fd7395320,0x5fd7398720,0x5fd7498720,0x5fd7198f20,0x5fd7498f20,0x5fd7199320,0x5fd7399320,0x6fd64cc720,0x6fd65cc720,0x5fd74cc720,0x5fd75cc720,0x6ff64cc720,0x6ff65cc720,0x6fd63d0720]
private def triD9Page44 : Array Nat := #[0x6fd65d0720,0x5fd73d0720,0x5fd75d0720,0x6ff63d0720,0x6ff65d0720,0x6fd65d0f20,0x5fd71d0f20,0x5fd75d0f20,0x6fd6510b30,0x5fd7110b30,0x5fd7510b30,0x5fe7210b30,0x6fd6550b30,0x5ff7150b30,0x5ff7550b30,0x5fc7254730,0x77d5454730,0x6fd6454730,0x5ff7454730,0x6ff7654730,0x6fd6454b30,0x5ff7154b30,0x5ff7454b30,0x5fc7255330,0x5ff7155330,0x6fc4258730,0x6fd4258730,0x6fe4258730,0x6ff4258730,0x6fd6590b30,0x5fd7190b30,0x5fd7590b30]
private def triD9Page45 : Array Nat := #[0x6fd7690b30,0x5ff7590b30,0x5fd7494730,0x5fe7294730,0x5fd7194b30,0x5fd7494b30,0x6fd7694b30,0x5fd7195330,0x5fe7295330,0x6fd65d0730,0x6fe62d0730,0x6fd65d0b30,0x5fd71d0b30,0x5fd75d0b30,0x5ff7055332,0x5ff7155332,0x5fd7095332,0x5fd7195332,0x6fd650cb40,0x5fd710cb40,0x5fd750cb40,0x5fe720cb40,0x6fd654cb40,0x5ff714cb40,0x5ff754cb40,0x5fc7254740,0x5ff7354740,0x6ff7654740,0x6fd6354b40,0x5ff7154b40,0x5ff7354b40,0x5fc7254f40]
private def triD9Page46 : Array Nat := #[0x5ff7154f40,0x6fc3258740,0x6fd3258740,0x6fe3258740,0x6ff3258740,0x6fd658cb40,0x5fd718cb40,0x5fd758cb40,0x6fd768cb40,0x5ff758cb40,0x6fd6394740,0x5fd7394740,0x5fe7294740,0x5fd7194b40,0x5fd7394b40,0x6fd7694b40,0x5fd7194f40,0x5fe7294f40,0x6fd65cc740,0x6fe62cc740,0x6fd65ccb40,0x5fd71ccb40,0x5fd75ccb40,0x7fd540c810,0x7fe540c810,0x7fc4354810,0x7fc4394810,0x7fd54cc810,0x7fe54cc810,0x7fd540c420,0x7fe540c420,0x7fd5310420]
private def triD9Page47 : Array Nat := #[0x7fe5310420,0x7fd544c420,0x7fd548c420,0x7fe548c420,0x7fc4394420,0x7ff4394420,0x7fd54cc420,0x7fd53d0420,0x7fe53d0420,0x7fe5210430,0x7fc4294430,0x7ff4294430,0x7fe52d0430,0x7fe520c440,0x7fd524c440,0x7fe524c440,0x7fc3254440,0x7fd3254440,0x7fe3254440,0x7ff3254440,0x7fd528c440,0x7fe528c440,0x7fc3294440,0x7fd3294440,0x7fe3294440,0x7ff3294440,0x7fe52cc440,0x7fc640c910,0x7fd540c910,0x7fe540c910,0x7ff640c910,0x7fc4318910]
private def triD9Page48 : Array Nat := #[0x7fd4318910,0x7fd7318910,0x7fe4318910,0x7fe7318910,0x7fc644c910,0x7fd544c910,0x7fe544c910,0x7ff644c910,0x7fc7250d10,0x7fc7650d10,0x7ff7250d10,0x7ff7550d10,0x7fc4354910,0x7fd4354910,0x7fe4354910,0x7fc648c910,0x7fd548c910,0x7fd748c910,0x7fe548c910,0x7fe748c910,0x7ff648c910,0x7fc4394910,0x7fd4394910,0x7fd7394910,0x7fe4394910,0x7fe7394910,0x7fc64cc910,0x7fd54cc910,0x7fe54cc910,0x7ff64cc910,0x7fc43d8910,0x7fd43d8910]
private def triD9Page49 : Array Nat := #[0x7fe43d8910,0x7fd540c520,0x7fd5310520,0x7fd544c520,0x7fe544c520,0x7fc7350520,0x7fd5350520,0x7fe5350520,0x7ff7350520,0x7fc4354520,0x7fd4354520,0x7fe4354520,0x7ff4354520,0x7fd548c520,0x7fe548c520,0x7fd5390520,0x7fd4394520,0x7ff4394520,0x7fd54cc520,0x7fd53d0520,0x7fc4218530,0x7fd4218530,0x7fe4218530,0x7ff4218530,0x7fd7118930,0x7fd7418930,0x7fe7418930,0x7fc6250530,0x7fc7650530,0x7fd5250530,0x7fe5250530,0x7ff6250530]
private def triD9Page50 : Array Nat := #[0x7fc4254530,0x7fd4254530,0x7fe4254530,0x7ff4254530,0x7fd7190930,0x7fe7190930,0x7fc4294530,0x7fd4294530,0x7fe4294530,0x7ff4294530,0x7fc62d0530,0x7fd52d0530,0x7fe52d0530,0x7ff62d0530,0x7fc42d8530,0x7fd42d8530,0x7fe42d8530,0x7ff42d8530,0x7fd3218540,0x7fe3218540,0x7fd7318940,0x7fe7318940,0x7fd524c540,0x7fe524c540,0x7fc3254540,0x7fd3254540,0x7fe3254540,0x7ff3254540,0x7fd528c540,0x7fe528c540,0x7fd718c940,0x7fe718c940]
private def triD9Page51 : Array Nat := #[0x7fd3294540,0x7fe3294540,0x7fd52cc540,0x7fe52cc540,0x7fd32d8540,0x7fe32d8540,0x7fd7018943,0x7fc640c950,0x7ff640c950,0x7fc6310950,0x7ff6310950,0x7fc4218550,0x7ff4218550,0x7fc4318950,0x7ff4318950,0x7fc644c950,0x7ff644c950,0x7fc648c950,0x7ff648c950,0x7fc64cc950,0x7ff64cc950,0x7fc63d0950,0x7ff63d0950,0x7fc42d8550,0x7ff42d8550,0x7fc43d8950,0x7ff43d8950,0x7fd540ca10,0x7fe540ca10,0x7fd5310a10,0x7fe5310a10,0x7fd544ca10]
private def triD9Page52 : Array Nat := #[0x7fe544ca10,0x7fc4354a10,0x7ff4354a10,0x7fd548ca10,0x7fe548ca10,0x7fd7390a10,0x7fe7390a10,0x7fc4394a10,0x7fd7394a10,0x7fe7394a10,0x7ff4394a10,0x7fd54cca10,0x7fe54cca10,0x7fd53d0a10,0x7fe53d0a10,0x7fd540c620,0x7fd5310620,0x7fd544c620,0x7fd548c620,0x7fe548c620,0x7fc4394620,0x7ff4394620,0x7fd54cc620,0x7fd53d0620,0x7fd7190a30,0x7fe7190a30,0x7fc4294630,0x7ff4294630,0x7fd52d0630,0x7fe52d0630,0x7fc3254640,0x7fd3254640]
private def triD9Page53 : Array Nat := #[0x7fe3254640,0x7ff3254640,0x7fd528c640,0x7fe528c640,0x7fc3294640,0x7fd3294640,0x7fe3294640,0x7ff3294640,0x7fd52cc640,0x7fe52cc640,0x7fd540c720,0x7fd640c720,0x7fe540c720,0x7fe640c720,0x7fd5310720,0x7fd544c720,0x7fd644c720,0x7fe544c720,0x7fe644c720,0x7fc7350720,0x7fd5350720,0x7fd6350720,0x7fe5350720,0x7fe6350720,0x7ff7350720,0x7fc7150f20,0x7ff7150f20,0x7fc4354720,0x7fd4354720,0x7fe4354720,0x7ff4354720,0x7fd4358720]
private def triD9Page54 : Array Nat := #[0x7ff4358720,0x7fd548c720,0x7fd648c720,0x7fe548c720,0x7fe648c720,0x7fd5390720,0x7fd4394720,0x7ff4394720,0x7fd4398720,0x7ff4398720,0x7fd54cc720,0x7fd64cc720,0x7fe54cc720,0x7fe64cc720,0x7fd53d0720,0x7fd63d0720,0x7fe53d0720,0x7fe63d0720,0x7fc4254730,0x7fd4254730,0x7fe4254730,0x7ff4254730,0x7fc4294730,0x7fd4294730,0x7fe4294730,0x7ff4294730,0x7fe52d0730,0x7fc3254740,0x7fd3254740,0x7fe3254740,0x7ff3254740,0x7fd3294740]
private def triD9Page55 : Array Nat := #[0x7fe3294740,0x7fe52cc740,0x580a01203c4,0x600b0140404,0xc80b0140404,0x3205c0400a0134006,0x6405d000140245,(natLimbs [0x1a8,0x33a1141e81a0540d4108]),(natLimbs [0x90058065,0x700642103700208814a]),0x141e8220640b40c5,(natLimbs [0xfc0b0,0x800e41102f002068189]),0xd80ce81d0740a0d46,0x33a174110300f20e8147,0xa0980c859070238186,(natLimbs [0x60,0x8a0800f8009540c0c88]),0xa0f4128186c40c0cc6,(natLimbs [0x40,0x7a0800f8020612a0cc8]),(natLimbs [0x1b41a8,0x33a0940c3620640b41c9]),0x33a0f40e8086d40a0d47,(natLimbs [0xe01b4060,0x800e0098000b80c058a]),(natLimbs [0xc2183b,0x46060d41983780d0149]),(natLimbs [0x1b01b8,0x3360ec0c0b40680ac109]),(natLimbs [0x1b41a8,0x33608c0c3640680ac1c9]),0x3360ec0d8086d80a0d47,(natLimbs [0x6a0cd843,0x7608c0c36c0680a1b0a]),(natLimbs [0x1a8,0x3360ec0c3681680cc108]),(natLimbs [0x1b8,0x35066c1181c0680ac1c8]),(natLimbs [0x360,0x37066c1d8230306a0588]),(natLimbs [0x19d,0x8a0f4128186c40a0d48]),(natLimbs [0x12a07c060,0x3e0141c8407a40a0d4a]),(natLimbs [0x283d,0x3e008188220501625c8]),0x1b683d0440c0cc5]
private def triD9Page56 : Array Nat := #[(natLimbs [0x4b8,0x2301001f8010440c0cc8]),(natLimbs [0x6d06a0cc805,0x4a0741e8420640a1b0b]),(natLimbs [0xc01741c020,0x340c25439d0040a1bcb]),(natLimbs [0x1a8,0x33a0f40c3681640d4108]),(natLimbs [0x18020038,0x30ed401030970e0058a]),0x3304681902f00a0e02c7,0x6741e81a0640b4106,0x2001800d037002080c87,(natLimbs [0x5c066,0x70068210370020a4109]),(natLimbs [0x4606b046,0x7c081988190521b818a]),(natLimbs [0x5e,0x7008823801052060508]),(natLimbs [0x3002b038,0x54101f88270040c40ca]),(natLimbs [0x2c030020,0x3c0e8238007ea0a0d4a]),(natLimbs [0x2829,0xa21940f046070208188]),(natLimbs [0x16011046,0x721541681f0012e050a]),(natLimbs [0x2821,0xb21940f046070208188]),(natLimbs [0x28028,0x4a07c0303a0812e0d49]),(natLimbs [0x110,0x204181b68287e01e04c8]),(natLimbs [0x9701802e828,0x40068230387ea0004cb]),0x6d04406c3020601e0807,(natLimbs [0x105,0xc41406e8189540c03c8]),(natLimbs [0xc014014014,0x8c0e1b6030700c002cb]),(natLimbs [0x1602800c,0x8c0f40c360330e8060a]),(natLimbs [0x6,0x741142e822060224147]),0xcc0e00d0470020a0d47,(natLimbs [0x1ae,0x74114328181140c4148]),(natLimbs [0x22016010227,0x3b81d0409740c414b]),(natLimbs [0x8f03a,0x840d40f8010401625c9]),(natLimbs [0x2301401423f,0x4581d0409740c410b]),(natLimbs [0x11e,0x741081a8080b12e1c08]),(natLimbs [0xc01581c028,0x3411400820970e0818b]),(natLimbs [0x4981d040,0xc06681a805020fc1d0a])]
private def triD9Page57 : Array Nat := #[(natLimbs [0x16028028,0x441181c3f5000e8060a]),(natLimbs [0x1703a,0x8a15c0005a0612a4109]),(natLimbs [0x1301802b038,0x3411c003f095208818b]),0x2441181c81f0040c0cc7,(natLimbs [0x4c05a,0x8c0e01081f0040c0cc9]),(natLimbs [0x4981d042,0x6a17410199030181f8a]),(natLimbs [0x90050,0x5c0e8203f7002060d49]),(natLimbs [0x300,0xea0f40d0320e4094148]),(natLimbs [0x1e8040,0x700041481f004080509]),(natLimbs [0x4806e845,0x7a0a1f90720640940ca]),(natLimbs [0x3002a838,0x5211c003f204206818a]),(natLimbs [0x2855,0x7a0b40d0706d4080508]),(natLimbs [0x65,0x521540f8000bc0c25c8]),(natLimbs [0x428040,0x7a0b40f8020412e0509]),(natLimbs [0x368,0x1ba0a8110750740c0908]),0xa1940c83a0601e8106,0xc0b40c861070218106,(natLimbs [0x50,0x800b40f800974080d08]),(natLimbs [0x1b4122,0xca0f40c0b07e01c04c9]),(natLimbs [0x4b8,0x160154140587ea018188]),(natLimbs [0x12e030040,0x7a0a00d0207ea0004ca]),(natLimbs [0xf41b4120,0x1ba0b40c3020601d41ca]),(natLimbs [0x300,0x1b41541e82a0601c0908]),(natLimbs [0x1e8050,0x800ec00198778080609]),(natLimbs [0x368,0x2460ec0c0b07e01c04c8]),(natLimbs [0xf41b4120,0x1b60ac0c3040601cc1ca]),0x60036c1d82c0601c0907,0x6d048c1d81c0601cc147,(natLimbs [0x48c2183b,0x5036c0c36c0601c180a]),(natLimbs [0xdb,0x760a1f83040601cc0c8]),(natLimbs [0x5,0xca0f40d030114084147]),(natLimbs [0x1800a5,0x741d43281a0440d4149])]
private def triD9Page58 : Array Nat := #[(natLimbs [0x2003d,0x303bc010320412e0549]),(natLimbs [0x3742283d,0x5a061b50220641c090a]),(natLimbs [0x2404202802f,0x40941c4b90808c818b]),0x6d04941e81a0601d4147,(natLimbs [0x494140dd,0x8a0741c3686040c038a]),(natLimbs [0xc014422838,0x500625e802064081bcb]),(natLimbs [0xdd,0x7a0a1f83020601d40c8]),(natLimbs [0x28040,0x700a1ea800774080609]),(natLimbs [0x4542a83d,0x520681b802040181e8a]),(natLimbs [0x142a83d,0x50281e90220e40d40c9]),(natLimbs [0x3d0,0x1301001f802064080cc8]),0x18819025070661f86,(natLimbs [0x3f0,0x1ba0b41d0220641d40c8]),(natLimbs [0x3f0,0x22014015027002060d08]),(natLimbs [0x1d836014024036,0x781140c0cc04066c00c]),0x3603981d0406001d40c7,(natLimbs [0x3c07602804e,0x700c01504500206810b]),(natLimbs [0x5c040,0x70f481b8010520880c9]),(natLimbs [0x78064055,0x700a4210370020880ca]),(natLimbs [0x2829,0xa2174138060601825c8]),(natLimbs [0xb0,0x800e42a82f004060d48]),0xa1741083a0601e80c6,0x141085e0302041c5,(natLimbs [0x5,0x4217c000660620e25c7]),(natLimbs [0xc8,0xa00b41085f004060d08]),0x23a1541e8286c01a04c7,0x3085505c0d4005,(natLimbs [0x2c850,0x800f4140250040604c9]),(natLimbs [0x3d0,0x6c04606c3020601b41c8]),(natLimbs [0x5,0x703742c8706040c0347]),(natLimbs [0xa01001c02c,0x380c0803d0176001d8b]),(natLimbs [0x5,0xba0f411030114064147])]
private def triD9Page59 : Array Nat := #[0x1901001f801054060d47,(natLimbs [0xc8,0xaa0e014847004060d48]),(natLimbs [0x6601602a838,0x5008422802030e6818b]),(natLimbs [0x5d,0x740c80e805010ec1e88]),(natLimbs [0x14020038,0x5a001e9031040ec80ca]),(natLimbs [0x4142a83d,0x540c413802030161e8a]),(natLimbs [0x2b03204c040,0x7215c010309520880cb]),0x2002e81901f00a0e02c7,0x19014014827004060d07,(natLimbs [0x1c01800c001,0x8a0f81838e05414410b]),(natLimbs [0x23c0d40d04a,0xac0b42283f0020802cb]),(natLimbs [0x414020038,0xc0a0730306e20840ca]),(natLimbs [0x106,0x641282b02f00a0602c8]),(natLimbs [0x1701882401e,0x64158178010ba0841cb]),(natLimbs [0x5c04007415816825,0x3e01818862092161e8d]),(natLimbs [0x2e03002d0400607f030,0x4e0014302a0a2161e8e]),(natLimbs [0x8c0c80800f818265,0x3c0a82b8010c08e410d]),(natLimbs [0x3980c016014020,0x341581703050a001bcc]),(natLimbs [0x1816825,0x34154228386d0201b09]),(natLimbs [0xc01001c01e,0x54141d8825000e0070b]),0xa078150506d0214106,(natLimbs [0x6,0x6a0682505605a0803c7]),(natLimbs [0x29820038030018,0x4cc0dc010560520e410c]),(natLimbs [0x6d01802003d,0x400502b02870600070b]),0x33c138188200f40e4147,(natLimbs [0x5c060,0x3c0c8243d7002080c89]),0x181904d0402281c5,(natLimbs [0x6,0x6413c0005d0540e2547]),(natLimbs [0x11e,0x421a4143d01a20781c8]),0xc138190390501e40c6,(natLimbs [0x58,0x4c0c8243d7002060c88]),(natLimbs [0x126,0x6a0882503f00a0a0308])]
private def triD9Page60 : Array Nat := #[0xc138190390401e40c6,(natLimbs [0x28028,0x1080708186e20881c9]),(natLimbs [0x6,0x6413c0103833a080307]),(natLimbs [0xb00c00741104e,0x6a0bc008590a40e120c]),(natLimbs [0x19016428025,0x541381a81f0040e430b]),(natLimbs [0x19014016822,0x9c0c42f8010c07881cb]),(natLimbs [0xc01601001d,0x54138188550040e0dcb]),(natLimbs [0x2862,0xaa0b41281a0712a0408]),(natLimbs [0x60,0x341381885d04e000c88]),(natLimbs [0x3a02c040,0x4a0781b800842180c8a]),(natLimbs [0x23014023030,0x5a0643380084208078b]),0x19a08210362070214147,(natLimbs [0x30050,0x5006212802070e00709]),(natLimbs [0x3d0,0x6d033414302070214108]),(natLimbs [0x16028028,0x4c0c82481d000e8084a]),(natLimbs [0x33035,0x44120cd03d002061d09]),(natLimbs [0x2601c019414019,0xae0181904a0712a410c]),(natLimbs [0x84058,0x44138183d70040e0cc9]),(natLimbs [0x4802b030,0x541341085f00206078a]),(natLimbs [0x18028028,0x20db411804070e0070a]),(natLimbs [0x1602800c,0x9c0c1b019b000e8084a]),(natLimbs [0x20014014001,0x8a0f8130306e41640cb]),(natLimbs [0xc0c82505e,0x4a1141f80033206030a]),(natLimbs [0xb80800e43281e,0x64138138050521482cc]),(natLimbs [0x1901482402e,0x64178138010ca0641cb]),(natLimbs [0x18428040,0x7a0a00d04e06a0005ca]),(natLimbs [0x2,0xaa0b811058600320407]),(natLimbs [0x1d41202003e,0x6c09c028190c12a054b]),(natLimbs [0x6405005008087030,0x3e001430220b08c430d]),0x338110586d0214146,(natLimbs [0xc01401401a,0x9c0c4204a86fa00080b]),(natLimbs [0xcd,0x8a0f414368600200808])]
private def triD9Page61 : Array Nat := #[(natLimbs [0xa01001c02e,0x641225481d000ee08cb]),(natLimbs [0x3104a,0xbc0d81019d002061dc9]),(natLimbs [0x2e824040,0x7c0c82f027002060cca]),(natLimbs [0x2a023044028028,0x414178138060620e40cc]),(natLimbs [0x28040,0x7813819800330ee08c9]),0x40f812800082062546,(natLimbs [0x14024040,0x600b8128010312a084a]),(natLimbs [0x3d,0x6c0882c335030c00848]),(natLimbs [0x6c028048,0x681781281833600084a]),(natLimbs [0x180140140e1,0x8a0fc004207e418410b]),(natLimbs [0x190,0x180be1e0828848190248]),(natLimbs [0x580400700781a827,0x2154150610b4120fcd]),(natLimbs [0xc00a00b80c85d,0x4c0dc010620920e1f8c]),(natLimbs [0x164280400700a011065,0x5c07819048370db400e]),(natLimbs [0x361,0xa212850784188248]),(natLimbs [0x60040,0x721741104e06e000cc9]),(natLimbs [0x8805005008062838,0x3e001428210b0fc830d]),0x1081b301a0ca0a0406,(natLimbs [0xb014420030,0x50088243f5000e6088b]),(natLimbs [0x14020038,0x5108832801040fc070a]),(natLimbs [0x1300e01801001c855,0x5e000fd0620912a410d]),(natLimbs [0x30028028,0x3841c4207e418410a]),(natLimbs [0xa01001c0bc,0xcc06182823000ec070b]),(natLimbs [0x856,0x3a0e4203686001c0708]),(natLimbs [0x18028028,0x321141f000840f2410a]),(natLimbs [0x3a42c855,0x7c0842304e0612a034a]),(natLimbs [0x16028028,0x421141c20e000f240ca]),0xc00748510401a0706,(natLimbs [0x28040,0x700a213001030f24109]),(natLimbs [0x600a413818028,0x32174103ce0020e254c]),(natLimbs [0x2c052,0x900a0103ce0020e0649]),(natLimbs [0x21642b04e,0x5c088030310712a064a])]
private def triD9Page62 : Array Nat := #[(natLimbs [0xa01001c029,0xb4134103ce0012a064b]),0xfc864421174124286,0x21541600606c1242c6,0x7903e0590921901c8247,0x1e5092192168245,(natLimbs [0x3f4,0x274130490b0f24288]),(natLimbs [0x600a00e014018,0x40f442c3ca09c00254c]),(natLimbs [0xb014824038,0x50084203d6000f2064b]),(natLimbs [0x856,0x9c0f81b0286001c0648]),(natLimbs [0x28040,0x700a213000792080649]),(natLimbs [0x368,0x242158143010701c0708]),(natLimbs [0x30050,0x5006213001070f24109]),(natLimbs [0x1602b030,0x500810483e000f240ca]),(natLimbs [0x520901001f030,0x52174103ce00206254c]),(natLimbs [0x1b0,0x1cc0b40c8606001d81c8]),(natLimbs [0x5,0x721182b029040208187]),(natLimbs [0x1201941c019,0x841415f8004d40c410b]),(natLimbs [0x5,0x721182b029030208187]),(natLimbs [0x1f81802402e838,0x421082b80084206818c]),0xc158150310402040c6,(natLimbs [0x3f030048040,0x70ae82882700206818b]),(natLimbs [0x48060,0x321741105605e000d09]),(natLimbs [0x12016024040,0x4a07c03028971080d0b]),(natLimbs [0x1201001c020,0x34158178007a12e0d4b]),0x142c8706d40c0445,(natLimbs [0x300400700502b028,0x2304101836870016c00d]),(natLimbs [0x6c01602003d,0x300302b02874600060b]),(natLimbs [0x24030030,0x3211c003d20ac0a0d4a]),(natLimbs [0x900b01201001f,0x2181e82960540c25cc]),(natLimbs [0x12016020038,0x47e0181505097208818b]),(natLimbs [0xc01601001a,0xac0a42037a06a0025cb]),(natLimbs [0x6,0x541540405a0612e1c07])]
private def triD9Page63 : Array Nat := #[(natLimbs [0xc01001c01e,0x5415400820970e0818b]),(natLimbs [0xb01001c026,0x54141dc81d000e8060b]),(natLimbs [0x90,0xc00682b02f002080d08]),(natLimbs [0x90,0xb008211057002060d08]),(natLimbs [0x90,0x800e82b02f002060d48]),0xcc8201020b81c5,(natLimbs [0x3d0,0x1701800d037002080c88]),0x8290302181c4,(natLimbs [0x330,0x23c08437039052078188]),(natLimbs [0x3d0,0xb00841481f0040e0508]),(natLimbs [0xa0060050,0x50fc41380207206818a]),0xa0a42885d04c0c03c6,(natLimbs [0x58060,0x40061fb8050540e0d49]),0xa0a42886503c0c03c6,(natLimbs [0x2c850,0x4a0b40f8020712e0509]),(natLimbs [0x50,0x500940f8009740e0d48]),0x9701541404606a001f87,(natLimbs [0xda0d5065,0x5a064003f2070d804ca]),(natLimbs [0x12e03005d,0x500800d0387ea0004ca]),(natLimbs [0x1b40f8,0x1ba0742c872060c081c9]),(natLimbs [0x18028028,0x20db411804060e007ca]),(natLimbs [0x1b0058,0xa0021d2038336000609]),0xca0800c85f0040c0c87,(natLimbs [0x58,0x4a060778020612e0c88]),(natLimbs [0x28028,0x23a07c008209740c0789]),(natLimbs [0x12e1c0060,0xa00a00c8250040c07ca]),(natLimbs [0x360,0x35036181038180f540c8]),(natLimbs [0x2c050,0x50081fa802070e80609]),(natLimbs [0x26030020,0x3e004283d09540c81ca]),(natLimbs [0x3d0,0x130160138020640e0cc8]),(natLimbs [0x4802802d,0x421640c3f70040c078a]),(natLimbs [0xe01801541c029,0x8e001f905884206818c])]
private def triD9Page64 : Array Nat := #[(natLimbs [0x14020028,0x1cc0940f800971080d0a]),(natLimbs [0xf2830036,0x4417414369000fc04ca]),(natLimbs [0x9701802003d,0x500682f0207ea0004cb]),(natLimbs [0x28040,0x78178118007e0660609]),(natLimbs [0x1001f020,0x1ce004302220612a414a]),(natLimbs [0xe00a00e014027,0x401184210812e818c]),(natLimbs [0x18028028,0x312e4228006f40c080a]),(natLimbs [0x14020038,0x50fc82e80103108060a]),(natLimbs [0x4d058,0x800f81081f0040c0cc9]),(natLimbs [0x1f80e0,0xa00a82f800842060d09]),(natLimbs [0x1b2,0xac0882c86d0c0c003c8]),(natLimbs [0x6c028048,0x1981181e8183360008ca]),(natLimbs [0x31042,0xbc0f81019d0020625c9]),(natLimbs [0x14024030,0x5c0e8204a903a0008ca]),(natLimbs [0x2c04402a838,0x52101050670040c410b]),(natLimbs [0x50,0x521741106603e000d08]),(natLimbs [0xd6828,0x7900d80d0606c20004c9]),(natLimbs [0x16428040,0x7a0a01106603a0004ca]),(natLimbs [0x8a85e,0x300206c3002440c1d09]),(natLimbs [0xc0028040,0x700b41203076600090a]),0x800f41085f0040c0cc7,(natLimbs [0x7c050,0x541980c84507e000d49]),(natLimbs [0x1a8,0x1ba1141c8009540c0888]),(natLimbs [0x2c051,0x800a01039d0040c0889]),(natLimbs [0x1d8050,0x800e0148250040c0909]),(natLimbs [0x2c026020039,0xae008330189540c410b]),(natLimbs [0x100,0xa00b80d067002080d08]),(natLimbs [0x1001c050,0x90661e8100356001d8a]),(natLimbs [0x6,0x3a0842c36907c0c1807]),0x2303a1f83010701b8187,(natLimbs [0x3f0,0x6003b81e8210b01b8188]),(natLimbs [0xe8,0x1cc1181c330602080348])]
private def triD9Page65 : Array Nat := #[(natLimbs [0x2804a,0x800c0141c904c0040c9]),(natLimbs [0x182303a,0x1619a8190c0c00809]),(natLimbs [0x500941181c030,0x50082570050312e080c]),(natLimbs [0x303a,0x8a1940f0003520802c8]),(natLimbs [0x14025046,0x700c0144be00208088a]),0x1201800f8010420a0d07,(natLimbs [0x4782303e,0x6c0843482884206068a]),(natLimbs [0x420,0x120160138010320a0d08]),(natLimbs [0x420,0x1c014017801032080d08]),(natLimbs [0x80060,0x3215416827002160d09]),(natLimbs [0x64058,0x421541681f002180d09]),(natLimbs [0x64050,0x521741281f002180d09]),(natLimbs [0x60,0xb21401001d05a000d08]),(natLimbs [0xc014008368,0x17a0902303b000e0070b]),(natLimbs [0xa00a02c00c,0x8c0f0270306c0e8030b]),(natLimbs [0x90,0xc00642e8270020a0d08]),(natLimbs [0x48058,0x421940c4270020a0d09]),(natLimbs [0x2100c8,0xa00b40c867002080d09]),(natLimbs [0x18028028,0x341181c425000e0070a]),(natLimbs [0x3a0,0xb014014025002060d08]),(natLimbs [0x60,0x303842b8010412a0d08]),(natLimbs [0x2d040,0x4c0e827037002060cc9]),(natLimbs [0x100,0xa00b41085f002060d08]),0x1721141d02103e000d47,(natLimbs [0x51,0x8a0e015027002060d48]),(natLimbs [0xc8,0xa00b40c8670020e0d48]),(natLimbs [0x61,0xa01001c01d05a000d48]),(natLimbs [0xa01001c02c,0x9c0c0883d3008081dcb]),(natLimbs [0x32028840,0x5a0e43281f004080d4a]),(natLimbs [0x30051,0x800a0100186fa000d49]),(natLimbs [0x1e83b8,0xa01001c02903a000d49]),(natLimbs [0x40,0x74138183d7004080cc8])]
private def triD9Page66 : Array Nat := #[0x1f0140178010320e0d47,(natLimbs [0xd80e2,0xaa0a436862070c00389]),(natLimbs [0xd8050,0x900d40e020336000849]),0xd481d00c0e02c5,(natLimbs [0x50,0x900c01481d004080848]),(natLimbs [0x1a839,0x8c13c000610412e80c9]),(natLimbs [0x1541c028,0x1c211c0042097406410a]),(natLimbs [0x2302101581802d,0x42168278020312e41cc]),0xa098190486c01a0746,(natLimbs [0x16020038,0x441381822037a0080ca]),(natLimbs [0x28040,0x700a1e9804030ec0709]),(natLimbs [0xb81181f01401802a,0x9e001388590812e80cd]),(natLimbs [0xee,0x64134128450712a0348]),(natLimbs [0x16028028,0x4413818175000e680ca]),0x1dc0c8243d06001b4107,(natLimbs [0x28040,0x700a1ea800764060709]),(natLimbs [0x1c01001c027,0x4138183d09521480cb]),(natLimbs [0x40028028,0x4039c004b88420e80ca]),(natLimbs [0x1a8,0xc20741c0420540c1d08]),(natLimbs [0x3706683281a,0x22001b103205a0843cb]),0x22c0642283e0621c1807,(natLimbs [0x3721e82283a,0x70d881a81a05601410b]),0x41f81f0310421a1806,0x40f8188210321f8146,0x6d0d9c0283a054180d47,(natLimbs [0x66045065,0x340481a83b0040a1b0a]),(natLimbs [0xda433019,0x221741083e06600180a]),(natLimbs [0x5,0x421643281e0621f8147]),(natLimbs [0x87a,0x8a0e81d033000661b08]),(natLimbs [0x20f21181c839,0xba0843281e06600180b]),(natLimbs [0x6603e81a,0x312e81a8020541741ca]),(natLimbs [0x44433019,0x321741303500211814a])]
private def triD9Page67 : Array Nat := #[(natLimbs [0x8807208a0e81e808,0xb40c81685d0ea00830d]),(natLimbs [0x44081823,0x30dac1c3640606e43ca]),0x1b40b4060d80dc5,0x10c1c36c0680a1b06,(natLimbs [0x101,0xf60f4000b40506a1b48]),0x6501836c0521e1b06,(natLimbs [0x7c87b,0x76094001ac0602c1b49]),(natLimbs [0x2103e021823,0x32001b43640660e0dcb]),(natLimbs [0x43d83b,0x30dac101bc0602c1b09]),(natLimbs [0xd808a821,0x3a0141d02d0f4180d4a]),(natLimbs [0x6607d065,0x34044010283521e1b0a]),(natLimbs [0x110,0x1fc0642e8260621e1808]),(natLimbs [0x4643d045,0x740e81902b00a081b4a]),(natLimbs [0x11a,0xfc0e43281e0621c1808]),0x1e21940f0310421f8147,(natLimbs [0x2,0xb21081283a0640a1bc7]),(natLimbs [0x4580c818,0x1fa0041302897211818a]),0x64c120340581ec0c6,0x32606c2d8240681e0cc7,0xca0330481e0cc5,0x1840d03205a0e1d06,(natLimbs [0x1a41b836066081065,0x340481902d07601410d]),0x2404180c83e0621c1807,0x2202f40d0350441e1807,0xc01280c82904c0c1dc7,0x2402f80c8286621c83c7,(natLimbs [0x151065,0x34060d282a0641f4109]),(natLimbs [0x825,0x4682303a06a0a1c08]),0x414110350341e1806,0x23c0d8108290d0cc83c7,(natLimbs [0x6a06905d,0x44080d282a0641f40ca]),(natLimbs [0x88d,0x540a8183f50441f40c8])]
private def triD9Page68 : Array Nat := #[(natLimbs [0x40,0x740a41081911c0c1488]),0x4238148210d0cc83c6,0x6d41181f8020c06a1f87,(natLimbs [0x110,0x1602740d07a060d84448]),(natLimbs [0xa80d1065,0x4a0680e8550541e0d4a]),(natLimbs [0x1980580a80b010111,0xaa0a42e82700c0c150d]),(natLimbs [0x3690c017413019,0x202d01085e0622283cc]),(natLimbs [0x2f401046,0x7a0b40c4bd11416050a]),0x200274110786d40c4447,(natLimbs [0x35013411020,0x34a1942a82d0341e050b]),(natLimbs [0x1721981a02e,0x4a0603201a0f222198b]),(natLimbs [0x446865,0x5a0940c1020641e1b09]),(natLimbs [0xb20900c19c,0x422242e8190cc0c148b]),(natLimbs [0x42242c8560520b012018,0xc0174108650341e198e]),(natLimbs [0x105e05405c0840806a,0xca154158610d01f04cd]),(natLimbs [0x1ad,0x402781d045004181f88]),(natLimbs [0x880b90b215017021,0x480002a82e0621903cd]),(natLimbs [0x980e01682a82a,0x5a048230380c40c1d0c]),(natLimbs [0x1d00d90c217013019,0x380002e8260621503cd]),(natLimbs [0x8a0890b21581482c,0x480002e8260621903cd]),(natLimbs [0x6c0b90c217810824,0x38000ce81e0621503cd]),(natLimbs [0x59,0x581181d81c06822c108]),(natLimbs [0x3,0x481181d863038220d47]),(natLimbs [0xd482c,0x8c0ec3181c1180cc109]),(natLimbs [0x1,0x500902303b038220d47]),(natLimbs [0xd018c06046,0x7016c3181c06600254b]),(natLimbs [0x8888d,0xb00b41281a0641e1809]),(natLimbs [0x199018,0x2221741380105c0c1509]),(natLimbs [0x66433019,0x202242e8220f20a198a]),(natLimbs [0x2a0,0x3441940d01d0506a83c8]),(natLimbs [0x2802c822,0x8c0e0168650340c254a]),(natLimbs [0x4007488d,0xc00b41281a0641e180a])]
private def triD9Page69 : Array Nat := #[(natLimbs [0x6c03a42f021,0x121940c0890541e198b]),(natLimbs [0x3506882e822,0x4a1940c0a20f40d414b]),0x232234150350441e1b47,(natLimbs [0x1,0xca060cc82111c0c1487]),(natLimbs [0x11a,0x11c0a4328186621c83c8]),(natLimbs [0x1120940d01a,0x8c0e81a8050541625cb]),(natLimbs [0x2242c04e,0x420880c82c0f219818a]),(natLimbs [0x90866,0x320605b0310421503c9]),(natLimbs [0x2382242804e,0x520a80f0310421903cb]),(natLimbs [0x5c85a,0x5c084130310321503c9]),(natLimbs [0x14a054,0x560a0d18240681ec0c9]),(natLimbs [0xa402602b,0x56080d18630381e0d4a]),(natLimbs [0x5206a0d2054,0x560ac3181c0f80cc10b]),(natLimbs [0x290,0x3481501582b0306b03c8]),0x420682303a060661d07,0x10350441e2544,(natLimbs [0x199018,0x2221541780104c0c1509]),0x24c0642a8290e0cc83c7,(natLimbs [0x5406a0d1065,0x340742a82a0f40d410b]),(natLimbs [0x3302841001a,0x8c0e02e8550540c1c0b]),(natLimbs [0xcc102,0xba088050350341e4449]),(natLimbs [0x6605c85e,0x420242a82e0621a83ca]),(natLimbs [0x3506605105d,0x440942a82a0641f40cb]),0x242234150350341e1b07,(natLimbs [0x2,0x521741081911c0c1487]),(natLimbs [0x122,0x11c0a42e8206621a83c8]),0x21f41d0350341c1806,0x694150220641f40c6,(natLimbs [0x88d,0x540a1f90350341c43c8]),(natLimbs [0x6c05a,0x521141f031032238109]),(natLimbs [0x2,0x11c0a42283e0421a1987]),(natLimbs [0xa4090850,0x7c0a41703103c0843ca])]
private def triD9Page70 : Array Nat := #[(natLimbs [0x5,0x521443281e0621f8107]),0x1321f41d0706d40c4447,(natLimbs [0x1a5,0xca1541681a0441e0508]),(natLimbs [0x2,0xfc0e43281e042221987]),(natLimbs [0x1,0x1102141683a0641c1b47]),(natLimbs [0x6406c818,0xc80781886107223810a]),(natLimbs [0x42242b029,0x521940c83e04600198a]),(natLimbs [0x44433019,0x321541703500211810a]),(natLimbs [0x3c06c0ac0e408802,0xca0b4298660421b04cd]),0x2201541d025004181f87,(natLimbs [0x2481e423039,0x721541703500219810b]),0x818078070ee1e85,(natLimbs [0x7706406c866,0x320781883d00215810b]),(natLimbs [0x49044856,0x520b81883d00219810a]),(natLimbs [0x82242b029,0x521940f03500211810a]),(natLimbs [0x1981b81e423039,0x7a0643303500215810c]),0x2b01a024116061486,(natLimbs [0x290,0x15618c0e03404822c1c8]),(natLimbs [0x183b,0xc606056034048221488]),0x2ac1e03404822c0c6,(natLimbs [0x3a44487d,0xca0f40e82a0641c180a]),(natLimbs [0x1d41e423039,0x721940d8060420a198b]),(natLimbs [0x1a5,0xca060510220fa0a8188]),0x3221940f0310521f8107,(natLimbs [0x120,0x212234150310f41c1b48]),(natLimbs [0x1b01041419c,0x721940f03108223810b]),(natLimbs [0x42844856,0x520a43281e0621f810a]),(natLimbs [0x2,0xaa0e8150320421e1187]),(natLimbs [0x48844856,0x520b81884300219810a]),(natLimbs [0x2481e423039,0x740781882d00219810b]),(natLimbs [0x44433019,0x306581a80105211810a]),(natLimbs [0x1101b218817019,0x321141f03500215810c])]
private def triD9Page71 : Array Nat := #[(natLimbs [0x1241121581482a,0x321141f03500219810c]),(natLimbs [0x2,0xa21081683a064081bc7]),(natLimbs [0x1b81e423039,0x740b81881d00215810b]),(natLimbs [0x82242b029,0x504381881d00211810a]),(natLimbs [0xcc87a,0x8a0e1e90350341c4449]),(natLimbs [0x6683c846,0x720e42b0350521b810a]),(natLimbs [0xcc0a1,0x740942a82a0f40d40c9]),(natLimbs [0x2,0x72154170310321f8107]),(natLimbs [0x8888d,0x540a8183f50741d40c9]),0x1b065818819072238107,0x2242381483e0421a1987,0x248650381e2105,(natLimbs [0x6704084e,0x620d40c8660421503ca]),(natLimbs [0x1c031044856,0x520b00081e0421303cb]),(natLimbs [0x82002c84e,0x620d00081c0f215810a]),0x1721f41d0350441a1807,0x6941501a0641f4106,(natLimbs [0x6488a,0xaa0a8150350441a43c9]),(natLimbs [0x62,0x521141f0310422380c8]),(natLimbs [0xca,0x11c0a42283e0321c1988]),(natLimbs [0x5,0x521442e8260621f80c7]),(natLimbs [0xb0,0x1321f41d06a060d84448]),0x34a0942a82a0341e0d47,(natLimbs [0x10780b21181c83c,0x402d81885d0422380cc]),0x192234150350741a1b07,(natLimbs [0xc8820,0xb8098188590722380c9]),(natLimbs [0x328440790b21581482d,0x401701180107c06198e]),(natLimbs [0x2e42f021,0x42154170350021180ca]),(natLimbs [0xb8,0xfa0b40283a064161e88]),(natLimbs [0x1901b02e03c85e,0x420981883d0021580cc]),(natLimbs [0x82242b029,0x52174130350021180ca]),(natLimbs [0x6e07908c0e41e020,0xbc0c42e8250021580cd])]
private def triD9Page72 : Array Nat := #[(natLimbs [0xd4058,0x820ac1e01c06822c109]),0x183c038220d44,(natLimbs [0x41,0x560801183c038220d48]),0x20ac1e03403822c106,(natLimbs [0x44487d,0xba0f4100ca0641a1809]),(natLimbs [0xc81141e423039,0x721741180105c06198c]),0xd101d0541e0d45,0x322174130310521f80c7,0x192234150310f41a1b07,(natLimbs [0x1081482c,0x72174130310822380ca]),(natLimbs [0x1942242a03e,0x520a42e8260621f80cb]),(natLimbs [0x2002282283a,0x720881901d00a0a82cb]),(natLimbs [0x4042f021,0x406581a8010521180ca]),(natLimbs [0x5c8590880e817021,0x401141f0350021580cd]),(natLimbs [0x2,0xaa0e819029084061cc7]),(natLimbs [0x81e423039,0x702d8188250021580ca]),(natLimbs [0x82242b029,0x503f8188250021180ca]),(natLimbs [0x6487a,0x8a0e1e90350441a4449]),(natLimbs [0xca,0xfc0e42a82e0321c1988]),(natLimbs [0x1a8,0x34a1541501a0f40d4108]),(natLimbs [0x2,0x72154170310421f80c7]),(natLimbs [0x6488a,0xaa0a81683a06a088349]),0x658188210722380c6,(natLimbs [0x2,0x11c0a08083e0321c1987]),0x5400f40e8220a41243c7,(natLimbs [0x16020039,0x340082908504418140a]),(natLimbs [0xe01941802c03d,0x34044010550441243cc]),(natLimbs [0xca03c00028845,0x7c0b82b03104c20430c]),(natLimbs [0x1101c21981b019,0x2c158148450721c840c]),(natLimbs [0x2a10c01782b036,0x32078140510421e140c]),(natLimbs [0x861,0x8a0e40c822104141308]),0x7a01140c83a0aa088407]
private def triD9Page73 : Array Nat := #[(natLimbs [0x85d,0x800940e83a104141308]),(natLimbs [0x66,0x641282b02d040a81d08]),(natLimbs [0x65065,0x34058150550442043c9]),(natLimbs [0xe10f01802d045,0x740e82a82300a06824c]),(natLimbs [0x1c41e423039,0x7c0d82b0290421a840b]),(natLimbs [0x182903e,0x6c0a0288210321e1409]),0x21041d081044141046,0xa001281a104141306,(natLimbs [0x43d045,0x740e82b02d0442140c9]),(natLimbs [0x6,0x681302b02b0481ec0c7]),(natLimbs [0x5409f42283d,0x36060208380a020c10b]),(natLimbs [0x2c83b0400800f034,0x901902b02b0381e14cd]),(natLimbs [0x239,0xc20642283c0a82042c8]),(natLimbs [0x5301802c83e,0x681302b02b0360903cb]),(natLimbs [0xa802c825,0x36060288381001014ca]),0x10053030201e85,(natLimbs [0x2a0,0x1e21041c8240a2190408]),(natLimbs [0x3d0,0x5421840e0510481243c8]),(natLimbs [0x15283b,0x720603005010a0813c9]),(natLimbs [0x866,0x6a0840c859074148408]),(natLimbs [0xa0021000,0x402e8328220aa0e840a]),(natLimbs [0x1b436054206827032,0xac0b41285f00a0e830d]),0x19a0682b02d074201b07,(natLimbs [0x101e0003202885d,0x4c0b82b03107c20430c]),(natLimbs [0x1c90cc06409006,0xac0b4108589720e840c]),(natLimbs [0x2503e0600c016819,0xc01541085e0521e140d]),(natLimbs [0x1e8859,0x820f410865034148409]),(natLimbs [0x2e827035,0x4a0682b02f002161e8a]),(natLimbs [0x41e423039,0x7c0d82b0290c216840a]),0x5321041c8620a42042c7,(natLimbs [0x21f43005d,0x7a0940d056054201b0a]),(natLimbs [0x7483c8460720e8001b1,0xba0982b0290ca06840e])]
private def triD9Page74 : Array Nat := #[0x21682103a0a4200f06,(natLimbs [0xf41841101a,0x9c0c02d05605a0e1d8b]),(natLimbs [0x77219819026,0x320782b02907217040b]),(natLimbs [0x22,0x21881f03006c0640c050,0x521741305605211040f]),(natLimbs [0x1100e,0x41141d03903a0202d04e,0x641581685d0ea008310]),(natLimbs [0x207908c0e41f032,0x3c1581485d04219040c]),0x7a01641281a104141407,(natLimbs [0x2a0,0x4721840d0510b41243c8]),(natLimbs [0x4e00e011000,0x841805e83d04414840b]),(natLimbs [0x80f00019014422839,0xba0981705606c20430d]),(natLimbs [0x1101f21981b019,0x2c158168210b21e840c]),(natLimbs [0x1060,0x700880d0510f4121388]),(natLimbs [0x3d1,0xc20642e822104141408]),(natLimbs [0x20c41201f035,0x400880f02a0a21e138b]),(natLimbs [0x23d,0x8a0741c8220a42042c8]),(natLimbs [0x1b283903044827030,0xb4158168250be00150d]),(natLimbs [0xf8,0x19a0682b0290f4201b08]),(natLimbs [0x6,0x60158148790c2161407]),(natLimbs [0x44433036,0x320582b0290b210840a]),0x7a0a003081a0aa088407,(natLimbs [0x14c8460720e017000,0xac0c25481e0ac2042cd]),(natLimbs [0x11a0f21181c83e,0x6c158168190c21c840c]),(natLimbs [0xc01581a01e,0x503c4328190421e140b]),(natLimbs [0x1,0x820f40c862104141307]),0x540a040e8220a2188407,(natLimbs [0x119,0xfa0e82b02d044201b48]),(natLimbs [0x1110cc0c813019,0x3c1581484507217040c]),(natLimbs [0x41201f032,0x4a01815051202101bca]),(natLimbs [0x40f21181c83e,0x640782b02904219040b]),(natLimbs [0x1110cc0d80c81c,0x3f82b02904211040c]),(natLimbs [0x60,0xb20f02a04b0460703c8]),(natLimbs [0x1e0,0xc81402e04b0460703c8])]
private def triD9Page75 : Array Nat := #[(natLimbs [0x298,0xc00702a04b0360903c8]),0x21140e8220a42041c6,(natLimbs [0x58,0x840083283a0aa088408]),(natLimbs [0x1941802c045,0x3404c0105507a08824b]),(natLimbs [0x19c1480f006,0x501581883904c20430b]),(natLimbs [0x24040433036,0x320582b0290721c840b]),0x21840c83a104141306,(natLimbs [0x61,0x3c0c82505605a0e1d08]),(natLimbs [0x40065065,0x340482b02d07421410a]),0x1c053040201e85,0x4721840c83c0a82042c7,(natLimbs [0xc2c825,0x360602c2600a02141c9]),(natLimbs [0x2a1,0x820e42e8240a8204308]),(natLimbs [0x150865,0x420642c8240a81243c9]),(natLimbs [0xa814c0650ba0ec1c818,0x4c20802d86041014040e]),(natLimbs [0x1500ce,0x9c0d81f801052181e89]),(natLimbs [0x2402e83c866,0x32058270310521d81cb]),(natLimbs [0x640b8,0xf80d40e822074201809]),0xd98030390506a1e86,(natLimbs [0x4683c85e,0x4c138183d10521b81ca]),(natLimbs [0x3002341301a800,0x9c0c81e81f00417414c]),0xd941103d034201806,0x52c138188210322381c7,(natLimbs [0x42283c856,0x520b82703104c0e434a]),(natLimbs [0x88a,0xaa0a21281a074214108]),(natLimbs [0x83104e,0x6a0b41101a072221209]),0x43085e070284445,(natLimbs [0x6d41e433019,0x2c1381885b0021581cb]),(natLimbs [0xda1b285809a0b41081d,0xc0c02d03d11418210e]),0x1902d40d039114201b07,(natLimbs [0x2a019407827031,0xaa0a42e82700c0e430c]),(natLimbs [0x3681641e433019,0x2c1381885d04c0e444c])]
private def triD9Page76 : Array Nat := #[(natLimbs [0x16d05e,0x6a0a8110490c40e4449]),(natLimbs [0x1741e42f021,0x1c138188630021581cb]),(natLimbs [0x1b40b904a0003104e,0x6a0743282a07a2282cd]),0xd9411039114201b46,(natLimbs [0x1b1021,0xaa0a43281f00c0e0d49]),(natLimbs [0x1741e42f021,0x1c138188650322381cb]),(natLimbs [0x1922e82b032,0x9a0842f802072660f0b]),(natLimbs [0x21141e42b029,0x5c138188610b60181cb]),0x223415038194201b06,(natLimbs [0xa402419d,0x421781a8190cc0e444a]),(natLimbs [0x4224280360520a432818,0x76c1341085866c0ec00e]),(natLimbs [0x82e82a,0x42141f90489740e0dc9]),(natLimbs [0x82e03d0640ac0d017022,0x3204c328510d0f181ce]),(natLimbs [0x82e8220420683104e,0x601541685207a001b4d]),(natLimbs [0x20790c40980c81e,0x9c0c42a8290ba0181cc]),(natLimbs [0x5e0790bc0841101e,0x9c0c42a8290ca0181cd]),(natLimbs [0xb414825029,0x301d818062070da1d0b]),(natLimbs [0x1d20790c40b80c81e,0x9c0c42e8210aa0181cd]),(natLimbs [0x10460790ac0a41501e,0x9c0c42e8210ca0181cd]),(natLimbs [0x5e0790bc0841019e,0x9c0d40c8610aa0181cd]),(natLimbs [0x10460790ac0a415026,0x9c0c4328190ba0181cd]),0x3321980c81835c0e4447,(natLimbs [0x5403280f04e,0x621741380105c0e430b]),(natLimbs [0xcc86006c0640885e,0x9a081983b10560181cd]),(natLimbs [0x6488d,0xb00b41281a074201809]),0x6c21940f8060706a2107,(natLimbs [0x1,0xbc0841081911c0e0507]),(natLimbs [0x3601d,0x1842f0240320243304e,0x6a064143b91d60181d0]),(natLimbs [0xd8182865,0x341381b80207417414a]),(natLimbs [0xd807488d,0xca0940e82a07420180a]),(natLimbs [0x148198,0x9c0d40c86104c0e4449]),0x1900e4cf8011706a1e87]
private def triD9Page77 : Array Nat := #[(natLimbs [0x8d08a0f01842b02c,0x3c0c4328188421d81cd]),0x2322341503d044201b47,(natLimbs [0x3381e433019,0x3c138188290ba0181cb]),(natLimbs [0x1981e42f021,0x4c138188290ca0181cb]),(natLimbs [0x2283281a,0x341381903d00a0a82ca]),(natLimbs [0x1201681e433019,0x3c138188210aa0181cc]),(natLimbs [0xcc1181e42b029,0x5c138188210ca0181cc]),(natLimbs [0x1781e42f021,0x4c138188190aa0181cb]),(natLimbs [0x41181e42b029,0x5c138188190ba0181cb]),(natLimbs [0x5403382403e,0x640642a82f002181e8b]),(natLimbs [0x2441e43301e,0x9c0c42a8287a21d81cb]),0x4206827032070661d07,0x103d044202544,(natLimbs [0x360,0x740842a82f0006a1e88]),(natLimbs [0x1981741e42f021,0x1c138188550521b81cc]),(natLimbs [0xcc820,0xa41381805a07a0a1c09]),(natLimbs [0x1b019a,0xba0881c3d5034204449]),(natLimbs [0x14804a,0x521741303103c0e4449]),(natLimbs [0x1221141e42b029,0x5c1381885d0421b81cc]),0x2422341503d034201b07,0x3281381982407822c0c7,(natLimbs [0x18c11818,0x3281381805c078221e8a]),(natLimbs [0x190,0xc81381981c07822c108]),(natLimbs [0x58,0x3281381982407822c0c8]),(natLimbs [0x1a410064,0x9c0c02e03b03600254a]),(natLimbs [0x222031050,0x7a0a81505d0321e824a]),(natLimbs [0x2c845,0x701381b02103c124449]),(natLimbs [0x2,0x11c0a42283a1021a1b07]),(natLimbs [0x52018027036,0x520b82f0210321e140b]),(natLimbs [0x851,0x5a0e42081a104161048]),(natLimbs [0xcc865,0x500742283a104161049]),(natLimbs [0x445055,0x540b81105d0342043c9])]
private def triD9Page78 : Array Nat := #[(natLimbs [0x54066c2281b,0x311c41c0400b021414b]),0xa0ec1c05d056060406,(natLimbs [0x2a0,0x3221041e059052190408]),(natLimbs [0x198,0x3221840e0590521f0248]),(natLimbs [0xa4112845,0x701041c0a80b020c0ca]),(natLimbs [0x110865,0x720642083c0b8204289]),(natLimbs [0x199,0xa20a42283c0b8204308]),(natLimbs [0x148061,0x302a41c058080201509]),0x5221041c81c0b8204287,0x5221441481c0b81243c7,(natLimbs [0x107a0a00c066,0x441781904d0341e148b]),(natLimbs [0xbc825042,0x7c0d4170220b218444a]),0x5221041c8620b4204287,(natLimbs [0x1,0xfa0e82f021114201b47]),(natLimbs [0x42882e,0x4a064304721020e82c9]),(natLimbs [0x1,0x11a0a82f025074201b47]),(natLimbs [0x2c191,0xca060270360420e4449]),(natLimbs [0x42242b029,0x5400432819074201b0a]),(natLimbs [0x4443103e06c0640c058,0x421541705e04211040e]),(natLimbs [0x7c0ac0e80c812,0xca0b4298610d02105cc]),(natLimbs [0x11208a0e81c81d,0xaa0b40104e0641805cc]),(natLimbs [0x207908c0e41f032,0x3c1781085505219040c]),(natLimbs [0x1e82881a,0x9c0c03302095a0e1dca]),(natLimbs [0x7721981b019,0x306582f02107215040b]),(natLimbs [0x41121581b029,0x540782f02107219040b]),(natLimbs [0x8220330590a40f81b029,0x5c0802c0210821b040e]),(natLimbs [0x207908c0e41f030,0x33c178128190c215040c]),(natLimbs [0x148066,0x641282f02503a0a83c9]),(natLimbs [0x5221181c83e,0xbc1381b02103222054b]),(natLimbs [0xea0f218423039,0x7a06032019054201b0c]),(natLimbs [0x3201802c04c,0x3c0d8108650321e054b]),(natLimbs [0x1d22243e865,0x7a0741505e04420180b])]
private def triD9Page79 : Array Nat := #[0x1941481a104161406,(natLimbs [0x290,0x332144150590c41243c8]),(natLimbs [0x66422838,0xbc0981a8190cc12444a]),(natLimbs [0x428440610ac0d81482c,0x3c178128190c21e840e]),(natLimbs [0x1052,0x500606505a0921e1188]),(natLimbs [0x1,0xa20b40c862104161407]),(natLimbs [0x41482403e,0x600781099a0b21e118a]),(natLimbs [0x19d,0x8a0b41c81a0b4204308]),(natLimbs [0x840c9,0x11a0b8110590f4201b49]),(natLimbs [0xcc0f21181c83e,0x680182f02105219040c]),(natLimbs [0x1902221981b019,0x380182f02105211040c]),(natLimbs [0x2221981b019,0x3c1781084507215040b]),(natLimbs [0x660890ac0d81482c,0xc1781084507219040d]),(natLimbs [0x81e423039,0x7c0d82f02103215040a]),(natLimbs [0x2182242b036,0x520b82f02103211040b]),(natLimbs [0x41c19e,0x641282f0220fa061489]),(natLimbs [0x43d045,0x740e0cd05d034124449]),(natLimbs [0x19a0f21181c83e,0x6c178108550521a840c]),(natLimbs [0x81f030,0xb2154170210321e1409]),(natLimbs [0x1,0x820e42a82a104161047]),(natLimbs [0x6643d045,0x740f81105d03420444a]),(natLimbs [0x222828045,0x540b40d05b0041341ca]),(natLimbs [0x58,0x32c0d8100490320e4448]),0x2242381483a1021a1b07,0x21441483a104161046,(natLimbs [0x44445055,0x540a82f0250742140ca]),(natLimbs [0x2a02d026,0x681302f02411606148a]),0x606028058150201486,0x5260e028058150201107,(natLimbs [0xa40300ae,0x681302f0230360f044a]),(natLimbs [0x4602b027030,0xc81781183b08607044b]),(natLimbs [0xae,0x681302f02307822c0c8])]
private def triD9Page80 : Array Nat := #[(natLimbs [0x5,0x36060280581060e0547]),(natLimbs [0x540a410683b,0x7014c318180b020054b]),0x8805405d076060406,(natLimbs [0x220,0x3221840e059072150408]),0x32214416059072190407,(natLimbs [0x1861,0x30181040a80ba0e0408]),(natLimbs [0x148861,0x820f40c19c0b8204289]),(natLimbs [0xa40cc851,0x5a0643081c0b81243ca]),(natLimbs [0x10460790a40d81482e,0xbc0843281909a0181cd]),(natLimbs [0x104207909c0c41819e,0xbc0940c8610aa0181cd]),(natLimbs [0xc41181e42b029,0x5c1781081909a0181cc]),(natLimbs [0x41081e427031,0x6c178108190aa0181cb]),0x81644036c0760c1806,0xc0805c36c0760a1986,(natLimbs [0x1040c110018c1981d,0x1e81205e04042180d]),0x900ec1b0240b0de1987,0x403020170c01bc5,(natLimbs [0x44403b,0x5042c0f0240b07225c9]),(natLimbs [0x888,0x960b02f023060de1988]),(natLimbs [0x880,0xa00ec188006002e1bc8]),0x1902f0230307225c6,0xb4080d03691080e1807,0x641b40b86680e4446,(natLimbs [0x32821220c1a05e,0x4032c3181d0080e180c]),0x1601d00a0c21e2106,(natLimbs [0x7e030845,0x701241303609c06444a]),(natLimbs [0xc2,0x11c0a42283a1021c1b48]),(natLimbs [0x52c1842b036,0x520b80c0610421e140b]),(natLimbs [0x851,0x8a0e01919a102080fc8]),(natLimbs [0x30445055,0x5c068304250442043ca]),(natLimbs [0x5d0a6c2183d,0x460802083810a0a0fcb]),0xa0ec1c065056080406]
private def triD9Page81 : Array Nat := #[0xa60ca0810b8182106,(natLimbs [0x298,0x322164120610581243c8]),(natLimbs [0x29d,0x720802c0800507e2108]),(natLimbs [0xa4136845,0x701041c198106080fca]),(natLimbs [0x858,0xa21141c821078201f88]),(natLimbs [0x2e9,0x521141c3f40c2170408]),(natLimbs [0x823,0xb01041c0800b6081f88]),0x14420839048201f86,0x5220a1f88240c21f0247,(natLimbs [0x107a0a01005e,0x341981904d0441e148b]),(natLimbs [0x825042,0x7c0d415066032221209]),(natLimbs [0x21e82283a,0x7a0b42e8220c412444a]),0x21041c8590a4200fc6,(natLimbs [0xb10f41141d03d,0x5c0683285d04420444c]),(natLimbs [0x42c856,0x6a0980d199074200fc9]),(natLimbs [0x445055,0x540ac0106209a0e1b09]),(natLimbs [0xc1,0x11a0a83301d074201b08]),0x2174101911120e1f86,(natLimbs [0x1842242b029,0x540042e821074201b4b]),(natLimbs [0x2e42d03e06c08410060,0x321541706603211040e]),(natLimbs [0x10620840f415026,0x300b819049172140dcc]),(natLimbs [0x207908c0e41f032,0x4c1980c85505217040c]),(natLimbs [0x3c826,0x641202d06603a0e2549]),(natLimbs [0x1721781b021,0x406583301907215040b]),(natLimbs [0x41121581b029,0x540983301907217040b]),(natLimbs [0x82242903e06c0a414060,0x321741306603211040e]),(natLimbs [0x207908c0e41f032,0x5c1980c85d04215040c]),(natLimbs [0x14805e,0x641283301d04a0a83c9]),(natLimbs [0xa4423039,0x7c07827031042220cca]),(natLimbs [0xc01241e423039,0x740042e821054201b4c]),(natLimbs [0x190,0x9c0642e8260621e0cc8]),(natLimbs [0xc11121e82283a,0x7a1741106603421414c])]
private def triD9Page82 : Array Nat := #[0x2148248290b21e0fc6,(natLimbs [0x22202d055,0x540a8050610f4121b0a]),(natLimbs [0x7e030845,0x721741303609c06444a]),(natLimbs [0xc21121581b029,0x5a0842f0660321e840c]),0x4148150620921e1386,(natLimbs [0x851,0x8a0e42e822334200fc8]),(natLimbs [0x1052,0x9c0c8150660321e1388]),(natLimbs [0xc1,0x11a0a8330190f4201b08]),(natLimbs [0x81e423039,0x7c0d83301905217040a]),(natLimbs [0x3204042f036,0x420983301905211040b]),(natLimbs [0x1001141141d03a,0x9c0c83301d00a0a82cc]),(natLimbs [0x1721781b021,0x4c1980c84507215040b]),(natLimbs [0x41121581b029,0x5c1980c84507217040b]),(natLimbs [0x1681e423039,0x7c0d83301904215040b]),(natLimbs [0x1f82242b036,0x520b83301904211040b]),(natLimbs [0x2c83e,0x641283301a0fa081489]),(natLimbs [0x43d045,0x740e0168220c4124449]),(natLimbs [0xc2,0xfc0e42a82a1021c1b48]),(natLimbs [0x81f030,0xc2154170190421e1409]),(natLimbs [0x1,0xa21041e829044200fc7]),(natLimbs [0x3043d045,0x740f80d06504420444a]),0x380218020ca0e2106,(natLimbs [0xfc190,0xc2080270360320e4449]),0x184238148381c21c1b47,0x214414839044200fc6,(natLimbs [0x30445055,0x541980c42507421410a]),(natLimbs [0x80c19e,0x681303301c116081489]),(natLimbs [0x3,0x860ec10050100660fc7]),(natLimbs [0x290,0x2d01541d83810066c108]),(natLimbs [0xa402c19e,0x6812c1301c0c60f044a]),(natLimbs [0x4e067027030,0xbc0703183b08609044b]),(natLimbs [0x19e,0x681380e06307822c108])]
private def triD9Page83 : Array Nat := #[0x608028083070660fc6,(natLimbs [0x293,0xb60ec10050100660fc8]),0x283b040201f84,0x32216410051078201f87,0x32214416061072170407,0x41005810a0e1f85,(natLimbs [0x1,0xb01442083d048201f87]),0x190f8182104,0x33c000bd0660a1e86,(natLimbs [0x1983085203205c043,0x760041c19b0fa0c0f0d]),(natLimbs [0x290,0x3421041e059060664448]),0xd08310f8161e85,0x50330f21e84,0x132220cc0cb000f54187,(natLimbs [0x2b9,0xaa0e4148440c06a4408]),0xea19803c0c21e2546,(natLimbs [0xa414088910c080800c8,0x17c0741c1d03306a43ce]),0xc140480c06a1d45,0x48350661e84,(natLimbs [0x100,0x17013c001a83360e0f08]),0x1828352201e84,(natLimbs [0x1a0,0x322144160610722102c8]),(natLimbs [0x640b9,0x6a08019d070181d89]),0x1830190c01e84,0x740880c3306004043c7,0x122144148040c2121d87,0x1201a066030ec1986,(natLimbs [0x36222440058,0x860c080800600f40e8b]),0x222025828190ec1986,0x86b02e19d002101e86,0xc0400100360f40e86,0xd4300192201e85]
private def triD9Page84 : Array Nat := #[(natLimbs [0x6,0x381843c3302060e1807]),(natLimbs [0x860,0x620642283a092081e48]),(natLimbs [0x82282804d,0x520781a8208441903ca]),(natLimbs [0x3f01101d41485a,0x6c1381985a0ea0603cc]),(natLimbs [0x12810845,0x721781b04903c00254a]),(natLimbs [0x859,0x8a0e018822092061e48]),(natLimbs [0x82282a82a,0x52088270350341703ca]),(natLimbs [0x2,0x921041c031042061e47]),(natLimbs [0x8008c06a0940d818,0x9510841c0c80941f414d]),(natLimbs [0x6408c0f41f41d83c,0x6a06c0c04e00608058d]),(natLimbs [0x4a88404703e83c,0x6a08c0c04e00033414c]),(natLimbs [0x20c80f01d41e035,0x340005985a0e813414c]),(natLimbs [0x660c8104,0x1902200438600216210a]),(natLimbs [0x40f,0x41ec2e83b0780cc1281b,0x30164100c811a0a0e0f]),(natLimbs [0x21181402483b,0x5c0cc0c42600810c10b]),(natLimbs [0xc9,0x740d40d81c0f6081e48]),0x47412078030321e46,(natLimbs [0x108c0a20ec1581c,0x9c0cc1300095810064c]),(natLimbs [0xf2045035,0x3824c2d0741981203ca]),(natLimbs [0xba08c8b81721841c81c,0x120f242283e0081242ce]),(natLimbs [0x42302804b,0x5c0cc1300084810064a]),(natLimbs [0x1942302982c,0x9c0cc104ac08c00c0cb]),(natLimbs [0xc9,0x7a06c0c8240f0401e48]),(natLimbs [0x101,0x7a08c1081c0f0321e48]),(natLimbs [0x4,0xfa0f01801819a081e47]),(natLimbs [0x103d07d,0x760f01881819a081e49]),0x3031070d81e44,(natLimbs [0x208c0f41541481a,0x9c0d4104aa0ca0f800c]),(natLimbs [0x2203a04c06a0a805001,0xbc1381985a0ea0e1b4e]),(natLimbs [0x104607a0aa0a814825,0xca068270320bc0141cd]),(natLimbs [0x48,0x640842c83e000322548]),(natLimbs [0xf0866095,0xa412c0e0290a01e210a])]
private def triD9Page85 : Array Nat := #[0xf21482583c051081f87,(natLimbs [0x104c,0x66062103621901e1e48]),0x866032060d81e45,(natLimbs [0x369,0xb80a1f8853040261b08]),0x794121b60006c2141e07,(natLimbs [0x86504c0520ac0e001,0xac0d8268550560e1b0d]),(natLimbs [0x1ec1e02c,0xa1581b04d0543245ca]),(natLimbs [0x86602b,0x3c1381a8550501e1b09]),(natLimbs [0xf60f016001,0xac1381a855056081b4b]),(natLimbs [0xf0866095,0xa6070020290a60e210a]),(natLimbs [0x104c,0x66062103621960e1e48]),(natLimbs [0x864079,0xb60ec0d04c060f245c9]),0xf60e1f81a86d0f045c7,(natLimbs [0x1e9094,0x60f342e823034121b49]),(natLimbs [0x2203d83c,0x60f284a85d044121b4a]),0x2839080d81e44,(natLimbs [0x82282a83d,0x541381a8209541903ca]),(natLimbs [0x8c09a0a411009,0xbc0d82585b0401e1b4c]),(natLimbs [0x8b81721581482e,0x9c0c42283e0003242cc]),(natLimbs [0x41141541e82a,0x5a1940d04e0641703cb]),(natLimbs [0x1,0xc412018819072081e47]),(natLimbs [0x2482282804d,0x5a0f81842600419410b]),(natLimbs [0x3f01181341e82a,0x40cc2f04e0641d40cc]),(natLimbs [0x10ac13814828,0x17c0d800049072061b0b]),(natLimbs [0x1,0xb413818821072061e47]),(natLimbs [0x82282a82a,0x541381a83e0041740ca]),0x3031030d81e44,(natLimbs [0x1902503201b,0x34010270330481483cb]),(natLimbs [0xe81702502e023,0x44010270330381483cc]),(natLimbs [0xe81241f02203b,0x781381982600814c0cc]),(natLimbs [0x1818,0x951080480ca0f0130448]),(natLimbs [0x6507b,0x740cc0c090096090449])]
private def triD9Page86 : Array Nat := #[(natLimbs [0x107b,0x712a210090096070448]),(natLimbs [0x6507c0c806c0c093,0xb6090270340ac00c1cd]),(natLimbs [0x5d07c0b808c10093,0xc6070270340ac00c1cd]),(natLimbs [0x83e0440760ec10093,0xc6070270360081405cd]),(natLimbs [0x2,0x661683a0cc090230487]),(natLimbs [0xc812818c1e01b,0x3616c1204e0681483cc]),(natLimbs [0xb812816c1e023,0x4618c0e04e0681483cc]),(natLimbs [0x5c0920f81101d83b,0xc60781a04e00814c10d]),(natLimbs [0x1902503201b,0x381381983e00814c10b]),(natLimbs [0x1702502e023,0x481381983e00814c0cb]),(natLimbs [0x1241f02203b,0x781381981e0081405cb]),(natLimbs [0x1818,0x95c0c0480c88460f0448]),(natLimbs [0xca,0xf60ec0c0481282205c8]),(natLimbs [0x83d83c,0x12a210090190130449]),0x1901f40d81b0403e1e47,0xc8030f41e44,(natLimbs [0x7a02340c0f8,0x7982506585a0ea0f024b]),(natLimbs [0xc88b81701e428818,0x7083304883e0081242cd]),(natLimbs [0x1ec2e81b,0x320806405b04a0e1e4a]),0xfa08c1081d070321e47,0x81f41c018190461e46,(natLimbs [0x40f41f42e83b,0x7a0802c821030321e4b]),(natLimbs [0x660808b81721041c818,0x7982443281e0081242ce]),0x2070782543,(natLimbs [0x84e,0x620c03c81819c0e2548]),(natLimbs [0x68846054,0x560ac1203e00812c0ca]),(natLimbs [0x108c0a80ac15818,0x34616c1300407812064c]),(natLimbs [0x34038846054,0x560ac1203e00812064b]),(natLimbs [0x1a01942302a02b,0x5616c1203e00812c0cc]),(natLimbs [0xd4061,0x34158140450740c1d09]),(natLimbs [0x1b4092,0xca068090350442243c9]),(natLimbs [0x1b41b2,0x321141c82700c0c0cc9])]
private def triD9Page87 : Array Nat := #[(natLimbs [0x22024843056,0x5c0642283e0621c0d8b]),(natLimbs [0x59,0x441581401a060a61c08]),(natLimbs [0x5c092,0xba088050350342243c9]),(natLimbs [0x20024843056,0x5c0842283e0621a0d8b]),0x5321781082033c0c43c7,(natLimbs [0x4887a,0x8a0e81e82206a068449]),(natLimbs [0x2484107e,0xac0f8170310421a0d8a]),(natLimbs [0x282,0x7c158148210321f8188]),(natLimbs [0x368,0x6c415817805074180d48]),(natLimbs [0x6d21e83281a,0x202542e82206a0e844b]),(natLimbs [0x368,0x3621741380107c0c0cc8]),(natLimbs [0xda0490810cc0640885d,0x4c1581483b00c0c0d8e]),(natLimbs [0x6c0a641281f,0x41581503097a0e82cb]),0x17025411035074221b47,(natLimbs [0xd80490810bc08404865,0x3c1581483b00c0c0d8e]),(natLimbs [0xa002804d,0x421643281e05c0c43ca]),(natLimbs [0x1221e82283a,0x7a0943281a0642205cb]),(natLimbs [0x2483c8460720e42e821,0xca0782b036056000d8e]),(natLimbs [0x1062,0xa40603f02a06a0e1d88]),(natLimbs [0x3501e82e822,0x441581680206a0e830b]),(natLimbs [0x7682042f021,0x4c158148390ca01818b]),(natLimbs [0x8a0810c01380c81e,0xac0a42e82108a01818d]),(natLimbs [0x440390450740f40405a,0xac0a81a85d0ea00830e]),(natLimbs [0x20840f21181c83e,0xac0a42e8210ca01818c]),(natLimbs [0x820810b013810826,0xac0a43281908a01818d]),(natLimbs [0x35,0x670300580a610c1c034,0x360602003c05820c10f]),(natLimbs [0x2800c01602a044,0x760e01982405607040c]),(natLimbs [0x19c,0xc806c0d83c058200d48]),(natLimbs [0x284,0x880ec1c01b040670408]),(natLimbs [0xce060,0x8806c0d82405820c1c9]),(natLimbs [0x400360440760ec08064,0xac0b0198630d60102ce]),(natLimbs [0xd808a825,0x41581683d0f4180d4a])]
private def triD9Page88 : Array Nat := #[(natLimbs [0x6d02483283d,0x340542e8220642243cb]),0x6a0842e8390806625c7,(natLimbs [0x22024843056,0x5c0642e8260621e0d8b]),(natLimbs [0x5d,0x74158140650340c1d88]),0x170254110310f4221b47,(natLimbs [0x20024843056,0x5c0843281e0621e0d8b]),(natLimbs [0x2,0xb4158150220621e1187]),(natLimbs [0x2042042f021,0x1c1581486300211818b]),(natLimbs [0x1702443d045,0x740f43281a06423410b]),(natLimbs [0x1242083f056,0x7c0a43281e0621c0d8b]),(natLimbs [0x1400f0,0xa21940f02904c0c43c9]),(natLimbs [0x10410217810826,0xac0a4228390ca01818c]),0x82b02a060de0d85,(natLimbs [0x41081e423039,0x7c158148210ca01818b]),(natLimbs [0x1101f82180c81e,0xac0a25c82108a01818c]),(natLimbs [0x1082082042f021,0x4c1581481908a01818c]),0x348158158240681ec0c7,(natLimbs [0x1a0,0xc60902b02b0381e0d48]),(natLimbs [0xd41a0,0xc81581581c0f80cc109]),0x6902b02b0381e0d46,0x1882b02a06a0e1d06,(natLimbs [0x1b4092,0xca0680a83a06a088449]),0x6d06dc0083904c0c0cc7,(natLimbs [0x48049086,0xac0b80c83e0621c0d8a]),0x1682b02a06a0e1c06,(natLimbs [0x5c092,0xba0880683a0642340c9]),(natLimbs [0x46049086,0xac0b81083e0621a0d8a]),(natLimbs [0x4887a,0x8a0e81e81a0602e8449]),(natLimbs [0x1242083f056,0x7c0a42e8260621a0d8b]),(natLimbs [0x1400f0,0xa21741302903c0c43c9]),(natLimbs [0x6d02e041065,0x340481d03300a08180b]),0x6d4078008290cc0c1e87]
private def triD9Page89 : Array Nat := #[0x2402f80c82e0721c1987,(natLimbs [0xc008c825,0x40e81a81f00417414a]),(natLimbs [0xd505d,0x440281e81b0040c1809]),0x4781082e0721a1986,(natLimbs [0x88d,0x540a4003f206a081bc8]),0x840b8188210322381c7,0x4238170390421a1986,(natLimbs [0x1b4365,0x4a0141503d114180d49]),(natLimbs [0x6d02c04d065,0x340440103a062221b0b]),(natLimbs [0xda198855,0x521741303f00219818a]),(natLimbs [0xda058866,0x320442e82607c0c444a]),(natLimbs [0x6d02e412805,0x5a0743103d11416050b]),(natLimbs [0xd505d,0x44024010391140c1b49]),0x17c0843281e072221987,(natLimbs [0x11141541502d,0x4a1940d8020706a1b0b]),(natLimbs [0x19d,0x421740c866072238188]),(natLimbs [0x211215814829,0xba0843281e07600198b]),(natLimbs [0x20b80d419810811,0xa1541703b0c21b04cc]),(natLimbs [0x6a82e822,0x4a154168020741804ca]),(natLimbs [0x2e42f021,0x421541703d00219818a]),(natLimbs [0x4d055,0x540a03805a0740c1d09]),(natLimbs [0x74036433019,0x321781e82500215818b]),(natLimbs [0x82242b029,0x521741303d00219818a]),(natLimbs [0x3302e42f021,0x4a0643303d00215818b]),0x64c1203407822c0c6,0xc6080c981c078220d47,(natLimbs [0x1a8,0x32018c0e03c1180cc108]),0xc981c078220d45,(natLimbs [0x82e0320540560ac0806c,0x702f01986b0c60102ce]),(natLimbs [0x1a8,0xa00cc10800600261bc8]),0xfc060d81bc4,0xc4060da1cc4]
private def triD9Page90 : Array Nat := #[0xf0641b409c072221b07,0x7c3683580e1805,0x3101c3630380c1806,0x261b603b050d90186,0x6a1b40f86080cc106,(natLimbs [0x780d4118,0xc60940181c070c0060a]),0x9c060c01bc4,0x1f222c14008350de1b07,(natLimbs [0x1,0x1100cc15818730301b47]),(natLimbs [0x3691141942e81a,0x2a0802d03a06600180c]),(natLimbs [0x1b4331,0xba0981f801052198189]),(natLimbs [0x66433019,0x221741303b0020a198a]),(natLimbs [0xd8182865,0x3029c0103a0b40d414a]),(natLimbs [0xd40e911a1882e822,0x1a0603103a06600180d]),(natLimbs [0x6c03a42f021,0x121940d8060720a198b]),(natLimbs [0x46445055,0x540a81d80206a081b4a]),0x33a06433039042238187,(natLimbs [0x11a,0x11c0a43281e0721c1988]),(natLimbs [0x45065,0x340681d03500a0a82c9]),(natLimbs [0x85e,0x420981c82d002198188]),(natLimbs [0x48058866,0x320781c82500215818a]),(natLimbs [0x1044856,0x520b81c825002198189]),(natLimbs [0x3605c85e,0x420981c81d00215818a]),0x1103a060661d05,(natLimbs [0x36a,0xca064003d2062221cc8]),(natLimbs [0x1b4331,0xaa0b81f801042198189]),0x24c0642a82e0721c1987,0x1406602903d0540c1c07,(natLimbs [0xd419a,0xba0880681a062221bc9]),(natLimbs [0x6605c85e,0x420242b03d0521b818a]),(natLimbs [0x48445055,0x540a81d03300a061b0a]),0x217413039032238186]
private def triD9Page91 : Array Nat := #[(natLimbs [0x122,0x11c0a42e8260721a1988]),(natLimbs [0x3005a,0xaa0a81502210a061409]),(natLimbs [0x7088d,0x540a4003f20621e1c09]),(natLimbs [0x814020,0xb21141c81e04c0c4449]),(natLimbs [0x1c422843058,0x6c0b8108450721a198b]),(natLimbs [0xa4140856,0x520b82f0210321f818a]),(natLimbs [0x141055,0x540b43281a04a0e8409]),(natLimbs [0x1c22282a82a,0x54178118050740c1b4b]),(natLimbs [0x58,0x3221940f021072238188]),(natLimbs [0x388450810ac0a414059,0xca0781305907600198e]),(natLimbs [0x1141021980c81e,0xbc0842a82908a01818c]),(natLimbs [0xf,0x1a83305c0ac0f017021,0x202142a82b0c21b04cf]),(natLimbs [0x2241141d03d,0xaa0b40105e0441804cb]),(natLimbs [0x20840f21181c83e,0xbc0842a8290ca01818c]),(natLimbs [0x105a,0xa40a03f02206a0e1dc8]),(natLimbs [0x3b832820433019,0x3c178108390aa01818c]),(natLimbs [0x41182042b029,0x5c178108390ca01818b]),(natLimbs [0x208c1021581482e,0xbc0843281908a01818c]),(natLimbs [0xce0840f21181c83e,0xbc0940c8610aa01818d]),(natLimbs [0x1,0x5817812034116061487]),(natLimbs [0x148061,0x581781181c0660f0449]),(natLimbs [0x118064,0xbc08022033076070449]),0x81781183c06822c0c6,(natLimbs [0x43c053,0x700c4018281c0e004c9]),0x381c0f21c04,0x606d0381d84,0x700987080c1805,0x401c0f21c04,0x222c140101c0ec1b46,(natLimbs [0x3844487d0c41141d039,0xa0603105e0440c180e]),(natLimbs [0xd00a0,0xc41781281a0fa0a8189]),(natLimbs [0x38445055,0x540a82f0220621e1b4a])]
private def triD9Page92 : Array Nat := #[(natLimbs [0xcc05d,0x72118128190cc0c4449]),(natLimbs [0xe21142042b029,0x521940f05e0421f818c]),(natLimbs [0x2,0xb41581099a0621e1187]),(natLimbs [0x41081e423039,0x7c178108290ca01818b]),(natLimbs [0x19022820433019,0x3c1781082908a01818c]),(natLimbs [0x1141021980c81e,0xbc084228390aa01818c]),(natLimbs [0x208c1021581482e,0xbc084228390ca01818c]),(natLimbs [0x41081e423039,0x7c178108190aa01818b]),(natLimbs [0x10c1182042b029,0x5c1781081908a01818c]),(natLimbs [0x50066051045,0x740e81285505a06840b]),(natLimbs [0x87a,0x8a0e81c19a062221c08]),(natLimbs [0xe21041e423039,0x721541705e0421b818c]),(natLimbs [0xcc0a0,0xa41781282a0fa068189]),(natLimbs [0x280,0xb21541702103c0c43c8]),(natLimbs [0x2,0xaa0a81683a04a068407]),(natLimbs [0xe1,0x11a0a8143f50740c1c08]),0x32017810819072238187,(natLimbs [0x38845086,0xbc0b8130310721a198a]),(natLimbs [0x41121581f029,0x5c178108650321303cb]),(natLimbs [0x19c1021381f031,0x6c178128190c21503cc]),0x480f06a1e84,(natLimbs [0x3,0xc60ac0c0480f06a1387]),0x480f06a1e84,0xc140480f06a1045,(natLimbs [0xa20a0d4818,0xc01ec3285505606138b]),0x144140580f0061f86,(natLimbs [0x104865,0x520642882c0b81e4249]),0x2154148290c81e1e86,(natLimbs [0x199,0xa20b40c8640b21303c8]),(natLimbs [0x50861,0x920d40c19c0b21503c9]),(natLimbs [0x1882242b03e,0x520b82f0210321303cb]),(natLimbs [0x20860b21381f031,0x6c0802c0210321503cc])]
private def triD9Page93 : Array Nat := #[0x4140500fa0c1e85,(natLimbs [0x28c3282b,0x52060302380f017418a]),(natLimbs [0x221,0xc00840c8340f8164288]),0x8310c81e1e84,(natLimbs [0x328,0x33a06c0c0580f60b4188]),(natLimbs [0x308,0x44a0ac140580fa0cc0c8]),(natLimbs [0x104199,0xc00840e0790521302c9]),0x164140240f2181e86,(natLimbs [0x2b8,0x41a0cc180580fa0ac0c8]),(natLimbs [0x3f0,0x572144160590321303c8]),(natLimbs [0x309,0x920c01081c0f8164288]),(natLimbs [0x7e06a031055,0x540b42283a03421410b]),(natLimbs [0x88a,0xaa0a8148020621e1d08]),(natLimbs [0x1028,0x3018422839042221f88]),(natLimbs [0x422843060,0x6c0b80c8450721c198a]),(natLimbs [0x3f2,0xaa0a81683a034200d48]),(natLimbs [0x22282a82a,0x541980d03300a0e1b0a]),0x2174101911120e1f86,(natLimbs [0x8450810a00d814829,0xba0983301907600198d]),(natLimbs [0xbc10217810826,0xcc0642a82908a01818c]),(natLimbs [0x1701e82a82a,0x541980d03500a0e82cb]),(natLimbs [0x1901782042f021,0x4c1980c8390aa01818c]),(natLimbs [0x208c1021581482e,0xcc0642e82108a01818c]),(natLimbs [0x6e0840f21181c83e,0xcc0642e8210aa01818d]),(natLimbs [0xd4040,0x3360f80e0641180cc109]),0x81980c19b078220d46,(natLimbs [0x198,0x8608c1f01c0c8220d48]),0x33c0703183c06822c107,(natLimbs [0x878,0xa60e018800600261d08]),0x4001107960e1d05,0x124060d81dc4,(natLimbs [0x43c063,0x7c0604d018330d81e49])]
private def triD9Page94 : Array Nat := #[0xc060883640660e1806,0x2030240c01d04,0x1033018130d81e45,0x681b01106080c43c6,(natLimbs [0x1,0xf60e0901a86080c1d07]),0x2030130c01d04,0x800c401838740f20887,0x24222c14008350ee1b07,(natLimbs [0x44487a08a0e81c05a,0xcc0741285a06600180d]),0x6883301d0541e0d46,(natLimbs [0x1101f22282a82a,0x520180d0620621e1b0c]),0x6a0842e839082221f87,(natLimbs [0xfa1142042b029,0x5c1980c85d0421f818c]),(natLimbs [0x2002282283a,0x741980d03500a0a82cb]),(natLimbs [0x1902082042f021,0x4c1980c82908a01818c]),(natLimbs [0x6c0bc10217810826,0xcc064228390aa01818d]),(natLimbs [0xb41081e423039,0x7c1980c8210aa01818c]),(natLimbs [0xfc1182042b029,0x5c1980c82108a01818c]),0x5041141d03833a088407,0x8188020112a1d05,(natLimbs [0x42083f066,0x700d80c8550521c198a]),(natLimbs [0xd41a0,0xa41980e82a0f40d4109]),(natLimbs [0x280,0xc21541701904c0c43c8]),(natLimbs [0x3f2,0xaa0a81683a034214108]),(natLimbs [0x8088a,0xaa0a81480206a0e1d09]),0xc88211120e1f85,(natLimbs [0x845086,0xcc0b80c1010721c1989]),(natLimbs [0x1045055,0x540a40d0350441903c9]),(natLimbs [0x1021581482a,0x321141c82600c0c430b]),(natLimbs [0x1045055,0x540a4110350341703c9]),(natLimbs [0x41181e82a82a,0x5a174110320cc0141cb]),(natLimbs [0x2042b029,0x521741083e00c0c430a])]
private def triD9Page95 : Array Nat := #[(natLimbs [0x41181e82a82a,0x5a1940d0320bc0141cb]),(natLimbs [0x1030059,0x5806c0e0320f6090289]),(natLimbs [0x5e059,0x5808c120330381483c9]),(natLimbs [0x20f01702203b,0x720ac0e03600814c10b]),(natLimbs [0x41f03201b,0x3616c120340ac00c1ca]),(natLimbs [0x1741f02e023,0x4618c0e0340ac00c1cb]),(natLimbs [0x20f81101d83b,0x4618c0e0360081405cb]),(natLimbs [0x40c616c1d824,0x360602c0240681483cb]),(natLimbs [0x2f02d83c,0x4608c3181c0681483ca]),(natLimbs [0x1741f02203b,0x7618c0e03600814c10b]),(natLimbs [0x2064,0x3606c1e03600814c108]),(natLimbs [0x3a05e05c,0x4608c1e03600814c0ca]),(natLimbs [0x1d41f02203b,0x700901981e0081405cb]),(natLimbs [0x82282a83d,0x540b42e8220641903ca]),(natLimbs [0x10215814829,0x8a0e42e82600c0c430b]),(natLimbs [0x82282a83d,0x540b43281a0641703ca]),(natLimbs [0x42302a02b,0x5068c1203600810c0ca]),(natLimbs [0x1a21181501582b,0x4618c0f00406810080c]),(natLimbs [0x1a02042302a02b,0x5618c0e03600810c10c]),(natLimbs [0x68846054,0x560ac0f00406810080a]),(natLimbs [0x1045055,0x540b41d036004194109]),(natLimbs [0x40856,0x520a41c82600c0c4309]),(natLimbs [0x47045055,0x540b41d0360041740ca]),(natLimbs [0x21442403e,0x12e255041042060e4a]),(natLimbs [0xe21101902a02b,0x581181d82600812c0cc]),(natLimbs [0x108c0a80ac1581b,0xb60902303e00812064c]),(natLimbs [0x835,0x460808082a118201bc8]),(natLimbs [0x1045089,0x6a0ac14820208201bc9]),(natLimbs [0x1045089,0x6a0ac14818198201cc9]),(natLimbs [0x211815015828,0x381181d82600812064b]),(natLimbs [0x8d,0x4608080833058201bc8]),0x8234140206f0410406]
private def triD9Page96 : Array Nat := #[0x823414018730450406,(natLimbs [0xca1181501582b,0xb60981e04600812c0cc]),(natLimbs [0x8228460821060d414820,0x9720625404600044080e]),(natLimbs [0x823042828,0x9760625404600044080a]),(natLimbs [0x1045088,0x10a0ac1481d060441cc9]),(natLimbs [0x100,0x11a08c100850660a1bc8]),0x82341402020a0c1bc6,0x82341401822a0c1cc6,(natLimbs [0x422841830,0x95a0825c04600606080a]),(natLimbs [0x1902e83203d,0x34048270350541f410b]),(natLimbs [0x1982703e,0x64060d0049052081dca]),(natLimbs [0x2402e43303e,0x32058270310521c83cb]),(natLimbs [0xc008c0440720940104e,0x641181e81f00417414e]),(natLimbs [0x6808105d,0x44028270350541f40ca]),(natLimbs [0x1782703e,0x64080d0049052061d8a]),(natLimbs [0x3404604885e,0x7c082130310521a83cb]),(natLimbs [0x68445055,0x540a8270350441f40ca]),(natLimbs [0x1a0,0x8c1381882103c0e4448]),(natLimbs [0xd1089,0xac0a4148201c21a83c9]),(natLimbs [0x38445055,0x540b4110430041340ca]),0x3441880c8520941e1207,(natLimbs [0x6d,0xd802682d0420740005a,0x8c0f81a85d11418210f]),(natLimbs [0xc81641941681a,0x2c0c82685d0441e444c]),(natLimbs [0x40,0x3421802485e07c0c4448]),(natLimbs [0x3690cc1381f036,0x32040241a10b21483cc]),(natLimbs [0x240,0xb41802904d05a0883c8]),(natLimbs [0x6074060d004d,0x42160328290ac0c1dcb]),(natLimbs [0x3681621981f019,0x2c1381a8210b22283cc]),(natLimbs [0x1062,0x9c0c80d042342221208]),0x6a02488a062181486,(natLimbs [0x14c260,0x344168108620921483c9]),(natLimbs [0xda05c8250001882303a,0x9c0d40e86505a2282ce])]
private def triD9Page97 : Array Nat := #[(natLimbs [0x1a020417416822,0x1a1940d04e0641e444c]),(natLimbs [0xb90bc1381f036,0x42020241a10c21483cc]),(natLimbs [0x5,0x501940d05a0f4121487]),0x4cc1181d0310c2148407,(natLimbs [0x6074080d004d,0x321802e8290ac0c1d8b]),(natLimbs [0x1a01721781f021,0x1a0643304e0622283cc]),(natLimbs [0x2,0xb409819049112181487]),0x480b0f41d84,0x3421682902a0941e0f07,(natLimbs [0x1a11141541502d,0x3a1741104e0641e064c]),(natLimbs [0x10890ac1381f036,0x520a0241a10c21683cc]),0x310b4201e84,(natLimbs [0x120d085d,0x421940f03e08c0c444a]),(natLimbs [0x1a21121581f029,0x501243281e09c0c1d8c]),(natLimbs [0x3245d052,0x84128d099f002160f0a]),(natLimbs [0x417c0f81a02e,0x4204c328510d0f003cb]),(natLimbs [0x1882e82204206823038,0xac0c82682d0aa001b4e]),(natLimbs [0x1a10cc0e813019,0x321541704e0621703cc]),(natLimbs [0xd00b90bc0f810822,0x321541704e0621903cd]),(natLimbs [0x82303a,0x44121f88b90a12e0dc9]),(natLimbs [0x414814070,0xb41181d04e060da1d0a]),(natLimbs [0x3a03421981f019,0x3c1381885d0421503cc]),(natLimbs [0x1a41121581f029,0x521741304e0621903cc]),(natLimbs [0x1981721781f021,0x4c1381a8190c21503cc]),(natLimbs [0x1a41121581f029,0x521940f04e0621703cc]),(natLimbs [0x2202a,0x781381982408822c0c9]),(natLimbs [0x78032046,0x78138198230b607044a]),(natLimbs [0x66,0x7811027033036090448]),(natLimbs [0x5e,0x7811027033046070448]),(natLimbs [0x1,0xc21440e82c0f06842c7]),(natLimbs [0x1,0xb21441282c0f0684307]),(natLimbs [0x20b80d,0x1902a02b05605023038,0x1781381986b0c60102d0])]
private def triD9Page98 : Array Nat := #[(natLimbs [0x1,0xc21640e8240f0684287]),(natLimbs [0x1,0xb2144168240f0684307]),(natLimbs [0x1,0xc21641281c0f0684287]),(natLimbs [0x1,0xc21441681c0f06842c7]),(natLimbs [0x1a01922283281a,0x2a1741104e0641f414c]),(natLimbs [0x3038,0x3401242e82105c0c1dc8]),(natLimbs [0xd01981221982703e,0x32048030300920a1d8d]),(natLimbs [0x6c0c143281a,0x8c0e82703700417414b]),(natLimbs [0x1001d22282e822,0x141381a8650341f414c]),(natLimbs [0x3038,0x3401243281905c0c1d88]),(natLimbs [0x6c21782703e,0x6c084041a00920a1dcb]),(natLimbs [0x46445055,0x540a8270350441e064a]),(natLimbs [0x241a1,0xca0602082607c0c4449]),(natLimbs [0x2342242b03e,0x5a064330308421c83cb]),(natLimbs [0x20ca0680c08a,0x8c0e82703500a0a82cb]),(natLimbs [0x3406643303e,0x32078270310521703cb]),(natLimbs [0x10bc1381f036,0x42080241a10521903cb]),(natLimbs [0x2402c43303e,0x32078270310421503cb]),(natLimbs [0x104485609c0f81b029,0x54060241a10421903cd]),(natLimbs [0x3402e42f03e,0x42098270310321503cb]),(natLimbs [0x1a41121581f029,0x54098270310321703cc]),0x21840c8283481e42c6,(natLimbs [0x1,0xb0124108283481e4307]),0x21840c8203481e4286,(natLimbs [0x1,0xa0124148203481e4307]),(natLimbs [0x1,0xb0124108183481e4287]),(natLimbs [0x1,0xa0124148183481e42c7]),0x4c0c82703a080661d07,(natLimbs [0x68065065,0x34048270350441e444a]),(natLimbs [0x3038,0x3401242a82904c0c1dc8]),(natLimbs [0x68090866,0x320442a8281c21c83ca]),0x104d0406683c4]
private def triD9Page99 : Array Nat := #[(natLimbs [0x38065065,0x340440104504412444a]),(natLimbs [0x198,0xac0c82703a08a0a1c08]),(natLimbs [0x6608105d,0x440381904d0341e444a]),(natLimbs [0x3038,0x3401242a82903c0c1d88]),(natLimbs [0x1981721781f021,0x1c138188550521a83cc]),0x6682d04d0302a83c6,(natLimbs [0xcc102,0xba0880504d032228209]),(natLimbs [0x1201922282a82a,0x5a174130320941f40cc]),(natLimbs [0xd0049,0xba0802081e07c0c4449]),(natLimbs [0x1221121581f029,0x5c1381885d0421a83cc]),(natLimbs [0x6a445055,0x540a8270350341c43ca]),(natLimbs [0x1a9,0x8a0f827031032238108]),(natLimbs [0x6a844856,0x520a42283e0421a840a]),(natLimbs [0x1481a9,0xac0a41481e0421e1409]),(natLimbs [0x44487a0a013415028,0x35a1940d04e0641d41cd]),(natLimbs [0x190,0x921940f031072238108]),(natLimbs [0x6a844856,0x520b8128190c4201cca]),(natLimbs [0x2221881f019,0x306a42a82e04211040b]),(natLimbs [0x1f81e029,0x2a141e18660421a040a]),(natLimbs [0x82283a0720608904e,0x6015416855004081b4d]),(natLimbs [0x3581e423039,0x740642a82e04219040b]),(natLimbs [0x104a,0x840e1f8850974080dc8]),(natLimbs [0x1052,0x940a03f03204a0e1dc8]),(natLimbs [0x1dc191,0xcc0640f021072150409]),(natLimbs [0xd6089,0xac0a41483e042190409]),(natLimbs [0x82242b029,0x506a43281e04211040a]),(natLimbs [0x6703c846,0x720f40c86604215040a]),0x3581381981c048221487,(natLimbs [0x290,0xc81381981c0460f0448]),(natLimbs [0x118064,0x9c0c022023076070449]),0x81381983c04822c0c6,(natLimbs [0x1091141541e82a,0x541381a8650341c43cc])]
private def triD9Page100 : Array Nat := #[(natLimbs [0xcc04d,0x721181a8190cc084449]),(natLimbs [0x42844856,0x520b40c8660421e840a]),(natLimbs [0x2,0xa41381899a0421e1187]),(natLimbs [0xd5089,0xac0a414866042108409]),(natLimbs [0xd6079,0x8c0e41c82e042190409]),(natLimbs [0xc8111,0xcc0640f021052110409]),(natLimbs [0x6a088866,0x320642283e04215040a]),(natLimbs [0x3582242b029,0x540642283e04219040b]),(natLimbs [0x2,0xa413819029084081bc7]),(natLimbs [0xd6079,0x8c0e41c81e042150409]),(natLimbs [0x1044856,0x520a087021032110409]),(natLimbs [0x6643d045,0x740e8270350341c444a]),0x334138190220fa061487,(natLimbs [0x44445055,0x540a8270350741d40ca]),0x32013818819072238107,(natLimbs [0x89089,0xac0a41483e0421a8409]),0x3843281e07a002106,(natLimbs [0x33820427031,0x6a0643303d00215810b]),(natLimbs [0x31044856,0x520b81c81d00213810a]),(natLimbs [0x104084e,0x620d81c81d002158109]),(natLimbs [0x445055,0x540a8270350441a43c9]),0x6422839042221f86,0x42283e0321c25c5,0x5221581482835c0643c7,(natLimbs [0x1,0x11a0a8270350741a1b07]),0x2174101911120e1f86,0x217411001020de25c6,(natLimbs [0xb80c21681f021,0x480042a82e03211040c]),(natLimbs [0x81e423039,0x740842a82e03217040a]),(natLimbs [0x41282103e,0x600a810851174060dca]),(natLimbs [0x1701e82a82a,0x541381901d00a0e82cb]),(natLimbs [0xc80b9,0xbc08413019072150409])]
private def triD9Page101 : Array Nat := #[(natLimbs [0x2089,0xac0a41483e032170408]),(natLimbs [0x822030856,0x520a42e82603211040a]),(natLimbs [0x103c846,0x720e42e826032150409]),0x81381a01c116081486,(natLimbs [0x148059,0x58138198240360f0449]),(natLimbs [0x13805c,0x9c0c02201b076090449]),0x81381983c03822c106,(natLimbs [0xf9,0x11a0a8270310f41a1b08]),0x3a0842e839082221f87,(natLimbs [0x3e844856,0x520b41085e0321e840a]),0x4138190190f09c0b86,(natLimbs [0x1089,0xac0a4170190b2108408]),(natLimbs [0x2002282283a,0x741381901d00a0a82cb]),(natLimbs [0x2079,0x8c0e41c82e032170408]),(natLimbs [0xc8101,0xbc08413019052110409]),(natLimbs [0x1d02e42f021,0x480042283e03215040b]),(natLimbs [0x82242b029,0x540842283e03217040a]),0x41201f032030e60b86,(natLimbs [0x1d02d03c846,0x720f00082603215040b]),(natLimbs [0x82242b029,0x580007c82603211040a]),0x8270350441a2545,0x41381a8220f4061486,(natLimbs [0x40445055,0x540a8270350741b410a]),0xc88211120e1f85,(natLimbs [0x81089,0xac0a21083e0321c8409]),(natLimbs [0x830863,0x241a43703504c0a43c9]),(natLimbs [0x3a0,0x6020181981d04c0a43c8]),(natLimbs [0x2079,0xfc0cc1280507c0ac0c8]),(natLimbs [0x37c,0x821141e80303c0c2548]),(natLimbs [0x60418c09069,0xda0e43303300c0b410b]),(natLimbs [0x1d01a8,0x23a0f81580303a098189]),(natLimbs [0x660c0c0886a,0xda0883086606a0a83cb])]
private def triD9Page102 : Array Nat := #[0x770e941703303a0883c7,(natLimbs [0x660c0c04872,0xea0682c85e06a0a83cb]),(natLimbs [0x3b0,0x700cd4170330441f40c8]),(natLimbs [0x20c,0x21842e03d0580b011812,0xd21b8183650441e444f]),(natLimbs [0x66,0xc044408c0b216c0886d,0x441843106e06a0a83cf]),(natLimbs [0x7706644408c,0xb21741303303a0a83cb]),(natLimbs [0x4,0x11222c130350560703c7]),(natLimbs [0x13306704488a,0xb216c130350560703cb]),(natLimbs [0x218c09069,0xd41981a8209522283ca]),(natLimbs [0x82c85b,0x141c43b0350341e4449]),(natLimbs [0x3b0,0x7004981a81b0422283c8]),(natLimbs [0x3986f0c0423032,0x80cd41583b00c0940cc]),(natLimbs [0x4,0x1122381981d05c0843c7]),(natLimbs [0xce089,0x1160f81a805056078109]),(natLimbs [0xe61bc111,0x8c0c82183911a07810a]),(natLimbs [0x410420398,0x6fc0d41583b00a0980ca]),(natLimbs [0x25d0790f21741602c,0x40d981a82307c06444d]),(natLimbs [0x22411016020,0x6f40f81884111c06480b]),(natLimbs [0xcd028851,0x520101701b0482643ca]),(natLimbs [0x810f,0x1e42e0510a40825e029,0x50d8c1301d0060f04d0]),(natLimbs [0x1e885c0a214c1d039,0x580a1b18260321f04cd]),(natLimbs [0x2e42882c,0x560f02a8060360904ca]),(natLimbs [0x1808881141e43e059,0xbc0d41183b00a0b80cd]),(natLimbs [0x114101bc842,0x7c0c19a82b00c06480b]),(natLimbs [0x4,0x1122381982505c0643c7]),(natLimbs [0x33,0x8224440810f01e82c85a,0x460981a82d00c06c1cf]),(natLimbs [0x41122282c85b,0x740f81982505c0643cb]),(natLimbs [0x19a089,0x1160f80e80505c0cc109]),(natLimbs [0x2080e61bc846,0x612a19983d04c06444b]),(natLimbs [0x1e9064,0x680ac0d085044141409]),(natLimbs [0x20c,0x21902a03e0680d015812,0xd21b82b02d0421e840f]),(natLimbs [0x1d011c0a41501f034,0x680b8168230321e840d])]
private def triD9Page103 : Array Nat := #[(natLimbs [0xa8432034,0x5082c0d05504420140a]),(natLimbs [0x842,0x640ac1283c0a820c0c8]),(natLimbs [0x42083b0460614c859,0x4206c328390c815040d]),(natLimbs [0x15083b,0x30a643d8240aa0f0249]),(natLimbs [0x150841,0x7606c3283c0a820c109]),(natLimbs [0x15085d,0x760614e0510f6090249]),(natLimbs [0xa083285d,0x42164110530342141ca]),(natLimbs [0x21e8308640b217819812,0xd21b82b02d04a0e840e]),(natLimbs [0x43c85c0a415818822,0xd981682507606840d]),(natLimbs [0x140865,0xba08c0c20a0aa0e8409]),(natLimbs [0x3c415825038,0x95e0082183a0906a0ccb]),(natLimbs [0x3d3,0x7a0940d0521021842c8]),(natLimbs [0xa60f090017c14423036,0x5e018250510c60e42ce]),(natLimbs [0xf09020fc0f8181d6,0xac0a05d8390c216840d]),(natLimbs [0x20790f81482b032,0x640ac1302d07607040c]),(natLimbs [0xf503c87a,0xc60843181d07820254a]),(natLimbs [0x12b03c87a0c219029056,0x640781581d07609040e]),(natLimbs [0x7a08e832839,0x7a1741108303414140b]),(natLimbs [0x20c,0x21902c85d07c0d011812,0xd21b82b02d0442043cf]),(natLimbs [0x41981823e,0xac0a1398190f216140a]),(natLimbs [0xee42e0520aa0e41f030,0x7a0d98168230321e840e]),(natLimbs [0xa8433036,0xac0a1388790b606140a]),(natLimbs [0xa843283d,0xba08c0c20a0a420140a]),(natLimbs [0x22,0x4102905108c0c819028,0x6f81141f02b04607040f]),(natLimbs [0xd88308640a,0x4150208460660841081c,0xa0f8158190b8204812]),(natLimbs [0x1b303204c06c0c808,0x3924582b02908820480d]),(natLimbs [0x1b60520a81042083e,0x64061cf02b04820488d]),(natLimbs [0x3602221782b036,0x5c060e484304241040c]),0x41941d05303a088406,(natLimbs [0x7a0c219819811,0xdc1581506d04a0e840c]),(natLimbs [0xe9029056,0x6c0a03e82303a0e840a]),(natLimbs [0x1,0xca0e10505303a088407])]
private def triD9Page104 : Array Nat := #[(natLimbs [0x142042,0x640ac1283c0a820c0c9]),(natLimbs [0x50619021823,0x36161e88640aa0f040b]),(natLimbs [0x1e8284,0x8618c0e055076090409]),(natLimbs [0x450780f,0x41843204a0980cc09069,0xd12b81a8250560181d1]),(natLimbs [0x20f,0x1e82c85c0980cc05071,0xec1381a82b00c0f40cf]),(natLimbs [0x20f,0x41843085c09413415812,0xd21b81a8206cc0e444f]),(natLimbs [0x20f81642e04d,0x510981a82303c0e444b]),0x216c100a10cc0e4446,(natLimbs [0x41f0308620b21741580a,0xe21d82703503c0e444e]),(natLimbs [0x20f21902504d,0x50db81a81b04c0e444b]),(natLimbs [0x2,0xb09a05086304c0e4447]),0x7801e42a80304c0e1f87,(natLimbs [0x103e0540560842b04b,0xcc0cc0c3c500c0e45cd]),(natLimbs [0x1e2051,0xa40740282b04c0e25c9]),(natLimbs [0x40f81442a82e,0x9c0c1e181d00c0e45cb]),(natLimbs [0xc04450790c,0x81642e04a09808c09069,0xdc0c8328250560181d2]),(natLimbs [0x6644507c0b21702504c,0x4c0d41180303a0b81ce]),(natLimbs [0x88a0f,0x8184310590b806c05071,0xec1381a81e07a0ac010]),(natLimbs [0x82244607c09412415818,0x6cc0cc1085d00c0e4cce]),(natLimbs [0x26704488c0f217025048,0x6cc0cc128050560781ce]),(natLimbs [0x83d0610c812825812,0xd21b8184ad04c0e444d]),(natLimbs [0x20f41642d80a,0xe21d82703503c0e444b]),(natLimbs [0x2660ce052,0x4610c1e0850560702ca]),(natLimbs [0x864,0xa20a40e05c1060e4cc8]),(natLimbs [0x814c21839,0x560641c8440b8204cca]),0x814c1e05d056070406,(natLimbs [0xa941d818,0x52816c148790781218ca]),(natLimbs [0x2838,0x54816c0c879078122388]),(natLimbs [0x865,0x70a902c87b038122388]),(natLimbs [0x14a8610820f40d83d,0x52064304750a416840d]),(natLimbs [0x3,0x7c0d4148610a4201787]),(natLimbs [0x83c87c0c21902d05e,0x6a0b81281b07222840d])]
private def triD9Page105 : Array Nat := #[(natLimbs [0x6c218820845,0x560f40c36a10222880b]),(natLimbs [0xa1431045,0x5a074288620b60e840a]),(natLimbs [0xf01b2051,0xa40941581c1082e43ca]),(natLimbs [0xf043e051,0xa618c0e82c1760f040a]),(natLimbs [0x3c20c81442983a,0x3a0ac3181c1082e43cc]),(natLimbs [0x1e0364,0xa214c1e82c1060705c9]),(natLimbs [0x3031,0x5c178102310f2661408]),(natLimbs [0xa582705e,0x6c081190490c42a43ca]),(natLimbs [0x19c1122302d05e,0x640981181d0521f040c]),(natLimbs [0x4448790c817818368,0x6c82381181b07a0b040d]),(natLimbs [0x8224448640b416c1f032,0x30db81181d0521f040e]),(natLimbs [0x22302d05e,0x6822c1f02505607040a]),(natLimbs [0x841,0x760e05505d034202388]),(natLimbs [0x41e43e05a,0xbc0d81281b07222840a]),(natLimbs [0x37a,0x8210c1e81a102228808]),0x5041005505b07a068407,(natLimbs [0xa9,0xa408c0e085058161408]),(natLimbs [0x140850,0x15618c0e82c0b60f0409]),(natLimbs [0xa442983c,0x5618c0e0840b82a140a]),(natLimbs [0x1,0xa02ac1e05d05820c0c7]),(natLimbs [0x50617029820,0x7e21641206505820c1cb]),(natLimbs [0x7f029839,0x7616c120840ca0a140a]),0x141d8240921e1f85,0x21741d8240921e1f86,(natLimbs [0x83c87c0c41902c85e,0x6a0b41301b07222840d]),(natLimbs [0x4207e818831046,0x660e42301911420480c]),(natLimbs [0x102b030,0x7e0f18330186d21e2109]),(natLimbs [0x1b43640ac0d016006,0x30f18303f30722f040d]),(natLimbs [0x780d902b030,0x7ec194170190f22f040b]),(natLimbs [0x1e2056,0x60fd83301b078202109]),(natLimbs [0x22283c87c0c41902c85e,0x680980e82307a0a840e]),(natLimbs [0x20c410423034,0x460f80c36d05420480b])]
private def triD9Page106 : Array Nat := #[(natLimbs [0x9d8182ee,0xcc068298290f216140a]),(natLimbs [0xa442b04e,0x309d8190490b21e8cca]),(natLimbs [0x44487c0c41842f030,0x6c822c1301d0560f040d]),(natLimbs [0x104488c0c41842d83e,0x60d8c1301d0521f040d]),(natLimbs [0x9541e43e062,0xcc0d80e82307222840b]),(natLimbs [0x12a1cc369,0x8410c1d08504222888a]),(natLimbs [0xa00fc19b,0xb60842a82c0c820c1ca]),(natLimbs [0x183c,0x507ec2d824108661408]),0x141e1983521e0f05,0x1c4180e00cb0381e2107,0x1c4040e020a1981e2107,(natLimbs [0x6c82284505a,0x607084a81b0441303cb]),(natLimbs [0x208a116160e1822,0x12c0c1303650341303cc]),(natLimbs [0x1c03606082702a035,0x46080e181c09a0a83cd]),(natLimbs [0xe01b01c01982702a035,0x4608c1f00303813414e]),0x3880e41c0e30381e2107,0x7101d81c0981e2546,0x3803283283b034122547,0x3840410683a094322547,0x3803283207b034122547,0x4107080a07a094322547,(natLimbs [0x1c0,0x1c41806581e00a0e2108]),(natLimbs [0x208,0x3840407283e004322108]),(natLimbs [0x3603882284505a,0x6a0e84982209c0140cc]),(natLimbs [0x208a1140c1301c5,0x7424c2d8260041340cc]),(natLimbs [0x1b0304,0x980ac101c20f8241f89]),(natLimbs [0x1b01c4,0x980ac1183c118241f89]),(natLimbs [0x1c0,0x1c81014181d07c002108]),0x5007102181d078122547,(natLimbs [0x108010418431812,0xdc1581486d04c0c43cc]),(natLimbs [0x7406c842052,0xa02181682303c0c43cb]),(natLimbs [0x8400820b217029053,0x141d81487503c0c43cd])]
private def triD9Page107 : Array Nat := #[(natLimbs [0x38036421029050,0x10c0a21281b04c0c43cc]),(natLimbs [0x84087a0c,0x21902c85c0a80ac09069,0xda0982b02e0660141d1]),(natLimbs [0x36,0x42043e0590b81482a029,0x4c0b4118060660741cf]),(natLimbs [0x20801081e43e052,0xac0ac1283b03a01818c]),(natLimbs [0x3682103c87c,0xac0a82981d07a008d4b]),(natLimbs [0x36,0x4208320590ba0ec09069,0xdc158168210cc0c43cf]),(natLimbs [0x97,0xf41dd0840b217029055,0x720f81682303c0c43cf]),0x20813c2310f46a0cc6,0x5308c42c19b04c0c43c7,(natLimbs [0x37c1002082a041,0x8c0b41e0550060825cc]),(natLimbs [0x2081,0x107382b0292021025c8]),(natLimbs [0x104085e,0xac0a0e49010860825c9]),(natLimbs [0x37c1081482a041,0x8c0b41d81d00c0c480c]),(natLimbs [0xd90820c60483486e,0xac0a43283e06601410d]),(natLimbs [0x7406a842052,0xaa0f81581b00a09818b]),(natLimbs [0x6c84105c0a414c05071,0xea0e42f02d03c0cc00e]),(natLimbs [0x840e0842052,0xaa0f81582300a07818b]),(natLimbs [0x33010418c09069,0xdc0e43282b00c0d410c]),(natLimbs [0x19830010602838876,0x741642e81b00a0b818d]),(natLimbs [0x3d0610c81642e82b,0x241b81886d04c0e444d]),(natLimbs [0xcc4450640b216c09069,0xdc0e43282606601414e]),(natLimbs [0xc0446059,0xbc0f41181b00a0b818a]),(natLimbs [0x2089,0x11c0ec1280505c0cc0c8]),(natLimbs [0x133822445059,0xbc0ec1280606a0ac0cb]),(natLimbs [0x12a431812,0xd21b81d06504c0c444a]),(natLimbs [0x82c85b,0x141c43b03d03c0c4449]),(natLimbs [0xa011819e,0xbc088298290c21f818a]),(natLimbs [0xa4118856,0xbc088548630521f818a]),(natLimbs [0x84822446084,0xb41781181d05c0c43cb]),(natLimbs [0x4241122304205a,0xb60f81282d00607818c]),(natLimbs [0x42083c87c,0xb41781281b07c0c444a]),(natLimbs [0x37a,0x8210c1e81e062228808])]
private def triD9Page108 : Array Nat := #[(natLimbs [0x19a0840a21500c806,0xca0b80e0630421f04cd]),(natLimbs [0x6682043f0610b,0x81442a02c03406415822,0xc0d980e0650060f04d3]),(natLimbs [0x82042e0510a60f00f065,0x56081b301c0c21f04ce]),(natLimbs [0x20840a21500f065,0x5c0703183d0060904cc]),(natLimbs [0x2228410790f818832059,0xba0980d83b00c0d414e]),(natLimbs [0x19830210818831043,0x7c0642282b00c0c480d]),(natLimbs [0x822446084,0xc41980d82505c0c43ca]),(natLimbs [0x411,0x22304087c0c41882c85a,0x360980e82d00c0cc1cf]),(natLimbs [0x104488c10818831059,0xb60ec1301d05c0c43cd]),(natLimbs [0x33411223042062,0xc60f80e82d00c0cc10c]),(natLimbs [0x9542083c87c,0xc41980e82307c0c444b]),(natLimbs [0x950e6198841,0x410c1f03504222888b]),(natLimbs [0x8308640941381e03b,0x241a43703505a0883cd]),(natLimbs [0x860,0x2aa0a0d181a0941f4108]),(natLimbs [0x770e902504e,0x780f81a82b03a0883cb]),(natLimbs [0x2a2,0xc06941504b0341f4108]),(natLimbs [0x10590bc0f01d80a,0xe21d82703505a0683cc]),(natLimbs [0x20c,0x21902c85c0941381e82b,0x241a4370350441e444f]),(natLimbs [0x43085d,0x54074101520f4681489]),(natLimbs [0x3bc0b21702504e,0x7a0b81a8230341e444c]),(natLimbs [0x151061,0xba0b4111a20f6061489]),(natLimbs [0x9842f03a,0x7c0d82488b04218148a]),(natLimbs [0x10308620b21701a82b,0x141c43a81a0f420444d]),(natLimbs [0x43085d,0x540940c2620f4681489]),(natLimbs [0xed030864,0x6a0b40d0830441e444a]),(natLimbs [0x14c860,0x9a0b40d8220f4681489]),(natLimbs [0x5306a82f038,0x4dc138198210c222148b]),(natLimbs [0x852,0x940e81805b050ec1e88]),0x829330f41d84,0xf042903b0481e1f86,(natLimbs [0x3c40a214819823,0xc6074148640f82045cc]),0x7881442a82b0481e25c7]
private def triD9Page109 : Array Nat := #[(natLimbs [0x81442b03d,0x5c138183c30381e45ca]),(natLimbs [0x430854,0x5608c0c2bc0f86814c9]),0x57214c0e82c0f86814c7,(natLimbs [0x111,0x4184320590b81282703b,0x241a43703504a0a83cf]),(natLimbs [0xa40d0155,0xba0843181a09a0a83ca]),(natLimbs [0x3b91181642e04a,0x9c0f81a82303a0a83cc]),(natLimbs [0xa81481a2,0xca1741104b03a0a83ca]),(natLimbs [0x2230308620b21781d80a,0xe21d82703503a0a83ce]),(natLimbs [0x41122282d031,0x5606c120790b8204ccb]),(natLimbs [0x4ce0891141642e04a,0x9c0f8198250560703cd]),(natLimbs [0x14985b,0x36080d085c0981e4cc9]),(natLimbs [0xa40d099c,0xa616c1204d0581ec0ca]),(natLimbs [0x2548640941381d812,0xd21b8190650422283cd]),(natLimbs [0x1a0,0x2a41e43181d044121488]),(natLimbs [0x950ee1d204a,0x9c0f81a8230322283cb]),(natLimbs [0x2a0,0x3441941104b0341e1488]),(natLimbs [0x20b21781d80a,0xe21d8270350322283cb]),0x4c21740d8220f4681487,(natLimbs [0xec1c204a,0x9c0f81a81b0422283ca]),(natLimbs [0x298,0x3441740d04b0441e1488]),0x1e00be0421e1f85,(natLimbs [0x1e2051,0xa40d81282b0782025c9]),0x7881442a8290fc0825c7,0xf042b023078201f86,(natLimbs [0x4,0x1122381181d0582043c7]),(natLimbs [0x41122243d061,0xc40cc0f0250560f040b]),(natLimbs [0x822445061,0xc60ec0f0250582043ca]),(natLimbs [0x4,0x11222c1f025056070407]),(natLimbs [0x1cc37a,0x821181281b072228409]),(natLimbs [0x25c3c4,0xa21e42a82e036090409]),(natLimbs [0x6c81442a02c,0xf025d83e0382045cb]),(natLimbs [0x12e1e0364,0xa2154170190f82045ca])]
private def triD9Page110 : Array Nat := #[(natLimbs [0x12e1e2054,0x60e42a82e03609040a]),(natLimbs [0x41122243d059,0xb12ec1301d0560f040b]),(natLimbs [0x97822445059,0xb60ec1301d0582043cb]),(natLimbs [0x970e61bd041,0x812ac1e82603222840b])]
def triD9 : Array (Array Nat) := #[triD9Page0,triD9Page1,triD9Page2,triD9Page3,triD9Page4,triD9Page5,triD9Page6,triD9Page7,triD9Page8,triD9Page9,triD9Page10,triD9Page11,triD9Page12,triD9Page13,triD9Page14,triD9Page15,triD9Page16,triD9Page17,triD9Page18,triD9Page19,triD9Page20,triD9Page21,triD9Page22,triD9Page23,triD9Page24,triD9Page25,triD9Page26,triD9Page27,triD9Page28,triD9Page29,triD9Page30,triD9Page31,triD9Page32,triD9Page33,triD9Page34,triD9Page35,triD9Page36,triD9Page37,triD9Page38,triD9Page39,triD9Page40,triD9Page41,triD9Page42,triD9Page43,triD9Page44,triD9Page45,triD9Page46,triD9Page47,triD9Page48,triD9Page49,triD9Page50,triD9Page51,triD9Page52,triD9Page53,triD9Page54,triD9Page55,triD9Page56,triD9Page57,triD9Page58,triD9Page59,triD9Page60,triD9Page61,triD9Page62,triD9Page63,triD9Page64,triD9Page65,triD9Page66,triD9Page67,triD9Page68,triD9Page69,triD9Page70,triD9Page71,triD9Page72,triD9Page73,triD9Page74,triD9Page75,triD9Page76,triD9Page77,triD9Page78,triD9Page79,triD9Page80,triD9Page81,triD9Page82,triD9Page83,triD9Page84,triD9Page85,triD9Page86,triD9Page87,triD9Page88,triD9Page89,triD9Page90,triD9Page91,triD9Page92,triD9Page93,triD9Page94,triD9Page95,triD9Page96,triD9Page97,triD9Page98,triD9Page99,triD9Page100,triD9Page101,triD9Page102,triD9Page103,triD9Page104,triD9Page105,triD9Page106,triD9Page107,triD9Page108,triD9Page109,triD9Page110]
private def triH9Page0 : Array Nat := #[0x8004000201000200c84,0x8c000840100422084a1,0x40528440000a118020,0x842000810152000803,0x23100210940001400,0x8c04080072908000c43,0x8881000200006608001,0x20c20110201840608c40,0x8403204290144100003,0x522214000800230803,0x18c00000a00090642421,0x18008000620004620408,0x402200000000020c00,0xa1390020000140042,0x10def3000700c412880d,0x60c002842210ce200060,0xbca5004101884318403,0x20398000844320006,0x21c01300013000011c4e,0xb8404a9411006300041,0x11c1284236808000420,0x19000088000040200420,0x11c0002020c1c8100400,0x18410806000406,0x0,0xb8000000000000000000,0xb0000000000005926f05,0x68e18000107,0x800003a0a0000000040d,0x600000000180c194569a,0xc8000000000007233e0c,0x9d]
private def triH9Page1 : Array Nat := #[0x728bb800000000000000,0xb00000000000000003a7,0x6808b12,0x0,0x0,0x4a508000000,0x49263d90858db7a1b800,0x76a6c000038da8000608,0x188,0x71fb80005a78000,0xd8000000000000000000,0x114f800079ad609a410,0x5e2780000971f837000,0x7a328000000048f7800,0x897000020688000000,0xb0000000000000000000,0x4893506f8000000078e,0x8e8bc80005a5d8000000,0x78ca80001dee51f,0x2085000041147979000,0x62480000000,0x40000726bdd638976800,0xe8000791780000000198,0x4c15a1863800078ca20e,0x1004fa5e000000007a1,0x7ce478000000064dc000,0x202400bf814da6,0x407c481200000000000,0xdd879d284800049f8000,0xb28ce000002a5800030c,0x52a,0x10000000000000000000]
private def triH9Page2 : Array Nat := #[0x580200000870187,0x0,0xe60ce90f1e0fb8000000,0x85700000000403,0x4222000,0xc3643800000000000000,0x70000000000000000593,0x3e888000000050b23e2,0x2905000000000000000,0x411eb800051a9c99f000,0x4d151a01159c480005a2,0x3000028268000308d08a,0x404a762800002885c9a,0x4f9ec000050628000000,0x19bb2811069325,0x556f80000000000,0x88000325b80000aa0000,0x280004e320000000078f,0x270000000002a1,0x90000000049560000000,0x19d80000000501,0x4bd72893580000000000,0x788000607,0x58c0000000003217000,0x7c8660000702c0000000,0x780b9800000000000210,0x3f80f296ca0b6ca5b094,0xd80003940aa86381ec1a,0x4a3,0x747f0000000,0x2eab0000000,0x492c000]
private def triH9Page3 : Array Nat := #[0x870403197f98e0000000,0x205,0x10000000000000000000,0x417cf904916d4a2a7d7,0xba01f088a00000000000,0x1138d990000182,0x69c6729300000000000,0xe687a800000000000000,0x218e800066588a3,0x69a70000000,0x580a000000000000000,0x82a779d6365730000000,0x121c31302a05306,0x4251b8f9c8860000000,0xe19c9e0fe80000000000,0xf800000000000000039f,0x3a0e800030b,0x98000000000006a99000,0x3a4f80000000688,0xbf84b800030d50000000,0xe9a70f8cc6239003af2a,0xa59deeda48000709611a,0x84cea23800002a,0x6e81800058943630000,0x20c8000000000000000,0x20be000000000000000,0xc316e800000988000000,0x80000000000030fe390,0x71e798ed58c,0xa5d8800072208000000,0x7a3501f,0x10483dfd800070c1000]
private def triH9Page4 : Array Nat := #[0x48cd000,0x2a1e0800000000000000,0xa8000000000000000020,0xd8000000000000000020,0x8996f00000000627f51e,0x400003e5e00007215402,0xf800000000000000048f,0x7a65800000000000221,0xc80007a2780000000000,0xf0000000074cdf067121,0x5573d06500000a0,0x8558000000,0x4e878000409e8000000,0x79b800004246000,0x7e96c6890a133d06c800,0x122970593a5,0x694600000000000,0x713f000000000000000,0x61bd000000000000000,0x48fda8458000000,0x410080006a4f0000000,0x5b0a7000000000000000,0x51f9d1ad80003e5dc1f,0x498609a4000,0x7a76ea411a4e0000000,0x48000000061918237800,0x31b,0xd8000000049d10000000,0x3e9b800000003dc,0x0,0xa5d00000000125a800,0x10000000000000000000]
private def triH9Page5 : Array Nat := #[0x21c,0x629768a500000000000,0x4682d0000000068ef000,0x181,0x129a00000000000,0x18a891e100006278800,0x31a14311800000000000,0x90000000000000185e8b,0xc7e000000002249407,0x7114800000000000000,0x80000000000000000000,0x40a100000000001,0x78c50000000,0x71420000000,0xdce2e000000005a46800,0x2012e8000102480007aa,0x70000000000000000557,0x60000000000000000225,0x990ff70cc8000000040b,0x214c802368d1501e182,0x400001870b06d0000000,0xad1ff0044900ef0aaf19,0xfa26e007e09616a4c819,0x327b28fa6aa371f3b82,0x327929baf83b000,0x24180003a35800,0x9c7800000005daa800,0xf95a800000003909000,0x517580000000315,0x40000157080000000000,0x4a32612f80000000582,0x19b1f82d80000000000]
private def triH9Page6 : Array Nat := #[0x2dad000000002093800,0x4987000,0x124d000010e98000000,0xd8000000000000000000,0x586,0x7009800000000000000,0x35d0b8f1000,0x0,0x391180000000000,0xa20647a08c1ab0000000,0x28980007121187,0x18360000000,0x20ee00003a54000,0xba8faa8b788398000000,0x1a3f5a4bd9ccba5c316,0x762a6f833a93d6a99800,0x79ed69c,0x71a18100000000000,0x326d20e801d30000000,0x9b7d01c80000000000,0xfb921b5948000694f000,0x380,0xb0000011280007294000,0x980000000000000005a6,0x3895289,0x9b150330000000,0x829b200000034b8e4800,0xc00000000000009dc20f,0x78619e9,0x75a580004080000,0x0,0x22318000000]
private def triH9Page7 : Array Nat := #[0x1848800070578000000,0x0,0x3203800,0xc0000000000000000000,0x980000000000000000a2,0x627,0xb80004a4380000000000,0xd890f800000000213518,0x20000000000000000314,0x41fb0000525,0x0,0x4a36000038780000000,0x4146800000006566800,0x0,0xeb294800011eeb065800,0x762,0x0,0xd0000000000000000000,0x60000321a49109132e21,0x100004008000030c3c81,0x4a9e800060ec000051f,0x40000000000000000000,0x1d26d8000283fc051ea3,0x7a2dc8f2580780000ca,0xb8000000000000000000,0x5de2000071c,0x4249f89df9a6800,0x58620000000,0x52dbefa5882428058800,0xfc14e706c50b0f9b719a,0x328a000000006902f5d,0x0]
private def triH9Page8 : Array Nat := #[0x30000000000000000000,0xf0000000000000000215,0x78de8000285,0x515900000000000,0x483580003169000,0x6238800000000000000,0xc8000181791da8000000,0x30600000125691a,0x210a8000215388f9000,0x1a6a408b800,0x41c519d90000000,0x6aa8999b000,0x4971000001948000000,0x52a25b10f26740000000,0x700d000000002e30a26,0x0,0x18220000727c000,0xc0000000000000000000,0x629,0x0,0x30000000000000000000,0xd80007049f86b40a9b17,0x19246a7c8000613,0x6882c8000608c0000000,0xf000029fa00000000409,0x38ed800000004a87a9c,0x65cf0000000,0xe8000000042230205800,0x8b,0x20d0800000005025800,0x1869800,0x582b3a938000069a800]
private def triH9Page9 : Array Nat := #[0x69e3000000000000000,0x6480000000109c800,0x0,0x40000426880007a3a800,0x4c92200000a108000184,0xb0000481760ebf16b118,0xefa0700e100000000710,0x40000000000000000105,0xd000000006034000052a,0x100000000217b0000794,0x687200000000526,0x9d000,0xe0000000000000000000,0x420,0x42710000000,0x80000000680e1e7c000,0x785fca66116,0x500000000216fb0ae800,0x1a280000683,0xa6c80000000000,0x5714e80000cdb882f000,0xb000072844a2ac09c305,0xc00000000000039437e5,0xa911938c0de1a08104,0x85d00000000000,0x2800000004a4d8000000,0x66150022f21a79a8d897,0x79b,0x11c000,0x50b4800,0x78d80000619efa2f800,0x0]
private def triH9Page10 : Array Nat := #[0x98c56aa800051bb000,0xc0000000000000a48800,0x606e000011dfa0a,0x0,0x1d1d080f08a9092a6000,0x68000618538f62a067aa,0xaa074028096aa3e6fdc6,0x611880005a9,0xa0000112a51db8000000,0x180000000323001c1e18,0x60948425800000000622,0x580004a75000069f540e,0x9000000007593598b590,0x700000000711f79db2e6,0x591fc0b,0x39828000227d000,0xc8000000000000000000,0x5280000000007007318,0x0,0x0,0x79e811c200000000000,0x5d7000000000000,0x8e8fd000009c58000000,0x140d2b92bf29bc18d2a8,0x302551b00aa,0x5986800,0x30000407d80000941800,0x90000625e800000002a0,0x209,0x19e70000000,0x7a900000000,0x6a690000000]
private def triH9Page11 : Array Nat := #[0x1827b8e28000000,0x107b800000005164800,0x70df204731cb0000000,0x45a53990000,0x0,0x5995000000000000000,0x0,0xf38321967e1708000000,0x79326979e18fd9d190b,0x3843b891800,0x269800,0x691d6d0e6997d4854800,0x549397aa2302180002d9,0xba2821a960001d1ef787,0x4838322,0x91b000,0x713329bc800,0xcc0b5368500770000000,0x71e60000720d4872b13,0x8d91e000039af88e3000,0x69c2e1173a83f1a5d9a,0x382e386a800,0xa08a3288a991915a8800,0x80000000008ba00007a5,0x10830000698a800071c,0x683280000000000,0x71a1000,0x60ba9957800,0xed188000000000000000,0x195500000e7b327,0x0,0x6955800000000000000]
private def triH9Page12 : Array Nat := #[0x4901800,0x6a92800068c4800,0x78dc88ec80001a72800,0x2b664904200000000000,0xb000000000000000025a,0x84,0x781a800000000000000,0x31da0000000009d5800,0xe0000000000000000000,0x716600005a8,0xd8000000,0x5c96a800000000000000,0x700000000000000003e7,0x41fd3180e574a9d,0x5a9d800,0xe0a15800000000000000,0x4115000000005a1,0xf8000000039f7f465800,0x4000021318000004d829,0x6860a106426879f,0x94daca17209ca0000000,0x6f9be1a9180007d78014,0xdcd7508ef8e3e909e41c,0x70b82818ad71e881b1f,0x311d800,0x62ac00000000000,0x2e030000000,0x1a0,0xf8000000000000000000,0x595c000000000000188,0xa00000000284f0000000,0x1830988280000000696]
private def triH9Page13 : Array Nat := #[0x3a538a0f800,0xa9963000012738000000,0x400018af0000185,0x480d4219600000000000,0x298e8b910e7c65,0x88000000000000000000,0xf591bd1eb000000002cd,0x5aae39990000289821a,0x18f4800,0x60b,0x900000000000011f2000,0x312,0x6a818000000,0x40d738f500000000000,0x7161f891000,0x59b6800000000000000,0x115800000001685800,0x71800000723c800,0x1892786e800,0x696e000000000000000,0x0,0x41c068f58000000,0x5482a5852000020aa000,0x306780000000425,0xe404d0000695f0000000,0x71380000565e800015a,0xe2143f1c900000000000,0x7a4360d8daa5000051e,0x1e38000000,0x7147000000000a2b000,0x2218000000003136000,0xb0000000000000000000]
private def triH9Page14 : Array Nat := #[0x80000000000000004a9,0x88000000000003929cea,0x462fcaaf0000000078c,0x20890000000,0x46442116890300f3000,0x0,0x12648000000,0xa0000187300006e79800,0x75d1a,0xb0000321a80000000000,0x11bf80002d7,0x29f2800,0x0,0x5263000040904077800,0x719e0000000,0x0,0x8c180000000000,0x1080800,0x315b8000000,0x31a1800,0x0,0x40000000009228000000,0x308b7e52800000007e8,0x38000000000000000000,0xc923300000000000039c,0x59ba35e,0x2b9f618b280000000000,0x8e8000428f996,0xc99d020e400000000000,0x9ba4aae23529e000018f,0x80000000001520000522,0xe44d94a5141786993596]
private def triH9Page15 : Array Nat := #[0x600000000000025e4b8a,0xb110d000000007a1b0a7,0x3594000000005a0cc24,0x5800000006a310000000,0x80000000008630000380,0x4a5b8888e69b8c9bc6a3,0x266890bf83180004a2,0xc1698261a9248000000,0x2977101d8000499,0x0,0x1228bc15ce95e0a8d000,0x288290218d1d390d7f0b,0x2403028f718a280002a8,0x51f3000060a,0x983000000238000000,0x317e80000000000,0x2106800,0xe8000000000000000000,0x4803c800000001177911,0x52a7000016613a870aa,0xfca958cdb70c79283000,0x78ac883969a0b19,0xa68dd800000005036800,0x19510000000000005a4,0x500002a8f0000527a000,0x29d,0xafaae800000000000000,0x7934f89,0x31670000386a000,0x71d4800000000000000,0x38000000000000000000,0x481]
private def triH9Page16 : Array Nat := #[0x597bae3f80001199800,0x48c5f056000,0x699580000000000,0x19928000000,0x4aa9000000000000000,0x1e900000000000,0x59dd800000003841800,0x38000000000006040800,0x1a6280004a11000040a,0x0,0x18dc6800000034974800,0x396010abe0a,0x0,0x20000000000000000000,0x59e00000726,0x18db8d480000000000,0x0,0x50e000000000000,0x118ffb1750000104e800,0xe0000415b38c98000613,0x900002183ae25920b190,0x49a2000000001d7,0xe2245800000000000000,0x10c7000020a92dd,0x8a9004940283f7162000,0x2901000000000000314,0xed9fef00900000000000,0x500001a2e800058cbaa1,0xaf136b00b4a270000112,0xf98df92529006c02801c,0x4191000000000000609,0xc0000000000004982000]
private def triH9Page17 : Array Nat := #[0xa0980007dc,0x478d6800000000000000,0x29e5194,0x0,0x413a000000000000000,0x6812a957000,0xf800000004846957a800,0x613700002149dc6fb9e,0x6323d3ea980000908800,0x28e80000000504,0x3a6f80000888800,0x58000000050008000000,0x8e520a,0xc8000000000000000000,0x4418781d20049000061f,0xb0000000000000000417,0x3f28918cf80000000328,0x6aa,0xa0000000009e48000000,0x491,0x68000788d80007217800,0x2800078dc0000000059f,0xbd12c966d5ded800028f,0x800000000203c000069a,0x49ac096680004193a95,0xdd98000000,0x556c0de00000000,0x3189000,0x719cd7119800021a0000,0x680c800010fc424,0x0,0x71ae298899818000000]
private def triH9Page18 : Array Nat := #[0xae0c2800000002804000,0xa80000000000061be928,0x791,0x187eb9b2a81d0000000,0x0,0x3020800000000000000,0x28000000000000000000,0x582af05b6271a9d,0x697e00000000000,0x7800000007a59c904000,0x6d7a29c880000000704,0x78000000040b5d841000,0x729d684501d,0x8000619ccdd20000000,0xc2632ba26a9a48000764,0xa9f7011800020afc1c,0x78000384f80003137800,0x40a,0x715f8000000,0x6226000008d2000,0x30dbd66309258000000,0x0,0x0,0x0,0xae07d2010264d0000000,0xa800060130000000008e,0x228580000000182ea1f,0xc8000398f00000000000,0x21bf00000000590,0x29b3800,0x7a3b000051bbd130800,0x5189800000005a19800]
private def triH9Page19 : Array Nat := #[0x40e0e168a83a000,0x2123800001098000000,0x0,0x0,0xa800051b300000000000,0x59706a3ee1e6c2a,0x800028ea000075b3800,0x900005dd1601580000a6,0x2000000000000000029f,0x139df20428000000041e,0x291,0xd40d1800000000000000,0x78d98000000009a6391,0x3d85a00007a4021d6000,0x1f0168b800072a0897,0x0,0x5903f176000,0x78000643d40f02a2d000,0xd000000000000166015c,0x20000000000000000319,0x5a7,0xa0800,0x6a4780ad8000480a800,0xaa81b800000002806000,0x2b95d000000000000514,0x715,0x39aa80005a250000000,0x68000000036679a67000,0x31cf800000007201aa8,0x10000565680006562000,0x680,0x291600000000404e000]
private def triH9Page20 : Array Nat := #[0x40000000000000000000,0x480004a450000000018c,0x626a80002d79d14,0x205d80000000000,0x3a097691800018da000,0xdd48000000,0x29bd8000000,0xa8000000000000000000,0x11260000702140f6b1e,0x909075a3a00000000000,0x7887ca7bb8432a758a5,0xf7853a97a508402ad1a5,0xdd8b190e779e1913a909,0x30dd346f0958fa16597,0x67e839a440d988000000,0x280000000000048fb40d,0x42ac8000480,0x2a98000000000000000,0x615400000000000,0x59ce224212880000000,0x7a36800000000000000,0x5883e09580000000000,0x1514b00007a2e7852800,0x41b0883,0x6a010000000019cd800,0xb106f31de00000000000,0x4c003807f18ad08b8893,0x2c03d21e2815d800019f,0x72a9f5b469988000409,0xba810800000000000000,0x656e925f00000000414,0x50000000000000000000]
private def triH9Page21 : Array Nat := #[0x328,0x400000000517a9a40800,0x7956927de9c,0x781f800039922073800,0x0,0x40c20000685471ea000,0x123980000000000,0x4d6f0000000,0x22129b50000785c800,0x39986211800,0x861e59a44fa3c59b9800,0x188831d,0xfd996914c1a0c0000000,0xc11c300007934299c61f,0x780000000000000001a8,0x388a7a80000000392,0x2a1d8000727f800,0x70978000000,0x15c88000000,0x1564800,0x7a3fb27e000,0x7000031d880005127000,0x12375a22882,0x48c680000000000,0x58000000000000000000,0x114,0x11b580000000000,0x51d4583bf13e913bb8a,0x610a107f800,0x2111c800000000000000,0x2013e000040a6992de68,0x2a5f800031ce8000791]
private def triH9Page22 : Array Nat := #[0x97a288000397f20bb000,0x7d7700000000000060c,0x0,0x596380000000000,0x521200006928800,0x1a9720b80003086800,0x80000000000000000000,0x2800000002a3b800018a,0xc80006577800000007e0,0xb0000000000001e396a8,0x121f4a0d80000de,0x68000712300000000000,0x7056a20,0xd1850e86100000000000,0x20cb488cb16591d,0x2a01c000000000000000,0x40000510200001a2cc9a,0x4d7,0x88000401b3066c178800,0x18d361f700006939b9e,0xe8000291300000000000,0x715,0x58598000606b8000000,0x0,0x441fc68d39c6b8000000,0xda2049a1929e45053016,0x783,0x3ea380005815000,0xeca74800058e3f005000,0x7081792d00000000010,0xcd037800000002200800,0xe000000003a5ce14a287]
private def triH9Page23 : Array Nat := #[0x38bc000000000000105,0x793fb9b40000000,0x2050000,0x50000482000000000000,0x116,0x6a920000000,0x39c0f2a808f38000000,0xe712f000000005822800,0x1920000000000000492,0x8000000000000000000,0x8e240c3000000000a3,0xeb2a780001255b92a800,0x600001910000058d5e26,0x800007a6f00000000602,0x1a348000124e8000092,0x76518000000,0x68000000000000000000,0x5941759e1aa2f094fa1,0xb800000b380000000000,0xc0000000000004a56556,0xbd08f00005e118000597,0x297800068ab0000109,0x0,0xa0000000020198000000,0x5a4c1016f19,0x1508249f180000000000,0x115480003a04205,0x2d92fa07800,0x0,0xcda6059eccda4183e800,0xd80000000584a8000729,0x22730000416]
private def triH9Page24 : Array Nat := #[0x62740000000,0x4942800,0xb8000000000000000000,0x757,0x98dd308b419e98876800,0x3197000008e930e5c1d,0x631000000003959800,0x785c000,0x0,0x30a6000,0x68000000000000000000,0x48bd58cf00000000529,0x6920ca138000000,0x287600000000000,0x497ffd640000000,0x309b781a5a64000,0x880000000000070d9000,0x60e,0x5000068bdfea21295000,0x793,0x30a40000000,0x521019b94a206253000]
def triH9 : Array (Array Nat) := #[triH9Page0,triH9Page1,triH9Page2,triH9Page3,triH9Page4,triH9Page5,triH9Page6,triH9Page7,triH9Page8,triH9Page9,triH9Page10,triH9Page11,triH9Page12,triH9Page13,triH9Page14,triH9Page15,triH9Page16,triH9Page17,triH9Page18,triH9Page19,triH9Page20,triH9Page21,triH9Page22,triH9Page23,triH9Page24]
private def triD10Page0 : Array Nat := #[0x9f59410,0x9f59430,0xbf58c10,0xbf59410,0xbf98810,0xbf58420,0xbf58c20,0xbf59020,0xbf59420,0xbf98820,0xbf58430,0xbf59030,0xbf59430,0xbf98830,0xbf58032,0xbf58432,0xbf59032,0xbf59432,0xbf98832,0xbf58440,0xbf58c40,0xbf59440,0xbf98840,0xbf58043,0xbf59443,0xbf98843,0xbf18910,0xbf58d10,0xbf59510,0xbf98910,0xbfd8d10,0xbfd9510]
private def triD10Page1 : Array Nat := #[0xbfd8520,0xbfd8d20,0xbfd9120,0xbfd9520,0xbf18930,0xbf59130,0xbf59530,0xbfd8530,0xbfd9130,0xbfd9530,0xbfd8132,0xbfd8532,0xbfd9132,0xbfd9532,0xbf18940,0xbf59540,0xbfd8540,0xbfd8d40,0xbfd9540,0xbf18943,0xbf59543,0xbfd8143,0xbfd9543,0xbf18950,0xdf54550,0xdf54d50,0xbfd8550,0xbfd8d50,0xbfd9150,0xbfd8152,0xbfd8d52,0xbf18953]
private def triD10Page2 : Array Nat := #[0xbfd8153,0xbfd8553,0xbfd9153,0xbf58610,0xbf58e10,0xbf59210,0xbf59610,0xbf98a10,0xbf58620,0xbf58e20,0xbf59220,0xbf59620,0xbf58630,0xbf58e30,0xbf59230,0xbf59630,0xbf98a30,0xbf58232,0xbf58632,0xbf59232,0xbf59632,0xbfd9232,0xbfd9632,0xbf58640,0xbf58e40,0xbf59240,0xbf59640,0xbf98a40,0xbf58243,0xbf58643,0xbf59243,0xbf59643]
private def triD10Page3 : Array Nat := #[0xbf98a43,0xbf58650,0xbf58e50,0xbf59250,0xbf98a50,0xbf58252,0xbf58e52,0xbf58253,0xbf58653,0xbf59253,0xbf98a53,0xbf58720,0xbf58f20,0xbf59320,0xbf59720,0xbfd8f20,0xbfd9320,0xbfd9720,0xbf58730,0xbf59330,0xbf59730,0xbf98b30,0xbf58332,0xbf58732,0xbf59332,0xbf59732,0xbf58740,0xbf58f40,0xbf59740,0xbf98b40,0xff0c810,0xff10c10]
private def triD10Page4 : Array Nat := #[0xff4c810,0xff50c10,0xff54810,0xff54c10,0xff8c810,0xff90c10,0xff94810,0xff94c10,0xffcc810,0xff0c420,0xff10420,0xff10c20,0xff4c420,0xff50420,0xff50c20,0xff54420,0xff54c20,0xff55020,0xff8c420,0xff90420,0xff90c20,0xff94420,0xff94c20,0xff95020,0xffcc420,0xffd0420,0xffd0c20,0xff10430,0xff10830,0xff50430,0xff50830,0xff54430]
private def triD10Page5 : Array Nat := #[0xff54830,0xff55030,0xff90430,0xff90830,0xff94430,0xff94830,0xff95030,0xffd0430,0xffd0830,0xff55032,0xff95032,0xff0c440,0xff0c840,0xff4c440,0xff4c840,0xff54440,0xff54840,0xff54c40,0xff8c440,0xff8c840,0xff94440,0xff94840,0xff94c40,0xffcc440,0xffcc840,0xff0c910,0xff10d10,0xff18910,0xff18d10,0xff4c910,0xff50d10,0xff54910]
private def triD10Page6 : Array Nat := #[0xff54d10,0xff8c910,0xff90d10,0xff94910,0xff94d10,0xffcc910,0xffd8910,0xffd8d10,0xff0c520,0xff10520,0xff10d20,0xff4c520,0xff50520,0xff50d20,0xff54520,0xff54d20,0xff55120,0xff8c520,0xff90520,0xff90d20,0xff94520,0xff94d20,0xff95120,0xffcc520,0xffd0520,0xffd0d20,0xff10930,0xff18530,0xff18930,0xff19130,0xff50530,0xff50930]
private def triD10Page7 : Array Nat := #[0xff54530,0xff54930,0xff55130,0xff90530,0xff90930,0xff94530,0xff94930,0xff95130,0xffd0530,0xffd0930,0xffd8530,0xffd8930,0xffd9130,0xff55132,0xff95132,0xff0c940,0xff18540,0xff18940,0xff18d40,0xff4c540,0xff4c940,0xff54540,0xff54940,0xff54d40,0xff8c540,0xff8c940,0xff94540,0xff94940,0xff94d40,0xffcc540,0xffcc940,0xffd8540]
private def triD10Page8 : Array Nat := #[0xffd8940,0xffd8d40,0xff18143,0xff18943,0xffd8143,0xffd8943,0xffd9543,0xff0c950,0xff10950,0xff10d50,0xff18550,0xff18950,0xff18d50,0xff19150,0xff4c950,0xff50950,0xff50d50,0xff8c950,0xff90950,0xff90d50,0xffcc950,0xffd0950,0xffd0d50,0xffd8550,0xffd8950,0xffd8d50,0xffd9150,0xff10d52,0xff50d52,0xff90d52,0xff0ca10,0xff10a10]
private def triD10Page9 : Array Nat := #[0xff10e10,0xff4ca10,0xff50a10,0xff50e10,0xff54a10,0xff54e10,0xff55210,0xff8ca10,0xff90a10,0xff90e10,0xff94a10,0xff94e10,0xff95210,0xffcca10,0xffd0a10,0xffd0e10,0xff0c620,0xff10620,0xff10e20,0xff4c620,0xff50620,0xff50e20,0xff54620,0xff54e20,0xff55220,0xff8c620,0xff90620,0xff90e20,0xff94620,0xff94e20,0xff95220,0xffcc620]
private def triD10Page10 : Array Nat := #[0xffd0620,0xffd0e20,0xff10a30,0xff50a30,0xff54630,0xff54a30,0xff55230,0xff90630,0xff90a30,0xff94630,0xff94a30,0xff95230,0xffd0630,0xffd0a30,0xff55232,0xff58232,0xff58632,0xff59232,0xff95232,0xff98232,0xff98632,0xff99232,0xff0ca40,0xff4ca40,0xff54640,0xff54a40,0xff54e40,0xff8c640,0xff8ca40,0xff94640,0xff94a40,0xff94e40]
private def triD10Page11 : Array Nat := #[0xffcc640,0xffcca40,0xff0ca50,0xff10a50,0xff10e50,0xff4ca50,0xff50a50,0xff50e50,0xff8ca50,0xff90a50,0xff90e50,0xffcca50,0xffd0a50,0xffd0e50,0xff10e52,0xff50e52,0xff58252,0xff58e52,0xff90e52,0xff98252,0xff98e52,0xff0c720,0xff10720,0xff10f20,0xff4c720,0xff50720,0xff50f20,0xff54720,0xff54f20,0xff55320,0xff58720,0xff58f20]
private def triD10Page12 : Array Nat := #[0xff59320,0xff8c720,0xff90720,0xff90f20,0xff94720,0xff94f20,0xff95320,0xff98720,0xff98f20,0xff99320,0xffcc720,0xffd0720,0xffd0f20,0xff10b30,0xff50b30,0xff54730,0xff54b30,0xff55330,0xff90b30,0xff94730,0xff94b30,0xff95330,0xffd0730,0xffd0b30,0xff55332,0xff95332,0xff0cb40,0xff4cb40,0xff54740,0xff54b40,0xff54f40,0xff8cb40]
private def triD10Page13 : Array Nat := #[0xff94740,0xff94b40,0xff94f40,0xffcc740,0xffccb40,0x60142,0x18040383,(natLimbs [0x230800,0xc0200700c060170002ca]),(natLimbs [0x300,0xb0200701802004054009]),0x300b010030180503c7,0xc02c080100381c060448,(natLimbs [0x8c170300,0xa0200500e0701b0002cb]),(natLimbs [0x900b0280,0x50100881c3301b00030b]),0xc02c0a014020040603c8,0xc02c0a0140400c0603c8,0x300801c03018040447,(natLimbs [0x330880,0xa020070140601300030a]),0xc0280801c05008060388,0x300a014030180403c7,0xc028080140381c040408,0xc024080180381c040448,(natLimbs [0x640a0240,0x60140881c3301300030b]),(natLimbs [0x300,0xa024080180500a070389]),(natLimbs [0xd40,0xc028090180500c0403c9]),0x2c0801c04018030447,(natLimbs [0x2005c0,0xa020070140600f0002ca]),0xb0280801c05004060348,0x2c0a014040180303c7,0x280801c05010030407,0xa0240801c06014040348,0x2809018050100303c7,(natLimbs [0x300,0xb010030260602a0503c9])]
private def triD10Page14 : Array Nat := #[0xc0200700c0002c0a0408,(natLimbs [0x640c02c0,0x801c02004174000a024b]),0x300b010030280903c7,(natLimbs [0x230800c0200,0x700c098180a8170002cc]),(natLimbs [0x300,0xb020070080102a050409]),0xc02c0901003818070448,(natLimbs [0x8c170300,0xa0240500e0601f0002cb]),(natLimbs [0x900b0280,0x5010098183301f00030b]),0xc02c0a01402004070408,(natLimbs [0x300,0xa014030260602e0403c9]),(natLimbs [0x1,0x50280801c050300b0408]),(natLimbs [0x640c0280,0x801c050081202d00024b]),(natLimbs [0x300,0x801c030260602e040449]),(natLimbs [0x220280801c0,0x50260602e040cf00030c]),(natLimbs [0x300,0xa020070140202e040409]),0xc02c0a01403810070408,0xc02c0901803810070448,(natLimbs [0x640a0240,0x60140b8103301f00030b]),(natLimbs [0xc0280,0x9018058100202c07400a]),(natLimbs [0x2c0,0xa01404026060320303c9]),(natLimbs [0x1202c0,0xa02007014014000c024a]),(natLimbs [0x2c0,0x801c0402606032030449]),(natLimbs [0x2005c0a0200,0x7014098180c80f0002cc]),(natLimbs [0x2c0,0xa0200701401032030409]),(natLimbs [0x280,0x90180502e040320303c9]),(natLimbs [0xd40a0240,0x801c06014334000c02cb]),(natLimbs [0x280,0x801c0502e04032030409]),(natLimbs [0x2c0a0240,0x801c060160403203400b]),(natLimbs [0xc02c0,0xa024050100381a00020a]),0x4280682405000130487,0x209818000190b0386,(natLimbs [0xc02c0,0x9020070100381a00028a])]
private def triD10Page15 : Array Nat := #[(natLimbs [0xc0280,0x9020070140381a0002ca]),(natLimbs [0x2c0a0200,0x701404026060ce00030b]),(natLimbs [0x300,0xb028050100301e000249]),(natLimbs [0x350300,0xa024060140301e0002ca]),(natLimbs [0xc02c0,0xa024060140381200020a]),(natLimbs [0xc02c0,0xa020070140381200024a]),(natLimbs [0xc02c0,0x9020070180381200028a]),(natLimbs [0x28090200,0x70180502e040ce00030b]),0xc02c0801c0400c050408,(natLimbs [0x8c200300,0xa0200700e0501b0002cb]),(natLimbs [0x902202c0,0xa020070120501b00030b]),0xc02c0801c02004060448,0xc02c0a010038140603c8,0x300b0100301c060447,(natLimbs [0x2305c0,0xc0280500c0701b0002ca]),(natLimbs [0x330900,0xb028050100701b00030a]),(natLimbs [0x300,0xb0280701402004064009]),0xc02c0801c03810060448,(natLimbs [0x540,0xc0280801c0500c040409]),(natLimbs [0x880a0200,0x70140b8103301b00030b]),(natLimbs [0x300a0200,0x7016040080b40006070b]),0xc02c0a014038100603c8,(natLimbs [0x300,0xa014030220702e040409]),(natLimbs [0x300,0x9018030220702e040449]),(natLimbs [0x19028090180,0x50220702e040cf00030c]),(natLimbs [0x300,0xa024060140202e0403c9]),(natLimbs [0xd40,0xa024060143303c0c02c9]),(natLimbs [0xd40c0280,0x901805008224000802cb]),0xc02c0801c0480c060448,(natLimbs [0x80170300,0xa020070160301b0002cb]),(natLimbs [0xcc0,0xb0280801c05010030409]),(natLimbs [0xb0280,0x801c0580c0103006400a])]
private def triD10Page16 : Array Nat := #[0xc02c0a0140480c0603c8,0xc0280801c0580c040408,0xc0240801c0680c040448,(natLimbs [0x3508017028090200,0x70180506433c000302ce]),(natLimbs [0x280,0x90200701805032030389]),0xc028090180580c0403c8,(natLimbs [0x300,0xb020070100301a000289]),(natLimbs [0x300,0xa020070140301a0002c9]),(natLimbs [0x3302c0,0xa020070140401a00030a]),(natLimbs [0x300,0xb028050100301a000209]),(natLimbs [0xc02c0,0xa020050100381e00024a]),(natLimbs [0x300a0240,0x601403022070d60002cb]),(natLimbs [0x300,0xa0200701403800040249]),(natLimbs [0x300,0x90200701803012000289]),(natLimbs [0x330280,0x9020070180501200030a]),(natLimbs [0x300,0xa0240601403012000209]),(natLimbs [0x300,0xb0100302207026060449]),(natLimbs [0x2305c0c0280,0x500c0881c0981b0002cc]),(natLimbs [0x2402c0a0140,0x402207026060cf00030c]),(natLimbs [0x300,0xb02805008010260603c9]),(natLimbs [0x1,0x50300a0140302c0f0248]),(natLimbs [0x3,0x302c0a014040240f0308]),(natLimbs [0x200300b0280,0x5008010641202100024c]),0xc0240801c03818040448,(natLimbs [0x880a0200,0x7014098183301300030b]),(natLimbs [0x300,0xa0240801c0500a060389]),0xc02809014038180403c8,0x300a0140301c040407,0x30090180301c040447,(natLimbs [0x330640,0xa024060140701300030a]),0xc0280901805008070388,0xb0240801c04818030448]
private def triD10Page17 : Array Nat := #[(natLimbs [0x80170280,0x9020070160600f0002cb]),(natLimbs [0x2c0,0xa0240801c05006060349]),0xb02809014048180303c8,(natLimbs [0xd43380d0,0x38010841e05c0104818b]),(natLimbs [0x20,0x741e0081904c01038148]),(natLimbs [0x2543302c0,0x480d038030041e050d4b]),(natLimbs [0x320741c0440c0,0x38009502d04c02060ccd]),(natLimbs [0x254350cc0f8110,0x480d0325e0640107814d]),(natLimbs [0x970cc0f0380,0xb81d0780d03402050d4c]),(natLimbs [0x2543341d0480d0,0x380100020078150f0d4d]),(natLimbs [0x9,0x781d0780300412060cc8]),(natLimbs [0x9,0x50d433088200220480d0,0x440d0041d08818978150]),(natLimbs [0x970cc2403e0,0x741e0340e0640104814c]),(natLimbs [0xce0,0x340e0041e06c01048149]),(natLimbs [0xce0,0x340e0881f00412064149]),(natLimbs [0x358110,0x44020881d05c020640ca]),(natLimbs [0x8150,0x5822071f904c020640c9]),(natLimbs [0x7,0xe02c07015040120340d0,0x2a0881c08415110d50]),(natLimbs [0x3502a0,0x881c0601604410034000,0x7030970210540d110512]),(natLimbs [0xb815054100400e0,0x881c060330040c970d4e]),(natLimbs [0x25c3505c07416044120,0x340c00028051f80f04cf]),(natLimbs [0x970440,0xb8150580d030380f0d4a]),(natLimbs [0x3504c11432054160,0x4411030340c4360603ce]),(natLimbs [0xce0,0x880d0381c08c01050d49]),(natLimbs [0x350500c8110,0x482207c010325d05818c]),(natLimbs [0xd40c8150,0x58220740f0025d04818b]),(natLimbs [0x25c350cc1,0x18110480d0303d05818b]),(natLimbs [0x970901,0x18150580d038190403ca]),(natLimbs [0x1f83508c1,0x1815058110403d03818b]),(natLimbs [0xd40a80d0,0x382207417001f904818b]),(natLimbs [0xd4148110,0x48220742905c0103818b]),(natLimbs [0x1a0,0x54160881c7ec01030d49])]
private def triD10Page18 : Array Nat := #[(natLimbs [0x7a81d0,0x78010081905c020440ca]),(natLimbs [0x2054160,0x421071fa04c0103818a]),(natLimbs [0xa81d07414038010,0x25c050310381111050e]),(natLimbs [0x8150500e0,0x320440f0025d07818b]),(natLimbs [0x9703e0741e0,0x340c0a4147e8110004cc]),(natLimbs [0x971e81103e0,0x54160340e0640107810c]),(natLimbs [0x4c1103c0d4320741e0,0x5415020310d81100818f]),(natLimbs [0x500c81d0,0x78020440f0025d05818b]),(natLimbs [0x25c1441e05416004000,0x840d0c01e0443c7a818f]),(natLimbs [0x970cc1103e0,0x741e0340e0640105810c]),(natLimbs [0x25c2204c11022054160,0x341d038190840073810f]),(natLimbs [0x7e0440f81d0,0x7815051ea0640103810c]),(natLimbs [0x1e81481d0,0x78010a4170081103818b]),(natLimbs [0x1fa0,0x54160041e04c01038189]),(natLimbs [0x44100350c8190,0x6815054080c4360403cd]),(natLimbs [0x110420,0x641a05414008110303ca]),(natLimbs [0x7,0xa81d0781905c010480c8]),(natLimbs [0xd60,0x54150841e03c01048189]),(natLimbs [0xb81d074150,0x40110002805446030d4c]),(natLimbs [0x2c0,0x6815050130041e030d49]),(natLimbs [0x3505c0f42a0741d0,0x581104028054020304ce]),(natLimbs [0x7a0d41103e0,0x5416044120340107818c]),(natLimbs [0x440f02e0,0x741e054140e80d000d4b]),0x20741e03c01050d46,(natLimbs [0x1078150,0x5411000200780d0f0d4a]),(natLimbs [0xd41103e0,0x741e044120340105818b]),(natLimbs [0x6,0xf0d42004c11420078150,0x581104021078190080d0]),(natLimbs [0x1e81103e0,0x741e05416064010480cb]),(natLimbs [0x3581d0,0x7429051eb0080d04818a]),0x8150541e06c010480c7,(natLimbs [0xa421070180580d038000,0x90200782a0581a104110]),(natLimbs [0x8280981d0701a0,0x5800050290481a1040cd])]
private def triD10Page19 : Array Nat := #[0x1084110341c0a0406,0xb41d03028104106,(natLimbs [0x1782a0340e0,0x8140a4110b81a1041cc]),(natLimbs [0x1702e0741e004310,0x302a0582a064110b840e]),(natLimbs [0xf81a0,0x44120340e0a81507040a]),(natLimbs [0xf0380b81d0781a0,0x34060a8150342d0e040e]),(natLimbs [0x5c0980d03012058290,0xf02e0641d0442e10140f]),(natLimbs [0x190320a81d0700e0,0x8140a4310381a10410e]),(natLimbs [0x220800881a0480c0,0x82a054110341d08040e]),(natLimbs [0x2403e0741e0,0x680d030020a81504040c]),(natLimbs [0x20a80d0,0x3802050290781a10410a]),0x8411030281041c6,0x1310b41d034100a0407,(natLimbs [0x7a0cc0901a0,0x340e0981b0041607410c]),(natLimbs [0x7a024068110,0x44020981905c020740cc]),(natLimbs [0x8150,0x58260640f0081c844109]),(natLimbs [0x10b0260340d0,0x819054100b44607210c]),(natLimbs [0x2a044110,0x82606431034151181cb]),(natLimbs [0xb815058260,0x6411034330081d0b1e8c]),(natLimbs [0x1703d0a812038260,0x64150440c0a4007881ce]),(natLimbs [0x440f0380b8150580d0,0x18260640d0b4390081cf]),(natLimbs [0x440f03205416044080,0xd826064110c4350081cf]),(natLimbs [0x3302c0480d0,0x38260642d04c010581cc]),(natLimbs [0x10c026044110,0x30300381b0021207414c]),(natLimbs [0x10c026054150,0x30300381b0021207410c]),(natLimbs [0xcc1103e044120,0x340e09818844010581cd]),(natLimbs [0x7a0901103c098150,0x580d03818844010481ce]),(natLimbs [0x8c1103e054160,0x4412098187a4010381cd]),(natLimbs [0xa0160340e0,0x98187a42905c010481cc]),(natLimbs [0x2044120,0x98190a4170081d031e8a]),(natLimbs [0x8150,0x58260642d04c020740c9]),(natLimbs [0x205414048000,0xb4210782e0481a1040cc])]
private def triD10Page20 : Array Nat := #[(natLimbs [0x3,0x30c80a41d0302d050408]),0x10840d070540b0406,0xc41c1502d030406,(natLimbs [0x1905e0b02a0741e0,0x402d034320641610444e]),(natLimbs [0x1982e054160,0x8100b40d0c81a1041cc]),(natLimbs [0xf42a0,0x741e0340d050281005ca]),(natLimbs [0x1103e068150,0x580d0382e0425507040c]),(natLimbs [0x801,0x103e0741e06815050310,0x30360405c954310d0411]),(natLimbs [0x81d0700e0002e0,0x68100c2550c40e10054d]),(natLimbs [0x2,0x64098150500e0443c0,0xc82e0641d03432101410]),(natLimbs [0x3303e0741e0,0x680d030460b81105040c]),(natLimbs [0x25422044088150,0x580d030010742010080d]),(natLimbs [0x1103e0741e0,0x68150582e0425503040c]),(natLimbs [0x260741e0,0x4290582e0481a1040cb]),(natLimbs [0x20b8150,0x58020402d0781a1040ca]),0x1070150302c100546,0xc80840c1502d070407,(natLimbs [0x4,0x10cd0c41d030540b0408]),(natLimbs [0x441,0x3c0d81906815054081,0x7032044310d2550081d1]),(natLimbs [0x110400f819068150,0x50109502e044010381ce]),(natLimbs [0x8150500e000310,0x841c848320381a10410d]),(natLimbs [0x8,0x40c80a41d04030104148]),0x4110841c330407e0307,0x1f80b41c33041040307,(natLimbs [0x20741e00032064150,0x480d0b8400a8307e210e]),(natLimbs [0x26054160,0x42d048320381a1041cb]),(natLimbs [0x2,0x205c0f81d0781a040010,0x40290580e0c428780410]),(natLimbs [0x440f81a0,0x5416044120c80d07040b]),(natLimbs [0x2,0x20440f0380b81d0781a0,0x54150180e0c42d0e0410]),(natLimbs [0x10b0260741d0,0x480e000100b81a100ccc]),(natLimbs [0x228150502d0443c0,0x980e0c8190742e10140e]),(natLimbs [0xf81d0781a0,0x4410118320321105040c])]
private def triD10Page21 : Array Nat := #[(natLimbs [0x80114220,0x5416044110702010088b]),(natLimbs [0x1103e0741e0,0x6815058320321104040c]),(natLimbs [0x20c02a0741e0,0x8190580c0c841041f8c]),(natLimbs [0x26054160,0x832032110781a10410b]),0x8441c05410100cc6,(natLimbs [0x7,0xe0c80841033041070308]),(natLimbs [0x4,0xc42d07410331f80c0408]),(natLimbs [0x7a0d01905c0,0x941c200cf000310602cc]),(natLimbs [0x200641,0x70d5000cd070310f02ca]),(natLimbs [0x7a0641,0x741c0608033c000c0d4a]),(natLimbs [0x340c8200641,0x7020350cd07c000c02cc]),(natLimbs [0x801905c0,0xb41c330d47a4000c1d8b]),(natLimbs [0x19046054150,0x30008480c098180f410c]),(natLimbs [0x46098150,0x54100081a040250303cb]),(natLimbs [0x1103e0741e0,0x5414840260640e00410c]),(natLimbs [0x254840cc3204c0f0290,0x70190440c1980009414f]),(natLimbs [0x1e41,0x101d0440c120640903c9]),(natLimbs [0x790440f02d0,0x7019030481980009410c]),0x480c1e503026000647,(natLimbs [0x1,0x905c1103e054150381a0,0x30250b412092560041d0]),(natLimbs [0x11826068150,0x5811040240680107064c]),(natLimbs [0x1,0x103d0b8260741e054150,0x38180b02504800950650]),(natLimbs [0x6417045078150540e0,0x680c0942d048249503cf]),(natLimbs [0x118260,0x541604412060240f064a]),(natLimbs [0x1103e0741e0,0x5414840260680104064c]),(natLimbs [0x19046054150,0x3212030260641e00410c]),(natLimbs [0x46098150,0x5412068100941e0040cb]),(natLimbs [0x801,0x905c1103e0741e054160,0x60250b412098009540d1]),(natLimbs [0x2548,0x40180500019048090449]),(natLimbs [0x1e4320440,0x8411030481980107024b]),(natLimbs [0x1e41103d070190,0x3049040650b13200024d]),(natLimbs [0x1e4330440,0xf41d040081202600064b])]
private def triD10Page22 : Array Nat := #[(natLimbs [0x441003e0,0x641a05415048020740cb]),(natLimbs [0x9,0x70441003e0641a054150,0x440c0b2550c802071e90]),(natLimbs [0x441003e0641a0,0x54150c40c9780207410d]),(natLimbs [0x3580d0,0x34210782a05c0206410a]),(natLimbs [0x358110,0x44210782a05c0103818a]),(natLimbs [0x20,0x741e0a81504c020640c8]),(natLimbs [0x82a0,0x580d030140ac01070d49]),(natLimbs [0xd40c8110,0x482a0540f0025d07818b]),(natLimbs [0x81d074100,0xc40f0002a05828970d4b]),(natLimbs [0xd41003e044120,0x340e0a8149741d00818d]),(natLimbs [0x1003c0b81d0780d0,0x303a0a81497029000d4e]),(natLimbs [0x3,0x50400f0340c81d078110,0x282a054110c435008190]),(natLimbs [0x828084120,0x340d008140a41d0f0d4b]),(natLimbs [0x35811044000,0xc82a0541d0325d0f818c]),(natLimbs [0xd40c81d0,0x782a0540f0025d04818b]),(natLimbs [0x3,0x50882004008812034110,0x382a0525d07421008190]),(natLimbs [0x901003e0741e0,0x340e0a8149741100818d]),(natLimbs [0xd4230400f81d0,0x78110482a0540103818d]),(natLimbs [0x20,0x340e0a81507c02064108]),(natLimbs [0xd60,0x44120a81507c020640c9]),(natLimbs [0x20,0xa81d078140ac01030d48]),(natLimbs [0x1e83,0x380d0381b004150481c9]),(natLimbs [0x7a0d60,0x44110041606c020740ca]),(natLimbs [0x7,0xe8150581d04c020640c8]),(natLimbs [0x7e0290,0x480d034010581d110d4a]),(natLimbs [0xd6044110,0x25c0c4150381d11050b]),(natLimbs [0x8150,0x54100c40f0025e070d49]),(natLimbs [0x25c3505e044120,0x340c0a415001fa0704cd]),(natLimbs [0x25c110380,0xb8150580d0381d000d4b]),(natLimbs [0xd4130440d815058110,0x20310481d0c43500818f]),0xce0340e07c01050d47,(natLimbs [0xd4140320,0x441207c010325d05818b])]
private def triD10Page23 : Array Nat := #[(natLimbs [0x350320,0x541503c020725d04818a]),(natLimbs [0x970d4330460,0x44120340e0740105818c]),(natLimbs [0x971e8240460,0x54160340e064010481cc]),(natLimbs [0x1f83508c118150,0x5811041ea0740103818d]),(natLimbs [0x3580d0,0x3429051eb0081d04818a]),(natLimbs [0x1e8350520,0x44110a4170081d03818b]),0x1fa0541607c01030d47,(natLimbs [0x2054150,0x841e0b81300819031f8a]),(natLimbs [0xc8150,0x582e0440f0025d07818a]),(natLimbs [0x25c1,0x3e0741c050120340c0,0xa4140b82e041f90004d1]),(natLimbs [0x970441003c0b8150,0x580d038109541d00818e]),(natLimbs [0x130441,0x3c0d81d07815054082,0x32044310d255008192]),(natLimbs [0x1502e0741d0,0xc40c14c020425505818c]),(natLimbs [0x8014815054000,0xc8120b41d0325d0f818d]),(natLimbs [0x330441003e0741e0,0x340e0b8109741500818e]),(natLimbs [0x9708811022054160,0x340c9541d0840206080e]),(natLimbs [0x7e0441003c0b81d0,0x7815058109540103818e]),(natLimbs [0x1481d0,0x782e0442905c0103818a]),(natLimbs [0x8150,0x582e041f907c020640c9]),(natLimbs [0x1,0x104207819068150505c0,0xc40c0d810954310d03d0]),0x7a0190540c0f0d46,(natLimbs [0x5,0xd429034147a0d40f02c8]),(natLimbs [0x4,0x70cd0c415030d40f02c8]),(natLimbs [0x441081c078190,0x68150582e042550303cd]),0x1e8094150302c0f4187,(natLimbs [0x7,0xa0cc0a40c3503d0502c8]),0xc4143503d0302c6,(natLimbs [0x358150,0x54210783203c0206410a]),(natLimbs [0x8320,0x54160300c0cc01070d49]),(natLimbs [0xd41,0x70400f81d078110400d0,0xa4140c02a0c80d0004d1]),(natLimbs [0xd4110400f8150,0x5811048320341d00818d]),(natLimbs [0x2204c1,0x10400f0380b81d078150,0x5406038310b439008192])]
private def triD10Page24 : Array Nat := #[0x81d0701b00014350cc7,(natLimbs [0x830088150,0x54110080c0c41d0f0d4b]),(natLimbs [0xd4110400f81d0,0x7811048320341500818d]),(natLimbs [0xd420045088150,0x58110441c0840206088d]),(natLimbs [0x110400f81d0,0x7815058320341100818c]),(natLimbs [0x3581d0,0x74290583203c0206410a]),(natLimbs [0x20,0x54160c80d07c02064108]),(natLimbs [0x441,0x8150580d034120603c9]),(natLimbs [0x1f8350441,0x815058110440e0603cb]),(natLimbs [0x7e0441003e0,0x741e05415048020640cc]),(natLimbs [0x441003e054160,0x340d0b4109581a0041cd]),(natLimbs [0xd4110400f8150,0x5811044310381a0041cd]),(natLimbs [0x441003e0741c068150,0x54110c40c95032000d4f]),(natLimbs [0x11041078150,0x580d0342d042560603cc]),(natLimbs [0x350441041e0,0x5416044110c40e0603cc]),(natLimbs [0xd4110400f81d0,0x7815054310380206410d]),(natLimbs [0x110420,0x54160340d0780206410a]),(natLimbs [0x7e0d4110420,0x541604411078020640cc]),(natLimbs [0x2547e0441003e0,0x741c0681505801030d4d]),(natLimbs [0x44108220641a0,0x5416070206f4120040cd]),(natLimbs [0x441002c0,0x881906815054100400e0,0x7822000309540c970813]),(natLimbs [0x1bc220440,0x64150440c7308008040b]),(natLimbs [0x25435044104190,0x540c01088088006f080d]),(natLimbs [0x25c11040088190,0x68150581e0880104088d]),(natLimbs [0x1bc35088110250,0x5411031cc2080106020d]),0xb25504088088006f0808,(natLimbs [0x340cc1201e0340e0,0x824088190481e0f414e]),(natLimbs [0x3,0x40541202604412004000,0x740c082120781a0f4150]),(natLimbs [0xd009815058000,0x740c082120781a0f410d]),(natLimbs [0x340810b80d034150,0x4026064440b81e0f210e]),(natLimbs [0x3,0x40640a811040190383c0,0x94310581a07825111490]),(natLimbs [0x3,0x40640901a054140b4130,0x81c0840d0c81a091d90])]
private def triD10Page25 : Array Nat := #[(natLimbs [0x5d0a81e0480e0,0x981905411030287803cd]),(natLimbs [0x110380b81e054160,0x3406098190342d0e03ce]),(natLimbs [0x110340c81e054160,0x440a09819044310d03ce]),0x42805411032100f0d07,0x42d05011032100f0d07,0x10c4150440c0f0d06,(natLimbs [0x340cc1280d038000,0x942d048260681e0f414e]),(natLimbs [0x3405412811048010,0xc025032120781a0f414e]),(natLimbs [0xd019815058000,0x940d0c2120781a0f410d]),(natLimbs [0x33046078110,0x480d03826062110503cc]),(natLimbs [0x24046078150,0x580d03826062110403cc]),(natLimbs [0x8c1181e0,0x541604412098190303cb]),0x2100a411034140f0d07,0x2100b415034100f0d07,0xc4150440c0f0d06,(natLimbs [0x3480d038000,0x9429058260681e0f410c]),(natLimbs [0x34811048000,0x9429058260681e0f40cc]),(natLimbs [0xd020826054160,0x26064110b81e0f40cd]),(natLimbs [0x8150,0x54210782606c020440c9]),(natLimbs [0x815050240,0x64310382606c020441cb]),(natLimbs [0x1e00f42a0,0x741e0340c0a41604040b]),(natLimbs [0x7a0440,0xf8150580d0381107040a]),(natLimbs [0x440f0350c81d0,0x7815054080c43604040d]),(natLimbs [0x8815054020,0x941e0640d0c8110f1e8c]),(natLimbs [0x330440,0xf81d0780d0381105040a]),(natLimbs [0x73088114220,0x54160340d0702204040c]),(natLimbs [0x7a0440,0xf81d078150581103040a]),(natLimbs [0x20741e0,0x98190a41700811031e8a]),(natLimbs [0x20,0x54160981907c020440c8]),(natLimbs [0x110400d819068150,0x54080c81d0c43500810e]),(natLimbs [0x110420,0x641a054160740103810a]),(natLimbs [0x98150,0x54210781b0021203410a])]
private def triD10Page26 : Array Nat := #[(natLimbs [0x815050240,0x642d0482606c020341cb]),(natLimbs [0x1e01703d0a81d0,0x7810004110502a03040d]),(natLimbs [0x7a0440,0xf815058110480d07040a]),(natLimbs [0x440f0390b81d0,0x7815054040b43a03040d]),(natLimbs [0x8815054020,0x941e064110b80d0f1e8c]),(natLimbs [0x840440,0xf81d078110480d05040a]),(natLimbs [0x1bc20045088150,0x5810004110702203040d]),(natLimbs [0x840440f81d0,0x7815050007a80d04040c]),(natLimbs [0x20741e0,0x98190a41700412031e8a]),(natLimbs [0x8150,0x58260641f0080c844109])]
def triD10 : Array (Array Nat) := #[triD10Page0,triD10Page1,triD10Page2,triD10Page3,triD10Page4,triD10Page5,triD10Page6,triD10Page7,triD10Page8,triD10Page9,triD10Page10,triD10Page11,triD10Page12,triD10Page13,triD10Page14,triD10Page15,triD10Page16,triD10Page17,triD10Page18,triD10Page19,triD10Page20,triD10Page21,triD10Page22,triD10Page23,triD10Page24,triD10Page25,triD10Page26]
private def triH10Page0 : Array Nat := #[0x80051804040461,0x421000040040110000,0x42000c000002010423,0x860084240042810001,0x62004220080e08902,0x400380c01800101120,0xc6a184200042100420,0x200a0004040501805,0x1020004031802210120,0x88400800500801284a1,0x2005000802140c20022,0x10081000411804001403,0x802110001004211a804,0x8020084400802200020,0x80002001700c2100021,0x20400000009a00000461,0x11021688200800210001,0x60000670042100927,0x20400020832886100003,0x84c0001001182800063,0x18421004a1008252a000,0x28841080060000310c69,0x100c2090a00004000044,0x41028090001000871000,0x6200810000000404,0x8800180010082020141,0x1022000010082028c20,0x280e0004000886000c01,0x9ded0004100c4008800,0x80e0308022008410009,0x8600840000ca5188a8,0x8184809c000800118022]
private def triH10Page1 : Array Nat := #[0x84600840a000a000422,0x800200802d0c4200001,0x8444088040240010023,0x124e2004806040000c01,0x68404080020840318023,0x49d80000211004000442,0x1a4000000000000078b0,0x398eb8a8c00000003,0x3890000160140000,0x35a440000,0xb1390dec000000000cb8,0x30d300002,0x83c958429afc15940838,0x1856f7f9d5a24d0a,0xca66db5c00014c5dd714,0x4f3d0aa4b91cd7def61a,0x19900000000205000002,0x230d334000008580002,0x4d9c000185efce1e3adb,0x87822ab04284ad2c7556,0x2059c00018b31d5ae,0x21696c8ea51ff13dc,0x213a0000000000000,0x37c800000002836c02d8,0x1ac540001cde6,0xf10c000000000000,0x679400013a15da0ad960,0x99300000000377740003,0x3,0xe620520800000000,0x52c1ccc00000,0x56e877d3577400039200]
private def triH10Page2 : Array Nat := #[0x13678000205ad,0x2138b41a400000000,0x575f2c1c00000000039c,0xc7680000903c00000002,0x402ed173073800027624,0xd79c0001c04400000003,0x2264b,0x2c8dbc49fa69c0000,0xd12c00000003eb200000,0x8fd601c8000000000002,0x90000002,0x0,0x155c800000000,0x2ef73634000000020618,0x941c00000001025f0405,0xe9d83b7c00000000c1cc,0xd6880003131400000001,0xf77cc470c9001230f5a1,0x537c097267a191300000,0x59ec00002ad400030840,0x34b6c43799700003ab5d,0x191ae8a77303cd1ee,0x295340000,0x3b068000246aa7134,0x57c80000000000000000,0x331ec0000db79,0xe0299341db3cc9ac0000,0x2d03018a800028590,0x1692c000252c8,0x0,0xd62c0000000000000000,0xd07e95f599d61ae14ccf]
private def triH10Page3 : Array Nat := #[0x4a980002,0x2157c00000000,0x0,0x4c811910000000000000,0x4aec0000000000005119,0xb8b80001e05c0003f9f4,0x394c8000185a3d7fd,0x0,0x4b4c0000000000038f98,0x3,0x1b810,0xd69800000003d47a5048,0x1061c0003,0x32f00003d0b800004764,0xb52feb64000000000001,0x3374c00000003,0x95c000028b400003d3b0,0x6820000114a4f7bf0c35,0x3,0x30a6cc7e5d120,0x1c8e5ee4e7344,0x1ccd7d4140001c8b4,0xc5d40001c1f5ccc94b24,0x5a780002,0x2588000000003ca50,0x4514,0xf864,0xe7ec000290b400009690,0xc89000000002908689a4,0x87b9f4bdc6b400024ac4,0xd18a2a7e,0x955c0000000000000000]
private def triH10Page4 : Array Nat := #[0x25946,0x0,0x0,0x0,0x106eb98dc0000,0x372900001518da758,0x197a8000087e0,0x26c9d014000000000000,0x2c546fa83,0x554c0000000000000000,0x1264615824c6e8c4c,0x11ac645e0000201e0,0x2d62000038df00000,0x96140000000000000000,0x349f800000001,0xdac245b40003c7240000,0x57e000011a88e948178b,0xd1f80001023707440003,0x999618c33923c6fc0001,0x7a66d43f4ce6889b2628,0x1,0x1c755d794,0x0,0x2f2880000,0x2d2cc0003453c,0x8e31cd987017110c0000,0x998ae42c000000000001,0xb523752800000001,0x150249a000000,0x3608806c000000000000,0xd5419156dae800025424,0x2636400000003]
private def triH10Page5 : Array Nat := #[0x868978a4000000000000,0x12916,0x6b2c00000000,0x29656f770,0x42e04bc000099480000,0xad9c000000000001f8ce,0x8d880002ebc40001,0xa773a6fb712d4a200000,0x3e9bb551000000001,0xda280000000000000000,0x7b1a5870000000000003,0x50abad7000004cf00000,0xe66c00004e66,0xf0300000000154800000,0x85800000000000000003,0x5a90aa396accc7d677d5,0x2a26a,0x0,0x89355310000242e80000,0x316abd4fbeba3b69c,0x6415da39da6c00000000,0x41900000000000000003,0xcfe800000000895f,0xd1900000000000000000,0x35b4000000000003,0x3cb000000000007dc,0x6980bec76e4000356c0,0x10e88,0x97280000000301a8,0x3d06eee4400000000,0x259af1380,0x4144000000000002c800]
private def triH10Page6 : Array Nat := #[0x3,0x353e8,0xc7a405599977e0640000,0x16ca400004400,0x66ac03fb72980002c8c4,0x2,0x0,0xd0c800010bfc00000000,0x1ca45,0xd668000386300002c298,0xaba55404000000000001,0x244a80000548f3239,0x2d220878c0000,0x80416258000212a80000,0x3460d,0x1d0e8fb74,0x3a01271e00000,0x4549d25c00000000b90c,0x2c864000040c6,0xa678102000000000,0xdad995b8000000000000,0x208f49b00ce6bd49e,0xb83b14437400000000,0x2179b1aa1962ac790,0x34940729c0000,0x3d23c000000030b74,0xb7e5831a022800000000,0x4c0a90a32bd40002b1a5,0x6540331837d,0x157657eed07000000000,0x11280,0xa7980000000000000000]
private def triH10Page7 : Array Nat := #[0x81a1517400033b4a2d1c,0x3,0xcbc515cec498,0x14c580000,0x98840000000000000000,0x929,0x47ac00033097c33f8564,0x2,0x0,0x38a1110640600000,0xd4e94b1c000000020730,0x30ec750c000006c5d197,0x94ac000000039097ba19,0x3a4c000218cc0001,0x0,0x0,0x26a80000000000008490,0x244480002,0x5683f46be5c03af9380c,0x5380000000000000323,0x3bac6e74dc669,0xb500002bd20400000000,0x2880454f7e26c,0xa94f18780000f65c0000,0x131f464c01fc00000001,0x50900002c4a000000001,0x8a9c00000000000391f1,0x6e8a29df827400000000,0x1,0x3286c0000,0xcd0400000000000295e0,0x88171a8c97bb1a10c22c]
private def triH10Page8 : Array Nat := #[0x2c2f9b53f09be,0x238c800000000,0xc5b000000002c784403c,0x113ac000117f8,0xd2484d3a18b2f966d904,0xda3c0000000000000002,0x2f4c955d4,0x3194c0000,0xa3300000000000000000,0x3998c09f24b47a04f,0x5b454d6ef2400000cb2c,0x3367d,0x359a40000,0x15a5c91dc0000,0xc80dc014467c,0x83100001003601bbe128,0x4b5400034894410c8b6e,0x1,0xec980000000000000000,0x141f000000000,0x375f00000,0xe7a8,0x1b54000289e000000000,0x1,0x3d4b0000012e80000,0x0,0xd917c99400000000,0x1c2240000,0x3d1340002c09bc8b8,0x3940000,0x1d58c,0xb591d128000000000000]
private def triH10Page9 : Array Nat := #[0xe100000000000000003,0x1b63c00000000,0x0,0x0,0x78180000000330080000,0x983400000000958b094a,0x2e2c0000000000000000,0x3,0x18314000000000000,0x3526c00000000,0x4ad40000000000000000,0x7a9c0000000000000003,0xc6e0000000020bce,0x87c87a5c1938,0x8a84000387f0,0x214ab446800034b8c,0x58d0000000010ff00000,0x8d34cd4c000000005039,0x20168000000013b0e,0x41180000000000000000,0xcf12434800018ef6,0x58b6516c000338040000,0x445c72c000000000002,0x330f924184b5e,0x124f0b648,0x1230e0c440000,0x2c1d98610,0xd91cd444000018c74dc4,0xc4cc0000000132b8,0x0,0x80a40000,0x0]
private def triH10Page10 : Array Nat := #[0xd1a9d0f0000000000000,0x326a0000000000001,0x10830d619012c40cc,0xc148,0x3800c00000000,0xef24000000000000,0xc2800011aa40000,0x146d1457db840ac38,0xd4a000024eec0003809c,0x52d5b4fc0003c85fae63,0x1400596ef39800000001,0x31af40000,0x1643b4da0,0x16fc00000000000291a4,0x1b640003f34c0001052e,0xc81c8a3fac292ac8bb5f,0xcefc0001624c0000b763,0xcab0000000000003c93b,0x2,0xee2800000003d76c0000,0x4d20000302646e548e2e,0x289ecd70a88100003,0x19a4800032f234f80,0x87b400021454000212ec,0x49ff915c00000001b6b5,0x5702ed29442391000000,0x0,0x498000000002b2c40000,0x35a54069c00000002,0x24309b9140000,0x0,0x38450]
private def triH10Page11 : Array Nat := #[0x28dc2927c00000000,0x301c79a6b99f80000,0x2c20000336880003cc1c,0xe068571f42024a1941af,0x50e2da2c0002c3f4,0xcf25887c000000012c4c,0x2cd94163e34840002,0xc0d387e80003c0940000,0xc11d660a78529ab24a4d,0x106f80000,0x2da22273c0000,0xc385cb90,0x295e9156c00015aac,0xfaec,0x3f604000000000000,0x94910708000297bc0000,0x8b8ab3c00001cb69,0x1165c000000017b38,0xd3f96a5788c30122407c,0x2006400000000,0x266eac73400000000,0xd4e00000,0x17a36b2a4,0x26ee8000000000000,0x20c680001935c,0x0,0x9e71274000392280000,0xe68a2510d5b2,0x199f008f4b7c0001b5f4,0x47d858c834a40660489d,0x0,0x18df80000]
private def triH10Page12 : Array Nat := #[0x0,0x894c0000000000000000,0xea74000328ab4b998a92,0x3ba6b4440,0x3d7a40000,0x10880000000000000000,0x1899b3a7000010c84,0x77dbf78d945c00000000,0x2894000000000001da87,0x1558af1442500deaf271,0xb28c0000ba5967f9b610,0x353e5059400000001,0x28c240000,0x1f868000000000000,0x3f62bac32d5bc0000,0x11624,0xc6b24ac0000000000000,0x2919c00000001,0x24e5c00000000,0xd3750d7c000000000000,0x1f6f76bd80002127a,0x298580001c6700000,0x0,0x0,0x0,0xd2946da400000000,0xe7f1837800000000,0x0,0x0,0x9a580000000000000000,0x13d00000000000000003,0x4c780000000000000000]
private def triH10Page13 : Array Nat := #[0x14adaf21c00016d99,0x0,0x2760000000014921e994,0x1,0x4ba8,0x29218000000000000,0x0,0x1f504000000000000,0x0,0x0,0x0,0xb064b478000000000000,0xc718ceab34ec0003,0x465c000099a00000,0x8c740003ea3400000000,0x32a6400000002,0x2d758,0xd21c000000033b600000,0x91500002532394680000,0x8bd4000000000001,0x28a55c0dd2a00,0x0,0x3570fc47bbae3f898,0x2c964,0x32074,0x207c000035b0c,0x343d4000000000000,0xcf540000000000000000,0x1b0b5844000000000001,0x38eba,0x0,0x263da9c000000000000]
private def triH10Page14 : Array Nat := #[0x0,0xe8000000000000b85c,0x5238,0xdb4b02a8000000000000,0x3c48000000002cbf6,0x12040,0x25677daeef6400000,0x8816804000386c0,0x379c,0x1b00000d373c0c8,0x2415454fc0000,0x58fc0000000000000000,0x2c5f103b40003,0x58000001bb280002ca5c,0x5734c6ed27adcfc2,0x284e0000000000000,0xe65c0000000000028e6c,0x30d1c92986e30e09e,0xc8d2c172b8380000,0xce828fc80000,0xd6000003f3b000000000,0x2b41d11250bc00032be3,0x8ae88eeac4dc00000002,0x14974000000001b15,0x130091d83a9000000000,0x50e413600000ef3dd39d,0xc828074b06b892ad2b16,0x4242cfa4000000000003,0x637c000000000001,0x415c00000002ef180000,0x0,0x0]
private def triH10Page15 : Array Nat := #[0x4823db720288,0x38f7877c4,0x2635c,0x24ec000109b400000000,0x2d5140002,0x1ac800014e9800000000,0x7987803aed4db6c516d3,0x156325dd050585f80001,0x96cb8b674b28000217f1,0x4be800000002d2a4f4f2,0x554000000000002,0x479c,0x0,0x2167000000000,0x1020bd868,0x8f7c000000030ed5c268,0x42b346d800019056,0x2a05d1680000bb540000,0x2d3280000,0xabef899db88c00000000,0x94d40000000000000003,0x340580002db42,0x32c000256f53a740000,0x4862146000001548c77d,0x1af00455000009ae7,0x1082400000001c2d4,0xaa63d67c000000000000,0x4eacadbf365400012dc1,0x28cf7f111cadcdb58,0x38e080000,0xf48a818c0003c4b3d954,0x32980000000000003]
private def triH10Page16 : Array Nat := #[0x15b300000,0x191640000,0xc5d180a0000000000000,0x1b2d09d4000000000002,0x8f080000000000000000,0x6c500000000249680003,0x8e5800000000ed6e0fcd,0x94ec0000000000000001,0x1928800000001,0x112400000001cecbf8a8,0x371200000d51a,0x0,0x3c8540000,0xe7b4000000000000,0x188a8,0x34ae70f400000,0xc71000010418,0x18305eb180000,0x0,0x1d01000030fac,0x217c29874,0x4afb8c8e8c1ac7400000,0x320c55fcc3d800000003,0x6a8800036ca000000002,0xcd7a40ac00029acddb7c,0x3,0x1f7300000,0x65f00000b5580000,0x2c4d5ea140000,0x904000000000002890c,0x398e000000003,0x441f4090]
private def triH10Page17 : Array Nat := #[0x33ae8,0x199e80000,0x3d3cc00000000,0x779b9a240000,0x243e40000,0xd0287010,0x0,0x396dc5c1130800000000,0x3190f1253173f,0x0,0x1cf940001d2b80000,0x8381d148000000000000,0xd7d167cc000000000003,0xcb180000000000000002,0x2af680bf567b661c0002,0x16c0b947c0000,0x91b0000287608a1c0000,0x95acbfb38b53a7c0002,0x9240000093fd581bd412,0x24eb400000003,0x2169c,0x204140000,0xaa936b8000196500000,0x291be70f4,0x284dbce340000,0x8b9c,0x58200000000000000000,0x42e40003b7ec,0x42940000000016cc0000,0x38d2800000000,0xf4c0b86000025b20c2cc,0x8d5c0001d1eb281c0000]
private def triH10Page18 : Array Nat := #[0x2ec3c05bc00011431,0x4ca3d635422398a290cc,0x3c14c000000025b76,0x3d0fc0000,0x30f1c000000000000,0xd0640000000000024290,0x381fa59d800008e02,0x4de0000000000000,0x2b870000000000000,0x0,0x3d78000000000c0d8,0x118400010e38000254cc,0x17dbf91817b6163a0962,0x40c3cd600000,0x132400008b3b483c0000,0xd0180000000040800000,0x229500003792c74e4,0x10f8c00000000,0x296c4000000000000,0x881770b128a380000,0xec240000000359e3cd84,0x564e8104000000000001,0x1600000000000000003,0x24f7495f800000000,0x3513c0000,0x106e40003b9040000,0x4c63e7640574000218e4,0xfba59b4000000000000,0x1987f747d96580000,0xa9c40000b1f855dde138,0x2d742,0x192400002a222ab40000]
private def triH10Page19 : Array Nat := #[0x1,0x484fb1d0cf2c0001805c,0x1c6080002e8dc0001,0x3862c000000020d68,0x0,0x0,0x0,0x4300c954000000000000,0x44380002,0x149c00000,0x3ce2800032bbf9940,0xcabc0000000000000000,0xd6a00000d8da17b28f5d,0x29891d84d34dd,0x49d00000000000000000,0x4af40003b69400000003,0x776c000000000001,0x289f40000,0x0,0x0,0x1d0f9f6aa51cc0000,0xe8ae909c000000000000,0x78080002fa09,0xbc00000000000004ec4,0xce3f3b700002,0xa80d4fbc0000,0x5b82154774a32f438f9c,0x752b4d83a4400000000,0x0,0x38c8800031350,0x1ab1c000050c40758,0x111400000000]
private def triH10Page20 : Array Nat := #[0x106869c250ec00035a34,0x8eb245dc0003368d4ab6,0x30bdc0acf7ad00002,0x36a40000000000000000,0x306596fe80000,0x1b7a8000283440000,0x451930eb941800000000,0x3c92c0001,0x18b580000,0xab040000000000015354,0x8ea40000000000000000,0x95f1cc1000000002,0xc979030e99cc00000000,0x1114c00000002,0x605400030baf4367a7f4,0x291c3a5f80001,0x15680000000304640000,0xeefd53a80003,0x3d8480000,0x13a6c4f30443c,0xa67c0000000000000000,0x3,0x1145000036830,0x0,0x0,0x144880cfc000252e4,0x3d6640000,0x0,0xd7d4d44800000000,0x8d100000139400000000,0xe8e00000000000000000,0x30b6000000001]
private def triH10Page21 : Array Nat := #[0xb61c000389b000005ad0,0x1ca824dd5,0x91440000,0xe792d68cd2f0,0x417f2691d778,0x8f6c0000000000000000,0xb5c6,0x48ec0000000000000000,0x18b700000d7600001,0x600000000000000,0x0,0x201588c640001c030,0x9a8,0xa848000000000000,0x3c5f40003b6a0,0x1cb780003021c0000,0x68c0000000000000000,0x178c750771578,0xf8ac00000001c18a50ac,0x2a00000000000000001,0x3765b864653f40001,0x1d0d00000,0x30b040000,0xd5c4000282100000589c,0xba4815a4b4977783952d,0x3d9f00001,0x390bd6e4000000000000,0x52bc0000000148480002,0xd610000000000001862a,0x1,0x14e14000219d0,0x47013abc0002d04c]
private def triH10Page22 : Array Nat := #[0x3cda5793000000000,0x1c48400038cac0000,0xd5080000000000020624,0x2f7e09ab40001,0x316b000000000,0x2ad000000001455c0000,0x34d6b3b4000000000002,0xe784d7380001,0x3a8fc000000000000,0x121140000,0x207140000,0x20ef0000279f8,0x3d57344fc,0xd6600000000000000000,0x312fa1764,0x2fab00000,0x1705a265b4353f06c,0x0,0x225575967c3400000,0x9369240c000110800000,0x96ecf960000000000003,0x37af0d900d247d5a8,0x21a700000,0x34588ce07a62a8c8,0x251c628c298ee84c0,0x2a78a4800021ab80000,0x1d428000000034139,0x25abc000000000000,0x2d6840000000027e8,0x860575f975c800000000,0xce8ed1980001,0x1a07d3e3845c00000000]
private def triH10Page23 : Array Nat := #[0x4ca6b6b4fe400000001,0x2,0x2688cc6200000,0x4f4ee826477800000000,0x95200002d7ebf5080002,0x888cfa280003b08c,0x0,0xb1445b24,0xcd540001b989d4940000,0x1,0x19501495287cc,0x56bc0000000000000000,0xd9fc0000000000035935,0x1,0x6aa8000000006ef0,0xf8140000000000000000,0xba040002c0d40000039b,0x294644247,0xc5254214,0x19a800028f040000,0x10915040f36630f58,0x77f4d2540002978c,0x675c0000000000000000,0x0,0x986c1750000000000000,0x337b0000000000003,0x4a40000290a400000000,0x671ed060cf53a7240001,0x1d50c0003,0x2bb040000,0x153b54d67985c0000,0x25b522fdc00000000]
private def triH10Page24 : Array Nat := #[0x9378000000034ad00000,0x891c000119dc0003,0x114d8000000000000,0x36000000000000053d8,0xb7ccec9c0000d805,0x815000021470,0x3f8ec31dc0003b880,0x3d6080000d744,0x0,0x30cbc0002529c0000,0x664c0000000296b95980,0x96f9cc0400030523,0xb2780000000392fc0000,0x320240002d91b4b84,0x6a700000b734,0x2b40000000000008650,0x1f204da7c,0x34798000000000000,0xb81f31c4,0xb72c0000000392a00000,0x1333ba9800015b100001,0x3f78400000002,0x0,0xe278c8080000,0x4e900000000182c00000,0x343a81213c9440000,0xa9f800002774,0x2375c,0x0,0x98f00000000000038534,0x2b218c12400000001,0x2dc000000000000]
private def triH10Page25 : Array Nat := #[0xc018000390d400000000,0x291a000000001,0x2cb94000000000000,0x1521442fc00000000,0x24b3f8cec500a11b4,0x534db77a4b0b97cc89dc,0x5998d4e40001a58576b3,0x73d0000287894f6ad5d0,0xf3cbcdfc000000000003,0x458c0000000000000002,0x14a340001427211e7,0xe0adb54000020c94,0x130519f44c7c00000000,0x98ac00000001,0x25af38cdc00000000,0x584463c0002502c0000,0x217a3150400000003,0x30e000000003c1d00000,0x2440800000002,0x139bd950d4b8d6deef0c,0x1eccafce83941d60bf3,0xd96800025260c9118d2f,0x245cc000000000001,0x5b6000000000,0x242c8,0x3464a856c00000000,0x677cb500003fa551790,0x1c8c80003b6c14f49,0x28be4000000000000,0x1e228,0x2c83400001768,0x18ae14c0140700000]
private def triH10Page26 : Array Nat := #[0x0,0x10868000000000000,0x142092e00000000248dc,0xd61c0002d3ec00000002,0xc2800000000000000000,0x838c1a774db40c2c0002,0x191f6c5ca,0x2da94000000000000,0x10d80000000000000000,0x2f400000001,0x35ec000048b000000000,0x14bc0000000000000001,0x3c9b890f6,0xb1a00000000000000000,0x1800001c27c5a0c0000,0x2bc00031a1c0001ccd9,0x24dac0003,0x1cbb8000000009554,0x17788000000000000,0x2553800018388,0x0,0x396b57a8400000000,0x35b80000,0x281164a71cff8,0xcdf7b98c000000000000,0x2780000c57000000001,0x5b37a940000000000002,0x43ecb7480fdf36e9bb83,0x846e81e487a204af03bb,0xf61182d97e686f00001,0x1898916440bbd7927,0xd6a40000c8cc00000000]
private def triH10Page27 : Array Nat := #[0x4729ba1c0000000193d6,0x6e3d58f40e7983a4,0x47bfcd2400031180,0xc16c00028aba0e040000,0x1,0x54415718000000000000,0x1d2d80001917b,0x5b1b6e6800000002047c,0x20c0000000070040000,0x1c1e8000000000002,0x3414069fc00000000,0xd985132e044c00018ac8,0x8bd800000003fb580003,0x3,0x574d81bed39000019a60,0xd748000000000001,0x25318000096300000,0x5a800035a804b0c0000,0x17040003,0xaadc0002c0fc00000000,0x1f6926a1800000002,0xd8100000000000000000,0x2f13c0003383e87fa,0x1c08800000000,0xbb4c0000000000000000,0x997c00000001911c0003,0x1025503f113c6,0x0,0xcc31b05f44d000000000,0xfb1c000000017af40003,0x3329400000000,0x2b2ac]
private def triH10Page28 : Array Nat := #[0x24a3000000000,0xa1e14e7c000000008540,0x1,0x43acc0f400000000c878,0x48e2498c000066b80003,0x92680003cc400002,0xc5fc0000000000000000,0x0,0x30d182bac00000000,0xccfa938c000000000000,0x1140000336380003,0x1c0540000,0x0,0x215b7d3b800000000,0xc2f00000000000000000,0xb9800000000000000003,0x3888b,0x391ca47ec0000,0x697db58c0000,0x384940000,0xd359ae84000000000000,0x20c3c,0xcc7337accff6f11c0000,0x3,0x0,0x18e480000,0x0,0x14b64d0103a000019270,0x6998d8bac2e37b79981c,0x2100654f00002,0x1c8fc000000000000,0x2d1084774b9100000]
private def triH10Page29 : Array Nat := #[0x214dc050d49180000,0x3e738,0x2897c00000000,0x4a10000384e941840000,0x238fc00000003,0x0,0x1258,0x8e8689080001835a4024,0x158a4000000000002,0x15a9800035474,0x0,0xe710000000018bd00000,0x34d440001ca7e,0x0,0x30c4800018a580000,0x0,0x0,0x277c000000000,0x0,0x0,0xba500000cc200000,0x0,0x8b48,0x125c45865448c0000,0x3c087daab42b80000,0xf53598be4f225770ca68,0x4dab,0xd7560e60000385b80000,0x38bb01a4c000107f5,0x2130c0000,0xcbb72f04,0x395ee95e40001cd0c]
private def triH10Page30 : Array Nat := #[0xc37000005b39cb340000,0x4fd80000000000000003,0x723c0002768400000001,0x18e18000101980000,0xb26c0000000000000000,0x85e40000000000000e54,0xc73c0000000000000000,0x3,0x901c0000000000000000,0x1,0x29280000000000000000,0xccb40002,0xd5855a320f0c0002c2c4,0x3,0x856ad528000000000000,0x4c0000f886f2f7,0x0,0x43578c900001d8240000,0x2db80000000000000003,0xae740000000358f80001,0xae5c000300a80003b797,0x10c5183e800000003,0x53c004f188bcec03566c,0x6425583f9037fb400a62,0xe4eb27da5d983c346bc,0x1c2d00003,0x8ca63b53f4e22b600000,0x4a2c5af91959c0e00001,0x3fa380000,0x16050720000000000000,0x2cbe1a377,0x0]
private def triH10Page31 : Array Nat := #[0x56e0000340b400000000,0x80755b68000161441438,0x201b4000000000001,0x2ebbb07a80000,0xc140000000000000000,0x83de7888000000004e0d,0x936d34c400036a40813c,0x66e400000000000387fd,0x2303400000001682c,0xd34400000000,0x3cd710ebc00000000,0x4c400000000,0xb8940000000000000000,0x32200000000000000001,0x15225,0x2af28000000000000,0x19ad40000,0x0,0x0,0x1071c00000000,0xa61000010e25024c51d4,0x2c6ac0001,0x2cffc,0x297304db0,0x1183a99280000,0x0,0xc96c000000024e701894,0x3ed44000000000002,0x0,0x31b6c0d5800000000,0x19590000000001850,0x0]
private def triH10Page32 : Array Nat := #[0x383e2762c0000,0x9a50000000000001c3cc,0x1cca9517f3a780002,0xd0980000000000000000,0x329b40000322d8050,0xd5d80002485000000000,0x2cba000000003,0x14f1800000000,0x51cc068000000000000,0x349cc9b040001,0x1960c,0x4c380000000000000000,0xcf640000000000000000,0x10f84000000000001,0x3e8340000,0xa6b2a7dc00025b1e86dc,0x704524c59080000c112,0x2d6f3c1280000796b,0x32855d93c,0x386fe76c00000000,0x6920000199bc00000000,0x18d5577ee38000000003,0x8b8000000003faa00003,0xb97052df835d97840000,0x32b3e28d800020772,0x3972400000000,0x1c6d400030ed00000,0x54840001eba80000c870,0x493ca78ece7400000001,0xd4c6c07a789c00000002,0xaac440fbc1c00002,0x7d00000000272c25264]
private def triH10Page33 : Array Nat := #[0x2,0x99780000290000019720,0x2c2480000,0x2434c000000000000,0xc4f9c50932bc4d3c0000,0x153c000000015a640000,0xfb4000000030877d3f1,0x3e3bec696,0x3c3bd36bc0f700000,0x4dd80000000000000000,0x107986800000859bd527,0x24477a08411600000,0x739eb7a00003d0500000,0x8109,0x8a00002b28400000000,0x8f140000000194880003,0xe1c7eae302aea68dd40c,0x360900003,0x10ddff84800000000,0x20a7800000000,0xcf00c4b9d3bc00000000,0x137e9,0x922c4010000190580000,0x1463506a0f876,0xcc0c0000000000000000,0x431c000382efc4540001,0x2930000000000003c004,0x12ae400000002,0x12f400000000,0x0,0x6a44000052b00000c19c,0xc432b45c00030fa80002]
private def triH10Page34 : Array Nat := #[0x1c4b54cea359c,0xa77800000000,0x0,0x3074c,0x0,0x0,0x309e800000000,0x192b519c000000000,0x2ec425920c23f6c2c,0x28a093b6c30a40000,0x3195c000049300000,0x2c81800000000,0x2982800000001cba4,0x281300dbc00000000,0x97f40000,0x779000000000,0x29b2800000000,0xa6180000000000009290,0x3ca0000000002c427,0x290dc00000000,0x8987cf44000000008ea0,0x3,0x37a3c00000000,0x18fc4cd8000000000,0x32f1dc5a796d40000,0x2146c00035348,0x0,0x48fb72080a2800000000,0xc4a400034e5000000000,0x4f37eaa2172e401d,0x39980001882c00000000,0x3]
private def triH10Page35 : Array Nat := #[0xc1029044866400034dcc,0x1d33c06900000,0x2105c000000000000,0x149c8cf91ebf0,0x9553cd74000000000000,0x3698a8638,0x0,0x8c55c9a000022a50afe0,0x31860000000000001,0x3092400000428,0x12d0,0x4ee684ec000000008560,0x37dc00000002d9b85285,0xb20fa4000000fec0001,0x2,0x0,0x0,0x0,0x832400000000,0xd8304c9e04e400000000,0x34700000000000000001,0x0,0x190b2f90019c4,0xd909530000000000000,0xad200000000000000003,0x20615,0x2520c0000,0x0,0x188d40000,0x4cb000017b640000,0x0,0x75d900c000000000000]
private def triH10Page36 : Array Nat := #[0x98140000000316da5434,0x1592d28008392,0x20ef99711d898a814,0x12e48000000000000,0x3aa9c000000000000,0xea940000,0x87c6542c0001faa4,0x9640b975467800000000,0xe440000000030b4d4c2,0x2ccc44cd000006b33,0x53380000000193c80000,0x980dc204000000000003,0xabdfc6c8000000000001,0x0,0x151e00003f04b43b0,0x397ac000369e0,0x41ddfae7452800000000,0xce940000000000000001,0x18c9800030ecc0001,0xd6ae4884046000027224,0xc1351a16a24bc0f00000,0x351a80efca0400000003,0x84136603128cb8c0144f,0x2c64253a686ce,0x39a18,0xaa00000000000000000,0x7aab4b15,0x8d4800000002760f551c,0x8afa7d484f400000003,0x85c5c238cfb000024fd3,0x454c0000c5e800028579,0x355980001]
private def triH10Page37 : Array Nat := #[0xec040000000000000000,0x88a400018d511addb1f6,0x2aa1f86a6d8086b02,0x421b31574a8800018ed8,0x3c1940003,0x2536568f40000,0xd15b86f72f5000000000,0x879799c8000000000000,0x4ec09b4c00000002d0c0,0xcdcb0258000000000001,0x1,0x30022cd1400000000,0x3470c0000,0xc0494dd0000297c4,0x214d18334,0x34a1743380000,0x103fc026c4990ce40,0x2f4b0000000000000,0x187b1828fc845fab8,0x8e200000000000000000,0x3,0x4a0c00024684,0x30fa000004d8c0000,0x6bc203694af2b7b80000,0x13acc000128ed49c5,0x3fb30,0xd3859564000000000000,0x3d291d22e1e,0x39888000000005138,0x3d88dfa9400000000,0x40e7c178000000011234,0x508c000000000000]
private def triH10Page38 : Array Nat := #[0xf7f0000245d878bc0000,0x1,0xcaafb1b0000000000000,0x511816400028fe1086c,0xd9e4ad2400000000,0x0,0xa9667b3045800000000,0x59b1c0b20ee0f104c29e,0x343c56a26b234,0x1140800000000,0x34e9c000000000000,0x208f0,0xdb860f28000000000000,0x14f8b,0x876c0003cf386bcc0000,0x2f540000000000000001,0x1d040159c0002,0x3d648,0x0,0x3cd40,0xd45a1499c5310edd0bc8,0x6d56d2c4aa8ee8280002,0x85880000000000000001,0x3466c000000000003,0x8a240db9686491b80000,0x3,0xa7e1c3280000]
def triH10 : Array (Array Nat) := #[triH10Page0,triH10Page1,triH10Page2,triH10Page3,triH10Page4,triH10Page5,triH10Page6,triH10Page7,triH10Page8,triH10Page9,triH10Page10,triH10Page11,triH10Page12,triH10Page13,triH10Page14,triH10Page15,triH10Page16,triH10Page17,triH10Page18,triH10Page19,triH10Page20,triH10Page21,triH10Page22,triH10Page23,triH10Page24,triH10Page25,triH10Page26,triH10Page27,triH10Page28,triH10Page29,triH10Page30,triH10Page31,triH10Page32,triH10Page33,triH10Page34,triH10Page35,triH10Page36,triH10Page37,triH10Page38]
def triD11 : Array (Array Nat) := #[#[0x1fc10,0x1fc20,0x1fc30,0x1fc32,0x1fc40,0x1fc43,0x1fd10,0x1fd20,0x1fd30,0x1fd32,0x1fd40,0x1fd43,0x1fd50,0x1fd52,0x1fd53,0x1fe10,0x1fe20,0x1fe30,0x1fe32,0x1fe40,0x1fe43,0x1fe50,0x1fe52,0x1fe53,0x1ff20,0x1ff30,0x1ff32,0x1ff40,0x7030100600800147,0x8038140803800187,0x7030140600800107,0x8038180a03800107],#[0x38180a048000c6,0x38180a048000c6,0x1407028100600030408,0x90301408038001c7,0x1607028100600030408,0xb0301408038001c7,0x1807028100600030408,0x160703014080c01c008,0x9038180a04018007,0x301408030001c6,0x1c0b038180a03020008,0xa038140803800187,0x38140803800186,0xb038140803800187,0x16060281006000383c8,0xc038140803800187,0xc038180a03800107,0x38140803000186,0x8038180a04018007,0x38180a03000106,0x12060281006000383c8,0x9038180a03800107,0x38180a03800106,0x9038180a048000c7]]
private def triH11Page0 : Array Nat := #[0x10000050101001202,0x1001001200000001102,0x2002101100001000001,0x1061800000000,0x11321420110001000,0x7314111001020010301,0x1201000102000001100,0x171100100100,0x14900000000000000000,0xd500000000000,0x0,0x0,0x0,0x10e14e740000000000,0xe88f8000000000000000,0xec,0x0,0x4290,0x2f08c8ddec0,0x3975b0a68a7000000,0x153f0000000,0x0,0x175900,0x2ad7000,0x0,0x0,0x28632c0b8f2000000,0x0,0x1939000000000000000,0x2c02000000000,0x0,0x8e640000003c720000]
private def triH11Page1 : Array Nat := #[0xba24000000000000000,0x0,0xa900000000000925c000,0x9,0x400000000000002d6900,0x7b9,0xa24400000000000000,0xc12000000000000,0x0,0x11000000000000000000,0xc,0x1098b3f00,0xc6218510000000000,0x0,0x21700,0xfa340000000000000000,0x0,0x82c0,0x21097440000000000000,0x0,0xc000000000000000000,0x2c33000000000014,0x3cf40000000000000,0x0,0x0,0x0,0x2864000,0x72c40000000,0x10f0ab4000000000000,0x0,0x0,0x3173165c0000]
private def triH11Page2 : Array Nat := #[0x53ac000000000000,0x3d520003528000,0x55400000000000000,0x3b1c000000000000000,0xd0e00000003473000000,0xd00c0000000000,0xf800005384ea00000000,0xd7145800003,0xc6280000000000000,0x313400000000000000,0x4b640,0xa510000000000,0x5a88000,0x752000000000000,0xee3000000000,0x4c884d10000000000,0x810000000ed080000000,0x300000000001f8605a35,0xc2f40000000000000077,0xb710000a8f,0x0,0x0,0x2cbb000,0x0,0xa5d00,0xe5740000003c77000000,0x0,0x0,0x0,0xc27,0x33416a10,0xe0000000000000000000]
private def triH11Page3 : Array Nat := #[0x172,0x0,0x0,0xf39c00000034c500,0x74a8000000,0x26c500000000000,0x0,0x3ec90000000000000,0x38fc00000e2000399c,0x20a20,0x221e0000000000000000,0xc2503b20950000000000,0x249c00000000000001,0x3899000000000000,0x815c000000000,0x0,0x2c54a000000000000000,0xe8000000000000e,0x0,0x0,0x2217000000000000,0x1847000000,0x93d00000000000000,0x0,0x0,0x75d00000000000000000,0x0,0x60001f310000000bde00,0x25fc0000000c7,0x91b00000068506,0x0,0xd37c00000]
private def triH11Page4 : Array Nat := #[0x0,0xf2c00000860000,0x2adc00000000,0x0,0x3127940003f77ede8000,0x71800000000000b,0x0,0x30460000000000,0x0,0x2c84000000000000,0x0,0x3b69,0x70000000000000024040,0x1b9800000005685392c3,0x0,0xa6400000000,0x0,0x0,0x346100000000003297,0xbbd0b000000000000000,0xd3,0xa61c0000000000000,0x67c,0x0,0x0,0x14f6000000000038ed,0x0,0x231600,0x0,0xb558,0x80000000000390ca2d00,0x357000000000002ef]
private def triH11Page5 : Array Nat := #[0xa700000001d049c20000,0x94000000000000000004,0x251b0000000043c000e5,0x2b68000847,0xe664,0x0,0x445c00,0x0,0x3d98000000000000000,0xa535d3540004253c5d00,0xa4c,0x9614,0x50000000000000000000,0x38e,0x0,0x3845000000043a00000,0x26d10000000000000000,0x16990000000523,0x2400000000003d6b0000,0x2b,0xb5b2b23bc80000000000,0x2fc00000000000000000,0xd8000000000000000002,0x81a35054b1d000000000,0xc9f00008be32e,0xf404000000389b0000,0x28c000000000000000,0x28c0000000000000,0xc274000,0x0,0x577d0000d41000000000,0x48]
private def triH11Page6 : Array Nat := #[0xf5c87600000,0x0,0x51d400019c4000000000,0x30935122151,0x2ce8e000073900000000,0x4a,0x0,0xbec00000000000000,0x0,0x0,0x6000000000000000000,0x0,0x32c2000000000,0x0,0x0,0xb3168000000052d00000,0x8d,0x352e00000000000000,0x1f8f0,0x441000000000,0x0,0x105900000000000,0x30f780bc0,0x0,0x0,0x119000000000000000,0x20160001f4a60d400000,0x48000000000000000000,0x14ca00000000002,0xaa2950cd000336688f40,0x717ad000001d4d15dc17,0x2e38000]
private def triH11Page7 : Array Nat := #[0xb0000000000000000000,0xabba0dd72,0x2d200000000000000,0x8080001cad0000,0x13700000,0x565400,0xae100000000000,0x6c000000000000024110,0xe6,0x99100010670000000000,0x1,0x0,0xa22000,0x376c0000000,0x6a2000000000000,0x3e5c0001c9800000,0xd2b00000000000000000,0x43000000000038d90003,0xe000000000024c000004,0x86ba6300000002d7,0x5b200000000000,0x387d00000000,0x0,0x0,0x23d150000c028000f690,0x1c13000000063694,0x61e80000001852000000,0x0,0x8560,0x44f8000000000000,0xc60000010c4000000,0x910000c6d00000000000]
private def triH11Page8 : Array Nat := #[0xe000000000000000002a,0xd108000d5600000000d8,0x1538,0x9b3000000000000,0x8e30000000000000000,0x0,0x64459c00000000000000,0x15,0xe1577300000000000000,0x0,0x0,0x36c40000000000000000,0x0,0x13821c00000000000000,0x11635,0x6e080000000000000000,0x4280000000000eb00000,0x1e54000d,0xc0000000000000000000,0x88a00000000003907723,0x70000000000000000000,0xd0000000409c000ebd63,0x8,0x1cd0000b33f41c,0x1d7c00000000003c090,0x35a20000000000000000,0x0,0x8000396d00000000000,0x1aca5,0x0,0x18620000000,0x41400000]
private def triH11Page9 : Array Nat := #[0x0,0x92400000000000000000,0xa1e157100008060001,0x37480000000000000000,0x192,0x9100000,0x5515ecb3800000000000,0xbaf4000fa,0x74400000000000000000,0x39540000000731d,0xe05c000000000000000,0x401da94000000000,0xae28000,0xb226ee600000000,0x464c0000517d5300,0x340f0000000f57,0x960000000f3580000000,0xb618000000000000029,0xdc48000000000,0x8a8c000,0xc000000000000000000,0xc00000000d06b900000d,0xc5f4000316,0x0,0xa000000004bc00070840,0x3cf,0x133630a00000000000,0x0,0x900000000,0xf000000000000000000,0xf20800000000000000,0x70000000000000000000]
private def triH11Page10 : Array Nat := #[0xf20400000000000003c3,0xd9c000000000001fd870,0x8e40f642,0xd0d0000000000000,0x6ad40000000000000,0x24af00000000000,0xc0000000000074d00000,0x70f4d3,0xb3fe04f0000000,0x25400,0x119d0000000000000000,0xa8000,0x9980000000000702c,0x0,0x8bb40000000000000000,0xc080000,0x2e93c0780000,0x3d6000,0x40e8000000,0x0,0xd38000000000,0x26858a7400,0xa3900000000000,0x18de00000000,0x0,0x15b000,0x0,0xeaa00000,0xe8080000000000f09000,0x0,0xd49400000000000,0x4e30000000000000]
private def triH11Page11 : Array Nat := #[0x34ab604,0x0,0x2498000000000000,0xa0e40000000000000000,0x94f00000000000000,0x1ad6000000000000000,0x3f4b0000000000000000,0x2256000,0x0,0x0,0x2d40000000000000000,0x2892,0x60000000000000000000,0xfa,0x0,0x0,0x33c400000000,0x0,0x0,0x2cb30,0x91a0000000000000,0x0,0x356678f8,0x4414000000000000000,0x2e9f14b000,0xcfb4c64e840000000000,0x48000c6366e0439b8d4e,0xd0d800018830002984d4,0xf7600000000000000c3b,0x1d2498000000018b0003,0x3f910000000c3cf9,0x0]
private def triH11Page12 : Array Nat := #[0x0,0x780000000000d55c0000,0x5d,0x0,0x3d3b0000000b52c,0xbbc3e07b6a7bef6fb600,0x234c000003,0xb678000,0x314600000004b7c0000,0x0,0x0,0xd0c000000000000000,0x13300000,0x0,0x0,0xcbeacb00000000,0x0,0x87100039610000000000,0x830800000000004abd,0xe053d2200000,0xaa1c71f0000000000000,0xaa000038bf589b2df315,0x7,0x5b450000000000000000,0xeb2b6cd00024b95ba,0x1f400002e83b194,0x0,0x24a0000000,0xb740000000,0xc2c800000000000,0x1d3a0000000000000000,0x54300000000000000000]
private def triH11Page13 : Array Nat := #[0x269a0002,0x4ae40,0x0,0x5038b330000000,0x3c79000000000000000,0x91100,0x1393000,0x0,0x2074000000000000000,0x0,0x0,0x0,0x1b325cd4000000000000,0x0,0x0,0x0,0x8a0000,0x0,0x0,0xc00050b8000c57c00000,0xb14,0x0,0x0,0x16a6a34c000000000,0x60df5200000000000000,0x3b9c00000000006,0xc40811a00,0x0,0x0,0x4a2800000000,0xb32c0000000000000000,0x0]
private def triH11Page14 : Array Nat := #[0x75e00000,0x0,0x0,0x0,0x6258000000000000000,0x278100024ae000000,0x0,0x3e1b000381b0000b9c0,0x6a90000000000000000,0x0,0x0,0x0,0x0,0xa5240000000000,0x0,0x5300003d6000000,0xe17c0000000000000,0x41308d200000000000,0x20002019000000000000,0x12d0000398,0x37460000000,0x28b8000000000000000,0x3aa70000000363c00000,0xc4e00000000000000000,0xa2a800006480000003,0xcba00,0x4c100000000000000000,0x9088000,0x0,0xb2a4000000000000,0x0,0x0]
private def triH11Page15 : Array Nat := #[0xe3d400000000,0x0,0x296a,0x0,0x356400000,0x100581b8000000,0x62000000000000000000,0x3338a3a6d,0x107c00000032a0000000,0x7102c24000bbe8000,0x2ae18af000000039a00,0x0,0x0,0x4b0000000000000031a8,0x24d800000018,0xd4c4000000000,0x1963,0x382bb4d1a7042980000,0x0,0x0,0xd1a40000000,0x5284000000000000000,0x0,0x22f48e812810e0000000,0x20b651bec0de,0xd1d000000,0xaad9b500000000000000,0x490000000a6500000000,0xb,0x11f000,0x4a62c100000000000000,0xc]
private def triH11Page16 : Array Nat := #[0x0,0x0,0x16b0c0b4,0x0,0xd47800,0x14fb00000000000000,0x3a9200000000,0x1450000000000000,0x0,0x193000000000000,0x50001c490000000d4540,0x177,0x89e00000000000000,0xe40007268000000211f0,0x873c0001a65000000003,0x50d000256e000216fb0c,0x38940000001,0x0,0x0,0x0,0xe35000000000000000,0x0,0x0,0x0,0x9de40000003c2a00000,0x14072508000000000,0x0,0x14000000000000000000,0xc6652,0x236d000,0xaca800000000000000,0x0]
private def triH11Page17 : Array Nat := #[0x61fa95a0000000000000,0x30c0000000000d338000,0x95ec0009d8e0c92,0x45d8b72000000000,0xd030001d18fe356d2000,0x25e794763300003a86,0x290f800000000005d380,0x6e,0x3cb00001728,0xf8000000000000000000,0x34c119,0xfc0000000000000,0x9a000000000000000000,0x2d,0x0,0x3f40000000000bbf4000]
def triH11 : Array (Array Nat) := #[triH11Page0,triH11Page1,triH11Page2,triH11Page3,triH11Page4,triH11Page5,triH11Page6,triH11Page7,triH11Page8,triH11Page9,triH11Page10,triH11Page11,triH11Page12,triH11Page13,triH11Page14,triH11Page15,triH11Page16,triH11Page17]
def triD12 : Array (Array Nat) := #[#[0x3f,0x1]]
def triH12 : Array (Array Nat) := #[#[0x1d20013102a,0x34b001856e80d0000000,0x4ea457400031a55bc900,0x46421c375cc0034e78ea,0x31b000000018200000d4,0x16c00000b51b0003185d,0x32158c0000000be60600,0x40059e8f002f53054e71,0x98a002920000000190c6,0xb68cec9700c0000000d8,0x92000cc8b15beccfb]]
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
  | 6 => (18,6,0,0,0,0,0,triGet triD6)
  | 7 => (242,5,0,0,0,0,0,triGet triD7)
  | 8 => (1375,4,0,0,0,0,0,triGet triD8)
  | 9 => (1762,3,0,0,0,0,0,triGet triD9)
  | 10 => (421,2,0,0,0,0,0,triGet triD10)
  | 11 => (28,1,0,0,0,0,0,triGet triD11)
  | 12 => (1,0,0,0,0,0,0,triGet triD12)
  | _ => emptyPacking
def triI : Nat → Nat → Option (Nat × Nat)
  | 7 => triLookup 4 31 5 10 5 1 (triGet triH7)
  | 8 => triLookup 65 419 6 13 8 1 (triGet triH8)
  | 9 => triLookup 383 3833 5 16 11 1 (triGet triH9)
  | 10 => triLookup 602 6029 5 16 11 1 (triGet triH10)
  | 11 => triLookup 155 3163 4 14 9 1 (triGet triH11)
  | 12 => triLookup 12 83 4 10 5 1 (triGet triH12)
  | _ => fun _ => none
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
