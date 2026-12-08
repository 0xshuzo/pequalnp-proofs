import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_10968.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_10968
open PEqualNP.CircuitLowerBounds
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

def inputs : List Sig := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]
def graph : Sig := 0xfffffffffffffffefffffffffffffffefffffffffffefffcfffffffffffafff0fffffffeffffffeefffffefeffffeeeefffefffcffeeffccfefefcfcaaaa0000
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 4) || (x 1 && x 5) || (x 2 && x 5) || (x 1 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 4 && x 7) || (x 2 && x 8) || (x 3 && x 8) || (x 5 && x 8)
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
def varsX (m : Nat) : List Sig := if m<512 then vars m else vars m ++ [typeWord (m/512-1)]
def vertex (m j : Nat) := if m.testBit j then inputs.getD j zero else zero
def graphGoal (m : Nat) : Sig :=
  let x := vertex m
  (x 0 &&& x 4) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 4 &&& x 7) ||| (x 2 &&& x 8) ||| (x 3 &&& x 8) ||| (x 5 &&& x 8)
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
  | 0 => 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
  | 1 => 0x1000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
  | 2 => 0x100000000000000010000000000000000000000000000000000000000000000010000000000000001
  | 3 => 0x10000000000000000000000000000000000000000000000000000000000000001
  | 4 => 0x1000000000000000100000000000000010000000000000001
  | 5 => 0x100000000000000000000000000000001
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

def supportPairs (t : Nat) (mask : Nat) : List (Sig × Row × Row) :=
  (selected mask).map fun (i,a) =>
    let r := if t/81==2 && i==t/9 % 9 then 1 <<< (t % 9) else if t/81==2 && i==t % 9 then 1 <<< (t/9 % 9) else 0
    (a,Fin.ofNat 512 r,Fin.ofNat 512 (r ||| (1 <<< i)))

def graphPairs (m hints : Nat) : List (Sig × Row × Row) :=
  (selected m).map fun (i,a) =>
    let r := 1 <<< ((hints >>> (4*i)) &&& 15)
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


abbrev Bits := BitVec 62
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 62 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 62 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 62 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 62 → Row) (x : Decor) := x.2 = pairSig r s x.1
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

def asRow (cols : Nat → Bits) (i : Fin 62) : Row :=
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
theorem asRow_bit (cols : Nat → Bits) (i : Fin 62) (j : Fin 9) :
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
  (x 0 &&& x 4) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 4 &&& x 7) ||| (x 2 &&& x 8) ||| (x 3 &&& x 8) ||| (x 5 &&& x 8)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 62) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 62) :
    bit (asRow v i) (graphGoal m) = (liftGoal m v).getLsbD i.val := by
  have pos (j : Nat) (hj : j<9) : (vertex m j).getLsbD (asRow v i).val = ((if m.testBit j then v j else 0) : Bits).getLsbD i.val := bit_vertex m v i ⟨j,hj⟩
  simp only [bit,graphGoal,liftGoal,BitVec.getLsbD_and,BitVec.getLsbD_or]
  simp only [pos 0 (by decide),pos 1 (by decide),pos 2 (by decide),pos 3 (by decide),pos 4 (by decide),pos 5 (by decide),pos 6 (by decide),pos 7 (by decide),pos 8 (by decide)]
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
    if (rs ||| column d z.2) != BitVec.allOnes 62 then true else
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
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 62) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 62 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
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
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 62) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 62) (hq : chartSamples m q = 0) :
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
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 62) &&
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
def lanePlace (v : Nat) (upper : Nat) := 2^63*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^63 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<63 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<63 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<63 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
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
def fullMarks (r packed : Nat) := ((packed+r) >>> 62) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (63*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^63)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 63*(i+1)-63=63*i := by omega
      have ge : ¬63*(i+1)<63 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 62 = (a==BitVec.allOnes 62) := by
  by_cases h : a=BitVec.allOnes 62
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^62-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^62 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (63*i) =
      (f xs[i]==BitVec.allOnes 62) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^63*u+x+(2^63*v+1)=2^63*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^63 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬63*(i+1)+62<63 := by omega
      have di : 63*(i+1)+62-63=63*i+62 := by omega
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
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 63) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (63*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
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
      apply ih (mask:=mask >>> 63) (i:=i) (by simpa using hi) _ ok.2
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
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 62 then true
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
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 62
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

def neighbor10968 (i : Fin 9) : Nat := [4, 5, 5, 6, 0, 1, 1, 0, 2].getD i.val 0
def absentRow10968 (i : Fin 9) : Row := Fin.ofNat 512 (1 <<< neighbor10968 i)
def presentRow10968 (i : Fin 9) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< neighbor10968 i))

set_option maxHeartbeats 1000000 in
theorem requiredInputs :
    (∀ i : Fin 9, bit (absentRow10968 i) graph ≠ bit (presentRow10968 i) graph) ∧
    (∀ i j : Fin 9, i ≠ j →
      bit (absentRow10968 i) (inputs.getD j.val zero) =
      bit (presentRow10968 i) (inputs.getD j.val zero)) := by decide +kernel


theorem twoRoots (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : PEqualNP.MetaComplexity.circuitFun 9 C = edge) (small : C.size ≤ 14) :
    ∃ (u : Bool) (k : Nat), k ≤ (if u then 13 else 14) ∧ Live u graph k inputs.toFinset := by
  have goalEq : (execute C.gates inputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (table_eval C legal C.output r).trans ((congrFun computes (sample r)).trans (edge_table r).symm)
  have len : C.gates.length ≤ 14 := small
  have mode : ∃ u : Bool, (u=false → ∀ g ∈ C.gates, isNot g=false) ∧ C.gates.countP (fun g => !isNot g) ≤ (if u then 13 else 14) := by
    by_cases hn : ∀ g ∈ C.gates, isNot g=false
    · refine ⟨false,fun _ => hn,?_⟩
      have := List.countP_le_length (p:=fun g => !isNot g) (l:=C.gates)
      simp only [Bool.false_eq_true,ite_false]
      omega
    · refine ⟨true,by simp,?_⟩
      push Not at hn
      obtain ⟨g,hg,hx⟩ := hn
      have lt : C.gates.countP (fun g => !isNot g) < C.gates.length := by
        rcases Nat.lt_or_ge (C.gates.countP (fun g => !isNot g)) C.gates.length with h | h
        · exact h
        · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
          simp only [Bool.not_eq_true'] at eq
          exact absurd eq hx
      simp only [ite_true]
      omega
  obtain ⟨u,mono,count⟩ := mode

  have out := get_rep (u:=u) (execute C.gates inputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates inputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : inputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ inputs) : ∃ i : Fin 9, inputs.getD i.val zero = a := by
    rw [←input_list] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = inputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run inputs (inputs.getD i.val zero) sub (absentRow10968 i) (presentRow10968 i)
        (requiredInputs.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply requiredInputs.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨u,k,hk.trans count,eq ▸ run⟩

theorem directSplit
    (m : ∀ k, k ≤ 14 → ¬Live false graph k inputs.toFinset)
    (s : ∀ k, k ≤ 13 → ¬Live true graph k inputs.toFinset) :
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 9 edge 14 := by
  rintro ⟨C,legal,small,computes⟩
  obtain ⟨mode,k,hk,run⟩ := twoRoots C legal (funext computes) small
  cases mode
  · exact m k hk run
  · exact s k hk run
def g145Y : Array (Bits × Bits) := #[(0x33cf3cf3cf3cf3cf,0x1145145145145145),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x3cf3cf3cf3cf3cf3,0x2492492492492492),(0x0,0x0),(0x0,0x0),(0xf3cf3cf3cf3cf3c,0xa28a28a28a28a28),(0x0,0x0)]
def g145C : List ColumnInfo := []
def g145A : List (List Nat) := [[],[116],[64],[64,112],[112,64],[112]]
def g145D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g145L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g145D3)
  | _ => emptyPacking
def g145I (_ _ : Nat) : Option (Nat × Nat) := none
def g145 : Forest := ⟨145,3,fun i => g145Y[i]?.getD (0,0),g145C,g145A,g145L,g145I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g145P3_0 : block g145 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g145B3 : block g145 3 0 1=true := g145P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g145T : checkedTables g145 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g145 0 0 0 = true)
  · exact (rfl : block g145 1 0 0 = true)
  · exact (rfl : block g145 2 0 0 = true)
  · exact g145B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g145G : graphValid g145 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS145 : Lower true (varsX 145) (graphGoal 145) 4 := lower_forest (g:=g145) (i:=0) (hints:=4) (before_sound [] baseKnown) g145G g145T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS145 := extendKnown [] 4 [(145,[]),(292,[32,16,84,135])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS145 : Known true KS145 := extend_ok (m:=145) baseKnown lowS145 (by decide +kernel)
def g102Y : Array (Bits × Bits) := #[(0x0,0x0),(0x3df7df7df7df7df7,0xd34d34d34d34d34),(0x269a69a69a69a69a,0x269a69a69a69a69a),(0x0,0x0),(0x0,0x0),(0x1a69a69a69a69a69,0x1041041041041041),(0x279e79e79e79e79e,0x228a28a28a28a28a),(0x0,0x0),(0x0,0x0)]
def g102C : List ColumnInfo := []
def g102A : List (List Nat) := [[],[81,98]]
def g102D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g102L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g102D3)
  | _ => emptyPacking
def g102I (_ _ : Nat) : Option (Nat × Nat) := none
def g102 : Forest := ⟨102,3,fun i => g102Y[i]?.getD (0,0),g102C,g102A,g102L,g102I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102P3_0 : block g102 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g102B3 : block g102 3 0 1=true := g102P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102T : checkedTables g102 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g102 0 0 0 = true)
  · exact (rfl : block g102 1 0 0 = true)
  · exact (rfl : block g102 2 0 0 = true)
  · exact g102B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g102G : graphValid g102 (boundsBefore KS145) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS102 : Lower true (varsX 102) (graphGoal 102) 4 := lower_forest (g:=g102) (i:=0) (hints:=17827152) (before_sound KS145 VS145) g102G g102T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS102 := extendKnown KS145 4 [(102,[]),(163,[32,117,101]),(178,[66,50,117,101]),(195,[32,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS102 : Known true KS102 := extend_ok (m:=102) VS145 lowS102 (by decide +kernel)
def g147Y : Array (Bits × Bits) := #[(0x31e3c78f1e3c78f1,0x20c183060c183060),(0x32e5cb972e5cb972,0x30e1c3870e1c3870),(0x0,0x0),(0x0,0x0),(0x3c78f1e3c78f1e3c,0x183060c183060c18),(0x0,0x0),(0x0,0x0),(0xf9f3e7cf9f3e7cf,0x70e1c3870e1c387),(0x0,0x0)]
def g147C : List ColumnInfo := [(2,0,145,0,4)]
def g147A : List (List Nat) := [[],[64]]
def g147D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g147L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g147D4)
  | _ => emptyPacking
def g147I (_ _ : Nat) : Option (Nat × Nat) := none
def g147 : Forest := ⟨147,4,fun i => g147Y[i]?.getD (0,0),g147C,g147A,g147L,g147I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g147P4_0 : block g147 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g147B4 : block g147 4 0 1=true := g147P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g147T : checkedTables g147 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g147 0 0 0 = true)
  · exact (rfl : block g147 1 0 0 = true)
  · exact (rfl : block g147 2 0 0 = true)
  · exact (rfl : block g147 3 0 0 = true)
  · exact g147B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g147G : graphValid g147 (boundsBefore KS102) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS147 : Lower true (varsX 147) (graphGoal 147) 5 := lower_forest (g:=g147) (i:=0) (hints:=116) (before_sound KS102 VS102) g147G g147T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS147 := extendKnown KS102 5 [(147,[]),(294,[32,132,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS147 : Known true KS147 := extend_ok (m:=147) VS102 lowS147 (by decide +kernel)
def g110Y : Array (Bits × Bits) := #[(0x0,0x0),(0x2532994ca6532994,0x120904824120904),(0x2a753a9d4ea753a9,0x2a753a9d4ea753a9),(0x1e8f47a3d1e8f47a,0xc86432190c86432),(0x0,0x0),(0x1d4ea753a9d4ea75,0x140a05028140a050),(0x32b95cae572b95ca,0x32592c964b2592c9),(0x0,0x0),(0x0,0x0)]
def g110C : List ColumnInfo := []
def g110A : List (List Nat) := [[],[50,101]]
def g110D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g110L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g110D4)
  | _ => emptyPacking
def g110I (_ _ : Nat) : Option (Nat × Nat) := none
def g110 : Forest := ⟨110,4,fun i => g110Y[i]?.getD (0,0),g110C,g110A,g110L,g110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P4_0 : block g110 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g110B4 : block g110 4 0 1=true := g110P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110T : checkedTables g110 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g110 0 0 0 = true)
  · exact (rfl : block g110 1 0 0 = true)
  · exact (rfl : block g110 2 0 0 = true)
  · exact (rfl : block g110 3 0 0 = true)
  · exact g110B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110G : graphValid g110 (boundsBefore KS147) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS110 : Lower true (varsX 110) (graphGoal 110) 5 := lower_forest (g:=g110) (i:=0) (hints:=17851728) (before_sound KS147 VS147) g110G g110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS110 := extendKnown KS147 5 [(167,[48,32,117,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS110 : Known true KS110 := extend_ok (m:=110) VS147 lowS110 (by decide +kernel)
def g179Y : Array (Bits × Bits) := #[(0x731c731c731c731,0x133413341334133),(0x2df66df66df66df6,0x5d645d645d645d6),(0x0,0x0),(0x0,0x0),(0x1d481d481d481d48,0xc480c480c480c48),(0x1af81af81af81af8,0x1a291a291a291a29),(0x0,0x0),(0x320ff20ff20ff20f,0x3200320032003200),(0x0,0x0)]
def g179C : List ColumnInfo := [(0,32,145,2,5),(32,0,147,0,5),(1,0,178,0,4),(2,32,145,0,4),(16,0,163,0,4)]
def g179A : List (List Nat) := [[],[64]]
def g179D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5bd4940
def g179D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x20120240d140ff40fd40fd20
def g179H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x60
def g179D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x18989f
def g179H6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1e45a16f9
def g179L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g179D4)
  | 5 => (3,1,3,0,0,5,0,g179D5)
  | 6 => (1,0,3,0,0,0,0,g179D6)
  | _ => emptyPacking
def g179I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g179H5
  | 6 => lookupWord 1 5 0 7 2 1 g179H6
  | _ => fun _ => none
def g179 : Forest := ⟨179,6,fun i => g179Y[i]?.getD (0,0),g179C,g179A,g179L,g179I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g179P4_0 : block g179 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g179B4 : block g179 4 0 1=true := g179P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g179P5_0 : block g179 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g179B5 : block g179 5 0 3=true := g179P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g179P6_0 : block g179 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g179B6 : block g179 6 0 1=true := g179P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g179T : checkedTables g179 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g179 0 0 0 = true)
  · exact (rfl : block g179 1 0 0 = true)
  · exact (rfl : block g179 2 0 0 = true)
  · exact (rfl : block g179 3 0 0 = true)
  · exact g179B4
  · exact g179B5
  · exact g179B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g179G : graphValid g179 (boundsBefore KS110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS179 : Lower true (varsX 179) (graphGoal 179) 7 := lower_forest (g:=g179) (i:=0) (hints:=1048660) (before_sound KS110 VS110) g179G g179T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS179 := extendKnown KS110 7 [(179,[]),(211,[101]),(358,[32,132,101,84,117]),(422,[32,132,117,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS179 : Known true KS179 := extend_ok (m:=179) VS110 lowS179 (by decide +kernel)
def g181Y : Array (Bits × Bits) := #[(0x19b0cd866c33619b,0x1b00d806c03601b),(0x0,0x0),(0x37d3be9df4efa77d,0x1692b495a4ad2569),(0x0,0x0),(0x322f917c8be45f22,0x3209904c82641320),(0x2fcd7e6bf35f9afc,0x294d4a6a53529a94),(0x0,0x0),(0xc5e62f31798bcc5,0xc46623311988cc4),(0x0,0x0)]
def g181C : List ColumnInfo := [(0,4,145,32,5)]
def g181A : List (List Nat) := [[],[116],[82],[82,116],[64],[64,112],[64,82],[64,82,112],[112,64],[112],[112,82,64],[112,82]]
def g181D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g181L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g181D5)
  | _ => emptyPacking
def g181I (_ _ : Nat) : Option (Nat × Nat) := none
def g181 : Forest := ⟨181,5,fun i => g181Y[i]?.getD (0,0),g181C,g181A,g181L,g181I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181P5_0 : block g181 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g181B5 : block g181 5 0 1=true := g181P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181T : checkedTables g181 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g181 0 0 0 = true)
  · exact (rfl : block g181 1 0 0 = true)
  · exact (rfl : block g181 2 0 0 = true)
  · exact (rfl : block g181 3 0 0 = true)
  · exact (rfl : block g181 4 0 0 = true)
  · exact g181B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181G : graphValid g181 (boundsBefore KS179) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS181 : Lower true (varsX 181) (graphGoal 181) 6 := lower_forest (g:=g181) (i:=0) (hints:=2098436) (before_sound KS179 VS179) g181G g181T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS181 := extendKnown KS179 6 [(181,[]),(309,[32,84,135]),(405,[133,101]),(421,[32,84,116,100,134]),(433,[82,50,131,99]),(436,[32,16,65,49,83,115,99,134])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS181 : Known true KS181 := extend_ok (m:=181) VS179 lowS181 (by decide +kernel)
def g227Y : Array (Bits × Bits) := #[(0x3cbe5f2f97cbe5f2,0xce673399cce6733),(0xfc7e3f1f8fc7e3f,0x9c4e271389c4e27),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x233198cc6633198c,0x2231188c46231188),(0x2c361b0d86c361b0,0x2432190c86432190),(0x32f97cbe5f2f97cb,0x32190c86432190c8),(0x0,0x0)]
def g227C : List ColumnInfo := [(32,0,195,0,4)]
def g227A : List (List Nat) := [[],[101]]
def g227D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g227L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g227D4)
  | _ => emptyPacking
def g227I (_ _ : Nat) : Option (Nat × Nat) := none
def g227 : Forest := ⟨227,4,fun i => g227Y[i]?.getD (0,0),g227C,g227A,g227L,g227I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P4_0 : block g227 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g227B4 : block g227 4 0 1=true := g227P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227T : checkedTables g227 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g227 0 0 0 = true)
  · exact (rfl : block g227 1 0 0 = true)
  · exact (rfl : block g227 2 0 0 = true)
  · exact (rfl : block g227 3 0 0 = true)
  · exact g227B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227G : graphValid g227 (boundsBefore KS181) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS227 : Lower true (varsX 227) (graphGoal 227) 5 := lower_forest (g:=g227) (i:=0) (hints:=17825879) (before_sound KS181 VS181) g227G g227T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS227 := extendKnown KS181 5 [(227,[]),(230,[32,101,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS227 : Known true KS227 := extend_ok (m:=227) VS181 lowS227 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[(0x151d51d51d51d51d,0x1515515515515515),(0x1e61e61e61e61e61,0x460460460460460),(0x298e98e98e98e98e,0x280e80e80e80e80e),(0x0,0x0),(0xaf8af8af8af8af8,0xae8ae8ae8ae8ae8),(0x23c63c63c63c63c6,0x380380380380380),(0x1cbdcbdcbdcbdcbd,0x189d89d89d89d89d),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(0,1,102,16,5)]
def g119A : List (List Nat) := [[],[81,98],[64],[64,81,98]]
def g119D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g119L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g119D5)
  | _ => emptyPacking
def g119I (_ _ : Nat) : Option (Nat × Nat) := none
def g119 : Forest := ⟨119,5,fun i => g119Y[i]?.getD (0,0),g119C,g119A,g119L,g119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P5_0 : block g119 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B5 : block g119 5 0 1=true := g119P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119T : checkedTables g119 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g119 0 0 0 = true)
  · exact (rfl : block g119 1 0 0 = true)
  · exact (rfl : block g119 2 0 0 = true)
  · exact (rfl : block g119 3 0 0 = true)
  · exact (rfl : block g119 4 0 0 = true)
  · exact g119B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore KS227) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS119 : Lower true (varsX 119) (graphGoal 119) 6 := lower_forest (g:=g119) (i:=0) (hints:=17827156) (before_sound KS227 VS227) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS119 := extendKnown KS227 6 [(119,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS119 : Known true KS119 := extend_ok (m:=119) VS227 lowS119 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[(0x230eb18758c3ac61,0x106a0835041a820),(0x256612b3095984a,0x246012300918048),(0x79783cbc1e5e0f2,0x716038b01c580e2),(0x0,0x0),(0x1aea4d7526ba935d,0x12c8496424b21259),(0x3dc1fee0ff707fb8,0x3881fc40fe207f10),(0x0,0x0),(0x3c351e1a8f0d4786,0x2c3116188b0c4586),(0x0,0x0)]
def g183C : List ColumnInfo := [(4,0,179,0,7)]
def g183A : List (List Nat) := [[],[64]]
def g183D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g183L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g183D7)
  | _ => emptyPacking
def g183I (_ _ : Nat) : Option (Nat × Nat) := none
def g183 : Forest := ⟨183,7,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_0 : block g183 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 1=true := g183P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183T : checkedTables g183 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g183 0 0 0 = true)
  · exact (rfl : block g183 1 0 0 = true)
  · exact (rfl : block g183 2 0 0 = true)
  · exact (rfl : block g183 3 0 0 = true)
  · exact (rfl : block g183 4 0 0 = true)
  · exact (rfl : block g183 5 0 0 = true)
  · exact (rfl : block g183 6 0 0 = true)
  · exact g183B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183G : graphValid g183 (boundsBefore KS119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS183 : Lower true (varsX 183) (graphGoal 183) 8 := lower_forest (g:=g183) (i:=0) (hints:=1049940) (before_sound KS119 VS119) g183G g183T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS183 := extendKnown KS119 8 [(183,[]),(423,[32,132,117,100]),(435,[130,50,99]),(438,[32,64,48,131,117,99])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS183 : Known true KS183 := extend_ok (m:=183) VS119 lowS183 (by decide +kernel)
def g231Y : Array (Bits × Bits) := #[(0x19cd339a6734ce69,0x8cd119a23344668),(0x2c83d907b20f641e,0xc0198033006600c),(0x16f4ade95bd2b7a5,0x16d0ada15b42b685),(0x0,0x0),(0x0,0x0),(0x2b3e567cacf959f2,0x212e425c84b90972),(0x10f3a1e743ce879d,0x10f221e443c88791),(0x176a2ed45da8bb51,0x132226444c889911),(0x0,0x0)]
def g231C : List ColumnInfo := [(1,0,230,0,5),(4,0,227,0,5),(64,0,167,0,5),(32,4,195,0,4),(128,1,102,0,4)]
def g231A : List (List Nat) := [[],[32,117]]
def g231D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1be41
def g231D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x222317f
def g231H6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc0
def g231L : Nat → Packing
  | 5 => (1,1,3,0,0,0,0,g231D5)
  | 6 => (1,0,3,0,0,0,0,g231D6)
  | _ => emptyPacking
def g231I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g231H6
  | _ => fun _ => none
def g231 : Forest := ⟨231,6,fun i => g231Y[i]?.getD (0,0),g231C,g231A,g231L,g231I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P5_0 : block g231 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B5 : block g231 5 0 1=true := g231P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_0 : block g231 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B6 : block g231 6 0 1=true := g231P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231T : checkedTables g231 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g231 0 0 0 = true)
  · exact (rfl : block g231 1 0 0 = true)
  · exact (rfl : block g231 2 0 0 = true)
  · exact (rfl : block g231 3 0 0 = true)
  · exact (rfl : block g231 4 0 0 = true)
  · exact g231B5
  · exact g231B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231G : graphValid g231 (boundsBefore KS183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS231 : Lower true (varsX 231) (graphGoal 231) 7 := lower_forest (g:=g231) (i:=0) (hints:=17827159) (before_sound KS183 VS183) g231G g231T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS231 := extendKnown KS183 7 [(231,[]),(246,[32,64,48,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS231 : Known true KS231 := extend_ok (m:=231) VS183 lowS231 (by decide +kernel)
def g243Y : Array (Bits × Bits) := #[(0xfa43e90fa43e90f,0x7a01e807a01e807),(0x26f79bde6f79bde6,0x2e70b9c2e70b9c2),(0x0,0x0),(0x0,0x0),(0x30cec33b0cec33b0,0x204e813a04e813a0),(0x3d22f48bd22f48bd,0x3d00f403d00f403d),(0x1a586961a586961a,0x1818606181860618),(0x1919646591964659,0x1810604181060418),(0x0,0x0)]
def g243C : List ColumnInfo := [(32,0,211,0,7)]
def g243A : List (List Nat) := [[],[101],[64],[64,101]]
def g243D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g243L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g243D7)
  | _ => emptyPacking
def g243I (_ _ : Nat) : Option (Nat × Nat) := none
def g243 : Forest := ⟨243,7,fun i => g243Y[i]?.getD (0,0),g243C,g243A,g243L,g243I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g243P7_0 : block g243 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g243B7 : block g243 7 0 1=true := g243P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g243T : checkedTables g243 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g243 0 0 0 = true)
  · exact (rfl : block g243 1 0 0 = true)
  · exact (rfl : block g243 2 0 0 = true)
  · exact (rfl : block g243 3 0 0 = true)
  · exact (rfl : block g243 4 0 0 = true)
  · exact (rfl : block g243 5 0 0 = true)
  · exact (rfl : block g243 6 0 0 = true)
  · exact g243B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g243G : graphValid g243 (boundsBefore KS231) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS243 : Lower true (varsX 243) (graphGoal 243) 8 := lower_forest (g:=g243) (i:=0) (hints:=17825876) (before_sound KS231 VS231) g243G g243T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS243 := extendKnown KS231 8 [(243,[]),(486,[32,132,101,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS243 : Known true KS243 := extend_ok (m:=243) VS231 lowS243 (by decide +kernel)
def g311Y : Array (Bits × Bits) := #[(0x213fe13fe13fe13f,0x2127612761276127),(0x3dd83dd83dd83dd8,0x34d834d834d834d8),(0x3616361636163616,0x3014301430143014),(0x0,0x0),(0x3ef8fef8fef8fef8,0x1ed89ed89ed89ed8),(0xbc5cbc5cbc5cbc5,0xb01cb01cb01cb01),(0x0,0x0),(0x0,0x0),(0x14ab14ab14ab14ab,0x4aa04aa04aa04aa)]
def g311C : List ColumnInfo := [(0,1,294,16,6)]
def g311A : List (List Nat) := [[],[130],[64],[64,130]]
def g311D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def g311L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,g311D6)
  | _ => emptyPacking
def g311I (_ _ : Nat) : Option (Nat × Nat) := none
def g311 : Forest := ⟨311,6,fun i => g311Y[i]?.getD (0,0),g311C,g311A,g311L,g311I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g311P6_0 : block g311 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g311B6 : block g311 6 0 1=true := g311P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g311T : checkedTables g311 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g311 0 0 0 = true)
  · exact (rfl : block g311 1 0 0 = true)
  · exact (rfl : block g311 2 0 0 = true)
  · exact (rfl : block g311 3 0 0 = true)
  · exact (rfl : block g311 4 0 0 = true)
  · exact (rfl : block g311 5 0 0 = true)
  · exact g311B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g311G : graphValid g311 (boundsBefore KS243) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS311 : Lower true (varsX 311) (graphGoal 311) 7 := lower_forest (g:=g311) (i:=0) (hints:=8590984532) (before_sound KS243 VS243) g311G g311T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS311 := extendKnown KS243 7 [(311,[]),(407,[32,132,117,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS311 : Known true KS311 := extend_ok (m:=311) VS243 lowS311 (by decide +kernel)
def g437Y : Array (Bits × Bits) := #[(0x1398dd398dd398dd,0x300dc300dc300dc),(0x0,0x0),(0x2d30e2d30e2d30e2,0xd3040d3040d3040),(0x0,0x0),(0x3e610be610be610b,0x3821038210382103),(0x32eb432eb432eb4,0x20cb420cb420cb4),(0x0,0x0),(0x4df704df704df70,0x4de204de204de20),(0x28c7068c7068c706,0x20c3020c3020c302)]
def g437C : List ColumnInfo := [(0,1,292,144,6),(0,4,145,288,6),(0,16,292,129,6),(0,32,145,260,6),(0,128,292,17,6),(1,0,436,0,6),(4,0,433,0,6),(16,0,421,0,6),(32,0,405,0,6),(128,0,309,0,6)]
def g437A : List (List Nat) := [[],[133],[116],[116,133],[82],[82,130],[82,116],[82,116,130],[130,82],[130],[130,116,82],[130,116],[32,84,135],[32,84,116,132],[32,132,84,117],[32,132,117],[32,64,80,135],[32,64,80,112,128],[32,64,128,80,117],[32,64,128,117],[32,112,84,64,132],[32,112,84,128],[32,112,132,80],[32,112,132,84,80],[64],[64,133],[64,112],[64,112,133],[64,82],[64,82,130],[64,82,112],[64,82,112,130],[64,130,82],[64,130],[64,130,112,82],[64,130,112],[80,32,66,135],[80,32,66,116,132],[80,32,132,66,114],[80,32,132,114],[80,66,135],[80,66,112,128],[80,66,130,114],[80,66,130,112,32],[80,114,66,132],[80,114,66,64,128],[80,114,132],[80,114,132,64],[112,64],[112,64,133],[112],[112,133],[112,82,64],[112,82,64,130],[112,82],[112,82,130],[112,130,64,82],[112,130,64],[112,130,82],[112,130],[128,32,66,84,117],[128,32,66,117],[128,32,84,114],[128,32,84,116,66],[128,66,80,117],[128,66,117],[128,66,82,32,114],[128,66,82,114],[128,114,66,80,84],[128,114,66,84],[128,114,84,64],[128,114,84]]
def g437D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x94837261502bf
def g437L : Nat → Packing
  | 8 => (1,0,4,0,0,0,0,g437D8)
  | _ => emptyPacking
def g437I (_ _ : Nat) : Option (Nat × Nat) := none
def g437 : Forest := ⟨437,8,fun i => g437Y[i]?.getD (0,0),g437C,g437A,g437L,g437I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g437P8_0 : block g437 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g437B8 : block g437 8 0 1=true := g437P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g437T : checkedTables g437 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g437 0 0 0 = true)
  · exact (rfl : block g437 1 0 0 = true)
  · exact (rfl : block g437 2 0 0 = true)
  · exact (rfl : block g437 3 0 0 = true)
  · exact (rfl : block g437 4 0 0 = true)
  · exact (rfl : block g437 5 0 0 = true)
  · exact (rfl : block g437 6 0 0 = true)
  · exact (rfl : block g437 7 0 0 = true)
  · exact g437B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g437G : graphValid g437 (boundsBefore KS311) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS437 : Lower true (varsX 437) (graphGoal 437) 9 := lower_forest (g:=g437) (i:=0) (hints:=8592033028) (before_sound KS311 VS311) g437G g437T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS437 := extendKnown KS311 9 [(437,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS437 : Known true KS437 := extend_ok (m:=437) VS311 lowS437 (by decide +kernel)
def g247Y : Array (Bits × Bits) := #[(0x2bd261dabd261dab,0x22d020da2d020da2),(0x277d4c9277d4c927,0x2561489256148925),(0x355e92e755e92e75,0x355e82a355e82a35),(0x0,0x0),(0x39a5422f9a5422f9,0x1925420592542059),(0x1a00b55da00b55da,0xa00354ca00354ca),(0x1895bfa9895bfa98,0x1894b729894b7298),(0x46ab72046ab7204,0xa952000a95200),(0x0,0x0)]
def g247C : List ColumnInfo := [(4,0,243,0,8),(64,0,183,0,8),(0,64,181,2,7),(1,0,246,0,7),(16,0,231,0,7),(32,4,211,0,7),(0,1,102,144,6),(0,16,102,129,6),(2,0,181,0,6),(2,64,181,0,6),(128,0,119,0,6),(1,16,102,128,5),(17,0,230,0,5),(128,1,102,16,5),(128,16,102,1,5),(129,16,102,0,4)]
def g247A : List (List Nat) := [[],[64]]
def g247D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3097d8794760d5f7394560
def g247D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x20428c20a48c28c1d4808dc31d44c139e303c02feb8ec1df94760efca2b077e514c2bebb4a377dcd60
def g247H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x37e
def g247D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x73106155524106e8b6a91d0282e838d544907181aaf1c718558d182ba552d1a61735351a93454485b895e86310f83400ffd87fd61ffd83fd60ff4c3fd10df5977e51
def g247H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x85c30000001b3c0000d091e20000008400000000
def g247D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x12862a37f
def g247H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x15c038c0001580000000000000001b2280000000000000000000000000000000000000000035790000000000001c800008000004403f4000002
def g247L : Nat → Packing
  | 6 => (2,3,4,0,0,3,0,g247D6)
  | 7 => (6,2,4,0,0,7,0,g247D7)
  | 8 => (8,1,4,0,0,9,0,g247D8)
  | 9 => (1,0,4,0,0,0,0,g247D9)
  | _ => emptyPacking
def g247I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 5 1 0 g247H7
  | 8 => lookupWord 2 23 0 8 3 1 g247H8
  | 9 => lookupWord 2 59 1 8 3 1 g247H9
  | _ => fun _ => none
def g247 : Forest := ⟨247,9,fun i => g247Y[i]?.getD (0,0),g247C,g247A,g247L,g247I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P6_0 : block g247 6 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B6 : block g247 6 0 2=true := g247P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P7_0 : block g247 7 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P7_2 : block g247 7 2 4=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B7 : block g247 7 0 6=true := (@block_merge g247 7 0 2 4 g247P7_0 g247P7_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_0 : block g247 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_2 : block g247 8 2 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B8 : block g247 8 0 8=true := (@block_merge g247 8 0 2 6 g247P8_0 g247P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P9_0 : block g247 9 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B9 : block g247 9 0 1=true := g247P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247T : checkedTables g247 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g247 0 0 0 = true)
  · exact (rfl : block g247 1 0 0 = true)
  · exact (rfl : block g247 2 0 0 = true)
  · exact (rfl : block g247 3 0 0 = true)
  · exact (rfl : block g247 4 0 0 = true)
  · exact (rfl : block g247 5 0 0 = true)
  · exact g247B6
  · exact g247B7
  · exact g247B8
  · exact g247B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247G : graphValid g247 (boundsBefore KS437) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS247 : Lower true (varsX 247) (graphGoal 247) 10 := lower_forest (g:=g247) (i:=0) (hints:=17827156) (before_sound KS437 VS437) g247G g247T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS247 := extendKnown KS437 10 [(247,[]),(487,[32,132,117]),(499,[130,50]),(502,[32,64,48,131,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS247 : Known true KS247 := extend_ok (m:=247) VS437 lowS247 (by decide +kernel)
def g375Y : Array (Bits × Bits) := #[(0x31bdc3c6f70f1bdc,0x31b843c6e10f1b84),(0x7ccee1f33b87cce,0x5ccaa1732a85cca),(0x37c292df0a4b7c29,0x26c2829b0a0a6c28),(0x0,0x0),(0x8ff9c23fe708ff9,0x8479c211e708479),(0x281171a045c68117,0x11510045440115),(0x1e330e78cc39e330,0x1a330468cc11a330),(0x0,0x0),(0x19660d6598359660,0x19240c6490319240)]
def g375C : List ColumnInfo := [(0,1,358,16,8)]
def g375A : List (List Nat) := [[],[130],[64],[64,130]]
def g375D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xff
def g375L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g375D8)
  | _ => emptyPacking
def g375I (_ _ : Nat) : Option (Nat × Nat) := none
def g375 : Forest := ⟨375,8,fun i => g375Y[i]?.getD (0,0),g375C,g375A,g375L,g375I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g375P8_0 : block g375 8 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g375B8 : block g375 8 0 1=true := g375P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g375T : checkedTables g375 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g375 0 0 0 = true)
  · exact (rfl : block g375 1 0 0 = true)
  · exact (rfl : block g375 2 0 0 = true)
  · exact (rfl : block g375 3 0 0 = true)
  · exact (rfl : block g375 4 0 0 = true)
  · exact (rfl : block g375 5 0 0 = true)
  · exact (rfl : block g375 6 0 0 = true)
  · exact (rfl : block g375 7 0 0 = true)
  · exact g375B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g375G : graphValid g375 (boundsBefore KS247) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS375 : Lower true (varsX 375) (graphGoal 375) 9 := lower_forest (g:=g375) (i:=0) (hints:=8607761748) (before_sound KS247 VS247) g375G g375T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS375 := extendKnown KS247 9 [(375,[]),(471,[32,132,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS375 : Known true KS375 := extend_ok (m:=375) VS247 lowS375 (by decide +kernel)
def g439Y : Array (Bits × Bits) := #[(0x228b90ba4bc51721,0x2283121a48450624),(0xb3a913a8816752,0xa2a11228814542),(0x2466a6567148cd4c,0x440ad166108815a),(0x0,0x0),(0x92ce08ca89259c1,0x82ce180a09059c3),(0x3b4d775986769aee,0x390d52c982721aa5),(0x0,0x0),(0x15d05865772ba0b0,0x15500c65172aa018),(0x1eb200221cbd6400,0x2b200201c856400)]
def g439C : List ColumnInfo := [(2,0,437,0,9),(1,0,438,0,8),(4,0,435,0,8),(16,0,423,0,8),(256,0,183,0,8),(0,1,294,144,7),(0,4,147,288,7),(0,16,294,129,7),(0,32,145,262,7),(0,128,292,19,7),(0,256,147,36,7),(17,0,422,0,7),(32,0,407,0,7),(128,0,311,0,7),(260,0,179,0,7),(1,128,292,18,6),(2,32,145,260,6),(4,32,145,258,6),(16,128,292,3,6),(32,4,147,256,6),(32,256,147,4,6),(36,0,147,0,5)]
def g439A : List (List Nat) := [[],[130],[32,132,117],[32,64,128,117],[64],[64,130],[128,32,66,117],[128,66,117]]
def g439D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x637e1b7350950
def g439D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xa2069a902a2a60ac580ddf73d0950ddf7350950dd77348550
def g439H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd0
def g439D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x22823c28844343450428c921a2825530d32548888934b8a44c95222224d2e2904b00f22212203c888243eec1045a4c65d2ab3692c5200ffe85a87ff42543fea12a1fd48750fea42a873f54952fbb8aa977dcd50
def g439H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5000000000000006156004900f0001200
def g439D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1422501e98c2289407a230e2a86d702639851035d01a59061440d74049641a7a901698c6c8a1f01688e69301c5a631d5a61d8a710869270e4420c003fe54ff553fc54ffd43fd50ffd03fd40ff483f521
def g439H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x62c0021c0000000000b18000001ee10000061a00001218000068c22c6c00448a2001c0c0fc0
def g439D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x72c01ff
def g439H10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2e2800000a9400000000000007c240b6230180000148e43207b22f8972765486d8c000000018c40000000000000000800a8800000e500021200000000000000ea20000000000000000082000000000000000002270440200000000049c00
def g439L : Nat → Packing
  | 6 => (1,4,5,0,0,0,0,g439D6)
  | 7 => (3,3,5,0,0,6,0,g439D7)
  | 8 => (8,2,5,0,0,9,0,g439D8)
  | 9 => (9,1,5,0,0,9,0,g439D9)
  | 10 => (1,0,5,0,0,0,0,g439D10)
  | _ => emptyPacking
def g439I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g439H7
  | 8 => lookupWord 1 17 0 8 2 2 g439H8
  | 9 => lookupWord 3 29 3 10 3 3 g439H9
  | 10 => lookupWord 6 67 4 11 4 3 g439H10
  | _ => fun _ => none
def g439 : Forest := ⟨439,10,fun i => g439Y[i]?.getD (0,0),g439C,g439A,g439L,g439I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P6_0 : block g439 6 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g439B6 : block g439 6 0 1=true := g439P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P7_0 : block g439 7 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P7_1 : block g439 7 1 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g439B7 : block g439 7 0 3=true := (@block_merge g439 7 0 1 2 g439P7_0 g439P7_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P8_0 : block g439 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P8_3 : block g439 8 3 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P8_5 : block g439 8 5 3=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g439B8 : block g439 8 0 8=true := (@block_merge g439 8 0 3 5 g439P8_0 (@block_merge g439 8 3 2 3 g439P8_3 g439P8_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P9_0 : block g439 9 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P9_1 : block g439 9 1 8=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g439B9 : block g439 9 0 9=true := (@block_merge g439 9 0 1 8 g439P9_0 g439P9_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439P10_0 : block g439 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g439B10 : block g439 10 0 1=true := g439P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439T : checkedTables g439 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g439 0 0 0 = true)
  · exact (rfl : block g439 1 0 0 = true)
  · exact (rfl : block g439 2 0 0 = true)
  · exact (rfl : block g439 3 0 0 = true)
  · exact (rfl : block g439 4 0 0 = true)
  · exact (rfl : block g439 5 0 0 = true)
  · exact g439B6
  · exact g439B7
  · exact g439B8
  · exact g439B9
  · exact g439B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g439G : graphValid g439 (boundsBefore KS375) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS439 : Lower true (varsX 439) (graphGoal 439) 11 := lower_forest (g:=g439) (i:=0) (hints:=8590984532) (before_sound KS375 VS375) g439G g439T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS439 := extendKnown KS375 11 [(439,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS439 : Known true KS439 := extend_ok (m:=439) VS375 lowS439 (by decide +kernel)
def g503Y : Array (Bits × Bits) := #[(0x3c8e602a9883d529,0x48e000a10935529),(0x30ed55074061354,0xb0cd440540c0144),(0x873c8655782885,0x10872c82541c0884),(0x0,0x0),(0x3f64cc3808010a02,0x3b20cc30092c0202),(0x1718ab3267df5a3,0x2070003120e1b023),(0x9b0d08e802126a,0x930908abf2162a),(0x24120c5b080c83a,0x412085a2408890),(0x2b0930d0b020544,0x200930c0b020540)]
def g503C : List ColumnInfo := [(64,0,439,0,11),(0,64,437,2,10),(1,0,502,0,10),(4,0,499,0,10),(16,0,487,0,10),(256,0,247,0,10),(0,1,358,144,9),(0,4,211,288,9),(0,16,358,129,9),(0,256,211,36,9),(2,0,437,0,9),(2,64,437,0,9),(32,0,471,0,9),(128,0,375,0,9),(1,16,358,128,8),(4,256,211,32,8),(17,0,486,0,8),(32,4,211,256,8),(32,256,211,4,8),(128,1,358,16,8),(128,16,358,1,8),(260,0,243,0,8),(32,64,405,2,7),(36,0,211,0,7),(36,256,211,0,7),(64,32,145,262,7),(64,128,292,19,7),(128,64,309,2,7),(129,0,358,0,7),(129,16,358,0,7),(192,0,311,0,7),(288,4,211,0,7),(3,64,436,0,6),(34,64,405,0,6),(65,128,292,18,6),(66,1,292,144,6),(66,32,145,260,6),(66,128,292,17,6),(80,128,292,3,6),(320,32,145,6,6),(67,128,292,16,5),(322,32,145,4,5)]
def g503A : List (List Nat) := [[],[130],[32,132,117],[32,64,128,117],[64],[64,130],[128,32,66,117],[128,66,117]]
def g503D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc31aed4f07a14a2b0695fa7e0d4294560
def g503D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2206ec30e419002e13820ac39042b141e0b860b820693547c00e935282c6ac9278684e3e1a00cdf6634294760cf7e0d91d09609df6a74294560ed7e0f4294560ed7e0d42945609df6a74294530b5fe9d4294530c77e5f8350960cd76538394560
def g503H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x113
def g503D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x8e02c18008986071d87828090444861b09822090038061b08c3c11053886192e8762e118782430f8220900218615878248618461e088290c30ac561e092086143d11a451a8acb4d53c88651a86c0a2a51974f201ac9644261106c170096c3689787c361706d2e20642d8ec112b1a65329545a0a229f4349f028e524e8bc0a3d6050b61f0b830ce1304d2c712b265d268f45a1d011093a5d309a2d0ea5c044545274b20a382e0643262e089590c989c4e06389251c5e4c7e270b27c3c8e509427202c538922e22541b01c229f10a91245c4480b70da7c2a954614262033c2a985aa8524514480cf0aa6164514aa851202d52e2f12a3c3e154d15540c9616e270aa7c5e1948a35445158029948a2541490472994b142d3f8b4e455505e2b4a9c8aaa0bc5a060b89c3a9236a38e2594194371787c4c712b041b2786c0693461113658fc5e1a21274a17898e2524926911a8e27f27026124fe43238a2be1f20b9f81dddc15a959c98256c95914c541d3091d10e0fa8e70d38c00a5c8dc8107446785ac42c2d01bc0f00037fe84c0ec1f7f4294760bfec8e84b07dfd0a51583efa8528ac17fd91d0930fbeb94a2987dfd0a514c3efa8528a61f3d659d164f9eb2ae8b26fd48581d82efb2928ec1bdf83d0960defc1a84b05df652515837bf07a0ac1bdf8350560affcba84985df652514c2bff2ea12217749161564d3fc36c8aa69fe19645526ff2cc24a337d9899251d9ec24c928cdf6616494767b08b24a337d9819251bb6c90c928edb612329476db08994a337f98553609becc4a3b06d7553835836bf0728ac137d9894740
def g503H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2a60018924afa8000c080000080f420001809020000070653000000403044000001940000000000000000282000c4600000000001f9800000f0a0000000013
def g503D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x8a29290e050717113e39320b02351cf87478683434024c48e824b8d5236160d150c870310654a3946092e34e4a848241c54f43c0864c9d2d16110e0b02191e756091c87474483434084828e4b5293361209150d47014a192e74a4382c0559051931d31291609053d0f02411e4cb454382c09047935821251d150e090132412e4ca82454352c051904b93245427031239162d464c94320c5c4c04f8e4c8b47932c5e15150f03113e3a2e4d44b010013121114241c6b03130a4e5048452c91ac400c293c391944b272830170a4e513ca4743c294931f241868671703130f0a4e4a46512ccc0131211144b1914014c444a2d5071a80c4c2535412118b2702392e51485241a44c25352548a5124691007094f0d4550a494353528a51541b1303094d5048462c8c28b53541211241c64170f014f0a4a462c98a1a07040300c253c592c391548b1938670907014c484550849c2c553c31112548b19263303153d3a2d50744c0c5924e8b541e063a19493ca0604010051c38e0d248227286615030d4b123946092e34b190c09070600c5c3c48e4b2232360807170f123a18a098605848e52824f2520661611030e09471239492e4cc868482c5c3259d1f031238484c452c784828e924a93911e1238492c464c619c0c5c3c4928e91134b2866170f124a3a452a4c9c382405251904b93220b170e412a4c6c0c58fc48e13114b2226160e0b12392a4e449c0c5c3c4528e51138b244c1f0048505c5c38053c292c41a91540b2d023f16392e506848e114b94154b1713085b0c65442894fc54e8a54157d3a29504cbc5c308c0131a39d160875423207cfd07bd3cf1dbce9872137d1b4cd4867532b18bcc085e52e5165caf855d29b147c9f04d125b124c8e84492070f9c7803a11c10d9c67830d16d0acc52025d11f087c4001e50dd064c2e0155099042c1c80cd04f020c0d8045017006c000fff42d83ffd0760ffd41d83ffd0960ffd42583ffd0560ffd41583ff5c930fff424c3ff50930fff414c3ff50530ffd72443ffd0910ffd42442ff61a64bfd81993df61564fbe74593ef5d164bff81592ff60464f7f64553df59154fed714cbdf99251f7d64947df19251bfd86d07ef59341bff86506ff61941fbe64507ef59141fee32507fb4c941efd76d82ff61360f7d54d82ff60760f7e51d83bf5d960f7d54583df94560bfd81d03df94740f7d54502ffe0540f7e51503df55130f7e514c2ffe0520f7e51482ffe1110bed82192dfe1954f6d548cbdb55132b7d84947db8ca51f6d32946f7e0d60
def g503H10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xa091864001b1600029698188890000002cc3a9e0006a4d00748e40fa466c28e13e02ba94c36000a51a89000140150c0002c4381e0000002b478a200020568cb891c2be68800065db311870c2d00ad4ee193c01606206e843412a08c0bb88e00861d508886b00f20b901103d045e0e04b80030b18a00001978c4a000e100000722000011c48610884c088002c007
def g503D11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x34065c4844c9148044a3404544851491387008944868a06049928050890446880d02242166091a203218112145250cc911668c121c30197161c41c0a00d3420297161868074814080c41c4a01322499052e2c38848711804cb052e2c3804098e281828a3e20e804c8943048705022c388385932c045890e112222c896122981d00a0f2c21f1d00a0d1624384285840efdc0b3c5b69e91e1f73485b4908ce12016414800ffcc9ff593fe327ff41ffa83ffd83feb07ff40ffa81ff4c3fe907fd10efaa9fb8cbf69977e51
def g503H11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x938000a04ec48000000000000203c0000000000000000000000000000000000000000000000000000000000000000000040180000006070007a400000000000000000000000000000000000000000008349c92ec4000000000000240800000000000000000000000000000000102843342c000000080b4220000002c6e000000000000000000010a40000000000003e6ec11000000087000078bb22c000000000000000000000034e000000000000034e80000003e54000000c13000000000000000000000000000000000000000000000000021d785b42a00000000000000000000002d1a00000000000000000000000000000000000286ce00000000000000000000000000000000000001c30b3a80032200000000000000000e5300000006a00000000000f4900002bf820000a06000000000010f8000000000000000000000000048040000000000000000000000000000000000000000000005109008001e3b00000008380000000000000000664800000000000000018780000004880000f15c1700000018180000000000000000000000182d000000000000000000000018230000000000000841800000000000000000008395d7b0f4000000000000000000000000000000000000002c34000000000000000000000000000000000000000000f07000000081b00000bc000828000000000000000000000000000004e34000000000000000000099da2c000000000069e400140b0000000000000a87800000000009e000000000000000000000000000000000000d0400000000000000000000000000000000126f00000000000000000000000000000000296900f0000000000000000000000000000000000000000000002cf400000000000000000000000000000d138000000000153800000141361880027610ba0007a5400000000060cba260000000000000000738000000000000000000006330000000000000000000000000000000034920000000000000000000287400000000000000000000000000000000000000000000000000000000000000ee80006354150000000000000000000150d512d6400000000000003829e24000000000000000000000000000000000000000000000000000000000000000000000000000000000000396a0000000000c0d00d00000000002b100000000000000000003cfa00000010ac00000000000000000000000000000000d520000000000e0b80000014121490000000000000000050c4400000040
def g503D12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xb1440c2006ff
def g503H12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x72b00043b0af688d34b240b2824769852000001010003caf8e00000764000002a4d8d00000003cead159135a8002160008100034fca800000412000004d560ce000044800043e01800000000000000004208618535e99c14800a0a420100
def g503L : Nat → Packing
  | 7 => (2,5,6,0,0,3,0,g503D7)
  | 8 => (9,4,6,0,0,8,0,g503D8)
  | 9 => (38,3,6,0,0,12,0,g503D9)
  | 10 => (62,2,6,0,0,13,0,g503D10)
  | 11 => (16,1,6,0,0,11,0,g503D11)
  | 12 => (1,0,6,0,0,0,0,g503D12)
  | _ => emptyPacking
def g503I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 1 3 0 5 1 0 g503H8
  | 9 => lookupWord 4 47 2 11 4 3 g503H9
  | 10 => lookupWord 15 79 7 13 6 3 g503H10
  | 11 => lookupWord 27 557 2 13 6 3 g503H11
  | 12 => lookupWord 9 67 4 11 4 3 g503H12
  | _ => fun _ => none
def g503 : Forest := ⟨503,12,fun i => g503Y[i]?.getD (0,0),g503C,g503A,g503L,g503I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P7_0 : block g503 7 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g503B7 : block g503 7 0 2=true := g503P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P8_0 : block g503 8 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P8_2 : block g503 8 2 7=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g503B8 : block g503 8 0 9=true := (@block_merge g503 8 0 2 7 g503P8_0 g503P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P9_0 : block g503 9 0 17=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P9_17 : block g503 9 17 12=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P9_29 : block g503 9 29 9=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g503B9 : block g503 9 0 38=true := (@block_merge g503 9 0 17 21 g503P9_0 (@block_merge g503 9 17 12 9 g503P9_17 g503P9_29))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P10_0 : block g503 10 0 8=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P10_8 : block g503 10 8 39=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P10_47 : block g503 10 47 15=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g503B10 : block g503 10 0 62=true := (@block_merge g503 10 0 8 54 g503P10_0 (@block_merge g503 10 8 39 15 g503P10_8 g503P10_47))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P11_0 : block g503 11 0 4=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P11_4 : block g503 11 4 12=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g503B11 : block g503 11 0 16=true := (@block_merge g503 11 0 4 12 g503P11_0 g503P11_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503P12_0 : block g503 12 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g503B12 : block g503 12 0 1=true := g503P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503T : checkedTables g503 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g503 0 0 0 = true)
  · exact (rfl : block g503 1 0 0 = true)
  · exact (rfl : block g503 2 0 0 = true)
  · exact (rfl : block g503 3 0 0 = true)
  · exact (rfl : block g503 4 0 0 = true)
  · exact (rfl : block g503 5 0 0 = true)
  · exact (rfl : block g503 6 0 0 = true)
  · exact g503B7
  · exact g503B8
  · exact g503B9
  · exact g503B10
  · exact g503B11
  · exact g503B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g503G : graphValid g503 (boundsBefore KS439) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowS503 : Lower true (varsX 503) (graphGoal 503) 13 := lower_forest (g:=g503) (i:=0) (hints:=8607761748) (before_sound KS439 VS439) g503G g503T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KS503 := extendKnown KS439 13 [(503,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VS503 : Known true KS503 := extend_ok (m:=503) VS439 lowS503 (by decide +kernel)
def g511Y : Array (Bits × Bits) := #[(0x3fffffffffffffff,0x3fffffffffffffff),(0x0,0x3fffffffffffffff),(0x0,0x3fffffffffffffff),(0x0,0x3fffffffffffffff),(0x3fffffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g511C : List ColumnInfo := [(8,0,503,0,13)]
def g511A : List (List Nat) := [[],[64]]
def g511D13 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3ff
def g511L : Nat → Packing
  | 13 => (1,0,1,0,0,0,0,g511D13)
  | _ => emptyPacking
def g511I (_ _ : Nat) : Option (Nat × Nat) := none
def g511 : Forest := ⟨511,13,fun i => g511Y[i]?.getD (0,0),g511C,g511A,g511L,g511I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g511P13_0 : block g511 13 0 1=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g511B13 : block g511 13 0 1=true := g511P13_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g511T : checkedTables g511 13 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g511 0 0 0 = true)
  · exact (rfl : block g511 1 0 0 = true)
  · exact (rfl : block g511 2 0 0 = true)
  · exact (rfl : block g511 3 0 0 = true)
  · exact (rfl : block g511 4 0 0 = true)
  · exact (rfl : block g511 5 0 0 = true)
  · exact (rfl : block g511 6 0 0 = true)
  · exact (rfl : block g511 7 0 0 = true)
  · exact (rfl : block g511 8 0 0 = true)
  · exact (rfl : block g511 9 0 0 = true)
  · exact (rfl : block g511 10 0 0 = true)
  · exact (rfl : block g511 11 0 0 = true)
  · exact (rfl : block g511 12 0 0 = true)
  · exact g511B13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g511G : graphValid g511 (boundsBefore KS503) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g511R : Impossible true graph 13 inputs.toFinset := by
  rw [show graph = targetOf g511 by decide +kernel]
  exact root_index (g:=g511) (top:=13) (i:=0) (before_sound KS503 VS503) g511G g511T (by decide) (by decide +kernel)
theorem lowM145 : Lower false (varsX 145) (graphGoal 145) 4 := lower_down lowS145
def KM145 := extendKnown [] 4 [(145,[]),(292,[32,16,84,135])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM145 : Known false KM145 := extend_ok (m:=145) (known_down baseKnown) lowM145 (by decide +kernel)
theorem lowM102 : Lower false (varsX 102) (graphGoal 102) 4 := lower_down lowS102
def KM102 := extendKnown KM145 4 [(163,[32,117,101]),(166,[118]),(195,[32,117]),(202,[50,101,117]),(298,[129,33,50,99,118]),(330,[49,33,101,133,117]),(332,[49,133,117]),(354,[81,98,50,67,132,116]),(360,[49,82,66,132,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM102 : Known false KM102 := extend_ok (m:=102) VM145 lowM102 (by decide +kernel)
theorem lowM147 : Lower false (varsX 147) (graphGoal 147) 5 := lower_down lowS147
def KM147 := extendKnown KM102 5 [(147,[]),(300,[32,49,84,135])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM147 : Known false KM147 := extend_ok (m:=147) VM102 lowM147 (by decide +kernel)
theorem lowM110 : Lower false (varsX 110) (graphGoal 110) 5 := lower_down lowS110
def KM110 := extendKnown KM147 5 [(334,[49,33,101,133,117]),(419,[32,131,67,117,101,100]),(426,[81,50,114,66,129,97]),(458,[97,114,131,66,81,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM110 : Known false KM110 := extend_ok (m:=110) VM147 lowM110 (by decide +kernel)
theorem lowM179 : Lower false (varsX 179) (graphGoal 179) 7 := lower_down lowS179
def KM179 := extendKnown KM110 7 [(179,[]),(211,[101]),(358,[32,132,101,84,117]),(364,[32,49,84,100,135]),(422,[32,132,117,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM179 : Known false KM179 := extend_ok (m:=179) VM110 lowM179 (by decide +kernel)
theorem lowM181 : Lower false (varsX 181) (graphGoal 181) 6 := lower_down lowS181
def KM181 := extendKnown KM179 6 [(217,[50,101]),(409,[50,133,101]),(433,[82,50,131,99])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM181 : Known false KM181 := extend_ok (m:=181) VM179 lowM181 (by decide +kernel)
theorem lowM227 : Lower false (varsX 227) (graphGoal 227) 5 := lower_down lowS227
def KM227 := extendKnown KM181 5 [(230,[32,101,117]),(234,[48,32,118]),(482,[128,32,50,67,101,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM227 : Known false KM227 := extend_ok (m:=227) VM181 lowM227 (by decide +kernel)
def mo302Y : Array (Bits × Bits) := #[(0x0,0x0),(0x303030303030303,0x39b9b9b9b9b9b9b9),(0xc0c0c0c0c0c0c0c,0x1111111111111111),(0x3030303030303030,0x1757575757575757),(0x0,0x0),(0x7c7c7c7c7c7c7c7,0x646464646464646),(0x0,0x0),(0x0,0x0),(0x38f8f8f8f8f8f8f8,0x28a8a8a8a8a8a8a8)]
def mo302C : List ColumnInfo := [(2,0,300,0,5)]
def mo302A : List (List Nat) := [[],[49,133]]
def mo302D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def mo302L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,mo302D5)
  | _ => emptyPacking
def mo302I (_ _ : Nat) : Option (Nat × Nat) := none
def mo302 : Forest := ⟨1326,5,fun i => mo302Y[i]?.getD (0,0),mo302C,mo302A,mo302L,mo302I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo302P5_0 : block mo302 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo302B5 : block mo302 5 0 1=true := mo302P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo302T : checkedTables mo302 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo302 0 0 0 = true)
  · exact (rfl : block mo302 1 0 0 = true)
  · exact (rfl : block mo302 2 0 0 = true)
  · exact (rfl : block mo302 3 0 0 = true)
  · exact (rfl : block mo302 4 0 0 = true)
  · exact mo302B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo302G : graphValid mo302 (boundsBefore KM227) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM302 : Lower false (varsX 302) (graphGoal 302) 6 := lower_forest (g:=mo302) (i:=0) (hints:=8591017296) (before_sound KM227 VM227) mo302G mo302T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM302 := extendKnown KM227 6 [(302,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM302 : Known false KM302 := extend_ok (m:=302) VM227 lowM302 (by decide +kernel)
def mo362Y : Array (Bits × Bits) := #[(0x0,0x0),(0xf007803c01e00f,0x29554aaa5552aa95),(0x0,0x0),(0x3f01f80fc07e03f0,0x1b30d986cc3661b3),(0x0,0x0),(0x3e01f00f807c03,0x1622b11588ac4562),(0x7c03e01f00f807c,0x48a245122891448),(0x0,0x0),(0x380fc07e03f01f80,0x20cd066833419a0c)]
def mo362C : List ColumnInfo := [(2,0,360,0,4),(8,0,354,0,4),(32,0,330,0,4),(64,0,298,0,4)]
def mo362A : List (List Nat) := [[],[131,101],[49,133],[49,81,97,129],[81,134],[81,99,129,49],[97,83],[97,131,81,83],[129,49,83,101],[129,99]]
def mo362D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xc190fd20fd10
def mo362D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7209f
def mo362H6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7a170000eb0000004e000000f3a600b500000031004000004200000000
def mo362L : Nat → Packing
  | 5 => (2,1,2,0,0,4,0,mo362D5)
  | 6 => (1,0,2,0,0,0,0,mo362D6)
  | _ => emptyPacking
def mo362I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 29 0 8 1 3 mo362H6
  | _ => fun _ => none
def mo362 : Forest := ⟨1386,6,fun i => mo362Y[i]?.getD (0,0),mo362C,mo362A,mo362L,mo362I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo362P5_0 : block mo362 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo362B5 : block mo362 5 0 2=true := mo362P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo362P6_0 : block mo362 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo362B6 : block mo362 6 0 1=true := mo362P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo362T : checkedTables mo362 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo362 0 0 0 = true)
  · exact (rfl : block mo362 1 0 0 = true)
  · exact (rfl : block mo362 2 0 0 = true)
  · exact (rfl : block mo362 3 0 0 = true)
  · exact (rfl : block mo362 4 0 0 = true)
  · exact mo362B5
  · exact mo362B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo362G : graphValid mo362 (boundsBefore KM302) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM362 : Lower false (varsX 362) (graphGoal 362) 7 := lower_forest (g:=mo362) (i:=0) (hints:=12902752336) (before_sound KM302 VM302) mo362G mo362T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM362 := extendKnown KM302 7 [(362,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM362 : Known false KM362 := extend_ok (m:=362) VM302 lowM362 (by decide +kernel)
theorem lowM119 : Lower false (varsX 119) (graphGoal 119) 6 := lower_down lowS119
def KM119 := extendKnown KM362 6 [(315,[129,33,50,99,118]),(461,[49,116,133]),(476,[64,49,16,113,133]),(489,[49,82,116,130,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM119 : Known false KM119 := extend_ok (m:=119) VM362 lowM119 (by decide +kernel)
theorem lowM183 : Lower false (varsX 183) (graphGoal 183) 8 := lower_down lowS183
def KM183 := extendKnown KM119 8 [(183,[]),(219,[50,101]),(435,[130,50,99])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM183 : Known false KM183 := extend_ok (m:=183) VM119 lowM183 (by decide +kernel)
theorem lowM231 : Lower false (varsX 231) (graphGoal 231) 7 := lower_down lowS231
def KM231 := extendKnown KM183 7 [(235,[50,101]),(238,[32,48,101,117]),(483,[130,50,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM231 : Known false KM231 := extend_ok (m:=231) VM183 lowM231 (by decide +kernel)
theorem lowM243 : Lower false (varsX 243) (graphGoal 243) 8 := lower_down lowS243
def KM243 := extendKnown KM231 8 [(243,[]),(486,[32,132,101,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM243 : Known false KM243 := extend_ok (m:=243) VM231 lowM243 (by decide +kernel)
theorem lowM311 : Lower false (varsX 311) (graphGoal 311) 7 := lower_down lowS311
def KM311 := extendKnown KM243 7 [(411,[48,32,132,117,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM311 : Known false KM311 := extend_ok (m:=311) VM243 lowM311 (by decide +kernel)
def mo366Y : Array (Bits × Bits) := #[(0x0,0x0),(0x3003c7003c7003c7,0x12a1452a1452a145),(0xe0380e0380e038,0x1068d1068d1068d1),(0x31c0031c0031c00,0x31244b1244b1244b),(0x0,0x0),(0x3c003fc003fc003f,0x25142a5142a5142a),(0x1fc001fc001fc0,0xc5ab0c5ab0c5ab0),(0x0,0x0),(0xfe000fe000fe000,0xa8304a8304a8304)]
def mo366C : List ColumnInfo := [(2,0,364,0,7),(4,0,362,0,7),(8,0,358,0,7),(0,64,292,10,6),(64,0,302,0,6),(32,0,334,0,5)]
def mo366A : List (List Nat) := [[],[49,133]]
def mo366D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x30bd58453be58053
def mo366D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x43a8916a60d45d03faa7fc53
def mo366H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2e000439
def mo366D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x468817f
def mo366H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1c02
def mo366L : Nat → Packing
  | 6 => (2,2,3,0,0,3,0,mo366D6)
  | 7 => (2,1,3,0,0,5,0,mo366D7)
  | 8 => (1,0,3,0,0,0,0,mo366D8)
  | _ => emptyPacking
def mo366I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 5 0 6 1 1 mo366H7
  | 8 => lookupWord 1 3 0 5 1 0 mo366H8
  | _ => fun _ => none
def mo366 : Forest := ⟨1390,8,fun i => mo366Y[i]?.getD (0,0),mo366C,mo366A,mo366L,mo366I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo366P6_0 : block mo366 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo366B6 : block mo366 6 0 2=true := mo366P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo366P7_0 : block mo366 7 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo366B7 : block mo366 7 0 2=true := mo366P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo366P8_0 : block mo366 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo366B8 : block mo366 8 0 1=true := mo366P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo366T : checkedTables mo366 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo366 0 0 0 = true)
  · exact (rfl : block mo366 1 0 0 = true)
  · exact (rfl : block mo366 2 0 0 = true)
  · exact (rfl : block mo366 3 0 0 = true)
  · exact (rfl : block mo366 4 0 0 = true)
  · exact (rfl : block mo366 5 0 0 = true)
  · exact mo366B6
  · exact mo366B7
  · exact mo366B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo366G : graphValid mo366 (boundsBefore KM311) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM366 : Lower false (varsX 366) (graphGoal 366) 9 := lower_forest (g:=mo366) (i:=0) (hints:=8607786320) (before_sound KM311 VM311) mo366G mo366T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM366 := extendKnown KM311 9 [(366,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM366 : Known false KM366 := extend_ok (m:=366) VM311 lowM366 (by decide +kernel)
def mo413Y : Array (Bits × Bits) := #[(0x3001e003c007800f,0x1229245248a49149),(0x0,0x0),(0xf801f003e007c0,0x111aa235446a88d5),(0xf001e003c007800,0x111aa235446a88d5),(0x3006600cc0198033,0x25424a8495092a12),(0x0,0x0),(0x0,0x0),(0x7800f001e003c,0x8949129225244a4),(0xff81ff03fe07fc0,0x2ee55dcabb95772a)]
def mo413C : List ColumnInfo := [(0,256,145,12,6)]
def mo413A : List (List Nat) := [[],[116],[50],[50,116],[64],[64,112],[64,50],[64,50,112],[112,64],[112],[112,50,64],[112,50]]
def mo413D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def mo413L : Nat → Packing
  | 6 => (1,0,1,0,0,0,0,mo413D6)
  | _ => emptyPacking
def mo413I (_ _ : Nat) : Option (Nat × Nat) := none
def mo413 : Forest := ⟨1437,6,fun i => mo413Y[i]?.getD (0,0),mo413C,mo413A,mo413L,mo413I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo413P6_0 : block mo413 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo413B6 : block mo413 6 0 1=true := mo413P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo413T : checkedTables mo413 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo413 0 0 0 = true)
  · exact (rfl : block mo413 1 0 0 = true)
  · exact (rfl : block mo413 2 0 0 = true)
  · exact (rfl : block mo413 3 0 0 = true)
  · exact (rfl : block mo413 4 0 0 = true)
  · exact (rfl : block mo413 5 0 0 = true)
  · exact mo413B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo413G : graphValid mo413 (boundsBefore KM366) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM413 : Lower false (varsX 413) (graphGoal 413) 7 := lower_forest (g:=mo413) (i:=0) (hints:=8589969412) (before_sound KM366 VM366) mo413G mo413T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM413 := extendKnown KM366 7 [(441,[50,82]),(473,[98,131,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM413 : Known false KM413 := extend_ok (m:=413) VM366 lowM413 (by decide +kernel)
def mo427Y : Array (Bits × Bits) := #[(0x3001c007001c0070,0x1b1a6c69b1a6c69b),(0xf063c18f063c18f,0x91a246891a24689),(0x0,0x0),(0x3800e003800e00,0x3748dd23748dd237),(0x0,0x0),(0xfc03f00fc03f00f,0x3640d903640d9036),(0x0,0x0),(0x3007c01f007c01f0,0x24e593964e593964),(0xf803e00f803e00,0x8b722dc8b722dc8)]
def mo427C : List ColumnInfo := [(0,1,298,128,5),(0,8,163,256,5),(1,0,426,0,5),(8,0,419,0,5)]
def mo427A : List (List Nat) := [[],[48,81,135]]
def mo427D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe413f
def mo427L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,mo427D6)
  | _ => emptyPacking
def mo427I (_ _ : Nat) : Option (Nat × Nat) := none
def mo427 : Forest := ⟨1451,6,fun i => mo427Y[i]?.getD (0,0),mo427C,mo427A,mo427L,mo427I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo427P6_0 : block mo427 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo427B6 : block mo427 6 0 1=true := mo427P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo427T : checkedTables mo427 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo427 0 0 0 = true)
  · exact (rfl : block mo427 1 0 0 = true)
  · exact (rfl : block mo427 2 0 0 = true)
  · exact (rfl : block mo427 3 0 0 = true)
  · exact (rfl : block mo427 4 0 0 = true)
  · exact (rfl : block mo427 5 0 0 = true)
  · exact mo427B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo427G : graphValid mo427 (boundsBefore KM413) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM427 : Lower false (varsX 427) (graphGoal 427) 7 := lower_forest (g:=mo427) (i:=0) (hints:=12885983319) (before_sound KM413 VM413) mo427G mo427T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM427 := extendKnown KM413 7 [(427,[]),(442,[48,81,32,66,135]),(459,[131,101]),(462,[32,49,113,101,129])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM427 : Known false KM427 := extend_ok (m:=427) VM413 lowM427 (by decide +kernel)
def mo430Y : Array (Bits × Bits) := #[(0x0,0x0),(0x7b03d81ec0f607b,0x3a91d48ea47523a9),(0x840420210108084,0x11908c8464232119),(0x3003801c00e00700,0x11f48fa47d23e91f),(0x0,0x0),(0x7c03e01f00f807,0x6403201900c806),(0x0,0x0),(0x7803c01e00f0078,0x56e2b715b8adc56),(0x380fc07e03f01f80,0x2e0b705b82dc16e0)]
def mo430C : List ColumnInfo := [(8,0,422,0,7)]
def mo430A : List (List Nat) := [[]]
def mo430D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def mo430L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,mo430D7)
  | _ => emptyPacking
def mo430I (_ _ : Nat) : Option (Nat × Nat) := none
def mo430 : Forest := ⟨1454,7,fun i => mo430Y[i]?.getD (0,0),mo430C,mo430A,mo430L,mo430I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo430P7_0 : block mo430 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo430B7 : block mo430 7 0 1=true := mo430P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo430T : checkedTables mo430 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo430 0 0 0 = true)
  · exact (rfl : block mo430 1 0 0 = true)
  · exact (rfl : block mo430 2 0 0 = true)
  · exact (rfl : block mo430 3 0 0 = true)
  · exact (rfl : block mo430 4 0 0 = true)
  · exact (rfl : block mo430 5 0 0 = true)
  · exact (rfl : block mo430 6 0 0 = true)
  · exact mo430B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo430G : graphValid mo430 (boundsBefore KM427) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM430 : Lower false (varsX 430) (graphGoal 430) 8 := lower_forest (g:=mo430) (i:=0) (hints:=8859452752) (before_sound KM427 VM427) mo430G mo430T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM430 := extendKnown KM427 8 [(430,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM430 : Known false KM430 := extend_ok (m:=430) VM427 lowM430 (by decide +kernel)
theorem lowM437 : Lower false (varsX 437) (graphGoal 437) 9 := lower_down lowS437
def KM437 := extendKnown KM430 9 [(437,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM437 : Known false KM437 := extend_ok (m:=437) VM430 lowM437 (by decide +kernel)
def mo490Y : Array (Bits × Bits) := #[(0x0,0x0),(0xe7073839c1ce0e7,0x1a32d1968cb465a3),(0x0,0x0),(0x31838c1c60e30718,0x3691b48da46d2369),(0x0,0x0),(0x1c00e007003801,0x25852c29614b0a58),(0x1e00f007803c01e,0x14c0a6053029814),(0xe007003801c00e0,0x25cd2e69734b9a5c),(0x300f807c03e01f00,0x86a43521a90d486)]
def mo490C : List ColumnInfo := [(128,0,362,0,7)]
def mo490A : List (List Nat) := [[],[131,101]]
def mo490D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7f
def mo490L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,mo490D7)
  | _ => emptyPacking
def mo490I (_ _ : Nat) : Option (Nat × Nat) := none
def mo490 : Forest := ⟨1514,7,fun i => mo490Y[i]?.getD (0,0),mo490C,mo490A,mo490L,mo490I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo490P7_0 : block mo490 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo490B7 : block mo490 7 0 1=true := mo490P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo490T : checkedTables mo490 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo490 0 0 0 = true)
  · exact (rfl : block mo490 1 0 0 = true)
  · exact (rfl : block mo490 2 0 0 = true)
  · exact (rfl : block mo490 3 0 0 = true)
  · exact (rfl : block mo490 4 0 0 = true)
  · exact (rfl : block mo490 5 0 0 = true)
  · exact (rfl : block mo490 6 0 0 = true)
  · exact mo490B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo490G : graphValid mo490 (boundsBefore KM437) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM490 : Lower false (varsX 490) (graphGoal 490) 8 := lower_forest (g:=mo490) (i:=0) (hints:=13171187792) (before_sound KM437 VM437) mo490G mo490T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM490 := extendKnown KM437 8 [(490,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM490 : Known false KM490 := extend_ok (m:=490) VM437 lowM490 (by decide +kernel)
theorem lowM247 : Lower false (varsX 247) (graphGoal 247) 10 := lower_down lowS247
def KM247 := extendKnown KM490 10 [(247,[]),(251,[50,101]),(499,[130,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM247 : Known false KM247 := extend_ok (m:=247) VM490 lowM247 (by decide +kernel)
def mo253Y : Array (Bits × Bits) := #[(0xcc0033000cc003,0x34450d11434450d),(0x0,0x0),(0x3f000fc003f000fc,0x155b5556d555b555),(0x3f000fc003f00,0x33593cd64f3593cd),(0xf0003c000f0003,0xc90a32428c90a32),(0x3f000fc003f000fc,0x2aa4aaa92aaa4aaa),(0x3f000fc003f00,0xca6c329b0ca6c32),(0x3c000f0003c000,0x302b0c0ac302b0c0),(0x0,0x0)]
def mo253C : List ColumnInfo := [(0,4,217,32,7)]
def mo253A : List (List Nat) := [[],[116],[99],[99,116],[50,101],[50,116,101],[50,82,98],[50,82,116,98],[82],[82,116],[82,99],[82,99,116],[98,50,83],[98,50,116,83],[98,83],[98,83,116],[64],[64,112],[64,99],[64,99,112],[64,50,101],[64,50,112,101],[64,50,82,98],[64,50,82,112,98],[64,82],[64,82,112],[64,82,99],[64,82,99,112],[64,98,50,83],[64,98,50,112,83],[64,98,83],[64,98,83,112],[112,64],[112],[112,99,64],[112,99],[112,50,64,101],[112,50,101],[112,50,82,64,98],[112,50,82,98],[112,82,64],[112,82],[112,82,99,64],[112,82,99],[112,98,50,64,83],[112,98,50,83],[112,98,83,64],[112,98,83]]
def mo253D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xff
def mo253L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,mo253D7)
  | _ => emptyPacking
def mo253I (_ _ : Nat) : Option (Nat × Nat) := none
def mo253 : Forest := ⟨1277,7,fun i => mo253Y[i]?.getD (0,0),mo253C,mo253A,mo253L,mo253I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo253P7_0 : block mo253 7 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo253B7 : block mo253 7 0 1=true := mo253P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo253T : checkedTables mo253 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo253 0 0 0 = true)
  · exact (rfl : block mo253 1 0 0 = true)
  · exact (rfl : block mo253 2 0 0 = true)
  · exact (rfl : block mo253 3 0 0 = true)
  · exact (rfl : block mo253 4 0 0 = true)
  · exact (rfl : block mo253 5 0 0 = true)
  · exact (rfl : block mo253 6 0 0 = true)
  · exact mo253B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo253G : graphValid mo253 (boundsBefore KM247) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM253 : Lower false (varsX 253) (graphGoal 253) 8 := lower_forest (g:=mo253) (i:=0) (hints:=52454660) (before_sound KM247 VM247) mo253G mo253T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM253 := extendKnown KM247 8 [(253,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM253 : Known false KM253 := extend_ok (m:=253) VM247 lowM253 (by decide +kernel)
theorem lowM375 : Lower false (varsX 375) (graphGoal 375) 9 := lower_down lowS375
def KM375 := extendKnown KM253 9 [(381,[49,133]),(493,[49,116,133]),(508,[64,49,16,113,133])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM375 : Known false KM375 := extend_ok (m:=375) VM253 lowM375 (by decide +kernel)
def mo379Y : Array (Bits × Bits) := #[(0xfc003f000fc003f,0x39599e56679599e5),(0x30007c001f0007c0,0x14c635318d4c6353),(0x0,0x0),(0x78001e0007800,0x31ca9c72a71ca9c7),(0xfc003f000fc003f,0x6a661a9986a661a),(0x30380c0e030380c0,0x231988c66231988c),(0x1f0007c001f00,0xa31428c50a31428),(0x0,0x0),(0x3e000f8003e000,0xc24630918c24630)]
def mo379C : List ColumnInfo := [(0,1,362,16,8)]
def mo379A : List (List Nat) := [[],[131,101],[49,133],[49,81,97,129],[81,134],[81,99,129,49],[97,83],[97,131,81,83],[129,49,83,101],[129,99],[64],[64,131,101],[64,49,133],[64,49,81,97,129],[64,81,134],[64,81,99,129,49],[64,97,83],[64,97,131,81,83],[64,129,49,83,101],[64,129,99]]
def mo379D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xff
def mo379L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,mo379D8)
  | _ => emptyPacking
def mo379I (_ _ : Nat) : Option (Nat × Nat) := none
def mo379 : Forest := ⟨1403,8,fun i => mo379Y[i]?.getD (0,0),mo379C,mo379A,mo379L,mo379I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo379P8_0 : block mo379 8 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo379B8 : block mo379 8 0 1=true := mo379P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo379T : checkedTables mo379 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo379 0 0 0 = true)
  · exact (rfl : block mo379 1 0 0 = true)
  · exact (rfl : block mo379 2 0 0 = true)
  · exact (rfl : block mo379 3 0 0 = true)
  · exact (rfl : block mo379 4 0 0 = true)
  · exact (rfl : block mo379 5 0 0 = true)
  · exact (rfl : block mo379 6 0 0 = true)
  · exact (rfl : block mo379 7 0 0 = true)
  · exact mo379B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo379G : graphValid mo379 (boundsBefore KM375) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM379 : Lower false (varsX 379) (graphGoal 379) 9 := lower_forest (g:=mo379) (i:=0) (hints:=12902752340) (before_sound KM375 VM375) mo379G mo379T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM379 := extendKnown KM375 9 [(379,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM379 : Known false KM379 := extend_ok (m:=379) VM375 lowM379 (by decide +kernel)
theorem lowM439 : Lower false (varsX 439) (graphGoal 439) 11 := lower_down lowS439
def KM439 := extendKnown KM379 11 [(439,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM439 : Known false KM439 := extend_ok (m:=439) VM379 lowM439 (by decide +kernel)
def mo443Y : Array (Bits × Bits) := #[(0x387c003c3e001e1f,0x29291454948a2a4a),(0x78000c3c00061e0,0x20e53e50729f2839),(0x0,0x0),(0x7c00003e0000,0x1f9c8d4fce46a7e7),(0x7c03003e01801f,0x2d42a016a1500b5),(0x7838003c1c001e0,0x1f18810f8c4087c6),(0x0,0x0),(0x380003fc0001fe00,0x1402c1aa0160d500),(0x3fc0001fe0000,0x206372b031b95818)]
def mo443C : List ColumnInfo := [(0,8,179,256,8),(8,0,435,0,8),(0,256,147,40,7),(1,0,442,0,7),(2,0,441,0,7),(16,0,427,0,7),(32,0,411,0,7),(256,0,179,0,7),(0,1,298,144,6),(0,16,298,129,6),(8,32,145,258,6),(128,0,315,0,6),(1,16,298,128,5),(128,1,298,16,5),(128,16,298,1,5)]
def mo443A : List (List Nat) := [[],[64]]
def mo443D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe628c51737502987310712c104ad2731223820961cc520e51834a9e6b3800ff547fd50ff4c3fd10
def mo443D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xca9464e047f
def mo443H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x14c00000000340000000b20244200000000000b00
def mo443L : Nat → Packing
  | 8 => (4,1,4,0,0,8,0,mo443D8)
  | 9 => (1,0,4,0,0,0,0,mo443D9)
  | _ => emptyPacking
def mo443I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupWord 1 23 0 7 2 1 mo443H9
  | _ => fun _ => none
def mo443 : Forest := ⟨1467,9,fun i => mo443Y[i]?.getD (0,0),mo443C,mo443A,mo443L,mo443I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo443P8_0 : block mo443 8 0 4=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo443B8 : block mo443 8 0 4=true := mo443P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo443P9_0 : block mo443 9 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo443B9 : block mo443 9 0 1=true := mo443P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo443T : checkedTables mo443 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo443 0 0 0 = true)
  · exact (rfl : block mo443 1 0 0 = true)
  · exact (rfl : block mo443 2 0 0 = true)
  · exact (rfl : block mo443 3 0 0 = true)
  · exact (rfl : block mo443 4 0 0 = true)
  · exact (rfl : block mo443 5 0 0 = true)
  · exact (rfl : block mo443 6 0 0 = true)
  · exact (rfl : block mo443 7 0 0 = true)
  · exact mo443B8
  · exact mo443B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo443G : graphValid mo443 (boundsBefore KM439) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM443 : Lower false (varsX 443) (graphGoal 443) 10 := lower_forest (g:=mo443) (i:=0) (hints:=12885983316) (before_sound KM439 VM439) mo443G mo443T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM443 := extendKnown KM439 10 [(443,[]),(475,[131,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM443 : Known false KM443 := extend_ok (m:=443) VM439 lowM443 (by decide +kernel)
def mo445Y : Array (Bits × Bits) := #[(0x1c3c00e1e0070f,0x614d430a6a18535),(0x0,0x0),(0x183c00c1e0060f0,0x2a944154a20aa51),(0x1e0000f000078000,0x22efcd177e68bbf3),(0x603c0301e0180f,0x29202b49015a480a),(0x2003c3001e1800f0,0x20468902344811a2),(0x0,0x0),(0x7c0003e0001f00,0x10cb0086580432c0),(0x3f8003fc001fe000,0x1d1032e88197440c)]
def mo445C : List ColumnInfo := [(8,0,437,0,9)]
def mo445A : List (List Nat) := [[],[116],[82],[82,116],[64],[64,112],[64,82],[64,82,112],[112,64],[112],[112,82,64],[112,82]]
def mo445D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xff
def mo445L : Nat → Packing
  | 9 => (1,0,1,0,0,0,0,mo445D9)
  | _ => emptyPacking
def mo445I (_ _ : Nat) : Option (Nat × Nat) := none
def mo445 : Forest := ⟨1469,9,fun i => mo445Y[i]?.getD (0,0),mo445C,mo445A,mo445L,mo445I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo445P9_0 : block mo445 9 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo445B9 : block mo445 9 0 1=true := mo445P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo445T : checkedTables mo445 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo445 0 0 0 = true)
  · exact (rfl : block mo445 1 0 0 = true)
  · exact (rfl : block mo445 2 0 0 = true)
  · exact (rfl : block mo445 3 0 0 = true)
  · exact (rfl : block mo445 4 0 0 = true)
  · exact (rfl : block mo445 5 0 0 = true)
  · exact (rfl : block mo445 6 0 0 = true)
  · exact (rfl : block mo445 7 0 0 = true)
  · exact (rfl : block mo445 8 0 0 = true)
  · exact mo445B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo445G : graphValid mo445 (boundsBefore KM443) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM445 : Lower false (varsX 445) (graphGoal 445) 10 := lower_forest (g:=mo445) (i:=0) (hints:=8592065796) (before_sound KM443 VM443) mo445G mo445T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM445 := extendKnown KM443 10 [(445,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM445 : Known false KM445 := extend_ok (m:=445) VM443 lowM445 (by decide +kernel)
def mo477Y : Array (Bits × Bits) := #[(0xe00c1c018380307,0x1214a24294485289),(0x0,0x0),(0x7c000f8001f000,0x368d5ed1abda357b),(0x31803e3007c600f8,0x368516d0a2da145b),(0xe0301c060380c07,0x2c290d8521b0a436),(0x0,0x0),(0x30003e0007c000f8,0x97ae92f5d25eba4),(0x3c00078000f00,0x1c250384a070940),(0x1fc003f8007f000,0x972a12e5425ca84)]
def mo477C : List ColumnInfo := [(0,1,332,144,6),(0,16,332,129,6),(1,0,476,0,6),(4,8,145,320,6),(16,0,461,0,6),(64,256,145,12,6)]
def mo477A : List (List Nat) := [[],[116],[98,131],[98,131,116],[64],[64,112],[64,98,131],[64,98,131,112],[112,64],[112],[112,98,131,64],[112,98,131]]
def mo477D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4285637f
def mo477L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,mo477D8)
  | _ => emptyPacking
def mo477I (_ _ : Nat) : Option (Nat × Nat) := none
def mo477 : Forest := ⟨1501,8,fun i => mo477Y[i]?.getD (0,0),mo477C,mo477A,mo477L,mo477I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo477P8_0 : block mo477 8 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo477B8 : block mo477 8 0 1=true := mo477P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo477T : checkedTables mo477 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo477 0 0 0 = true)
  · exact (rfl : block mo477 1 0 0 = true)
  · exact (rfl : block mo477 2 0 0 = true)
  · exact (rfl : block mo477 3 0 0 = true)
  · exact (rfl : block mo477 4 0 0 = true)
  · exact (rfl : block mo477 5 0 0 = true)
  · exact (rfl : block mo477 6 0 0 = true)
  · exact (rfl : block mo477 7 0 0 = true)
  · exact mo477B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo477G : graphValid mo477 (boundsBefore KM445) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM477 : Lower false (varsX 477) (graphGoal 477) 9 := lower_forest (g:=mo477) (i:=0) (hints:=8640292868) (before_sound KM445 VM445) mo477G mo477T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM477 := extendKnown KM445 9 [(477,[]),(505,[82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM477 : Known false KM477 := extend_ok (m:=477) VM445 lowM477 (by decide +kernel)
def mo491Y : Array (Bits × Bits) := #[(0x3c000007800,0x3edea8e7dbd51cfb),(0xfc01c01f803803f,0xa48a80149150029),(0x0,0x0),(0x3001e03e003c07c0,0x13c2654a784ca94f),(0x0,0x0),(0x1fe00003fc00007,0x358645deb0c8bbd6),(0x3e00003fc00007f8,0x243512b486a25690),(0x1fc00003f800,0x1215718242ae304),(0x3fe00007fc0000,0x8399a2107334420)]
def mo491C : List ColumnInfo := [(8,0,483,0,7),(32,0,459,0,7),(64,0,427,0,7),(128,1,362,0,7),(256,0,235,0,7),(0,8,163,320,6),(0,256,195,40,6),(2,0,489,0,6),(8,256,195,32,5),(32,256,195,8,5),(64,8,163,256,5)]
def mo491A : List (List Nat) := [[],[131,101]]
def mo491D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x20702feba263f750d31
def mo491D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe40a93098e73082598c83902598c83849350c52080998c8208209a87b995714d2900ff50ffd62ff50bfd32ff4c7fd21
def mo491H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x244f80
def mo491D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x842062ff
def mo491H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1100200000280000000065030000db00003a000000e90092a400
def mo491L : Nat → Packing
  | 7 => (2,2,4,0,0,4,0,mo491D7)
  | 8 => (6,1,4,0,0,8,0,mo491D8)
  | 9 => (1,0,4,0,0,0,0,mo491D9)
  | _ => emptyPacking
def mo491I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 1 11 0 6 1 1 mo491H8
  | 9 => lookupWord 2 29 0 8 3 1 mo491H9
  | _ => fun _ => none
def mo491 : Forest := ⟨1515,9,fun i => mo491Y[i]?.getD (0,0),mo491C,mo491A,mo491L,mo491I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo491P7_0 : block mo491 7 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo491B7 : block mo491 7 0 2=true := mo491P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo491P8_0 : block mo491 8 0 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo491B8 : block mo491 8 0 6=true := mo491P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo491P9_0 : block mo491 9 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo491B9 : block mo491 9 0 1=true := mo491P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo491T : checkedTables mo491 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo491 0 0 0 = true)
  · exact (rfl : block mo491 1 0 0 = true)
  · exact (rfl : block mo491 2 0 0 = true)
  · exact (rfl : block mo491 3 0 0 = true)
  · exact (rfl : block mo491 4 0 0 = true)
  · exact (rfl : block mo491 5 0 0 = true)
  · exact (rfl : block mo491 6 0 0 = true)
  · exact mo491B7
  · exact mo491B8
  · exact mo491B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo491G : graphValid mo491 (boundsBefore KM477) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM491 : Lower false (varsX 491) (graphGoal 491) 10 := lower_forest (g:=mo491) (i:=0) (hints:=12902752343) (before_sound KM477 VM477) mo491G mo491T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM491 := extendKnown KM477 10 [(491,[]),(506,[64,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM491 : Known false KM491 := extend_ok (m:=491) VM477 lowM491 (by decide +kernel)
def mo494Y : Array (Bits × Bits) := #[(0x0,0x0),(0x7c0f07800f81e0f,0x2a4150ca55482a19),(0x38000f800f0001f0,0x18cb3588131966b1),(0x3f00007007e000,0x9c71398b138e273),(0x0,0x0),(0xfff800001ff,0x1140a31a0228146),(0x3ff0000007fe00,0x1438ac250a871584),(0x7c0000000f80000,0x15beaf35aab7d5e6),(0x38000007ff000000,0x2620c0464cc41808)]
def mo494C : List ColumnInfo := [(128,0,366,0,9),(0,128,364,2,8),(4,0,490,0,8),(8,0,486,0,8),(64,0,430,0,8),(2,0,364,0,7),(2,128,364,0,7),(32,0,462,0,7),(72,0,422,0,7),(256,0,238,0,7),(0,4,202,288,6),(0,8,166,320,6),(0,64,292,10,6),(128,64,292,10,6),(12,0,482,0,5),(32,4,202,256,5),(36,0,458,0,5),(66,0,300,0,5),(130,64,292,8,5),(256,4,202,32,5),(256,8,166,64,5),(260,0,234,0,5),(264,0,230,0,5),(6,128,360,0,4),(10,64,292,0,4),(34,128,332,0,4),(288,4,202,0,4)]
def mo494A : List (List Nat) := [[]]
def mo494D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2281dd5e0f2aaa2c6b0a636cd921cd63582dab2239ac6b063721d634c960
def mo494D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x63c2098c1000a004019600b0c142058924207058f08282043c101258c282061c1e007801031810a09070c501a2e0084c1c6c00b1b0024604c00f80186045018964660e278d98389e3190f822a08396a4c91a408ca2c85a087e9e4759c06c9a4679885e96c579505293c479103e8ec358c028894218781683c07800f3d6455163df5741c563f75541c563df5721c563df4715c163d7d545c463df9845c063fd48158d32d7d7654d32f5d6354d32f6d5358932f3d6455161e7d5458d61edd634c961d7d7655131f3d6455131f5d5458d31f755458531bed821cd60bf5811cd60edc7358d60ef48158d609fc874c960edd634c960bdc835c560edd634c560bed8218d40bf58118d40bf98018d40df4815d930ef96358130ef96358120d6d545c863d75545c463d79545c063ed56358531
def mo494H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x6000038b7b
def mo494D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x8d1048e1240d102890048a0c40ca2286189450c3470822a1d08c109c208a8f088094630443082202c2840a2c010943809081d1408c224c01404614028122c014044110804c31c26014262911919140143c019184222a3401080a8d0048c8b0068a0460e324c0196171a009023051b004563401e20f8d011083e3401c2c5888a01828295880e01414844802c42c0a01310b87803c484a130780d04324a84d1c50e1416016a060e14203c08850e30487080c1141f813141d1288c3451a8a31a124c2909868b08d484c205900b00b17014901c91f8a426143e0105048f09426130421e187890e1261e3490f206a614284078078b261284c26027083890e12634293c024788164601e20b12147e0904c79098d062f04210685058078828289c05240f156e035184182c203351816020a131e24907c01880e080488c2c60402446282c610503442231410360292040f18203858078e101808c4c5161c0048c4c60e4e30f111938c3c4241b04234292c10831a154e2182230a3f1090e485cc3f20bc4243e020a661427407c0394c43c4e80f807c71c56c49c35c1abffbe4bd0baeb9ab86b64b50b3cb2fb1baf9ad7ac3aafa9ba87a73a58a2fa069e49c29a098596a94f92d9199058e38c189886f8468248027e07c57b17887587216d56ac68a66163f6165fb5d25b058e57354351a4f14cf4b448b4694474103f53cc3a337a35831a2dc2ac2832682462241ed1c41941721501270fe0d50ac06e037000ffae8b1ffd6458ffeb92c7ff5c163ffac6a1ffd6358bfeb1a65ff59161ffa86b0ffd62587fe992c3ff59131ffa8698ffd624c7fe99263ff5cd60ff8e6b07fd63583feb92c1ff58960ffa64b07fd71583feb0ac1ff4c560ffa42b07fd63503fe31a81ff58540ffa62a07fd764c3feb1a61ff5c930ffac4987fd324c3feb8a61ff58530ffa62987fd214c3feb1a41ff58520ffa62907fd62443fe99221df55163fe8e2b1f7d5418efeb90c77f5c463bfae031f7d6454fbeb1aa7df54d43efaa6b15fd764cbeeb1a65df54d32fdac49977d545877eb1ac3df54d61efaa6a0dfd764c7beaa263f758d31efaa698ff5614c6febb2437f5cd21efaa690fed62487f699243fd58521dfac6b05fd764c3fcb02617f5d920bfae6907ed32483f690a41fe58120bfaec885fd73442feb9221fd4c510fea42887f960443fc98221cf59154b7ae831ded7218efab88c77e5c063
def mo494H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xac00197a60c3621b84f69400a3e006904800c275300a82fc4b06ad94407a800040eca1c6006c062f2600001ee800006a56d0000030446c3288800973c0604842
def mo494D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2478884853660a881a19436204f2688072491c18884861e62e25a020726689480818d1c29a881a1c91c869214d2429a881a1c91c29a06881c91e0892a061c91c088818d1c9660892a061d82478225062082470a04a86862222060c78a8184b42a69aa40841e66d99258932408d22886c0d81e003fd64ff58ffc63ff50ffd62ff4cbfd61ff507fd31ff487fd60ff503fd30ff483fd10df5537d53
def mo494H9 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then 0x1e5d69800000003a8aaa000000000d9000000000000000005280000000000000000000000000000000000000000000000000000d1000000000000000000000024e0000000000000000000000000000000000000000000000000000000008000000000000000000074e0016b800001d5400000756000000000000000000000000000000000000000000000000000000000000000000000000000006c000000000000000000000000000000000000000001638002ae00000000000000000000000000000000000000000000001b2c0000000000000534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113c0000019a0000000000000000000000000000000000000000000000000000000000000000016a3cfd350008900000063a00000612000001dc0000000000013e0000000000098a00000000498000001880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000187800000000000000000000000000000000000000000001de8000000000000000161c0000099400000000000000000000000000000000146000000000000000000000000000000000359f13000002ac716000000000000000000072d00000000000000000000000000000000000088645800000000000000000000000000000000000000000000c6000000004320000000000000000000000000000000000000000000000000000000000000000000000028180000000000000000000000000014dc0000000000000000000003220000000000000000000000000001f00000000000000000000000000000d340000000000000000000000000003850000000029c0000000000090c003080000000000000000000000000000a80001360000000024900000000000b2a90c0000000000000000000000000000000000000000000000000f840004029400000000219000000000000a8000000000000006080000000000000000ac40000000000000000000000000000000000000000000000000000aa69d800e1800000000000000001a3c90000000000000000000000176c0000000000000000000000000000000080000000054800000000000000000001680000000000000000000000000000000000000000000000000000000000000000000000000000000000000a040013f7154b113000000001c6800001ae400591000000000000000000000000000157800000000000000000000000000055800000000000000000000000000083600000000000000000007120000058f00000000000000000000bc00000140000100800 else 0x6740000000000000000000000000a800088e000000000000)
def mo494D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x6120027f
def mo494H10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5bd45e133731494b0000000e770295e00041eb4014a24f221c008220
def mo494L : Nat → Packing
  | 6 => (4,4,5,0,0,5,0,mo494D6)
  | 7 => (36,3,5,0,0,10,0,mo494D7)
  | 8 => (92,2,5,0,0,12,0,mo494D8)
  | 9 => (17,1,5,0,0,10,0,mo494D9)
  | 10 => (1,0,5,0,0,0,0,mo494D10)
  | _ => emptyPacking
def mo494I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 7 0 6 2 0 mo494H7
  | 8 => lookupWord 9 47 5 10 6 0 mo494H8
  | 9 => lookupWord 23 769 2 11 7 0 mo494H9
  | 10 => lookupWord 4 23 4 9 5 0 mo494H10
  | _ => fun _ => none
def mo494 : Forest := ⟨1518,10,fun i => mo494Y[i]?.getD (0,0),mo494C,mo494A,mo494L,mo494I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P6_0 : block mo494 6 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo494B6 : block mo494 6 0 4=true := mo494P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P7_0 : block mo494 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P7_4 : block mo494 7 4 32=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo494B7 : block mo494 7 0 36=true := (@block_merge mo494 7 0 4 32 mo494P7_0 mo494P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P8_0 : block mo494 8 0 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P8_5 : block mo494 8 5 44=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P8_49 : block mo494 8 49 43=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo494B8 : block mo494 8 0 92=true := (@block_merge mo494 8 0 5 87 mo494P8_0 (@block_merge mo494 8 5 44 43 mo494P8_5 mo494P8_49))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P9_0 : block mo494 9 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P9_2 : block mo494 9 2 15=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo494B9 : block mo494 9 0 17=true := (@block_merge mo494 9 0 2 15 mo494P9_0 mo494P9_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494P10_0 : block mo494 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo494B10 : block mo494 10 0 1=true := mo494P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494T : checkedTables mo494 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo494 0 0 0 = true)
  · exact (rfl : block mo494 1 0 0 = true)
  · exact (rfl : block mo494 2 0 0 = true)
  · exact (rfl : block mo494 3 0 0 = true)
  · exact (rfl : block mo494 4 0 0 = true)
  · exact (rfl : block mo494 5 0 0 = true)
  · exact mo494B6
  · exact mo494B7
  · exact mo494B8
  · exact mo494B9
  · exact mo494B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo494G : graphValid mo494 (boundsBefore KM491) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM494 : Lower false (varsX 494) (graphGoal 494) 11 := lower_forest (g:=mo494) (i:=0) (hints:=8876221776) (before_sound KM491 VM491) mo494G mo494T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM494 := extendKnown KM491 11 [(494,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM494 : Known false KM494 := extend_ok (m:=494) VM491 lowM494 (by decide +kernel)
def mo255Y : Array (Bits × Bits) := #[(0x330000cc0003,0x606d1181b44606d),(0x181c0060700181c,0x282710a09c42827),(0x7e0001f80007e0,0x27aa719ea9c67aa7),(0x3e0000f80003e000,0x12e7f14b9fc52e7f),(0x3c0000f00003,0x998242660909982),(0x7fc001ff0007fc,0x18558e6156398558),(0x3f8000fe0003f800,0x2d180eb4603ad180),(0xf00003c0000,0x30610ac1842b0610),(0x0,0x0)]
def mo255C : List ColumnInfo := [(4,0,251,0,10)]
def mo255A : List (List Nat) := [[],[50,101],[64],[64,50,101]]
def mo255D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1ff
def mo255L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,mo255D10)
  | _ => emptyPacking
def mo255I (_ _ : Nat) : Option (Nat × Nat) := none
def mo255 : Forest := ⟨1279,10,fun i => mo255Y[i]?.getD (0,0),mo255C,mo255A,mo255L,mo255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo255P10_0 : block mo255 10 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo255B10 : block mo255 10 0 1=true := mo255P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo255T : checkedTables mo255 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo255 0 0 0 = true)
  · exact (rfl : block mo255 1 0 0 = true)
  · exact (rfl : block mo255 2 0 0 = true)
  · exact (rfl : block mo255 3 0 0 = true)
  · exact (rfl : block mo255 4 0 0 = true)
  · exact (rfl : block mo255 5 0 0 = true)
  · exact (rfl : block mo255 6 0 0 = true)
  · exact (rfl : block mo255 7 0 0 = true)
  · exact (rfl : block mo255 8 0 0 = true)
  · exact (rfl : block mo255 9 0 0 = true)
  · exact mo255B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo255G : graphValid mo255 (boundsBefore KM494) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM255 : Lower false (varsX 255) (graphGoal 255) 11 := lower_forest (g:=mo255) (i:=0) (hints:=17851732) (before_sound KM494 VM494) mo255G mo255T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM255 := extendKnown KM494 11 [(255,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM255 : Known false KM255 := extend_ok (m:=255) VM494 lowM255 (by decide +kernel)
def mo383Y : Array (Bits × Bits) := #[(0x3f0000fc0003f,0x3b7d50edf543b7d5),(0x3cc000f30003cc0,0x214733851cce1473),(0x20300180c0060300,0x28c430a310c28c43),(0x1c0002700009c000,0x245c309170c245c3),(0x3f0000fc0003f,0x482af120abc482a),(0x3c0c00f03003c0,0x1438c450e311438c),(0x1fc0007f0001fc00,0x1aa0cc6a8331aa0c),(0x0,0x0),(0x20000f80003e0000,0x3030b0c0c2c3030)]
def mo383C : List ColumnInfo := [(0,1,366,16,10)]
def mo383A : List (List Nat) := [[],[49,133],[64],[64,49,133]]
def mo383D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1ff
def mo383L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,mo383D10)
  | _ => emptyPacking
def mo383I (_ _ : Nat) : Option (Nat × Nat) := none
def mo383 : Forest := ⟨1407,10,fun i => mo383Y[i]?.getD (0,0),mo383C,mo383A,mo383L,mo383I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo383P10_0 : block mo383 10 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo383B10 : block mo383 10 0 1=true := mo383P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo383T : checkedTables mo383 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo383 0 0 0 = true)
  · exact (rfl : block mo383 1 0 0 = true)
  · exact (rfl : block mo383 2 0 0 = true)
  · exact (rfl : block mo383 3 0 0 = true)
  · exact (rfl : block mo383 4 0 0 = true)
  · exact (rfl : block mo383 5 0 0 = true)
  · exact (rfl : block mo383 6 0 0 = true)
  · exact (rfl : block mo383 7 0 0 = true)
  · exact (rfl : block mo383 8 0 0 = true)
  · exact (rfl : block mo383 9 0 0 = true)
  · exact mo383B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo383G : graphValid mo383 (boundsBefore KM255) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM383 : Lower false (varsX 383) (graphGoal 383) 11 := lower_forest (g:=mo383) (i:=0) (hints:=8607786324) (before_sound KM255 VM255) mo383G mo383T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM383 := extendKnown KM255 11 [(383,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM383 : Known false KM383 := extend_ok (m:=383) VM255 lowM383 (by decide +kernel)
def mo447Y : Array (Bits × Bits) := #[(0x303c00381e001c0f,0x10d438286a1c1435),(0x1c000c0e0006070,0x7e79203f3c901f),(0xe000c0700060380,0x44c1542260aa113),(0xf00000780000,0x3fcd175fe68baff3),(0x3c03001e01800f,0x32b410195a080ca),(0xfc30007e18003f0,0x3b81021dc0810ee0),(0x0,0x0),(0x300003f80001fc00,0x2c0086d600436b00),(0x3fc0001fe0000,0x32e8a01974500c)]
def mo447C : List ColumnInfo := [(8,0,439,0,11)]
def mo447A : List (List Nat) := [[],[64]]
def mo447D11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1ff
def mo447L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,mo447D11)
  | _ => emptyPacking
def mo447I (_ _ : Nat) : Option (Nat × Nat) := none
def mo447 : Forest := ⟨1471,11,fun i => mo447Y[i]?.getD (0,0),mo447C,mo447A,mo447L,mo447I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo447P11_0 : block mo447 11 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo447B11 : block mo447 11 0 1=true := mo447P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo447T : checkedTables mo447 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo447 0 0 0 = true)
  · exact (rfl : block mo447 1 0 0 = true)
  · exact (rfl : block mo447 2 0 0 = true)
  · exact (rfl : block mo447 3 0 0 = true)
  · exact (rfl : block mo447 4 0 0 = true)
  · exact (rfl : block mo447 5 0 0 = true)
  · exact (rfl : block mo447 6 0 0 = true)
  · exact (rfl : block mo447 7 0 0 = true)
  · exact (rfl : block mo447 8 0 0 = true)
  · exact (rfl : block mo447 9 0 0 = true)
  · exact (rfl : block mo447 10 0 0 = true)
  · exact mo447B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo447G : graphValid mo447 (boundsBefore KM383) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM447 : Lower false (varsX 447) (graphGoal 447) 12 := lower_forest (g:=mo447) (i:=0) (hints:=8591017300) (before_sound KM383 VM383) mo447G mo447T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM447 := extendKnown KM383 12 [(447,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM447 : Known false KM447 := extend_ok (m:=447) VM383 lowM447 (by decide +kernel)
def mo479Y : Array (Bits × Bits) := #[(0x180c00c0600603,0x50994284ca14265),(0x20f0010780083c,0xd405e6a02f35017),(0x1f0000f80007c000,0x23673d1b39e8d9cf),(0x20070300381801c0,0x21621d0b10e85887),(0xc00c0600603003,0xa406a520352901a),(0x0,0x0),(0x7f0003f8001fc,0x129da094ed04a768),(0xf80007c0003e00,0x30b60185b00c2d80),(0x3f0003f8001fc000,0x1c98c2e4c6172630)]
def mo479C : List ColumnInfo := [(4,0,475,0,10)]
def mo479A : List (List Nat) := [[],[64]]
def mo479D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1ff
def mo479L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,mo479D10)
  | _ => emptyPacking
def mo479I (_ _ : Nat) : Option (Nat × Nat) := none
def mo479 : Forest := ⟨1503,10,fun i => mo479Y[i]?.getD (0,0),mo479C,mo479A,mo479L,mo479I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo479P10_0 : block mo479 10 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo479B10 : block mo479 10 0 1=true := mo479P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo479T : checkedTables mo479 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo479 0 0 0 = true)
  · exact (rfl : block mo479 1 0 0 = true)
  · exact (rfl : block mo479 2 0 0 = true)
  · exact (rfl : block mo479 3 0 0 = true)
  · exact (rfl : block mo479 4 0 0 = true)
  · exact (rfl : block mo479 5 0 0 = true)
  · exact (rfl : block mo479 6 0 0 = true)
  · exact (rfl : block mo479 7 0 0 = true)
  · exact (rfl : block mo479 8 0 0 = true)
  · exact (rfl : block mo479 9 0 0 = true)
  · exact mo479B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo479G : graphValid mo479 (boundsBefore KM447) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM479 : Lower false (varsX 479) (graphGoal 479) 11 := lower_forest (g:=mo479) (i:=0) (hints:=8606738532) (before_sound KM447 VM447) mo479G mo479T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM479 := extendKnown KM447 11 [(479,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM479 : Known false KM479 := extend_ok (m:=479) VM447 lowM479 (by decide +kernel)
def mo495Y : Array (Bits × Bits) := #[(0x3e0000f80003e00,0x3867f2e19fcb867f),(0xc03b0300ec0c03b,0x382192e0864b8219),(0x300041c001070004,0x14a4905292414a49),(0x1c0200700801c0,0x15a8d056a3415a8d),(0x0,0x0),(0x7c0001f00007,0x158640561901586),(0x1f80007e0001f8,0x2562d0958b42562),(0xfe0003f8000fe00,0x7980d1e60347980),(0x30000fc0003f0000,0x2a030ba80c2ea030)]
def mo495C : List ColumnInfo := [(1,0,494,0,11)]
def mo495A : List (List Nat) := [[]]
def mo495D11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1ff
def mo495L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,mo495D11)
  | _ => emptyPacking
def mo495I (_ _ : Nat) : Option (Nat × Nat) := none
def mo495 : Forest := ⟨1519,11,fun i => mo495Y[i]?.getD (0,0),mo495C,mo495A,mo495L,mo495I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo495P11_0 : block mo495 11 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo495B11 : block mo495 11 0 1=true := mo495P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo495T : checkedTables mo495 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo495 0 0 0 = true)
  · exact (rfl : block mo495 1 0 0 = true)
  · exact (rfl : block mo495 2 0 0 = true)
  · exact (rfl : block mo495 3 0 0 = true)
  · exact (rfl : block mo495 4 0 0 = true)
  · exact (rfl : block mo495 5 0 0 = true)
  · exact (rfl : block mo495 6 0 0 = true)
  · exact (rfl : block mo495 7 0 0 = true)
  · exact (rfl : block mo495 8 0 0 = true)
  · exact (rfl : block mo495 9 0 0 = true)
  · exact (rfl : block mo495 10 0 0 = true)
  · exact mo495B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo495G : graphValid mo495 (boundsBefore KM479) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM495 : Lower false (varsX 495) (graphGoal 495) 12 := lower_forest (g:=mo495) (i:=0) (hints:=8607786327) (before_sound KM479 VM479) mo495G mo495T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM495 := extendKnown KM479 12 [(495,[]),(510,[64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM495 : Known false KM495 := extend_ok (m:=495) VM479 lowM495 (by decide +kernel)
theorem lowM503 : Lower false (varsX 503) (graphGoal 503) 13 := lower_down lowS503
def KM503 := extendKnown KM495 13 [(503,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM503 : Known false KM503 := extend_ok (m:=503) VM495 lowM503 (by decide +kernel)
def mo507Y : Array (Bits × Bits) := #[(0x1f80003f00003f,0x30aa9a505b8ae155),(0x3fe00000c001ffc0,0x287988f1480050f3),(0x0,0x0),(0x1f000fe0000,0xbe1843bc52617c3),(0x1f800f0000003f,0x95520a7001412aa),(0x7e07e0000000fc0,0x1786060e877e2f0c),(0x3800000000fff000,0x1406730432d9a80c),(0xfff000000,0x6004508a4610c00),(0x7ff000000000,0x201879c03881c030)]
def mo507C : List ColumnInfo := [(1,0,506,0,10),(8,0,499,0,10),(16,0,491,0,10),(32,0,475,0,10),(64,0,443,0,10),(256,0,251,0,10),(0,1,362,144,9),(0,8,179,320,9),(0,16,362,129,9),(0,256,211,40,9),(2,0,505,0,9),(128,0,379,0,9),(0,32,217,258,8),(1,16,362,128,8),(8,256,211,32,8),(16,1,362,128,8),(17,0,490,0,8),(32,256,211,8,8),(64,8,179,256,8),(72,0,435,0,8),(128,1,362,16,8),(128,16,362,1,8),(256,8,179,64,8),(264,0,243,0,8),(2,32,217,256,7),(2,64,433,8,7),(34,0,473,0,7),(40,0,211,0,7),(40,256,211,0,7),(96,0,411,0,7),(129,0,362,0,7),(34,8,145,320,6),(72,32,145,258,6),(98,0,409,0,6),(288,64,145,10,6),(74,32,145,256,5),(290,64,145,8,5)]
def mo507A : List (List Nat) := [[],[131,101],[64],[64,131,101]]
def mo507D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3c06c10644c10410036003226002a2e4c00bfecaa82b07ef55141582ffb2aa0a61fbd5450530
def mo507D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3151422231615163a045452487c8519594c5c2c0231d47150c54508c6878582818095945118212939125653170b007d489828095945257511e151539045451487c885828095944e531f21160a00625651497084785458444824281418040195554910b18461516120d0e090a0100615639520648f8a4a8545434252518d82c11d94345e342e292a11120d0d0a0126091e18f4e8d0b8a4a854583434280138247863c6d3a36292a1509150e0a5148c4785458444428141518d821a94353a342a1515120d0d0906007a0a1948f4a4543805251c1909424422d2e292a2211120d0d26091e18e104e8b4b8a4a8885450483438247863c413a292a15150e0a5148a474544418051909420413a2d2c2a221515120d0d060a1948f518d0a8545438242801dc11894345e342a11120d0e090a01251e50d4e8d0a85458343824280134794346d3a342a16090a01150e5148c518d8545844482428141801894353a36151512090906030e5148c550a0292c1c091c55484182d561407023b155062489c21543c01451c523206547171304542850309550591c2c0185420202f154b0a47070110609550ac0c511541820230b054b031445106080c0ac4c119151f142058542850485180ac4c1190b1f0f238c37ab6b35db48334b25313b022f0acd2ada92272a53239a1e1fe9eb1cd9ae19898716794c1309150fb8e00c68af09b88a07686505184002e81d0118003ff59564ffd6458bff61161ffd64587ff55161ffd82587ff5c961ffd62587ff54961ffd42587ff58541ffd61487ff55160ffd72583ff54960ffd42583ff50560ffd21583ff55130ffd724c3ff54930ffd424c3ff50530ffd214c3ff55110ffd72443ff54910ffd42443ff50510ffd21442ff61954fbd6450bbf59161bfd84186ff61941bfd85507ef59141fbd54506ef61061bed82186fe60061
def mo507H10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x100a3001a740016a21b008
def mo507D11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x50708061408a54a114658b142034280122c12444e9834f8b150a0122238a0a0e1158038f942450b140e2a0850071f081cb302c5058b087400648a121e2c4870a0c02a50a30284878904c953e50a16203860b1211f830088c4868b080e123811471f2450a0516243843609424505080610d228ca122a2c487041141c505063a10d3e509131624382361141e02ba46dac856728246c7a8c493d1f02cc3e037001ff593feaa7fd72ffac5ff54bfea17fd61ff8c3ff507fe90ffd60ffa81ff4c3fe907fd10
def mo507H11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x80b000911e2089b00051e91b000301000108228e9c423000f1c000000000000000000000000000858000000a66000000000c0ad0d00060744b78ee13000e8cd5f551000000000000000a80000000443f0f000000000000015865510000d5a00000021d616000000000804000000000000000e4cc00000000f52000603000000341000a6300000000000000060694200026171f227598b8be9ae5d000000f1a00034e618000125454000000000000922000000000000000000000000f2400000000000000000008d000b4685e000000000000000821000f02e5900000000000028f00050e000c0c000614547d12000000000297890000a09000000317000000948d60000000000000000000d0500000000000000000000000000044d000000000000000553000799000000819000000000000f57626000000000000000313081a91200040
def mo507D12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5103081006ff
def mo507H12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x240e440000000120000038606cc10014b113d30029990f4a38d640021a00333585a09324d00000e0a9e4c70ed2487357c5000160282312
def mo507L : Nat → Packing
  | 9 => (4,3,6,0,0,7,0,mo507D9)
  | 10 => (41,2,6,0,0,12,0,mo507D10)
  | 11 => (15,1,6,0,0,11,0,mo507D11)
  | 12 => (1,0,6,0,0,0,0,mo507D12)
  | _ => emptyPacking
def mo507I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupWord 2 11 2 8 2 2 mo507H10
  | 11 => lookupWord 20 211 3 12 6 2 mo507H11
  | 12 => lookupWord 7 41 4 10 4 2 mo507H12
  | _ => fun _ => none
def mo507 : Forest := ⟨1531,12,fun i => mo507Y[i]?.getD (0,0),mo507C,mo507A,mo507L,mo507I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507P9_0 : block mo507 9 0 4=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo507B9 : block mo507 9 0 4=true := mo507P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507P10_0 : block mo507 10 0 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507P10_3 : block mo507 10 3 8=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507P10_11 : block mo507 10 11 30=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo507B10 : block mo507 10 0 41=true := (@block_merge mo507 10 0 3 38 mo507P10_0 (@block_merge mo507 10 3 8 30 mo507P10_3 mo507P10_11))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507P11_0 : block mo507 11 0 15=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo507B11 : block mo507 11 0 15=true := mo507P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507P12_0 : block mo507 12 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo507B12 : block mo507 12 0 1=true := mo507P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507T : checkedTables mo507 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo507 0 0 0 = true)
  · exact (rfl : block mo507 1 0 0 = true)
  · exact (rfl : block mo507 2 0 0 = true)
  · exact (rfl : block mo507 3 0 0 = true)
  · exact (rfl : block mo507 4 0 0 = true)
  · exact (rfl : block mo507 5 0 0 = true)
  · exact (rfl : block mo507 6 0 0 = true)
  · exact (rfl : block mo507 7 0 0 = true)
  · exact (rfl : block mo507 8 0 0 = true)
  · exact mo507B9
  · exact mo507B10
  · exact mo507B11
  · exact mo507B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo507G : graphValid mo507 (boundsBefore KM503) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM507 : Lower false (varsX 507) (graphGoal 507) 13 := lower_forest (g:=mo507) (i:=0) (hints:=12902752340) (before_sound KM503 VM503) mo507G mo507T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM507 := extendKnown KM503 13 [(507,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM507 : Known false KM507 := extend_ok (m:=507) VM503 lowM507 (by decide +kernel)
def mo509Y : Array (Bits × Bits) := #[(0x3c007001e003800f,0x188a3298c45194c6),(0x0,0x0),(0x3e007e01f003f0,0x44696aa2234b551),(0x1c00f800e007c00,0xc2f5e60617af30),(0x3c018001e00c000f,0x275101073a880839),(0x200007e100003f0,0x880695444034aa2),(0xf8000007c00,0x3f3d0a19f9e850cf),(0x1f000000f8000,0x24cc6001266300),(0x3fe00001ff00000,0x3339000199c8000c)]
def mo509C : List ColumnInfo := [(0,1,364,144,9),(0,16,364,129,9),(0,128,364,17,9),(1,0,508,0,9),(4,0,505,0,9),(8,64,437,0,9),(16,0,493,0,9),(32,0,477,0,9),(128,0,381,0,9),(0,4,217,288,8),(0,32,217,260,8),(256,0,253,0,8),(4,32,217,256,7)]
def mo509A : List (List Nat) := [[],[116],[82],[82,116],[64],[64,112],[64,82],[64,82,112],[112,64],[112],[112,82,64],[112,82]]
def mo509D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x724b11bc2cc9a6a62d52c46d099d352fd03feb8ffd41
def mo509D11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x21d8904c149ff
def mo509H11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xcb04048
def mo509L : Nat → Packing
  | 10 => (2,1,4,0,0,6,0,mo509D10)
  | 11 => (1,0,4,0,0,0,0,mo509D11)
  | _ => emptyPacking
def mo509I : Nat → Nat → Option (Nat × Nat)
  | 11 => lookupWord 1 5 0 7 1 2 mo509H11
  | _ => fun _ => none
def mo509 : Forest := ⟨1533,11,fun i => mo509Y[i]?.getD (0,0),mo509C,mo509A,mo509L,mo509I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo509P10_0 : block mo509 10 0 2=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo509B10 : block mo509 10 0 2=true := mo509P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo509P11_0 : block mo509 11 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo509B11 : block mo509 11 0 1=true := mo509P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo509T : checkedTables mo509 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo509 0 0 0 = true)
  · exact (rfl : block mo509 1 0 0 = true)
  · exact (rfl : block mo509 2 0 0 = true)
  · exact (rfl : block mo509 3 0 0 = true)
  · exact (rfl : block mo509 4 0 0 = true)
  · exact (rfl : block mo509 5 0 0 = true)
  · exact (rfl : block mo509 6 0 0 = true)
  · exact (rfl : block mo509 7 0 0 = true)
  · exact (rfl : block mo509 8 0 0 = true)
  · exact (rfl : block mo509 9 0 0 = true)
  · exact mo509B10
  · exact mo509B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo509G : graphValid mo509 (boundsBefore KM507) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lowM509 : Lower false (varsX 509) (graphGoal 509) 12 := lower_forest (g:=mo509) (i:=0) (hints:=8642389252) (before_sound KM507 VM507) mo509G mo509T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def KM509 := extendKnown KM507 12 [(509,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem VM509 : Known false KM509 := extend_ok (m:=509) VM507 lowM509 (by decide +kernel)
def mo511Y : Array (Bits × Bits) := #[(0x2000003f0000000f,0x24c2405305951591),(0x1c0007f00f0,0x224a4250008c038b),(0x7c0000000ff00,0x2009c2ca1c81b303),(0x780000ff800000,0x20394ac533806f73),(0x20003e000000000f,0xa1896000a280a2e),(0x1f8000000000fff0,0x1b00c0563024c74),(0xffff0000,0x1d84b52acc739004),(0x3fff00000000,0x112529acf042e040),(0x1fffc00000000000,0x1e463130807c0088)]
def mo511C : List ColumnInfo := [(4,0,507,0,13),(8,0,503,0,13),(1,0,510,0,12),(2,0,509,0,12),(16,0,495,0,12),(64,0,447,0,12),(0,1,366,144,11),(0,16,366,129,11),(0,64,437,10,11),(17,0,494,0,11),(32,0,479,0,11),(128,0,383,0,11),(256,0,255,0,11),(0,4,219,288,10),(0,8,183,320,10),(0,128,364,19,10),(0,256,211,44,10),(1,16,366,128,10),(2,64,437,8,10),(16,1,366,128,10),(36,0,475,0,10),(66,0,445,0,10),(128,1,366,16,10),(128,16,366,1,10),(264,0,247,0,10),(1,128,364,18,9),(2,128,364,17,9),(32,256,211,12,9),(34,0,477,0,9),(129,0,366,0,9),(129,16,366,0,9),(130,0,381,0,9),(3,128,364,16,8),(18,128,364,1,8),(288,4,219,0,8),(320,8,183,0,8)]
def mo511A : List (List Nat) := [[],[64]]
def mo511D10 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x67586e103c5706e103c5706e103457061178410d735bc1b16c81757d5bc4f0a1bf03c1868882381788e2b0037fadb34242ae17f76cc8558570bfdb6442ac2b85ff5b1215615c3afad3aecc890b9bf6d8a95d581
def mo511D11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x22a952792d10c0840f1d4ec190d846051474ec54aa488321b08c0222a9147a289506c21210c4a7439846061854e8720d8421b00b63c54aa48833030435172f96e270b83c02923c9253218ac46145e2dc1c1f021e595c99c0e095b2b881f0844c11082a4b2570383882817486451d8f46635158b446250984102603c97c1e025c5c915f824ce01587a451e8d4542d1109424103307c1e023ceabd5a90c56230b824bc1f00365d230f8662b11844be0f03061b2daed6891318ac46142b83c08d868c6431e8ac5a231099c1e0558a491311549e2f07809bab120b251230a45c793039c1e06258786370b43e0f0313862d8f0ac2916061de0f031250c3141c2963f0a4ae0f0313862d941865b159f0e8642b81c969141465b3e1b0c8572782d22591c56bb599f0ce4f07801c29970ce0727821c640e1c6bb599f0c8570393c16414c58670780c90e3587cbe5899c1e4f00a50f20a04fc5616af56e4f078092281157ab71725c9e0704361a2b8b97cb64b93c0251608e2e5f2d92267278254238b974965899c9e0f0094493f93882612b81c1ca91c9c47009458ca8d8bc193393c12a6207c593381c9e0873103e2c984ac1f038253c411c5c915c99c1e01587e2e48afc126700ac3e2b8a922b93383c02b10d76b02b8a038972783c00d868b4852b13c1e0258a43e3f864c2512383c0c4e1890c62f1e4ee2f0c984ae06270c5853178f26f17864c2570713862c398bc7f14984ae0f0313862b064c2506713c1e06230c486094c1c4f032d921f164ce0953139218384c2561783c0c4e5882862a87c5a970781894b121827714984ac1f031396270b83267071254cb0e92e293095c1e06272c44b4a51b23f8f446d62e113486ec1d205efc678f3b65caadec6c1b445962c5a5efae69674ada53d288d38697e48f236511682b3e59df4e5e6d83451938c125c42bb14c49d849e21a8fc0732330163899c4201cb0c785041d40930270003ffd855d561fff615655c3ffd8558570fff215615c3ffda854570fff615515c3ffd8558550bff2a5865d7dfd855d571bff69487586ffda81d561dff66197546ffda921d51dff65d85547f7d985d551fdf61575547ff59760551dff66190547ff58164151bff684855c3bfd8560570bff6a1515c3ff58154570df75d9932177ed7664885dfd69d912177f5a664485dfd5d9912177f5a064485bbf698985d67fca961d659ff2a575606fdda321571bfb688855c6ff5a121571b7f69c85586fdda321561bfb68885586ff5a121561bfe680855867fda921d51bdf69487546ff5a121d51fdd5d5815467fca959580bbf698855c2fdda321570bfb688855c2ff5a121570b7f69c85582fdda321560bfb68885582ff5a1215609ff2a581542fdda321510bfb68885442ff5a121510
def mo511H11 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x8d0000650000c4220000e10000000000000000003b800013000000ec4ac
def mo511D12 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then 0x230a4c975096c9c0c1522a202f165f0e3e5b2707006cb0b4fc0c9c11b921d5f055a488858b4b05c9c1c01b922217006d5d5b27048a489c5128357c1c01b56215d5a4b170703246c6890f4a229796c58392508fc9c19fc0385c584a0f143e5e5a493327070128e4c4a57565088c9c0c11a952e29320d5f0306215881a4b474650c988c0c162952c6a2d1d19320f2703062128b4c4a575695c0c1c9881a2a312a0d5f0306215884bc592c9c1c01c1b21315d5b164b2707007068a1c5756c592c1c9c01b1a284a0f16495f05588884b8786c592c9c1c01c1b29315d5b146e4b2707006870b4cc59249c1c01c562240312b0227065948815908a4a8c43c089c148962c723243154b0627025891d508a4a8f4c8b86c0c189523129221143170e1b070278a110f48c58fc34cc1c089864a307631323e2d2a1b03062548b4a8443c5865b52c1c09e28563132292a3e2d0f0306252218d1c8c4c438bc5528fc1c05c898635288a2707025a487110c89c1c0964a9221408e2b02270659488c5c3c189c01b961e31302b02270659488c54389c1c01b961c563132290f0227052258a8c1bc552c189c01c9625288a4b160f062702589201185124c83c1c0894a962c230c5f0458886c5520c1716c1c01f215d5b14302b0703246890f0706c552c90cc1c01c2a5e58170727006c6880a1716c9c1c01b1a20170c5c2b07005840808c51bc117c0161c200e4b270700686c7c592c983c1c01b1e5e582b1648420f0703243cb4a92c51716c9c1c0830f282f164a0f0727006c80c8a5756c58392c1c9c00f2f140c715d5a4b27070068a0ac51c12c9c1c01b205c3307005848621c5c90c0ac1c02020302b270700486c5c30ac9c0181b170c3327045061cc50c0ac9c1c01f0c30285b07004c7a6051aa8493ce9b84cca6092be93848aa3b9166878424a098fee7c83ce9de8eae72c3809b78d6668433098f8c1e5e82da9628aae52827e931891e47022690a88163e81e48e786ee3501908c185c62bc14889b8496228102879838e1980b685282360f006682c811e07402c80f803e0007ff5d985ffebb10bffc985d7ffb0cbafff61575ffec3acbffc87597ffb0ab2fff5d565ffe4bb03ffd75607ffb0ab8fff21571ffec3ac3ffc87587ffb0ab0fff21561ffebaac3ffc75587ffb30a8fff65d51ffec3aa3ffc87547ffb0aa8fff5d551ffec82a3ffd65603ffac2c07ff54580ffec32e1ffd855c3ff90ab87ff59570ffec0ae1ffd615c3ffaa2b87ff61560ffe42ac1ffd86543ffb0aa87ff59550ffec0aa1ffd61543ffaa2a87ff61510ffe42a217fd9521effb2243dff65c85bfec890b7fd985d7bfb0ebadff66075bfec88ebbfd876077fb0ac0dff66171efebaae37fd98546ffb2ea8fdf5d551ffac0aa36fd9621ebfb2e42dbf65885beec990b7ed92216feb2242dfe64085 else 0x228895d3d5b2707014890f17164f8cc9c0c18a522923165e5b270468888)
def mo511H12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x90a82d8991e81f4d00063140400592f657956380073ea32ae000000c35e4800b4988c005c5f56f9000000000276339b5000eb0000000006a4000007830de952a7000cb631d14001203fa800e660024bd190000c400508569b98000005369dc0002f00028810800b506da05d116900780039591551293484ba3e4000340dc5008005b000000349800ae7e3bfb00080c0000041c5943d125800001318000000006820b0000000000000000000000472a700949730358004238e00919304005b001080882
def mo511D13 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x14207c5865cb498300d96222c3185e0c02c40c1628dc09304910305171e5a0498248916203868b0e0109305116203868b0c6498300514305088b0cb8f2d260c02c445370c5178300b123058a81260921c60b141c345064a4c1806cc18281c52e5890f930601f3060b140e04982208182c3868a0c9498300e16305108b0e0c012589182858f8b0e0c01218a18284c1805890e3054587060092c40c144a2838300496265fc81886ff9d5b5f618b1d482363b8678a590617420c22800ffd87ffc87ffd86ffd76ffd85ffc85ffd75ffc75ffd65ffd81ffd71ffd61ffd51ffd80ffd70ffd60ffd50ffd10
def mo511H13 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xa19414000b3100043ff2d14273e3275a8000000b9a920221b004300008a741a325000e41e2a8a4935fa9000c2280b000d2ce17f03f1f90649f000000d0dd3700069744390c7a1f1332fd28812733000e080008a5036000207fab000000000f02c3999bd9d6011a272952b00021b61d61500000030a00010ec09000000305f34e26000000b1100042494000023200039c000ea3380000504a23c1cfa080f91841019813d7aaf44a3b53a21639e000000000000000299c1e3a600062e238e3c0822c70400000810286831410001010cf
def mo511D14 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x28648200bff
def mo511H14 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x14288600140000000000000001e300000000000000051fa600000608e4000000000071ca000000492886c905d8e0880090804b1800000012500000000000000039bb100000000003029
def mo511L : Nat → Packing
  | 10 => (6,4,6,0,0,9,0,mo511D10)
  | 11 => (57,3,6,0,0,13,0,mo511D11)
  | 12 => (69,2,6,0,0,13,0,mo511D12)
  | 13 => (18,1,6,0,0,11,0,mo511D13)
  | 14 => (1,0,6,0,0,0,0,mo511D14)
  | _ => emptyPacking
def mo511I : Nat → Nat → Option (Nat × Nat)
  | 11 => lookupWord 2 29 2 8 3 1 mo511H11
  | 12 => lookupWord 20 131 6 11 6 1 mo511H12
  | 13 => lookupWord 22 127 6 12 7 1 mo511H13
  | 14 => lookupWord 5 59 1 10 5 1 mo511H14
  | _ => fun _ => none
def mo511 : Forest := ⟨1535,14,fun i => mo511Y[i]?.getD (0,0),mo511C,mo511A,mo511L,mo511I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P10_0 : block mo511 10 0 2=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P10_2 : block mo511 10 2 4=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo511B10 : block mo511 10 0 6=true := (@block_merge mo511 10 0 2 4 mo511P10_0 mo511P10_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P11_0 : block mo511 11 0 34=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P11_34 : block mo511 11 34 16=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P11_50 : block mo511 11 50 7=true := by
  apply cellsBlock (ar:=12) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo511B11 : block mo511 11 0 57=true := (@block_merge mo511 11 0 34 23 mo511P11_0 (@block_merge mo511 11 34 16 7 mo511P11_34 mo511P11_50))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P12_0 : block mo511 12 0 7=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P12_7 : block mo511 12 7 16=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P12_23 : block mo511 12 23 46=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo511B12 : block mo511 12 0 69=true := (@block_merge mo511 12 0 7 62 mo511P12_0 (@block_merge mo511 12 7 16 46 mo511P12_7 mo511P12_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P13_0 : block mo511 13 0 18=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo511B13 : block mo511 13 0 18=true := mo511P13_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511P14_0 : block mo511 14 0 1=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem mo511B14 : block mo511 14 0 1=true := mo511P14_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511T : checkedTables mo511 14 := by
  intro k hk
  interval_cases k
  · exact (rfl : block mo511 0 0 0 = true)
  · exact (rfl : block mo511 1 0 0 = true)
  · exact (rfl : block mo511 2 0 0 = true)
  · exact (rfl : block mo511 3 0 0 = true)
  · exact (rfl : block mo511 4 0 0 = true)
  · exact (rfl : block mo511 5 0 0 = true)
  · exact (rfl : block mo511 6 0 0 = true)
  · exact (rfl : block mo511 7 0 0 = true)
  · exact (rfl : block mo511 8 0 0 = true)
  · exact (rfl : block mo511 9 0 0 = true)
  · exact mo511B10
  · exact mo511B11
  · exact mo511B12
  · exact mo511B13
  · exact mo511B14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511G : graphValid mo511 (boundsBefore KM509) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mo511R : Impossible false graph 14 inputs.toFinset := by
  rw [show graph = targetOf mo511 by decide +kernel]
  exact root_index (g:=mo511) (top:=14) (i:=0) (before_sound KM509 VM509) mo511G mo511T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_10968
open PEqualNP.Outside.L_meta_10968 in
theorem PEqualNP.Outside.L_meta_10968 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 9 (fun x : Fin 9 → Bool => (x 0 && x 4) || (x 1 && x 5) || (x 2 && x 5) || (x 1 && x 6) || (x 3 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 4 && x 7) || (x 2 && x 8) || (x 3 && x 8) || (x 5 && x 8)) t → 15 ≤ t := by
  intro t hs
  by_contra! small
  obtain ⟨C,hf,hsize,heq⟩ := hs
  exact directSplit mo511R g511R ⟨C,hf,by omega,heq⟩
