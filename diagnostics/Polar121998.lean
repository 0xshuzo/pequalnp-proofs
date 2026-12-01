import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_121998.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_121998
open PEqualNP.CircuitLowerBounds
private def word80 (xs : List Nat) : Nat :=
  xs.foldl (fun a b => (a <<< 80) ||| b) 0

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

def inputs : List Sig := [(BitVec.ofNat 512 (word80 [0xaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaaaaaa])),(BitVec.ofNat 512 (word80 [0xcccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc,0xcccccccccccccccccccc])),(BitVec.ofNat 512 (word80 [0xf0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0f0f0])),(BitVec.ofNat 512 (word80 [0xff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00,0xff00ff00ff00ff00ff00])),(BitVec.ofNat 512 (word80 [0xffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000,0xffff0000ffff0000ffff,0xffff0000ffff0000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffff0000,0xffffffff00000000,0xffffffff00000000ffff,0xffff00000000ffffffff,0xffffffff0000,0xffffffff00000000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffff000000000000,0xffffffffffffffff,0xffff,0xffffffffffff00000000,0xffffffffffff,0xffff0000000000000000])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xffff0000000000000000,0xffff,0xffffffffffffffffffff,0xffffffff000000000000,0])),(BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xffffffffffffffffffff,0xffffffffffffffff0000,0,0,0]))]
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xfffffffeffffffffffff,0xfffefffffffffffffffe,0xfffeffeefefeeca0ffff,0xfffffffffffeffffffff,0xfffffffeffffffffffff,0xfffefffeffeefefeeca0]))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 2) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7)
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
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
  | 0 => (word80 [0x1000000000000,0x10000000000000001,0x10000,0x100000000,0x1000000000000,0x10000000000000001])
  | 1 => (word80 [0x10000000000000000,0x10000,0,0x1000000000000,1])
  | 2 => (word80 [1,0x10000,0,0,0x10000000000000001])
  | 3 => (word80 [0x10000,0,0,1])
  | 4 => (word80 [0x100000000,0x1000000000000,0x10000000000000001])
  | 5 => (word80 [0x1000000000000,1])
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 4 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 152) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 152) :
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

def kwDir (u p n : Bool) : Prop := p≠n ∧ (u=false → p=true)
structure PolarRooms (u : Bool) (S : Finset Sig) (T : Sig) where
  owns : Sig → Row → Row → Prop
  total : ∀ p n, bit p T=true → bit n T=false → ∃ v, owns v p n
  valid : ∀ {v p n}, owns v p n → v∈S ∧ kwDir u (bit p v) (bit n v)
  unique : ∀ {v w p n}, owns v p n → owns w p n → v=w
  rect : ∀ {v p n p' n'}, owns v p n' → owns v p' n → owns v p n

def polarLeaf (u : Bool) (T : Sig) : PolarRooms u {T} T where
  owns v p n := v=T ∧ bit p T=true ∧ bit n T=false
  total p n hp hn := ⟨T,rfl,hp,hn⟩
  valid := by rintro v p n ⟨rfl,hp,hn⟩; exact ⟨by simp,by simp [kwDir,hp,hn]⟩
  unique := by rintro v w p n ⟨rfl,_,_⟩ ⟨eq,_,_⟩; exact eq.symm
  rect := by rintro v p n p' n' ⟨e,hp,_⟩ ⟨_,_,hn⟩; exact ⟨e,hp,hn⟩

def kwBoolGate (d : Nat) (x y : Bool) : Bool :=
  if d=0 then x && y else if d=1 then x || y else if d=2 then x && !y else !x && y
def kwTurn (d : Nat) (a : Bool) :=
  (if d=3 then !a else a) == decide (d=1)
def kwTurnGate (d : Nat) (p n value : Bool) :=
  if value=decide (d=1) then kwTurn d p else kwTurn d n
theorem kwGateTable : ∀ (u : Bool) (d : Fin 4) (pa pb na nb : Bool),
    allowed u d.val → kwDir u (kwBoolGate d.val pa pb) (kwBoolGate d.val na nb) →
      kwDir u (if kwTurnGate d.val pa na (kwBoolGate d.val pa pb) then pa else pb)
        (if kwTurnGate d.val pa na (kwBoolGate d.val pa pb) then na else nb) := by
  unfold kwDir allowed
  decide +kernel

def polarFork {u : Bool} {U : Finset Sig} {T a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : a∉U) (hb : b∉U) (hz : bin d a b∉U)
    (H : PolarRooms u (insert (bin d a b) U) T) : PolarRooms u (insert a (insert b U)) T := by
  let z := bin d a b
  let branch := fun r : Row => if kwTurn d (bit r a) then a else b
  let sel := fun p n : Row => if bit p z=decide (d=1) then branch p else branch n
  have pick (p n) : sel p n=a ∨ sel p n=b := by
    dsimp only [sel,branch]; split <;> split <;> simp
  have outside (p n) : sel p n ∉ U := by
    rcases pick p n with eq | eq
    · simpa only [eq] using ha
    · simpa only [eq] using hb
  have separates (p n) (h : kwDir u (bit p z) (bit n z)) :
      kwDir u (bit p (sel p n)) (bit n (sel p n)) := by
    have lt : d<4 := by rcases hd with h | ⟨_,h⟩ <;> omega
    have gate (r : Row) : bit r z = kwBoolGate d (bit r a) (bit r b) := by
      dsimp only [z,kwBoolGate,bin]; split_ifs <;> simp [bit,r.isLt]
    have ok := kwGateTable u ⟨d,lt⟩ (bit p a) (bit p b) (bit n a) (bit n b) hd
      (by simpa only [←gate] using h)
    change kwDir u (if kwTurnGate d (bit p a) (bit n a) (kwBoolGate d (bit p a) (bit p b)) then _ else _)
      (if kwTurnGate d (bit p a) (bit n a) (kwBoolGate d (bit p a) (bit p b)) then _ else _) at ok
    rw [←gate] at ok
    by_cases side : bit p z=decide (d=1)
    · cases ha : kwTurn d (bit p a) <;> simpa only [sel,side,ite_true,branch,kwTurnGate,ha,
        Bool.false_eq_true,ite_false] using ok
    · cases ha : kwTurn d (bit n a) <;> simpa only [sel,side,ite_false,branch,kwTurnGate,ha,
        Bool.false_eq_true,ite_true] using ok
  refine { owns := fun v p n => (v∈U ∧ H.owns v p n) ∨ (v=sel p n ∧ H.owns z p n)
           total := ?_
           valid := ?_
           unique := ?_
           rect := ?_ }
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with eq | mem
    · have vz : v=z := eq
      refine ⟨sel p n,Or.inr ⟨rfl,?_⟩⟩
      rw [←vz]
      exact hv
    · exact ⟨v,Or.inl ⟨mem,hv⟩⟩
  · intro v p n h
    rcases h with ⟨mem,hv⟩ | ⟨e,hv⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem),(H.valid hv).2⟩
    · subst v
      have inS : sel p n ∈ insert a (insert b U) := by
        rcases pick p n with eq | eq <;> simp [eq]
      exact ⟨inS,separates p n (H.valid hv).2⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨ve,hv⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨we,hw⟩
    · exact H.unique hv hw
    · apply False.elim
      apply hz
      change z∈U
      rw [←H.unique hv hw]
      exact vU
    · apply False.elim
      apply hz
      change z∈U
      rw [←H.unique hw hv]
      exact wU
    · exact ve.trans we.symm
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨ve,hv⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨we,hw⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact False.elim (outside p' n (we ▸ vU))
    · exact False.elim (outside p n' (ve ▸ wU))
    · refine Or.inr ⟨?_,H.rect hv hw⟩
      have e : bit p z = bit p' z := by
        have v1 := (H.valid (H.rect hv hw)).2.1
        have v2 := (H.valid hw).2.1
        cases ep : bit p z <;> cases ep' : bit p' z <;> cases en : bit n z <;> simp_all
      by_cases h : bit p z=decide (d=1)
      · simpa only [sel,h,ite_true] using ve
      · have h' : bit p' z≠decide (d=1) := e ▸ h
        simpa only [sel,h,h',ite_false] using we

theorem kwWidth {u T k S} (h : Live u T k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf tail ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a:=a) (insert b U)
    have h2 := Finset.card_insert_le (a:=b) U
    omega

theorem polarTight {u T k S} (run : Live u T k S) (tight : S.card=k+1) :
    Nonempty (PolarRooms u S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact ⟨polarLeaf u T⟩
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b∉U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := kwWidth tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le (a:=a) (insert b U)
    have le2 := Finset.card_insert_le (a:=b) U
    have ha : a∉U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a∈insert b U)] at tight
      omega
    have hb : b∉U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    exact ⟨polarFork hd ha hb fresh H⟩

def polarOnly (u : Bool) (S : Finset Sig) (T v : Sig) (p n : Row) :=
  bit p T=true ∧ bit n T=false ∧ ∀ w∈S, kwDir u (bit p w) (bit n w) → w=v

theorem polarOwn {u S T v p n} (H : PolarRooms u S T) (one : polarOnly u S T v p n) : H.owns v p n := by
  obtain ⟨w,hw⟩ := H.total p n one.1 one.2.1
  have eq := one.2.2 w (H.valid hw).1 (H.valid hw).2
  exact eq ▸ hw

theorem polarCross {u S T k a b p n pa pb na nb} (size : k+1=S.card) (different : a≠b)
    (A : polarOnly u S T a p na) (B : polarOnly u S T b p nb)
    (C : polarOnly u S T a pa n) (D : polarOnly u S T b pb n) : Impossible u T k S := by
  intro j hj run
  have lb := kwWidth run
  have tight : S.card=j+1 := by omega
  obtain ⟨H⟩ := polarTight run tight
  exact different (H.unique (H.rect (polarOwn H A) (polarOwn H C)) (H.rect (polarOwn H B) (polarOwn H D)))
def kwProbe (xs q : Nat) : Row := Fin.ofNat 512 ((xs >>> (9*q)) &&& 511)
def CutRow (g : Forest) (k start n : Nat) : Prop :=
  ∀ j, start≤j → j<start+n → nodeVerified g k j=true ∨ Impossible g.mode (targetOf g) k (stateSet g k j).toFinset
theorem mixedEmpty (g : Forest) (k a : Nat) : CutRow g k a 0 := by
  intro j lo hi
  omega
theorem checkedRow {g k a n} (h : block g k a n=true) : CutRow g k a n :=
  fun j lo hi => Or.inl (block_at h j lo hi)
theorem joinRow {g k a x y} (first : CutRow g k a x) (last : CutRow g k (a+x) y) :
    CutRow g k a (x+y) := by
  intro j lo hi
  by_cases e : j<a+x
  · exact first j lo e
  · exact last j (by omega) (by omega)
def mixedTables (g : Forest) (top : Nat) := ∀ k ≤ top, CutRow g k 0 (g.levels k).1
theorem mixedForest (g : Forest) (top : Nat) (prior : Nat → Nat)
    (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geometry : graphValid g prior=true) (rows : mixedTables g top) :
    ∀ k ≤ top, ∀ i < (g.levels k).1, Impossible g.mode (targetOf g) k (stateSet g k i).toFinset := by
  simp only [graphValid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at geometry
  intro k
  induction k with
  | zero =>
    intro hk i hi
    rcases rows 0 hk i (by omega) (by omega) with checked | done
    · exact nodeVerified_sound g 0 i (chart_pairs geometry.1.1.1 geometry.1.1.2)
        (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2 (by omega) checked
    · exact done
  | succ k ih =>
    intro hk i hi
    rcases rows _ hk i (by omega) (by omega) with checked | done
    · exact nodeVerified_sound g _ i (chart_pairs geometry.1.1.1 geometry.1.1.2)
        (fun x hx => col_sound _ prior lower (geometry.1.2 x hx)) geometry.2
        (fun _ => by simpa using ih (by omega)) checked
    · exact done
theorem mixedRoot {g top prior k i ws} (lower : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior=true) (blocks : mixedTables g top) (le : k≤top)
    (idx : indexedRoot g k i ws=true) : Impossible g.mode (targetOf g) k ws.toFinset := by
  simp only [indexedRoot,Bool.and_eq_true,decide_eq_true_eq] at idx
  rw [←sameWords_sound idx.2]
  exact mixedForest g top prior lower geom blocks _ le i idx.1
def polarCell (ws : List Sig) (T v : Sig) (p n : Row) :=
  bit p T && !bit n T && ws.all (fun w => (bit p w==bit n w) || w==v)
theorem polarCell_sound {ws T v p n} (h : polarCell ws T v p n=true) :
    polarOnly true ws.toFinset T v p n := by
  simp only [polarCell,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro w hw sep
  have e : (bit p w==bit n w)=false := beq_eq_false_iff_ne.mpr sep.1
  simpa only [e,Bool.false_or,beq_iff_eq] using h.2 w (List.mem_toFinset.mp hw)
def polarWord (T : Sig) (ws : List Sig) (k v : Nat) :=
  let a := ws.getD (v &&& 15) zero
  let b := ws.getD ((v >>> 4) &&& 15) zero
  let pos := kwProbe (v >>> 8)
  let negs := kwProbe (v >>> 35)
  decide (k+1=ws.toFinset.card) && decide (a≠b) &&
    polarCell ws T a (pos 0) (negs 1) && polarCell ws T b (pos 0) (negs 2) &&
    polarCell ws T a (pos 1) (negs 0) && polarCell ws T b (pos 2) (negs 0)
theorem polarWord_sound {T ws k v} (h : polarWord T ws k v=true) : Impossible true T k ws.toFinset := by
  simp only [polarWord,Bool.and_eq_true,decide_eq_true_eq] at h
  exact polarCross h.1.1.1.1.1 h.1.1.1.1.2 (polarCell_sound h.1.1.1.2)
    (polarCell_sound h.1.1.2) (polarCell_sound h.1.2) (polarCell_sound h.2)
def polarSeries (g : Forest) (k start n : Nat) (data : Nat→Nat) :=
  (List.range n).all (fun j =>
    let r := packedAt data (64*j) 64
    if r=0 then nodeVerified g k (start+j) else polarWord (targetOf g) (stateSet g k (start+j)) k r)
theorem polarBlock {g k start n data} (mode : g.mode=true)
    (ok : polarSeries g k start n data=true) : CutRow g k start n := by
  intro j lo hi
  have h := List.all_eq_true.mp ok (j-start) (List.mem_range.mpr (by omega))
  have e : start+(j-start)=j := by omega
  split at h
  · left; simpa only [e] using h
  · right; rw [mode]
    apply polarWord_sound
    simpa only [e] using h
theorem mixedLower {g prior i hints} (low : ∀ q, Lower g.mode (varsX q) (graphGoal q) (prior q))
    (geom : graphValid g prior = true) (blocks : mixedTables g g.cap)
    (idx : indexedRoot g g.cap i (vars g.mask) = true) (hp : properB (targetOf g) = true)
    (ess : checkEssential (targetOf g) (vars g.mask) (graphPairs g.mask hints) = true)
    (all : (graphPairs g.mask hints).map Prod.fst = vars g.mask) :
    Lower g.mode (vars g.mask) (targetOf g) (g.cap+1) := by
  apply lower_impossible (proper_of _ hp) (essential_plain ess).1 (essential_plain ess).2 _ (mixedRoot low geom blocks (Nat.le_refl _) idx)
  intro a ha
  apply essential_ok ess a
  rw [all]
  exact List.mem_toFinset.mpr ha



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[7,6]⟩,⟨.or,[4,3]⟩,⟨.or,[4,2]⟩,⟨.or,[3,0]⟩,⟨.or,[8,5]⟩,⟨.or,[8,0]⟩,⟨.or,[5,10]⟩,⟨.or,[12,9]⟩,⟨.and,[13,14]⟩,⟨.and,[15,1]⟩,⟨.and,[12,11]⟩,⟨.and,[4,2]⟩,⟨.or,[16,17]⟩,⟨.or,[20,18]⟩,⟨.or,[21,19]⟩], 22⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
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


def sevenInputs : List Sig := vars 255
def sampleSeven (r : Row) (i : Fin 8) : Bool := bit r (sevenInputs.getD i.val zero)
theorem sevenList : List.ofFn (fun i : Fin 8 => sevenInputs.getD i.val zero) = sevenInputs := rfl
theorem sevenSampled (r : Row) : List.ofFn (sampleSeven r) = sevenInputs.map (bit r) := by
  rw [←sevenList,List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sevenTable : ∀ r : Row, bit r graph = target (sampleSeven r) := by decide +kernel

theorem sevenEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates sevenInputs).getD i zero) =
      (C.wires (List.ofFn (sampleSeven r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sevenSampled]
  rfl

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([2, 3, 0, 1, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([2, 3, 0, 1, 0, 0, 0, 0] : List Nat).getD i.val 0))

set_option maxHeartbeats 1000000 in
theorem allSevenRequired :
    (∀ i : Fin 8, bit (lowRow i) graph ≠ bit (highRow i) graph) ∧
    (∀ i j : Fin 8, i ≠ j →
      bit (lowRow i) (sevenInputs.getD j.val zero) =
      bit (highRow i) (sevenInputs.getD j.val zero)) := by decide +kernel

theorem physicalSigned (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k sevenInputs.toFinset := by
  have goalEq : (execute C.gates sevenInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (sevenEval C legal C.output r).trans ((computes (sampleSeven r)).trans (sevenTable r).symm)
  have out := get_rep (u:=true) (execute C.gates sevenInputs) C.output
  rw [goalEq] at out
  unfold Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=true) C.gates sevenInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : sevenInputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ sevenInputs) : ∃ i : Fin 8, sevenInputs.getD i.val zero = a := by
    rw [←sevenList] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = sevenInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run sevenInputs (sevenInputs.getD i.val zero) sub (lowRow i) (highRow i)
        (allSevenRequired.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply allSevenRequired.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨k,hk,eq ▸ run⟩

theorem replaceShort 
    (lower : Impossible true graph 13 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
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
def g21Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f])),(BitVec.ofNat 152 (word80 [0x492049204920492049,0x20492049204920492049]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7])),(BitVec.ofNat 152 (word80 [0x924092409240924092,0x40924092409240924092]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8])),(BitVec.ofNat 152 (word80 [0x248124812481248124,0x81248124812481248124]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g21C : List ColumnInfo := []
def g21A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g21D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x7
def g21L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g21D3)
  | _ => emptyPacking
def g21I (_ _ : Nat) : Option (Nat × Nat) := none
def g21 : Forest := ⟨21,3,fun i => g21Y[i]?.getD (0,0),g21C,g21A,g21L,g21I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21P3_0 : CutRow g21 3 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g21B3 : CutRow g21 3 0 1 := g21P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21T : mixedTables g21 3 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g21 0 0
  · exact mixedEmpty g21 1 0
  · exact mixedEmpty g21 2 0
  · exact g21B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21G : graphValid g21 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low21 : Lower true (varsX 21) (graphGoal 21) 4 := mixedLower (g:=g21) (i:=0) (hints:=2) (before_sound [] baseKnown) g21G g21T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K21 := extendKnown [] 4 [(21,[]),(42,[16,50,84]),(69,[100,84]),(74,[16,50,100,84]),(81,[66,50,99,83]),(82,[16,66,50,99,83]),(84,[32,16,65,49,99,83]),(97,[82,50,100]),(98,[16,82,50,100]),(104,[48,16,82,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) baseKnown low21 (by decide +kernel)
def g23Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfdf00fff81fc7e3ffb,0xe01fff03f8fc7ff7c03f])),(BitVec.ofNat 152 (word80 [0x45c09245142904808b,0x81248a28520901170249]))),((BitVec.ofNat 152 (word80 [0xe6a8703ffe007fc7cd,0x50e07ffc00ff8f9aa1c0])),(BitVec.ofNat 152 (word80 [0x96a9b6d618b228112d,0x536dac316450225aa6db]))),((BitVec.ofNat 152 (word80 [0xfbb781ffffff8007f7,0x6f03ffffff000feede07])),(BitVec.ofNat 152 (word80 [0x235249820c0312204,0x6a49304180624408d492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8])),(BitVec.ofNat 152 (word80 [0x249204100400400,0x4924082008008000924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g23C : List ColumnInfo := [(2,0,21,0,4)]
def g23A : List (List Nat) := [[],[32]]
def g23D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g23L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g23D4)
  | _ => emptyPacking
def g23I (_ _ : Nat) : Option (Nat × Nat) := none
def g23 : Forest := ⟨23,4,fun i => g23Y[i]?.getD (0,0),g23C,g23A,g23L,g23I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23P4_0 : CutRow g23 4 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g23B4 : CutRow g23 4 0 1 := g23P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23T : mixedTables g23 4 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g23 0 0
  · exact mixedEmpty g23 1 0
  · exact mixedEmpty g23 2 0
  · exact mixedEmpty g23 3 0
  · exact g23B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g23G : graphValid g23 (boundsBefore K21) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low23 : Lower true (varsX 23) (graphGoal 23) 5 := mixedLower (g:=g23) (i:=0) (hints:=66) (before_sound K21 V21) g23G g23T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K23 := extendKnown K21 5 [(23,[]),(43,[16,50,84]),(53,[32,81,64,49]),(58,[48,65,82]),(71,[100,84]),(75,[16,50,100,84]),(77,[49,100,84]),(78,[16,32,48,100,84]),(89,[49,66,98,82]),(92,[32,49,64,16,97,81]),(102,[16,32,80,48,100]),(108,[48,33,81,100]),(116,[32,81,64,48,99]),(120,[48,65,82,97,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V23 : Known true K23 := extend_ok (m:=23) V21 low23 (by decide +kernel)
def g27Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x2fc38ff01fff1ff02,0xfc38ff01fff1ff02fc38])),(BitVec.ofNat 152 (word80 [0x42ccdb2a5451240242,0xccdb2a5451240242ccdb]))),((BitVec.ofNat 152 (word80 [0xfdcbc7fffe07fe3ffd,0xcbc7fffe07fe3ffdcbc7])),(BitVec.ofNat 152 (word80 [0x1448490c1860408414,0x48490c18604084144849]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xece607fffff8003fec,0xe607fffff8003fece607])),(BitVec.ofNat 152 (word80 [0x8a7b6b06085892808,0xa7b6b06085892808a7b6]))),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8])),(BitVec.ofNat 152 (word80 [0x893124c08106003089,0x3124c081060030893124]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g27C : List ColumnInfo := []
def g27A : List (List Nat) := [[],[48,65]]
def g27D3 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xf
def g27L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g27D3)
  | _ => emptyPacking
def g27I (_ _ : Nat) : Option (Nat × Nat) := none
def g27 : Forest := ⟨27,3,fun i => g27Y[i]?.getD (0,0),g27C,g27A,g27L,g27I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P3_0 : CutRow g27 3 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B3 : CutRow g27 3 0 1 := g27P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27T : mixedTables g27 3 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g27 0 0
  · exact mixedEmpty g27 1 0
  · exact mixedEmpty g27 2 0
  · exact g27B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27G : graphValid g27 (boundsBefore K23) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low27 : Lower true (varsX 27) (graphGoal 27) 4 := mixedLower (g:=g27) (i:=0) (hints:=4148) (before_sound K23 V23) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K23 4 [(27,[]),(30,[32]),(39,[16,50,84]),(45,[32,81,16,64]),(54,[32,83]),(57,[48,16,33,66,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V23 low27 (by decide +kernel)
def g83Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7])),(BitVec.ofNat 152 (word80 [0x51d124928a290a051,0xd124928a290a051d1249]))),((BitVec.ofNat 152 (word80 [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38])),(BitVec.ofNat 152 (word80 [0x884b924930c3210884,0xb924930c3210884b9249]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f])),(BitVec.ofNat 152 (word80 [0x100024924104020100,0x2492410402010002492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0])),(BitVec.ofNat 152 (word80 [0x200049248208040200,0x4924820804020004924]))),(0x0,0x0),(0x0,0x0)]
def g83C : List ColumnInfo := [(1,0,82,0,4)]
def g83A : List (List Nat) := [[],[100],[16],[16,100]]
def g83D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1f
def g83L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g83D4)
  | _ => emptyPacking
def g83I (_ _ : Nat) : Option (Nat × Nat) := none
def g83 : Forest := ⟨83,4,fun i => g83Y[i]?.getD (0,0),g83C,g83A,g83L,g83I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83P4_0 : CutRow g83 4 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g83B4 : CutRow g83 4 0 1 := g83P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83T : mixedTables g83 4 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g83 0 0
  · exact mixedEmpty g83 1 0
  · exact mixedEmpty g83 2 0
  · exact mixedEmpty g83 3 0
  · exact g83B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g83G : graphValid g83 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low83 : Lower true (varsX 83) (graphGoal 83) 5 := mixedLower (g:=g83) (i:=0) (hints:=68) (before_sound K27 V27) g83G g83T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K83 := extendKnown K27 5 [(83,[]),(86,[16,32]),(90,[48,65,32]),(99,[84]),(101,[32,81,16,64]),(113,[64,81,33,50]),(114,[64,81,32,50,49])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V83 : Known true K83 := extend_ok (m:=83) V27 low83 (by decide +kernel)
def g85Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff])),(BitVec.ofNat 152 (word80 [0x820404444444210408,0x8888888420810111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f])),(BitVec.ofNat 152 (word80 [0x40808888888420810,0x11111110841020222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0])),(BitVec.ofNat 152 (word80 [0x81011111110841020,0x22222221082040444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc03ffc003fffff80,0x7ff8007fffff00fff000])),(BitVec.ofNat 152 (word80 [0x102022222221082040,0x44444442104080888888]))),(0x0,0x0),(0x0,0x0)]
def g85C : List ColumnInfo := [(1,0,84,0,4),(4,0,81,0,4),(16,0,69,0,4),(64,0,21,0,4)]
def g85A : List (List Nat) := [[],[100],[66],[66,98],[98,66],[98],[32],[32,100],[32,64],[32,64,96],[32,96,64],[32,96],[64,32],[64,32,98],[64],[64,96],[64,98],[64,98,32],[96,32,66],[96,32],[96,64],[96],[96,66,32],[96,66]]
def g85D3 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x8028,0x23ea6a1221e12148110])
def g85D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x609085870,0x2fd0910bd42443e48110])
def g85H4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xe8
def g85D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0xd1027d10
def g85H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x69584007236,0x2e0000046b0c004])
def g85D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3904f
def g85H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x3c000,0x681d00082002442a])
def g85L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g85D3)
  | 4 => (3,2,2,0,0,5,0,g85D4)
  | 5 => (1,1,2,0,0,0,0,g85D5)
  | 6 => (1,0,2,0,0,0,0,g85D6)
  | _ => emptyPacking
def g85I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupWord 1 2 0 5 1 0 g85H4
  | 5 => lookupWord 2 13 3 9 2 3 g85H5
  | 6 => lookupWord 1 11 0 9 0 5 g85H6
  | _ => fun _ => none
def g85 : Forest := ⟨85,6,fun i => g85Y[i]?.getD (0,0),g85C,g85A,g85L,g85I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P3_0 : CutRow g85 3 0 2 := by
  apply checkedRow
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B3 : CutRow g85 3 0 2 := g85P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P4_0 : CutRow g85 4 0 3 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B4 : CutRow g85 4 0 3 := g85P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P5_0 : CutRow g85 5 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B5 : CutRow g85 5 0 1 := g85P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P6_0 : CutRow g85 6 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B6 : CutRow g85 6 0 1 := g85P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85T : mixedTables g85 6 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g85 0 0
  · exact mixedEmpty g85 1 0
  · exact mixedEmpty g85 2 0
  · exact g85B3
  · exact g85B4
  · exact g85B5
  · exact g85B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85G : graphValid g85 (boundsBefore K83) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 7 := mixedLower (g:=g85) (i:=0) (hints:=2) (before_sound K83 V83) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K83 7 [(85,[]),(106,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V83 low85 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf003ff87fe1fffc01f,0xfff87fffe474a4007c1f])),(BitVec.ofNat 152 (word80 [0xa12845108440228940,0xa01108826014a45294a5]))),((BitVec.ofNat 152 (word80 [0xfffc0007ffe1ffffe0,0xfffffc0335be20f83e0])),(BitVec.ofNat 152 (word80 [0xc030162028040b0182,0xc0a00108225922318c63]))),((BitVec.ofNat 152 (word80 [0xfffffff80001ffffff,0xf0007ffccfd11df0001f])),(BitVec.ofNat 152 (word80 [0x240980130884c0203,0x2c2120087c108a5294a]))),((BitVec.ofNat 152 (word80 [0x1ffffff,0xffff80004d2fe80003e0])),(BitVec.ofNat 152 (word80 [0xb82e045c111702c14,0xb005c104d26c9ce739c]))),((BitVec.ofNat 152 (word80 [0xfffffffffffe000000,0x33aa61bfffc00])),(BitVec.ofNat 152 (word80 [0xc0300060001803018,0xc046021182211084210]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(0,8,21,2,5),(8,0,23,0,5),(2,8,21,0,4),(1,0,30,0,4),(4,0,27,0,4)]
def g31A : List (List Nat) := [[],[32]]
def g31D4 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5bd4940
def g31D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x2012,0x260d140ff40fd40fd20])
def g31H5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1
def g31D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x18d09f
def g31H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x357,0x200000000000000a9b58])
def g31L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g31D4)
  | 5 => (3,1,3,0,0,5,0,g31D5)
  | 6 => (1,0,3,0,0,0,0,g31D6)
  | _ => emptyPacking
def g31I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g31H5
  | 6 => lookupWord 1 19 0 7 2 1 g31H6
  | _ => fun _ => none
def g31 : Forest := ⟨31,6,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P4_0 : CutRow g31 4 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B4 : CutRow g31 4 0 1 := g31P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : CutRow g31 5 0 3 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : CutRow g31 5 0 3 := g31P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P6_0 : CutRow g31 6 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B6 : CutRow g31 6 0 1 := g31P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31T : mixedTables g31 6 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g31 0 0
  · exact mixedEmpty g31 1 0
  · exact mixedEmpty g31 2 0
  · exact mixedEmpty g31 3 0
  · exact g31B4
  · exact g31B5
  · exact g31B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31G : graphValid g31 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 7 := mixedLower (g:=g31) (i:=0) (hints:=4146) (before_sound K85 V85) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K85 7 [(31,[]),(47,[16,50,84]),(61,[32,81,64]),(62,[48,65,82,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V85 low31 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff00ffffc3fff007fe,0x1ff0fffff85e060f00ff])),(BitVec.ofNat 152 (word80 [0xa0a05008800a05014,0x40220020980602111111]))),((BitVec.ofNat 152 (word80 [0xffff007ffc3ffff800,0x1fff0ff01cb4b9f00f00])),(BitVec.ofNat 152 (word80 [0x2c0c16050082c06058,0x81402042189431333333]))),((BitVec.ofNat 152 (word80 [0xffffff80003fffffff,0xe0000fff23b56600f00f])),(BitVec.ofNat 152 (word80 [0x301018261113048260,0x984448021b064666666]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffff,0xfffff000134bf800fff0])),(BitVec.ofNat 152 (word80 [0x40a0a0482224090480,0x12000904024988888888]))),((BitVec.ofNat 152 (word80 [0xffffffffffc0000000,0xcea8c5ff0000])),(BitVec.ofNat 152 (word80 [0x80c0c07000380e0701,0x1c088e084628c4cccccc]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(2,0,53,0,5)]
def g55A : List (List Nat) := [[],[64,81]]
def g55D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g55L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g55D5)
  | _ => emptyPacking
def g55I (_ _ : Nat) : Option (Nat × Nat) := none
def g55 : Forest := ⟨55,5,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_0 : CutRow g55 5 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : CutRow g55 5 0 1 := g55P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : mixedTables g55 5 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g55 0 0
  · exact mixedEmpty g55 1 0
  · exact mixedEmpty g55 2 0
  · exact mixedEmpty g55 3 0
  · exact mixedEmpty g55 4 0
  · exact g55B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 6 := mixedLower (g:=g55) (i:=0) (hints:=66) (before_sound K31 V31) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K31 6 [(55,[]),(59,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V31 low55 (by decide +kernel)
def g79Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc01ff87fc3fff00,0xffff1ffed2e680007c1f])),(BitVec.ofNat 152 (word80 [0x222894451108808a4a,0xa02444252268a5294a5]))),((BitVec.ofNat 152 (word80 [0xffffe0007ffc3ffff,0xffffe11773400f83e0])),(BitVec.ofNat 152 (word80 [0x40b018162050082c0c,0x2c140089146346318c63]))),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,0xff001ffce8f541f0001f])),(BitVec.ofNat 152 (word80 [0x84c120980261113010,0x30588900a8d154a5294a]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,0xffffe0005f98fe0003e0])),(BitVec.ofNat 152 (word80 [0x701c0e0438221c060,0x40600e104b9898c6318c]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80201000400020080,0x80801000000021084210]))),(0x0,0x0),(0x0,0x0)]
def g79C : List ColumnInfo := [(1,0,78,0,5),(2,0,77,0,5),(4,0,75,0,5),(8,0,71,0,5),(5,0,74,0,4),(10,0,69,0,4)]
def g79A : List (List Nat) := [[],[49],[16,50],[16,32,48],[32],[32,49],[48,16,33],[48,33]]
def g79D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x31825f635474,0x9bd89544426d6215110])
def g79D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0xc110204810001,0x882188201141080d176b,0xcc8d018160c02faa3a07,0xbd4940bfa8a81fb40502,0xfea8885f95110beaa221,0x7c54443f280885bd4940])
def g79H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x2200b0,0xe800d9000000b10000])
def g79D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x3140cc503,0x540a0380ff40fd40fd10])
def g79H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x3d99500000289,0x78645a100071bc800000,0x18300000001c000000,0x309910020725c81002d3])
def g79D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x1605f
def g79H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x3d00000120,0x6900000000000002,0xa20000000c0000040882,0x7e95999005c85540])
def g79L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g79D4)
  | 5 => (10,2,3,0,0,7,0,g79D5)
  | 6 => (3,1,3,0,0,6,0,g79D6)
  | 7 => (1,0,3,0,0,0,0,g79D7)
  | _ => emptyPacking
def g79I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 13 0 8 2 2 g79H5
  | 6 => lookupWord 4 29 0 10 4 2 g79H6
  | 7 => lookupWord 3 31 3 9 2 3 g79H7
  | _ => fun _ => none
def g79 : Forest := ⟨79,7,fun i => g79Y[i]?.getD (0,0),g79C,g79A,g79L,g79I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4_0 : CutRow g79 4 0 3 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B4 : CutRow g79 4 0 3 := g79P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5_0 : CutRow g79 5 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P5_1 : CutRow g79 5 1 9 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B5 : CutRow g79 5 0 10 := (@joinRow g79 5 0 1 9 g79P5_0 g79P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P6_0 : CutRow g79 6 0 3 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B6 : CutRow g79 6 0 3 := g79P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P7_0 : CutRow g79 7 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B7 : CutRow g79 7 0 1 := g79P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79T : mixedTables g79 7 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g79 0 0
  · exact mixedEmpty g79 1 0
  · exact mixedEmpty g79 2 0
  · exact mixedEmpty g79 3 0
  · exact g79B4
  · exact g79B5
  · exact g79B6
  · exact g79B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79G : graphValid g79 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low79 : Lower true (varsX 79) (graphGoal 79) 8 := mixedLower (g:=g79) (i:=0) (hints:=4146) (before_sound K55 V55) g79G g79T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K79 := extendKnown K55 8 [(79,[]),(124,[32,49,64,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V79 : Known true K79 := extend_ok (m:=79) V55 low79 (by decide +kernel)
def g87Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff0ff01fe3f8ffe0,0x3fc7f1ffd675000f00ff])),(BitVec.ofNat 152 (word80 [0xa0a20a14148120142,0x82902402163411111111]))),((BitVec.ofNat 152 (word80 [0xff000fffe003ff1fff,0xc007fe3f317a00f00f00])),(BitVec.ofNat 152 (word80 [0x2c2c42c18590a04583,0xb214084b17a33333333]))),((BitVec.ofNat 152 (word80 [0xffffffc001fff,0xfff8003fede10f00f00f])),(BitVec.ofNat 152 (word80 [0x303083020600c48604,0xc01890829c122222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffff0000000001fff,0xffffffc01388f000fff0])),(BitVec.ofNat 152 (word80 [0x404004040801000808,0x10020010000044444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffffe000,0x2816ffff0000])),(BitVec.ofNat 152 (word80 [0x808008081002001010,0x20040020000088888888]))),(0x0,0x0),(0x0,0x0)]
def g87C : List ColumnInfo := [(2,0,85,0,7)]
def g87A : List (List Nat) := [[],[100],[32],[32,100]]
def g87D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g87L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g87D7)
  | _ => emptyPacking
def g87I (_ _ : Nat) : Option (Nat × Nat) := none
def g87 : Forest := ⟨87,7,fun i => g87Y[i]?.getD (0,0),g87C,g87A,g87L,g87I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87P7_0 : CutRow g87 7 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g87B7 : CutRow g87 7 0 1 := g87P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87T : mixedTables g87 7 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g87 0 0
  · exact mixedEmpty g87 1 0
  · exact mixedEmpty g87 2 0
  · exact mixedEmpty g87 3 0
  · exact mixedEmpty g87 4 0
  · exact mixedEmpty g87 5 0
  · exact mixedEmpty g87 6 0
  · exact g87B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87G : graphValid g87 (boundsBefore K79) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low87 : Lower true (varsX 87) (graphGoal 87) 8 := mixedLower (g:=g87) (i:=0) (hints:=66) (before_sound K79 V79) g87G g87T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K87 := extendKnown K79 8 [(87,[]),(117,[32,81,64,49]),(122,[48,65,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V87 : Known true K87 := extend_ok (m:=87) V79 low87 (by decide +kernel)
def g91Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff007f87f87ffc0,0x3fff8ffc48be5000f0f0])),(BitVec.ofNat 152 (word80 [0x5442a1505109100a8a,0x85092009489a53333333]))),((BitVec.ofNat 152 (word80 [0x1ffff8007ff87fff,0xc07ff1ffbb19600f0f0f])),(BitVec.ofNat 152 (word80 [0x1880c0606202010303,0x6020410290941111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xff8001ff941fb0f0000f])),(BitVec.ofNat 152 (word80 [0x610b0582802c222c0c,0x82c48a01416b6666666]))),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06030430443010,0x103000c20264a4444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008040040004020,0x20400100000008888888]))),(0x0,0x0),(0x0,0x0)]
def g91C : List ColumnInfo := [(1,0,90,0,5),(2,0,89,0,5),(8,0,83,0,5),(16,0,75,0,5)]
def g91A : List (List Nat) := [[],[48,65]]
def g91D6 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x4689f
def g91L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g91D6)
  | _ => emptyPacking
def g91I (_ _ : Nat) : Option (Nat × Nat) := none
def g91 : Forest := ⟨91,6,fun i => g91Y[i]?.getD (0,0),g91C,g91A,g91L,g91I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P6_0 : CutRow g91 6 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B6 : CutRow g91 6 0 1 := g91P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91T : mixedTables g91 6 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g91 0 0
  · exact mixedEmpty g91 1 0
  · exact mixedEmpty g91 2 0
  · exact mixedEmpty g91 3 0
  · exact mixedEmpty g91 4 0
  · exact mixedEmpty g91 5 0
  · exact g91B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91G : graphValid g91 (boundsBefore K87) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low91 : Lower true (varsX 91) (graphGoal 91) 7 := mixedLower (g:=g91) (i:=0) (hints:=4148) (before_sound K87 V87) g91G g91T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K91 := extendKnown K87 7 [(91,[]),(94,[32]),(103,[16,50,84]),(109,[32,81,16,64]),(118,[32,83]),(121,[48,16,33,66,82])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V91 : Known true K91 := extend_ok (m:=91) V87 low91 (by decide +kernel)
def g93Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff0ff87ffc0,0x7fff8fffdcb91000f0ff])),(BitVec.ofNat 152 (word80 [0x244121202209100489,0x20920084c8901111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffff000fff87fff,0x80fff1ffb31f200f0f0f])),(BitVec.ofNat 152 (word80 [0x488240414412010902,0x14120410311602222222]))),((BitVec.ofNat 152 (word80 [0x1fffffff00007fff,0xff0001fc0c1ef0f00000])),(BitVec.ofNat 152 (word80 [0x710b8585805c222e0c,0x185c48a10c1ef7777777]))),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06060860443010,0x206000c20260b4444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080080004020,0x40800100000008888888]))),(0x0,0x0),(0x0,0x0)]
def g93C : List ColumnInfo := [(8,0,85,0,7)]
def g93A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g93D7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g93L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g93D7)
  | _ => emptyPacking
def g93I (_ _ : Nat) : Option (Nat × Nat) := none
def g93 : Forest := ⟨93,7,fun i => g93Y[i]?.getD (0,0),g93C,g93A,g93L,g93I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93P7_0 : CutRow g93 7 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g93B7 : CutRow g93 7 0 1 := g93P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93T : mixedTables g93 7 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g93 0 0
  · exact mixedEmpty g93 1 0
  · exact mixedEmpty g93 2 0
  · exact mixedEmpty g93 3 0
  · exact mixedEmpty g93 4 0
  · exact mixedEmpty g93 5 0
  · exact mixedEmpty g93 6 0
  · exact g93B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g93G : graphValid g93 (boundsBefore K91) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low93 : Lower true (varsX 93) (graphGoal 93) 8 := mixedLower (g:=g93) (i:=0) (hints:=24578) (before_sound K91 V91) g93G g93T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K93 := extendKnown K91 8 [(93,[]),(110,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V93 : Known true K93 := extend_ok (m:=93) V91 low93 (by decide +kernel)
def g115Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fe1fe01fe1fc3ffc,0x7ffe3ff1ecd460071c7])),(BitVec.ofNat 152 (word80 [0x141441414144088028,0x50a04802424506249249]))),((BitVec.ofNat 152 (word80 [0xfe001fffe001ffc3ff,0xf80ffc7fe17493038e38])),(BitVec.ofNat 152 (word80 [0x181881818188100830,0x60c08104095412249249]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffffffe0003ff,0xfff0007ffcc2f51c003f])),(BitVec.ofNat 152 (word80 [0xa0a10a0a0a00a11140,0x810512280082e1492492]))),((BitVec.ofNat 152 (word80 [0xffffe00000000003ff,0xffffff80003b4be00fc0])),(BitVec.ofNat 152 (word80 [0xc0c00c0c0c10c22181,0x2060030902a49492492]))),((BitVec.ofNat 152 (word80 [0xfffffffffffffffc00,0x30628fff000])),(BitVec.ofNat 152 (word80 [0x10010101001000202,0x4080040000000924924]))),(0x0,0x0),(0x0,0x0)]
def g115C : List ColumnInfo := [(1,0,114,0,5)]
def g115A : List (List Nat) := [[],[84],[16],[16,84],[64,81],[64,81,16],[80,65,16],[80,65]]
def g115D5 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3f
def g115L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g115D5)
  | _ => emptyPacking
def g115I (_ _ : Nat) : Option (Nat × Nat) := none
def g115 : Forest := ⟨115,5,fun i => g115Y[i]?.getD (0,0),g115C,g115A,g115L,g115I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115P5_0 : CutRow g115 5 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g115B5 : CutRow g115 5 0 1 := g115P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115T : mixedTables g115 5 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g115 0 0
  · exact mixedEmpty g115 1 0
  · exact mixedEmpty g115 2 0
  · exact mixedEmpty g115 3 0
  · exact mixedEmpty g115 4 0
  · exact g115B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g115G : graphValid g115 (boundsBefore K93) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low115 : Lower true (varsX 115) (graphGoal 115) 6 := mixedLower (g:=g115) (i:=0) (hints:=68) (before_sound K93 V93) g115G g115T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K115 := extendKnown K93 6 [(115,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V115 : Known true K115 := extend_ok (m:=115) V93 low115 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1ffff72ac9,0x182ea80003f8001fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044032080,0x180ca80a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe03d528,0x15d8c201fc000fe03f80])),(BitVec.ofNat 152 (word80 [0x300b00500008235028,0x150840060c183060c183]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffad8ce,0x83211e000007f000007f])),(BitVec.ofNat 152 (word80 [0x410c1160889000d84e,0x81201654a952a54a952a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f6,0x691ab3fe000000003f80])),(BitVec.ofNat 152 (word80 [0x8050058002e04804c4,0x2812b33870e1c3870e1c]))),((BitVec.ofNat 152 (word80 [0x91711,0xa28774000007ffffc000])),(BitVec.ofNat 152 (word80 [0x26026011300880711,0x228300a142850a142850]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0x38038021c01048913,0x424004c183060c183060]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(1,0,62,0,7),(2,0,61,0,7),(16,0,47,0,7),(32,0,31,0,7),(0,4,42,17,6),(4,0,59,0,6)]
def g63A : List (List Nat) := [[],[16,50,84],[64,81],[80,65,50]]
def g63D8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x2c6881bf
def g63L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g63D8)
  | _ => emptyPacking
def g63I (_ _ : Nat) : Option (Nat × Nat) := none
def g63 : Forest := ⟨63,8,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : CutRow g63 8 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : CutRow g63 8 0 1 := g63P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : mixedTables g63 8 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g63 0 0
  · exact mixedEmpty g63 1 0
  · exact mixedEmpty g63 2 0
  · exact mixedEmpty g63 3 0
  · exact mixedEmpty g63 4 0
  · exact mixedEmpty g63 5 0
  · exact mixedEmpty g63 6 0
  · exact mixedEmpty g63 7 0
  · exact g63B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K115) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 9 := mixedLower (g:=g63) (i:=0) (hints:=4146) (before_sound K115 V115) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K115 9 [(63,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V115 low63 (by decide +kernel)
def g95Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff801ffffe1fff9ae2,0x181cf000000fc003f03f])),(BitVec.ofNat 152 (word80 [0x450940500441101ac2,0x800f145145145145145]))),((BitVec.ofNat 152 (word80 [0xffffe007fffff8390b,0xb483500003f000fc0fc0])),(BitVec.ofNat 152 (word80 [0x160181602800213803,0xb40140c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xfffffff8001fffd03d,0x39712000fc003f00003f])),(BitVec.ofNat 152 (word80 [0x98020180b082400039,0x3171028a28a28a28a28a]))),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,0x8bc7903f000000000fc0])),(BitVec.ofNat 152 (word80 [0xe02c0a02c00b824628,0xbc6971c71c71c71c71c]))),((BitVec.ofNat 152 (word80 [0x4984,0x67ac8fc000003ffff000])),(BitVec.ofNat 152 (word80 [0x300c03010c044104,0x428c0410410410410410]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x2651,0x42404fffffffc0000000])),(BitVec.ofNat 152 (word80 [0x4010040010000000,0x820820820820820]))),(0x0,0x0),(0x0,0x0)]
def g95C : List ColumnInfo := [(2,0,93,0,8),(8,0,87,0,8),(16,0,79,0,8),(1,0,94,0,7),(4,0,91,0,7),(64,0,31,0,7),(5,0,90,0,5),(65,0,30,0,4),(68,0,27,0,4)]
def g95A : List (List Nat) := [[],[32]]
def g95D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [5,0xe3c1243e437695254120])
def g95D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x81c60d4c70c871,0x481c5c705328c82071b1,0xc32187c70572186ae8a5,0x42a00ff58950bfd8950d,0xf54950bf59520fe54120])
def g95H7 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3
def g95D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x1e851c6121c,0xa38c2461a403faa1fd20])
def g95H8 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5871007000920094f300
def g95D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5431021bf
def g95H9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x3c000a4000f000000
def g95L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g95D6)
  | 7 => (5,2,4,0,0,8,0,g95D7)
  | 8 => (2,1,4,0,0,6,0,g95D8)
  | 9 => (1,0,4,0,0,0,0,g95D9)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g95H7
  | 8 => lookupWord 1 11 0 8 3 1 g95H8
  | 9 => lookupWord 1 11 0 6 1 1 g95H9
  | _ => fun _ => none
def g95 : Forest := ⟨95,9,fun i => g95Y[i]?.getD (0,0),g95C,g95A,g95L,g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_0 : CutRow g95 6 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B6 : CutRow g95 6 0 1 := g95P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_0 : CutRow g95 7 0 4 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_4 : CutRow g95 7 4 1 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B7 : CutRow g95 7 0 5 := (@joinRow g95 7 0 4 1 g95P7_0 g95P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P8_0 : CutRow g95 8 0 2 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B8 : CutRow g95 8 0 2 := g95P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P9_0 : CutRow g95 9 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B9 : CutRow g95 9 0 1 := g95P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95T : mixedTables g95 9 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g95 0 0
  · exact mixedEmpty g95 1 0
  · exact mixedEmpty g95 2 0
  · exact mixedEmpty g95 3 0
  · exact mixedEmpty g95 4 0
  · exact mixedEmpty g95 5 0
  · exact g95B6
  · exact g95B7
  · exact g95B8
  · exact g95B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95G : graphValid g95 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low95 : Lower true (varsX 95) (graphGoal 95) 10 := mixedLower (g:=g95) (i:=0) (hints:=4146) (before_sound K63 V63) g95G g95T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K95 := extendKnown K63 10 [(95,[]),(111,[16,50,84]),(125,[32,81,64]),(126,[48,65,82,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff003ff87fe1fffffa,0x261b1000007c1f003ff])),(BitVec.ofNat 152 (word80 [0xa02805100440020da,0x2011004210842108421]))),((BitVec.ofNat 152 (word80 [0xffffc0007ffe1ff05d,0x3ccb008000f83e007c00])),(BitVec.ofNat 152 (word80 [0x2c0301620280404259,0x3c43000c6318c6318c63]))),((BitVec.ofNat 152 (word80 [0xffffffff80001fff20,0xf4791e001f00000f801f])),(BitVec.ofNat 152 (word80 [0x302409801308848020,0xf4780218c6318c6318c6]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffe00010,0xab842f83e000000fffe0])),(BitVec.ofNat 152 (word80 [0x404812002400090400,0x1842da1084210842108]))),((BitVec.ofNat 152 (word80 [0xe,0x11bac77c00003ff00000])),(BitVec.ofNat 152 (word80 [0x80701c0438110e0804,0x1b8c7318c6318c6318c]))),((BitVec.ofNat 152 (word80 [0xc1,0x4514407fffffc0000000])),(BitVec.ofNat 152 (word80 [0x8020004000100000,0x42108421084210]))),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(2,0,117,0,8),(32,0,87,0,8),(34,0,85,0,7),(1,0,118,0,7),(16,0,103,0,7),(4,0,115,0,6),(64,0,55,0,6),(3,0,116,0,5),(5,0,114,0,5),(6,0,113,0,5),(18,0,101,0,5),(20,0,99,0,5),(33,0,86,0,5),(48,0,71,0,5),(66,0,53,0,5),(21,0,98,0,4),(65,0,54,0,4),(80,0,39,0,4)]
def g119A : List (List Nat) := [[],[64,81]]
def g119D4 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x930c0b,0x89caac6a1aa088760e49,0x7550d30442b232f32a86,0x9822139398595434c110])
def g119D5 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x521c21340c24389021,0x682003c1813f1ecf0753,0x91bcd8693318cc05d2d1,0x5ca8512712c9045210fc,0x78391b0a83c120541e00,0x9b583dd165442dc60265,0x54d10b958399543442ec,0x6026550d109b78759543,0x442ece157050d10db175,0x5c143442dce156354110,0xf516354d504436ca1d43,0x54110db18750d50443cc,0xa154354110f318550d50,0x443e45cd4354110f9153,0x50d50442dce156254110,0xde3825d5304427c61e65,0x4c110bd18399530442ec,0xe11654c110bd38359530,0x443d4995534c110f5165,0x54d30442ece1165c8110,0xbe382597204439559563,0x54d10f916350d50443d8,0x5895254110f926550d30,0x443e4595434c110f1153,0x50d50443645d5434c110])
def g119H5 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x300,0x1d5a80])
def g119D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x30490100389020a26,0x91c9024e2d0b0d84983,0x926830c281c98307260,0x90c1c9020e076124101c,0x9584384c4c3081b87803,0xc4e006e10f10941f8440,0x48ec0c30c9b84003c42d,0xc47820f149b84003c40,0xe10f0c1f84403c407e1,0x260f10401f843c461870,0xf0c1f84983c41007e10f,0x104003843c407e10f0c1,0xf84ac31007e12b1108b6,0x1c3c497d2e2594ac94d2,0x824d49491d2224147c8e,0xd1c2354648bd1622944c,0x88d1021d43485d0a2114,0x1c81d001fd3e479cee1d,0x13846ccd21953145dcb2,0x15928c4cc901111fc39c,0x6a0c516427c4607d0d41,0x5c2203504c04c0037ca8,0x6c0a977b7054950ddee4,0xb2a61f654d504c37db82,0xca907eb7054920fd2a4a,0x82417d5ca65443dbba2c,0xa885f77359510beee4b2,0xa217ddd563442fabb6a6,0x8877565d4d10beeeca9a,0x217d5d953443f8b82a68,0x87b57650d10beeeab122,0x17d5db52442fbbb2a488,0x5f57654910fe6e0a9221,0xfc5cd50443f8a9aa0887,0xf17254110fe2a4a8221f,0xc99720442fab9cca886f,0x56558d10eeccaa9a21dd,0x59553443eab1aa6887b6,0x6550d10f6acaa1a21bd5,0x9562443f2b12a4887f16,0x354110fe2c4a8221fc99,0x530443f8b2a60887f165,0xc81109dee4b2a61d654d,0x504c3b4a92a0905f1709,0x9510b6ee8b2a217c5c35,0x3443d8b8286885f170d4,0x910be6e0a92217cdcd50,0x443b9a9aa08877153541,0x10f6286a8221dcd49504,0x43b8a92a0885f1754c11,0xfa2a6982217c5d72044,0x3f0a964088791434c110])
def g119H6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0xe800000001610000000,0x39a00000000005980,0x2a5cb8000000,0x11c0000,0,0xad801ccf3a0070,0xa000000063c000000000,0x1c4000005ab928000000,0x2a,0xc6580000000006384200,0x19a80,0,0x65000e000,0x7b000000000000000,0x1e3f0,0xc00000a661291c28cd18,0x60000000000078012f8c,0x4a9d6800000000004080,0x168f7200000001240840])
def g119D7 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x361,0xc03c40d8700b102e1c03,0xc30d8700f10361c03c4c,0x1b08f130e0203c4c380,0x30f108900d8700f1b0e0,0x203c4c18430f10806c18,0x478a44861c03c5218308,0xf130e0862c421830c316,0x290c184789803611e260,0x2184788952610e985809,0x520ec21c614983e11e28,0x7818530f160074d8478a,0x25307c23c50f030a61e2,0xc00e9b08f1700616204c,0x21858813006162044301,0x6c71e2c0201c7e1143e1,0x1e187c2ac3a093fa7c4f,0x29d939a6249b90117a1e,0x41a7f0f59d33846c4ce5,0x882ee598a8d40a5f47a8,0x50f21bb3245a4a01171d,0xc330550880be0d80d800,0xffd8152ff58152ff58d5,0xff54d50ff58950ff549,0x50bf58352bf59652bfd8,0x152bf58f50bf58b50df5,0x4b50bfd8d50dfd4d50df,0x54d50bfd8950dfd4950d,0xf54950bf59530fe54130,0xbf59720fb54b20bf5952,0xfb54920fe54120fd995,0x10fd59510fd58d10fdd4,0xd10fd54d10fd58910fdd,0x4910fd54910dbd4a52bd,0x58452be58052ed50d10f,0xc54110fc4c110fcc8110])
def g119H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x1daf31e640012680,0x11d000001772cf,0x89d57be82c6517000713,0x4c099d42608000005b60,0x608a22e3f4f02279,0x1c738300000000000000,0x102f87000001577,0xa838e000007a6f764248,0xa5af3606d10012a80200,0x1ab00006d49000d52,0x16537000e4312e360,0x359e160000034503,0xc00020d1193800013800,0x513e2a0030d5adb1b690,0x85e278862e400404f1c8,0x94003898b884040a04b])
def g119D8 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x2180f1841a180b,0x2051a180f1040c62e084,0x81c38213c61500c68213,0xc61a180f1060e180b146,0x8213c40070e13c5a2482,0x4d257210cc4212003fe,0xa5fe52fea97f14bfea1f,0xd50fe987fc83fa41f510])
def g119H8 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x6380000000151400,0,0x1018000000000,0x26200091600110ccafb,0xe00000401000000006c7,0x224000000000000,0x53200000000c490440,0x135800257d4f74,0x83160200000000000000,0,0x340075000152c0000,0x54100000000,0x1a0c00000000001,0xad0006c200000000001e,0x4800000001b500000000,0x1a240000a00000000000,0x1d9e4ee1e000000000,0x2a000068c0,0,0x1d300000000202800000,0x61b000000000000,0,0,0x14c000000000,0,0x480000009440000000,0x59500000000000,4,0x9600085c000000440000,0,0x14000000000000000000,0,0xc780,0x124c00,0x1470,0,0xf3000f1,0x103103f9a64a00000000,0x808a5000000000773cf8,0,0,0x400000800f])
def g119D9 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x20c2013f
def g119H9 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x3c14200,0x59000009ab950e00a4,0x8022800e1718006011e4,0x40048000000000590021])
def g119L : Nat → Packing
  | 4 => (4,5,5,0,0,5,0,g119D4)
  | 5 => (32,4,5,0,0,9,0,g119D5)
  | 6 => (62,3,5,0,0,11,0,g119D6)
  | 7 => (40,2,5,0,0,11,0,g119D7)
  | 8 => (10,1,5,0,0,9,0,g119D8)
  | 9 => (1,0,5,0,0,0,0,g119D9)
  | _ => emptyPacking
def g119I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 17 0 6 2 0 g119H5
  | 6 => lookupWord 9 149 3 10 5 1 g119H6
  | 7 => lookupWord 17 107 5 11 6 1 g119H7
  | 8 => lookupWord 15 307 3 11 6 1 g119H8
  | 9 => lookupWord 3 29 2 9 4 1 g119H9
  | _ => fun _ => none
def g119 : Forest := ⟨119,9,fun i => g119Y[i]?.getD (0,0),g119C,g119A,g119L,g119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P4_0 : CutRow g119 4 0 4 := by
  apply polarBlock (data:=fun _ => (word80 [0x802,0x30580a503200420201,0x40822221004202014082,0x22320800001088846041])) rfl
  decide +kernel
theorem g119B4 : CutRow g119 4 0 4 := g119P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P5_0 : CutRow g119 5 0 2 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P5_2 : CutRow g119 5 2 5 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P5_7 : CutRow g119 5 7 25 := by
  apply polarBlock (data:=fun _ => (word80 [0x8000010888460530400,0x220104c0223208010010,0x88845042004202018082,0x22430800001088846053,0x2202018082214300c0,0x12018088054004040030,0x144c604200c010814028,0x5300800110084c04132,0x800110084c0413200c0,0x10814028053000c01081,0x40280530004202014082,0x22420042020140822242,0x2040030142c50410400,0x220104c0223104002201,0x4c0224200c012014088,0x5400800001088846052,0x800208044a0423200c0,0x12014088053000c01201,0x40880530080000088482,0x605200c00080502a0543])) rfl
  decide +kernel
theorem g119B5 : CutRow g119 5 0 32 := (@joinRow g119 5 0 2 30 g119P5_0 (@joinRow g119 5 2 5 25 g119P5_2 g119P5_7))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_0 : CutRow g119 6 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_1 : CutRow g119 6 1 19 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_20 : CutRow g119 6 20 14 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_34 : CutRow g119 6 34 28 := by
  apply polarBlock (data:=fun _ => (word80 [0x410120,0xd04c122000410120d04c,0x12200042020180842231,0x420201808422200041,0x120d04c122000410201,0x4084121000410120d04c,0x12100200212098681252,0x810201408814210800,0x208048a0425404806201,0x8c026530200220108a0,0x125200810008440a1421,0x810008440a14210204,0x110824504202040011,0x82450420400220104c0,0x224200840009040a4431,0x480620108c026530081,0x8440a142100840009,0x40a444100840009040a,0x44410200112098681141,0x400220104c022420400,0x220104c0224202002120,0x98681241020021209868,0x12410200112098681141])) rfl
  decide +kernel
theorem g119B6 : CutRow g119 6 0 62 := (@joinRow g119 6 0 20 42 (@joinRow g119 6 0 1 19 g119P6_0 g119P6_1) (@joinRow g119 6 20 14 28 g119P6_20 g119P6_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_0 : CutRow g119 7 0 7 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_7 : CutRow g119 7 7 27 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_34 : CutRow g119 7 34 6 := by
  apply polarBlock (data:=fun _ => (word80 [0x410120d04c1231,0x410120d04c12310042,0x2018084224100420201,0x8084224100410120d04c,0x123100410120d04c1231])) rfl
  decide +kernel
theorem g119B7 : CutRow g119 7 0 40 := (@joinRow g119 7 0 7 33 g119P7_0 (@joinRow g119 7 7 27 6 g119P7_7 g119P7_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8_0 : CutRow g119 8 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8_1 : CutRow g119 8 1 9 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B8 : CutRow g119 8 0 10 := (@joinRow g119 8 0 1 9 g119P8_0 g119P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P9_0 : CutRow g119 9 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B9 : CutRow g119 9 0 1 := g119P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119T : mixedTables g119 9 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g119 0 0
  · exact mixedEmpty g119 1 0
  · exact mixedEmpty g119 2 0
  · exact mixedEmpty g119 3 0
  · exact g119B4
  · exact g119B5
  · exact g119B6
  · exact g119B7
  · exact g119B8
  · exact g119B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore K95) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low119 : Lower true (varsX 119) (graphGoal 119) 10 := mixedLower (g:=g119) (i:=0) (hints:=66) (before_sound K95 V95) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K119 := extendKnown K95 10 [(119,[]),(123,[16,50,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V95 low119 (by decide +kernel)
def g127Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fc0003fc0003,0xfc03fc0208c0c9a387b9])),(BitVec.ofNat 152 (word80 [0x42850a141414141414,0x14141402080048818388]))),((BitVec.ofNat 152 (word80 [0xfe0003fc0003fc,0x3fc00004f0106c4f9fc])),(BitVec.ofNat 152 (word80 [0xc183060c0c0c0c0c0c,0xc0c0c004a0002c0a8e8]))),((BitVec.ofNat 152 (word80 [0x7f0000000003fc00,0x3fd04700e37181e3b])),(BitVec.ofNat 152 (word80 [0x952a54a8a8a8a8a8a8,0xa8a8a904400637081c31]))),((BitVec.ofNat 152 (word80 [0x3f800003fc00000000,0x3fc00278030381f1fc6])),(BitVec.ofNat 152 (word80 [0xe1c38707070707070,0x707070260010181f1704]))),((BitVec.ofNat 152 (word80 [0xc0000000000003ffff,0xfc000238003fc01fe003])),(BitVec.ofNat 152 (word80 [0x2850a1414141414141,0x41414220003980164002]))),((BitVec.ofNat 152 (word80 [0x3fffffc0000,0x3c0003fffe00004])),(BitVec.ofNat 152 (word80 [0x3060c1818181818181,0x81818300002da5000000]))),((BitVec.ofNat 152 (word80 [0xfffffffc0000000000,0x3ffffc000000000])),(BitVec.ofNat 152 (word80 [0x20202020202,0x2020091248000000000]))),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(1,0,126,0,10),(2,0,125,0,10),(4,0,123,0,10),(8,0,119,0,10),(16,0,111,0,10),(32,0,95,0,10),(64,0,63,0,9),(3,0,124,0,8),(5,0,122,0,8),(10,0,117,0,8),(17,0,110,0,8),(34,0,93,0,8),(40,0,87,0,8),(48,0,79,0,8),(21,0,106,0,7),(42,0,85,0,7),(6,0,121,0,7),(9,0,118,0,7),(18,0,109,0,7),(24,0,103,0,7),(33,0,94,0,7),(36,0,91,0,7),(65,0,62,0,7),(66,0,61,0,7),(80,0,47,0,7),(96,0,31,0,7),(0,4,42,81,7),(0,8,21,98,7),(1,4,42,80,6),(2,8,21,96,6),(12,0,115,0,6),(16,4,42,65,6),(32,8,21,66,6),(64,4,42,17,6),(64,8,21,34,6),(68,0,59,0,6),(72,0,55,0,6),(7,0,120,0,5),(11,0,116,0,5),(13,0,114,0,5),(14,0,113,0,5),(19,0,108,0,5),(25,0,102,0,5),(26,0,101,0,5),(28,0,99,0,5),(35,0,92,0,5),(37,0,90,0,5),(41,0,86,0,5),(44,0,83,0,5),(49,0,78,0,5),(50,0,77,0,5),(65,4,42,16,5),(66,8,21,32,5),(69,0,58,0,5),(74,0,53,0,5),(80,4,42,1,5),(84,0,43,0,5),(96,8,21,2,5),(104,0,23,0,5),(23,0,104,0,4),(29,0,98,0,4),(30,0,97,0,4),(45,0,82,0,4),(81,4,42,0,4),(98,8,21,0,4),(70,0,57,0,4),(73,0,54,0,4),(82,0,45,0,4),(88,0,39,0,4),(97,0,30,0,4),(100,0,27,0,4)]
def g127A : List (List Nat) := [[],[16,50,84],[64,81],[80,65,50]]
def g127D6 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x1b4070b21e00dd075,0x1c484409f8f6783a9c8,0xde6c34998c6602e968ae,0x54289389648229087e3c,0x1c8d866301687400e4d3,0x6b2f24c22c0a8746b73,0x5979261160543a34b9ac,0xbc9308b02a1c9a60565e,0x498458150e8d6e2b2f24,0xc22c0a87469715979261,0x160542f18daac8b0a82b,0x2a198e657a564564581,0x40e56302b2722c1ac0a0,0x72b1815939158d60502f,0x18daac8b0aa2b028172c,0xed5745916158110b9636,0xaba2c8b0ac0886cb1a55,0xd16458560443639dbb4c,0xaa2c2a8221f0ced57659,0x14154110f8634abb2c8a,0xaa0885b31b6e1954505,0x50443999cb70caa282a8,0x221ccce5986551415411,0xe6632cc32a8a0aa0886,0xd33ba5d9545055044369,0x8d32ecaa282a8221b2ce,0xdda65516150110f8676a,0xbb2c8a8a80887c31a55d,0x96454540443998cb30ca,0xa2a2a0221ec8ec986551,0x5150110da6774bb2a8a8,0xa80886d31a65d9545454,0x443618d32ecaa282a82,0x21b0c699765515150110])
def g127D7 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (word80 [0x10f2ee95,0x7659140443cb9a55d964,0x50110f2e655765914044,0x3cbba35d96450110f2e6,0x8d7659140443cb9935d9,0x6450110f2e5957659140,0x443cb9635d96450110e6,0xe5d98559140443b39656,0x156450110bece9591591,0x404437b1956456450110,0xeec61591591404437b19,0x36456450110eeae89865,0x51404435bba95d954501,0x10d6e6597655140443d3,0x9a55d95450110d6ee919,0x7d8d404433f186e45635,0x110d7c5db9158d40443,0x7b164e456350110bf4e8,0xd9558540442bf3a66156,0x150110ebc6a165585404,0x43eb1a45956150110afc,0x6a16558540443af18659,0x56150110edc615655854,0x443eb1a55916150110f,0xac6556458540443eb1a3,0x5916150110eec6156458,0x540443eb165591615011,0xbec6995458540443bb1,0x865516150110fcc65554,0x58540443f31655516150,0x110fac5919358540443a,0xf18658d6150110fac591,0x63585404433f19661951,0x50110ef8e89865454044,0x3db3a45d95150110dec6,0xa564545404437b196591,0x5150110f6c5d96454540,0x443f31a55915150110fc,0xc5956454540443cbba45,0xd9644c110ebcaa164585,0x30443db3a45d9414c110,0xeecaa16450530443eb16,0x45854158150baee95915,0x9160502ebba364564581,0x40dae5939160d605036b,0x964e456358140dae5939,0x360560503eb164585515,0x8140fac59181505604c3,0xe65655896154520dbae4,0xd6260560483e69655895,0x158120f9c59561545604,0x83ee1625855158120fb2,0x58d624c560483ee16258,0x53158120f9c685655496,0x44366965e498458150d,0x2e65164dcd6054347965,0x6477258150a9ee9165e0,0x560542c7ba4597715815,0xd1e59594dc560542c79,0xa5d937158150d2e65164,0xdc560542c79a5d8b7158,0x150d1765565dd1634c38,0x5d8559563dc930b35687,0x7458d614c34d56364772,0x58530d1e65565dd1604c,0x369b945916358130d1e6,0x5565dc9604c2c7ba15d5,0x6558120b3ae857558960,0x482c7ba45d56558110d1,0xe5d79459560442cb9a4d,0x957458110d1e65575d91,0x60442cbba55d16458110,0xd2ee5574591604434799,0x75955458110d2e65d645,0x51604436b164e4543581,0x10d1e65575d8960442ce,0xba55c96258110d3ae557,0x2589604436e162e45325,0x8110f2c5d16458560443,0x47976e516554110e1e5d,0x965e1150443479766576,0x454110d1e65976551504,0x42e73a45956154110e9c,0x5978458550442e71a5d9,0x16154110b9c699545855,0x443e31645516154110f,0x2c5d96450550443b3386,0x5514154110ecc6195450,0x550443d3176551415411,0xd2e5d994d9540443879,0x766156550110d2e5db95,0x591404438b9766156450,0x110d2e6597655140442e,0xb1a4d956150110e9c615,0x6558540442eb3a559161,0x50110eac615645854044,0x2eb1a65516150110f8c5,0x955458540442eb1a4d8d,0x6150110f2c5d96454540,0x443b31865515150110f4,0xc5d95454540442ed3a45,0x8d614c110eb4e1163585,0x30443cb176591414c110]) else (if j<2 then (word80 [0x8110bdce,0x85855516044357997595,0x5458110ece6158455160,0x443e39656115458110fa,0xc68564551604435b9975,0x915458110daee516460d,0x60443cb9745918358110,0xcfc6139160d604436f16,0x4e458358110b7ae89845,0xcd604436f164e4563581,0x10fac6856450d60443c7,0x9755958258110bbce858,0x558960443ce9a25d5625,0x8110bbce858358960443,0xc79755956258110bbce8,0x56358960442df3a55d16,0x158110f3c5d564585604,0x42df1a75516158110bbc,0x6995458560443eb16455,0x16158110f3c5d5625856,0x4433b96465386541108,0xfee9198a19504431f984,0x65e8654110cde61195a1,0x950442779a5652865411,0xcee61194a19504433f1,0x846468654110ddc55191,0xa19504433b964e518654,0x110afc69391619504433,0xf194e458654110cee613,0x94619504427f1a4e4586,0x54110cfc613916195044,0x2d79a4e557654110f1ee,0x917659550443c79a45d9,0x6554110f1e6517659550,0x443c79845d96554110f1,0xee897659550443c79a25,0xd96554110f1e64976595,0x50443c79825d96554110,0xf1e59176595504437719,0x46456554110ddc649915,0x95504439797659784541,0x10edc68565e115044357,0xba565f6454110f1ee957,0x6d9150443c7ba55d9645,0x4110f1e6557659150443,0xcbba45d96454110f2e61,0x176591504433f2986456,0x454110cfc66191591504,0x43771956456454110ade,0x69b8655150443b73a161,0x95454110bdce85865515,0x44357ba95d95454110d,0x5e6597655150443d39a4,0x5d95454110d5ee9597d8,0x950443c7976595625411,0xedce858654950442f73,0xa16195254110d5e2a576,0x54950442bf1a4e196154,0x110afce918658550443e,0x71a45956154110f9c611,0x6558550443e71a259561,0x54110f9c609655855044,0x3e71656516154110afc6,0x9b8458550443b7165e11,0x6154110ebcaa16458550,0x443af1a85916154110f9,0xc6956458550443eb1845,0x916154110ebce1964585,0x50443af1865916154110,0xf9c5956458550442f71a,0x65516154110edce19545,0x8550443b718655161541,0x10fcc6515458550443f3,0x1645516154110f9c5959,0x258550443af186589615,0x4110f9c5956258550443,0x3f396e1941541109fc6a,0x68650550442bf1a8a194,0x154110b7c69e86505504,0x42f71a5a194154110bec,0x69286505504433f39661,0x94154110cfc659865055,0x443db3a45d94154110e,0xecaa16450550443bb1a8,0x5914154110eece196450,0x550443bb186591415411,0xf6c5d96450550443f31,0xa55914154110fcc59564,0x50550443f32865514154,0x110fcc61954505504433,0xe995e498650110cfa64f,0x9261940442db9a5e5176,0x501108fe69b966154044,0x35bba465f6550110f2ee,0x9176d95404431fba7661,0x6550110ceee919859540,0x4433eba26616550110cf,0xce859859540443c7ba55,0xd96550110f2ee9176595,0x40443cb9945d96550110,0xe5e5d985595404433f19,0x86456550110edc615915,0x95404437b19464565501]) else (word80 [0x154520f1,0xd65d6558551483e65a25,0x956154520f1d5d965585,0x51483c79935d56558120,0xdba64d9259560483c797,0x56456558120bb6e8d915,0x95604836e99264565581,0x20f9a6896554d60482ee,0xba36156258120bbae858,0x558960482eeba560d625,0x8120eba6158358960482,0xeeba160d6258120bba6a,0x15358960483ec98354d6,0x258120f9a54d65589604,0x82eeba558d6258120bba,0x6956358960483ec95358,0xd6258120bbae85635896,0x483e69a35955258120f,0x9a68565549604836eb95,0x5898158120eba6156260,0x560483ae983589815812,0xf9a6896554560483e71,0x815955158120dba66162,0x54560483ee1815895158,0x120dba65962545604836,0xe9985893158120dba659,0x624c5604831dfa365784,0x5d910c7be17926117644,0x31ed85e49845d910d3b5,0x9792611764431ef83e49,0x845d910c7b60f9261176,0x4435e551e49845d910d7,0xa54392611764435e930e,0x49845d91097e69790611,0x764434f965e41845d910,0xd6ee1390611764435f15,0x1e41845d910c6fe17946,0x9764431bd85e51825d9,0x10d2f59794609764431b,0xf83e51825d910c6f60f9,0x4609764435b551e51825,0xd910d6e5439460976443,0x5b930e51825d910d3e59,0x790609764435f151e418,0x25d910c5f59595e19744,0x421ffa5662865d11096f,0x69594a19744431bd8565,0x2865d110c7d61591a197,0x44435b554646865d110c,0x7e61590a19744425bfa5,0xe51865d11096f6979461,0x9744435b960e51865d11,0xc7b61792619744435ad,0x54e49865d110c7b60f92,0x6197444387fa55d985d9,0x110c5fe95985d7644431,0x7d65e558759110a6f697,0x9461d644431ef95e4987,0x59110c7b6579261d6444,0x39af94e498759110c7be,0x4f9261d644431ed93e49,0x8759110e6ee539061d64,0x4439eb92e418759110b2,0xf697945d9644425bda5e,0x517659110cdd61795605,0x64442bf3a56058059110,0x87f69b9661d544431bda,0x4e617655110c6f593985,0xd9544421ffa666176551,0x10c3fe99985d9544431e,0xfa26617655110c7ee819,0x85d95444317fa566175d,0x8910e3e5d965e0162443,0x87ca85d96554910ddc64,0x59059552443b71a15978,0x549109fc69391615604,0x433f184e458558110f1e,0x6917559560443c79945d,0x56558110f1e689755956,0x443c79925d56558110d,0xbc65191595604436f192,0x6456558110b5ee917559,0x560443c79645d5655811,0xf1e5d565611604433e9,0x85e498458110d7a5d792,0x611604436e965e498458,0x110cfa60f9261160443c,0x79955957458110f2e691,0x655d160442ebba461564,0x58110bbce85855916044,0x3c79955d56458110f2e6,0x917559160443cb9a55d1,0x6458110f2e6557459160,0x443cb9855d16458110f2,0xe68d7459160443cb9935,0xd16458110bbce9591591,0x604436f1956456458110,0xdbc64d9159160442dbba,0x55d16458110f2e595745,0x9160443cb9635d164581,0x10d3ee9997551604434f,0x8a665d5458110d3ee9d9,0x6551604436f1a1659545]))) else (if j<5 then (if j<4 then (word80 [0x77258150,0xf1e68565dc9605436797,0x16576258150f3a5c5725,0x8960543ab97459381581,0x509dee93956056054277,0x9a4e558158150d9e5939,0x56056054367962e55815,0x8150b9ee916560560543,0x67b945958158150e9e61,0x16560560543a79825958,0x158150f1e69165dc5605,0x43c79845977158150f1e,0x68965dc560543c798259,0x77158150f1e58965dc56,0x543579656537158150d,0x6e59194dc560543c79a5,0x5937158150b9ee91655c,0x560543c7974595715815,0xb9ee89655c560543c79,0x725957158150f1edd165,0x58560543e71715956158,0x150d9ee6165505605436,0x79985954158150d9ee5d,0x6550560543c7a9759541,0x58150d9e65d655056054,0x3c79975954158150f9c6,0x5655056054367b96595,0x4158150d9e6596550560,0x543cba975914158150f2,0xe65d6450560543eb1815,0x914158150d6e5539060d,0x765025f9a1e41835d940,0xa7be8593e09765029efa,0x5647825d940c7b65591e,0x9765029efa3647825d9,0x40c7b64d91e09765029e,0xfa160f825d940e7ae818,0x3e09765025bfa5e51815,0xd94096f6979460576503,0x1ef95e09815d940c7b65,0x782605765039af94e098,0x15d940c7be4f82605765,0x31ed93e09815d940e7a,0xe4382605765035b954e4,0x1815d940c7be07925d96,0x35031ed85e498758540d,0x3b5979261d615031ed83,0xe498758540d3b58f9261,0xd615035e551e49875854,0xd794c79261d615034ed,0x65e497658540d3b58f92,0x5d9615031bfa465f8558,0x540c7be8997e15615033,0xbba46438558540c6fe91,0x97e0d615031efa265f83,0x58540ceee9190e0d6150,0x31eda8e497654540c7b6,0x1b925d9515035e561e49,0x7654540cee6079461560,0x5036b99464d6558140da,0xe6519159560502edba36,0x4565581409ee6979460d,0x605036b965e518358140,0xcee6079460d605036bb9,0x55918358140eae615646,0xd6050367b9559563581,0x40eae69165e05605027b,0xba5e5181581409ee6979,0x4605605036b965e51815,0x8140daee556460560503,0xab9855918158140eae60,0xd6460560503e71815955,0x158140dae66164545605,0x3eb1815915158140dae,0x65964545605030fd8565,0xa8759130d2f55196a1d6,0x44c24ffa165a87591309,0x3f68596a1d644c34bd41,0x65a8759130d3e44196a1,0xd644c25f5a6646875053,0xc7d61991a1d414c35b5,0x646468750530d7558d91,0xa1d414c35f1606468750,0x530f2da9d64585414c3c,0xb6875916150530f35a1d,0x63585414c33e985e4984,0x58130d7add792611604c,0x35e975e498458130dba5,0x9792611604c35eb71e49,0x8458130baee918559160,0x4c2beba26118158130da,0xee5164605604c3cba975,0x914158130f1e61176595,0x504c3e59845956354130,0xbd3e8d91595524831bd8,0x5e518758520d2f597946,0x1d614831bd83e5187585,0x20d2f58f9461d614835b,0x551e518758520d6d4c79,0x461d614831dda7e4d865,0x4520c775db9361951483,0x3cd62e4d8654520cf658,0x39361951483c75a75956]) else (word80 [0x496f4b62,0x5a52cc9634b025752b49,0x574aa254529c94b4a425,0x1528493f49e24e526c93,0x349824b5254927492248,0x523c91b48c245522490f,0x486242520c90348023f5,0x1f48f747a23c51dc8eb4,0x7423951c48df46e23651,0xac8d346823351948c746,0x2230517c8bb45c22d516,0x48af45622a514c8a3450,0x227513489744a224511c,0x88b444221510487f43e2,0x1e50ec87343821b50d48,0x6743221850bc85b42c21,0x550a484f426212508c84,0x342020f5074837411203,0x50087ef3f31f44f787b3,0x3d21e3cee87653ab1d1c,0xe7071d37e1b9cd8c6ab3,0x4819d4cb4645315183cb,0xe85df2e2168cb105672a,0x614c4a2c4fb27012fc93,0xc48322b10a481c3ed1e9,0xedc73837b1b00cfc63c,0x2f716e0b0454028b13e0,0x96c48c22b10b07d439c1,0xad0c6059428812908703,0xcc1b00c9054021c0e405,0x701e0084000a7be8d75e,0x9745829efa15d7825d1,0x609be69790605645832f,0x985e418159160c9f6538,0x559573583a7940e15655,0xcd60e9e4838559573583,0x1ef85e49745cd60c7b61,0x7925d1735834ed65e497,0x45cd60d7354f925d1735,0x831ef81e49745cd60d7a,0xe03925d173582abda5e1,0x1645cd60aaf687845917,0x35838bd71e11645cd60e,0xae5438459173583a7953,0x5978058960a9fe938559,0x571582a7da4e15655c56,0xe9e5038559571583a79,0x20e15655c560c7be1792,0x5d1715831ed85e49745c,0x560d3b597925d1715831,0xef83e49745c560c7b60f,0x925d1715835e551e4974,0x5c560aafe97845917158,0x2abda5e11645c560eae5,0x4384591715821fda4e45,0x879d950c7ee079060976,0x5431f981e41825d95095,0xfe93956057654257da4e,0x55815d950c77e1393605,0x765431dd84e4d815d950,0xd5755393605765431df8,0x2e4d815d950c7760b936,0x57654355d52e4d815d9,0x508fe68590e1d625431f,0x971e418758950c7be899,0x7e056254237da4657875,0x8550c5f5d195e1d61543,0x1f9746438758550cde55,0x190e1d61543379526438,0x75855093fe9196a1d615,0x424fda465a8758550d1f,0x55196a1d615434f54165,0xa8758550d3d48596a1d6,0x154237fa4e5587585508,0xdf6939561d615431dd74,0xe4d8758550cd75539361,0xd615431dd72e4d875855,0xcd754b9361d615434f5,0x64647765855097d69391,0x5d9615434f564e457658,0x550c5fe9597e11615433,0x7ba56438458550d9d5c5,0x95d91615431f96066287,0x5055097d69991a1d4154,0x31f5866468750550d5d5,0x9591a1d415435b564646,0x8750550d7c58191a1d41,0x5431f5616637650550c7,0xe61d909d9415433e983e,0x498458150d7adcf92611,0x605433e981e498458150,0xd7adc792611605435f16,0x16477458150d9e5c595d,0x9160543e39955d164581,0x50f2e5cd7459160543cb,0x9715d16458150d9e6559,0x35916054367995645645,0x8150d5edd39560d60543,0x57974e558358150d9e59,0x39560d6054367962e558,0x358150d9ee516560d605,0x43a79845958358150e9e,0x60d6560960543c79a359])) else (if j<6 then (word80 [0x1085001c,0xc3d21b038501801680e7,0xf029140a4261c3e0384,0x3102d03202990fc0e00,0x61c0c40a40c80b603b43,0xc018701640e90f193108,0x5001cc3d21b038511a80,0xe01970f11051c3c46a03,0x8411a01690f40e100480,0x1c088838260502909941,0x6a0e1010c85a05303a83,0xc5029017016a0fc0e142,0x6485b03c03703a81c609,0x980f784c071005d03ee1,0x8504019017c07b8440f,0x1426603f01c380f20e08,0x5c05801e03b03c50128,0xe2140c11485004a0384,0x80e40788d0c0b405c05a,0x83b43c5017416814a0e9,0xf88d180b426105b03ac,0x3c501741680e88db0f14,0x26085803703a81f43c60,0x1801790fc0760e140c40,0x5c85043c4098a0e50fc0,0x7100c405d43c83840989,0xfa0ec071043e8382018,0x1760ec0790f1405c058,0x1e83b43c503f90f20e0,0xe43d01e83a234411229b,0x780f1005de1084603c,0x401600703480ec0f17a4,0x5d1ce8b7443a15d04e7f,0x73e39e5cece7373839b5,0xcd4e677323985cbce5b7,0x2c3955ca4e4f7263925c,0x8ce4372038f5c74e3771,0xa38c5c5ce2b7143895c4,0x4e1f70e3865c2ce13708,0x3835c14e077023805bfc,0xdfb6fc37d5be4def6f63,0x7a5bccde36f03775bb4d,0xd76ea3745b9cdcb6e437,0x15b84dbf6de36e5b6cdb,0x36d836b5b54da76d2368,0x5b3cd9b6cc3655b24d8f,0x6c63625b0cd836c035f5,0xaf4d776ba35c5adcd6b6,0xb43595ac4d5f6ae3565a,0xacd536a83535a94d476a,0x23505a7cd3b69c34d5a6,0x4d2f69634a5a4cd23690,0x3475a34d1768a3445a1c,0xd0b6843415a04cff67e3,0x3e59eccf367833b59d4c,0xe767233859bccdb66c33,0x559a4ccf666332598ccc,0x366032f5974cb765a32c,0x595ccab6543295944c9f,0x64e326592cc936483235,0x914c8764232058fcc7b6,0x3c31d58e4c6f63631a58,0xccc6363031758b4c5762,0xa314589cc4b624311588,0x4c3f61e30e586cc33618,0x30b5854c27612308583c,0xc1b60c3055824c0f6063,0x2580cc036002ff57f4b,0xf75fa2fc57dcbeb5f42f,0x957c4bdf5ee2f657acbd,0x35e82f35794bc75e22f0,0x577cbbb5dc2ed5764baf,0x5d62ea574cba35d02e75,0x734b975ca2e4571cb8b5,0xc42e15704b7f5be2de56,0xecb735b82db56d4b675b,0x22d856bcb5b5ac2d556a,0x4b4f5a62d2568cb435a0,0x2cf5674b3759a2cc565c,0xb2b5942c95644b1f58e2,0xc6562cb135882c35614b,0x75822c055fcafb57c2b,0xd55e4aef5762ba55ccae,0x35702b755b4ad756a2b4,0x559cacb5642b15584abf,0x55e2ae556cab35582ab5,0x554aa75522a8553ca9b5,0x4c2a55524a8f5462a255,0xca8354029f54f4a7753,0xa29c54dca6b53429954c,0x4a5f52e29654aca53528,0x2935494a47522290547c,0xa3b51c28d5464a2f5162,0x8a544ca235102875434a,0x1750a284541ca0b50428,0x154049ff4fe27e53ec9f,0x34f827b53d49e74f2278,0x53bc9db4ec27553a49cf,0x4e6272538c9c34e026f5,0x3749b74da26c535c9ab4,0xd4269534499f4ce26653,0x2c9934c826353149874c,0x226052fc97b4bc25d52e]) else (word80 [0xe05184,0xe000c05c02ae04331b04,0x9002a60430240405c02,0xae0c3985604e000c8581,0xa1ab000805c022800391,0xaa02581a001380808425,0x1a9850a469604251a983,0xa25581de0d070441840,0xa705d844161483805b43,0xc301601401930fc0e148,0x66059e136044219814d8,0x160e1005005d43e83844,0x1401750fa0e1083805b4,0x3c341401750fa0e10850,0x83c063438402019910fe,0xe12c3806103c301d006,0xd0e20f1085004405b038,0xc3c501803903420e10a6,0x4468058c3f038531a017,0x18fa0e1046a03805ce3c,0x490f01860e02d100a426,0x50528384007b0f28640e]))))
def g127H7 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x1c30028f00002d,0x7c0015ddc318002414c0,0x2c7000523,0x63db001c464d1ec04000,0x11d002ec25140765d14,0x3bdab170800015000000,0x3ca0344bd59c914200a])
def g127D8 (j : Nat) : Nat := if 14 ≤ j then 0 else (if j<7 then (if j<3 then (if j<1 then (word80 [0x57258110,0xb7ccaec4b0221cf975d8,0x960442df72ab12c08873,0xe5d56258110e7cb9ac4b,0x2216f99654960443cf2,0xcaa92c0887ba58952581,0x10f74b1264b02217f391,0x4c960443be2e8b0ac088,0x7bc5916158110f78b12c,0x2b02213f994e19504427,0xf331432a08857e65e865,0x4110bbccad0ca82217f1,0x91a19504427f728c32a0,0x886fce458654110bf9c8,0xb0ca8221d7b955d95044,0x3af2ecb2aa0885dee516,0x554110bbdc92caa8221f,0x7191595504427f32dc22,0xa08867e5db8454110dbc,0xb2f08a82213f998d9150,0x442bf32fb22a08873e5d,0xb6454110bbccaec8a822,0x17f191d91504439f2ecb,0x22a0886dee195454110d,0xbcc32a8a8221d7976551,0x504427f331b12a08857e,0x65f6254110bbccaec4a8,0x2217f191d89504427f73,0xb12a0885dee59525411,0xbbccb2a4a8221b7b865,0x49504436f30ca92a0887,0x5e5d95254110fb4b12a4,0xa8221bf386585504437e,0x30cb0aa0887dc5956154,0x110bf9ca2c2a8221bf38,0x458550443de6c8b0aa08,0x87bc5916154110fb8aa2,0xc2a82217f39258550443,0xee2a4b0aa0886fce1941,0x54110df8c3282a8221df,0x17650550443f62c8a0aa,0x884fee558650110df5c,0x930ca0221dbb945d9404,0x427f72cc2a808867e5d9,0x85501109fccc6caa0221,0x5f997d95404439f2edb2,0xa80885ee6536550110bf,0x8c8ecaa02213f9985954,0x4439f2ecb2a80886de6,0x156550110edcbb2c8a02,0x217bb95591404437730a,0xb2280887ec6456450110,0xddcc32a8a0221db97655,0x1404427f331b1a808857,0xe65f6350110bdcca6c6a,0x2217f191d8d40442fe7,0x22b1a80886fc61961501,0x10bf9caac2a0221bf185,0x58540443de6cab0a8088,0x7bc5956150110fd8b22c,0x2a0221fb15458540443d,0xe6c6b0a80887bc58d615,0x110df8c32a2a0221df1,0x7654540443f62c8a8a80,0x884fee51864c1109fccb,0x708982219f976e113044,0x39f2ecb2260885f6e516,0x34c110dedc22c6982217,0xdb9258d304437e708b0a,0x60887bc591614c110bf9,0xcb282982217f19650530,0x4437e70ca0a60886fc61,0x9414c110ef8bb2829822,0x1fb16450530443fa2c6a,0xa60886fce19214c110d,0xf8c324298221df176485,0x30443fc2c490a608843f,0xe61761d932b74c80ecb1,0x2651ef9261375582cf32,0xbb22c0a869e597835815,0xe3cb2ee4b02a167995d,0x89605434f2cbc0ac0a87,0x1e59771581508f7c930f,0xb1a811ef9261f61502d7,0x329b2ac0a06ae5938158,0x1408f7c930eb2261cb97,0x4591604c3d32c8a1ac09,0x87b25893258130e3cbb2,0xcaa8261e596558d504c3,0xe92a4992a0985ba64b65,0x58120e3cbaacab02416e,0xb95589604839d2eab12c,0x9073a5cd6258120b74c,0xb2a4b0241e6965549604,0x823df24c3ac88846fe51,0x8758910e3cbaacab0221,0xcb974591604439d2e4b1,0x2c08871e5d96554110f3,0x8b2ac2a8221f31545055,0x443972ecb2280887ac5,0x916150110f98aa2a2a02,0x21ed16358530443f2286,0xa0a60887f04c9214c110]) else (if j<2 then (word80 [0x9873edd,0x56458130f6cc9ac8b026,0x17db9458d604c3bb6e8b,0x1ac0987b65916358130a,0xfccaee4b0261cf965dc9,0x604c2bf323b92c0985be,0xe556258130e7dbaac4b0,0x261ed963589604c2df32,0xca92c09879e595525813,0xf74b12a4b02619fb74e,0x5604c35f2c9c0ac0987,0x3e5937158130e7cb16e2,0xb0261eb964505604c3dd,0x2c490ac0985f6e516354,0x130bedc92c6a8261b798,0x6549504c3af2eca92a09,0x87da58952541308fec8f,0xabb2411fd95e0576482,0x3fb2dc0aea9047fe4587,0x59520abfc8aeab2a41af,0x965603634838faeab2ac,0x69057be457558920af7c,0x8aeca9241e6d6558d524,0x835f2cac06c29056fe51,0x8758520e3ebaacab0a41,0xe6d65549614827bf26c3,0x2a29079d5956154520af,0xdc8aeab0241ee9925956,0x483cf2caa9ac0907ba6,0x156258120f74c1ac4b02,0x41ee95358960483dd2ca,0xb12c0907ba58d6258120,0xf74b1302b0241ee96258,0x560483cf2caa8ac0907b,0xa5895158120f74b1262b,0x2411fd95e1176442bdf,0x24c22ec8857ee41845d9,0x108fecaf04bb2215bf94,0x60976442bf720c12ec88,0x47f657865d1108fecc50,0xcba2215bd94a1974442b,0xeb23432e88857e642865,0xd110adfca30cba2215ef,0x9261974442bf720c32e8,0x8847f65b855d1108ffca,0xb0fb22218fd766176444,0x23fb30baec88865f6157,0x5d91109fbc8b07b22219,0xf575607644433f2eac06,0xc88847fe558759110cdf,0xca30eb22219ef9261d64,0x4433f720c3ac88872fe5,0x17659110adfca2ecb222,0x11fd97e15644431faedc,0x2ac8884fd64785591109,0xfcc870ab22215bf955d1,0x6444337f0aba2c88847f,0x65f83591109fac8f06b2,0x2213f990e0d644437e30,0x2c02c88847fe59875511,0x8ffcc2ecaa2211fd985,0xd9544431fb0cbb2a8884,0x7f65b855c9108ffcab0f,0xb12211fd985d7624432f,0xb0abaec4884fde4583d8,0x910cfabab03b12219f97,0x5603624423fb2bc3ac48,0x847fe5587589108fecbf,0xab12213f591e1562442,0x3fb2fc1ac4884fd64783,0x58910af7caae4b12219e,0xf855c9624433f2edc02c,0x4884fe65780589108ffc,0xbb0ca92213fb90619524,0x438faecb2aa48857be5d,0x6254910bf5c82c4a9221,0x3f996e01524436f2cbc0,0x2a4886fa58b80549108f,0xecb70e992211ff976193,0x24427f720c32648867be,0x1d624c9109fccb700992,0x21bd963e01324437d2c5,0xc0264884fe6538558110,0xbf9c8b0ab02215fb945d,0x560442df329b2ac0885b,0xe64b6558110b7dca2cab,0x2216fb9259560443de3,0x22b2ac08875e5d565581,0x109fccaf08b02217eb92,0x61160442bf72aba2c088,0x73ed957458110e7cb2ae,0x8b02216f995d91604439,0xf2ebb22c0885bee55645,0x8110e7cbaac8b0221ef1,0x9159160443b72e8b22c0,0x8857e65d5458110b7ccb,0x2a8b0221e79655516044,0x3d72c8aa2c0884fe6538,0x358110bf9c8b06b02215,0xfb945cd604439f2c8b9a,0xc0885fce456358110f5c,0xb2286b02217f39150d60,0x442bf72ab92c08873e59]) else (word80 [0xfb2fc1ac,0x4a84df65783589508fec,0xbf02b12a137d95e05625,0x423fb2dc3a64a847fe5d,0x864c950cf7c3ac4992a1,0x1ff9461b715423fb31b1,0x6e2a855f65762dc550af,0xcc86c5b8aa157d959d97,0x1542bf3213b2e2a847fe,0x5187d85508fecc6e9b0a,0xa197d85dd3615433f6e8,0xc06c2a84df6578758550,0x9fcc870eb0aa14fd96a1,0xd615426ff2ac3ac2a84f,0x7e4d8758550afac8eecb,0xaa15f7915d9615423fb,0x2fc22c2a84fe64384585,0x508fecc6e8b0aa15f591,0xdd161542cfb2bb22c2a8,0x47f65f82585509fcc870,0x4b0aa11fd98dc961542b,0xeb23b92c2a847f662875,0x550afac8d0ea0aa11fd,0x98dd9415423ff30bb282,0xa879e5958458150bf5c9,0x308b02a15f991dd16054,0x3cf32ab22c0a87ae5d16,0x458150bbdcab06b02a1e,0x796560d60542bf329b9a,0xc0a873e5937358150f3c,0xb2b04b02a15f991dc960,0x543cf2cab92c0a873edc,0xd6258150f74b92c4b02a,0x1e796558960543cf2ca9,0x92c0a87ba5893258150c,0xfdba702b02a1af964e05,0x60542ef72ac0ac0a879e,0x5958158150ebcb2ee2b0,0x2a15f994dc5605439f6c,0x9b8ac0a873e593715815,0xe7db16e2b02a1cf962d,0xc560543cf2cab8ac0a87,0x9e5956158150f3cb2a82,0xb02a1eb96450560542bf,0x720c1aeca067b64f825d,0x940cf6c8f04bb2819ed8,0x3e09765023fb2bc0aeca,0x56fe51815d940cf7c13,0x2bb2815fb9060576502,0xbdf24bb2c6a057be4987,0x58540af7c92ecb0a811f,0xd97e15615027f321c2ac,0x2a05af65365585408fec,0xbf06b0a813f990e0d615,0x2d7b29b1ac2a057be49,0x7654540bddca30ab0281,0xeb99459560503d7322b2,0x2c0a05eee518358140f5,0xcb2306b0281eb96458d6,0x5035f2cbc0ac0a05eee,0x518158140f5cb2302b02,0x81eb96458560503cf2ca,0xa8ac0a07ae5915158140,0x8ffca30f3b2613df9460,0xe764c23fb2bc22ec9847,0xf647845d9308fecaf04b,0xb2611fd91e09764c23ff,0x28c36ea9847fe5187d95,0x309efca307b2a611ff95,0x61b744c23ff22c36e898,0x47f66365dd130c7ec36c,0xbba2615dd93d97744c2b,0xf321b2ee89847f66165d,0xd130c7ec32cbba26197d,0x85597744c29fb2d43ac8,0x9856fe5176591309eeca,0xf08b1a615dd95dd1634c,0x39becbba2c6987375977,0x458d30aeec8ee8b1a61b,0x9f84591634c27bb2bc12,0xc69847f66165dc930c7e,0xc32cbb926197d8559772,0x4c33bb0ab1ee49873759,0x563dc930ceeb1b03b926,0x11ff9461b714c2bbf28b,0x1ee29847fe5187d85308,0xfecc6e9b0a613df9460f,0x614c33bee8c1ec2985b7,0xe5163d8530e6fba2c7b0,0xa619fb74603614c35f2c,0x8c06c29847f663745853,0xafac8ee8b0a613dd94e,0xd614c2dbf28b1ac2987,0x37dd163585308fecc6e4,0xb0a61cdd63dc9614c2be,0xb23b92c29857d6468750,0x5308ffcc2eca0a61eb56,0x4585414c3daac6b0a829,0x85be6536558130b7cc96,0xcab02617eb92611604c2,0xbf32bba2c09873ed9774,0x58130e7cb2ee8b02615f,0x991dd1604c2df72ab22c]))) else (if j<5 then (if j<4 then (word80 [0xd9404437,0xf52cc2a80886fe659855,0x110dfccc2caa0221bf9,0x8659540443bf2ecb2a80,0x887ee6516550110fdcca,0xac8a0221fb9655914044,0x3f7326b2280886fe6196,0x350110efcbb2c6a0221f,0xb96458d40443fe722b1a,0x808877ee51764c110efc,0xca2ec98221dfb925d930,0x443bf324bb260886fea6,0x1644c110ff8c8ac89822,0x1ff19650530442dff2ac,0xac8b05bfe4d8159160d,0x7eb2702b9ac1afd64e05,0x635835fac9c1ae2b06bf,0xe0d625c560bfac8ceca0,0xaa17f9909d941543df32,0x6b22c0a87be645645815,0xf7cb22c6b02a1ef9645,0x8560543df2c4b0ac0a87,0xde5954158150fdcb2282,0xb02a1ff16150560542fe,0xf22b1ac2a05fee4d8558,0x140bfdc8b0ab0281ef99,0x359560503df322b2ac0a,0x5fee458358140bfdcaa,0xc6b0281ef96558d60502,0xff722b1ac0a05fee4d81,0x58140f7cb2ac2b0281ef,0x96358560503ef2caa8ac,0xa07ee5915158140ff8b,0xaa2b0281ef965611604,0xc3df30ab22c0985fee51,0x8158130dfcc2302b0261,0xef964605604c3df2c4c0,0xac0987fc6054158130fb,0x6c8acaa9241eed655896,0x1483ddac6b12c2907db5,0x956254520fbab2ac2a8a,0x41fe56258551483f9ac6,0xb1262907be6456558120,0xbfdc9b02b0241ef96558,0x560483df2c6b0ac0907d,0xe5955158120ff4b12a2b,0x241ff16154560483fb2,0xc698ac0907fa58931581,0x20ff8b0a62b02417f795,0x605644439faecb1ac488,0x6fe5978058910fbac8ac,0xaa9221f799059552443d,0xf2cac22c0887be615645,0x8110fbcc2aa8b0221f79,0x6555160443f7308aa2c0,0x887ee5915458110f7cb2,0x306b0221df9845cd6044,0x3df2cac12c08877e5cd8,0x258110f7cc2ac4b0221e,0xf98358960443df2cab12,0xc0887be58d6258110ff8,0xaa2c2b02217f994a1950,0x442ff325432a0885fee5,0x18654110bfdc930ca822,0x1ff19159150443ef30ca,0xa2a0887de5956254110f,0xbcc32a4a8221ff194585,0x50443fe2c8b0aa0887fc,0x6496154110ff8b12c2a8,0x221ff28650550443fe30,0xca0aa0887fc645655011,0xff8caac2a0221ff1655,0x8540443fe326b0a80887,0xfc58d61501108ffca30b,0xb8ac51ff906177158a3f,0xf28c1ee2b147fe4183dc,0x5628ffc8b0bb82c51ff9,0x56077058a3ff2ac36e09,0x947fe4586dc132af7caa,0xc5b82651fd91e1572d82,0x3fb2bc0ae5b047fe5183,0xdd5608ffca303baac11f,0xf91617745823ff2ac0ee,0x8b067b5d7825d160d76b,0x2f04ba2c16fb90605645,0x834ff0ab2ae6b057be49,0x745cd60d5fc22c8b9ac1,0x3f994e01635835f2c9c0,0x2c6b047fe4585dc9608f,0xfcab03b92c16fb9058d6,0x25835f2cbc02c4b05bbe,0x55624c960d77c2ac4992,0xc1aed62e05325823ff28,0xc2ee2b053fe5165dc560,0x8ffca307b8ac1a7f8559,0x571582bdf24ba2e2b06a,0xfe11645c5608ffc8b0f3,0xb2a11fd91e0976542bf7,0x20c12eca847f653815d9,0x50abfcab02bb2a15df93,0x605765423ff22c3ec4a8,0x47f64787589509fcc870,0xeb12a13fb9061d625423]) else (word80 [0x21dfb906,0x1176442bfb2bc12ec886,0x7fe17825d910cfec2f04,0xbb2219ff83e0976442bf,0xf2ac12ec8867fe15825d,0x910cfec2b04bb2219ff8,0x3609764433fb06c12ec8,0x857f656865d110afec9d,0xcba2215ff9561974443,0xb7f28c32e88857fe4d86,0x5d110ef7c930cba221df,0xb9061974442bff2cc2ae,0x88867fa19855d110cfec,0x330aba2215ff9660d744,0x433fb0cc1ae88867fe55,0x87d9110cfecab0fb2221,0xcff955db644439fb2abb,0x6c88867f66175d9110cf,0xfcab0eb22219fd9561d6,0x44433ff26c3ac88867f6,0x4d8759110affcab0eb22,0x219fd8561d64443b7f28,0xc3ac88867f60d8759110,0xe7fcaaecb2221cfd955d,0x9644439fb0abb2c88873,0xfe4d7659110e7ec9aecb,0x2221cfd835d964442bff,0x2abb2c88876fe5176591,0x10affcc2eab22219fe98,0x5d564442bfb30baac888,0x67f6617559110affcb2e,0xab2221d7d855d564443b,0x7b28baac88867f61d655,0x9110e7ebb2cab2221dbd,0x955d164443b7b0aba2c8,0x8876f5957459110edec9,0xae8b2221dbd835d16444,0x37eb0ac0ac8886fd60d8,0x159110dfcc2b00b2221b,0xf983601644433ff2cc3a,0xa88867fa598755110cfe,0xcb30eaa2219fc9661d54,0x4433ff30bb2a88867f66,0x17655110cfec32ecaa22,0x1dbd945d9544433fd30b,0x2ae48867fe5587d8910c,0xfecab0fb12219fd985d7,0x62442bff2abb2c48867f,0xa617558910cfecc2eab1,0x2215ff965d562443bdb2,0x4baac48857f65d655891,0xe7ebb2cab1221d7d755,0x95624437f2c7c02c4886,0x7fa617654910cfe4c2ec,0xa9221d7d97595524433f,0xd30bb2648867f261764c,0x910bfdca30ab0221df99,0x45d560443bf324baac08,0x87be6516558110f7cc92,0xcab0221bf98561160443,0xbf2eac22c08877e65974,0x58110efccaae8b0221df,0x9855d160443bf2caba2c,0x8877e64d7458110f7cc,0xaac8b0221ef993591604,0x43bf2eab22c0887be595,0x6458110bfccc2a8b0221,0x7f99655160442ff728c1,0xac0886fe6118358110ef,0xcba306b0221df97458d6,0x443df2c8b1ac0885fee,0x614358110dfcc2b04b02,0x21df975609604437f306,0xc12c08877e5d56258110,0xdfdca30ca8221bf99461,0x9504437f724c32a0886f,0xe6498654110efdca2eca,0x8221df9945d950443bf7,0x24bb2a08877e64976541,0x10fbcca2caa8221f7992,0x595504437f50cc22a088,0x6fe6198454110efcbb30,0x8a8221f796561150442f,0xf331b22a0885fee61645,0x4110dfd4c2c8a82217f9,0x98591504437f330b22a0,0x886fee196454110dfcc3,0x2c8a8221df9765915044,0x3ef32ab22a0887de5956,0x454110fdcc22c8a8221f,0x7a86551504437f30cc12,0xa08877e5d98254110fbc,0xb2b04a82217f998d8950,0x442ff730b12a0885fe66,0x16254110dfdc32c4a822,0x1bf98658950443bf2ecb,0x12a0887fa6096254110f,0xf8cc2c2a8221ff186585,0x50443fe308b0aa0887fc,0x6096154110dfccab0ca0,0x221bf99361940443bf72,0xabb2808877e655765011,0xefdc9aeca0221df9935])) else (if j<6 then (word80 [0xc9b0ab0a,0x81cfd87595615039faec,0xb2ac2a067f61d8358540,0xe7ec3ac6b0a81ef79158,0xd615039faecb1ac2a06f,0xe6158058540f7cb2b00b,0xa81fbb94601615037f3,0x6c02c2a07be58d80585,0x40cfecc2eca8a819fd86,0x5d951503bdf24bb2a2a0,0x5fee558358140dfcc2b0,0x6b0281ef96560d60502f,0xf72ac0ac0a06fe615815,0x8140f7cb2b02b0281fbb,0x94605605037f306c0ac0,0xa05fe6615158140bfccb,0x2a2b0281ff1815456050,0x33fb2bc22ec9867f6478,0x45d930cfecab0dba2619,0xfd9161b744c2bfb2b43a,0xc89867f6168759130afe,0xc8d0eb22619fd81a1d64,0x4c39fd2eb22c29857f65,0xa8750530cfec350ea0a6,0x19fe97619414c2bff30b,0xb2829876fa5d6450530e,0xdf43ac8a0a61dde8758d,0x414c3bed0eb0a82985fe,0xe518558130dfcc2b08b0,0x261dfb75611604c3bf30,0xbba2c0987be655645813,0xf7cc8ac8b0261bf9856,0x9604c3bf6eac12c0987,0xbe5958258130f7cc2ac4,0xb0261dfb74605604c37f,0x304c0ac09877e6137158,0x130efcc16e2b02617fb9,0x8505604c2ff330a0ac09,0x877ea5d4158130dfdca3,0xca8261bf994619504c3,0x7f724c32a0986fe64986,0x54130bfdca30ca8261bf,0x986611504c3bf2ecc22a,0x987de5958454130bfdc,0xc2c8a82617f998591504,0xc3ef32ab22a0987ee611,0x6454130fecc22c6a8261,0x9fd8361d65482bff22c3,0xaca9075f60d7559520df,0x6c1b04b2a419fd876056,0x5483afaeac0aca905f7e,0x4d8159520df6c1302b2a,0x41cfd655d9634833faed,0xc2ac6906df5978558d20,0xe7ecbacab1a41e7f8559,0x563483ddb24b2ac69067,0xf5db8158d20cfec32eca,0x9a41dfb905d953482fdf,0x2ab1ac4907bb59563589,0x20bf7c8ac6b12417ed96,0x54d62483f9ac6a9ac490,0x7fa54f8058920fb6c9ac,0xaa92415ff9561d614833,0xfb0ec2ac2905f7e4d855,0x8520affcc2eab0a41cfd,0x97595614839fb0eb2ac2,0x907bb6496558520e7ebb,0x2cab0a419fd8760d6148,0x39fb0eb1ac2907bde456,0x358520e7ebb2c6b0a417,0xf79158d614833fb2ec32,0xa2906f7e4d8654520cfe,0xc32eca8a41dfb905d951,0x483afb2eb2aa29075f5d,0x96554520fb6c92caa8a4,0x1bed8658951483fd720b,0x12a29077d65d6154520e,0xfabb2c2a8a419fd865d9,0x31483bf720bb262906fb,0x619624c520ff5c82c498,0xa417fb9361560482ff72,0x2c2ac0907be64d655812,0xbfdcab06b0241bf9856,0xd60483df2cac1ac0905,0xfee458358120bfdcaac6,0xb0241ef96558d60482ff,0x722b1ac0905fe6615358,0x120bfccb2a6b0241f796,0x554d60483fb306a9ac09,0x7f658d5358120ff4a9a,0xc4b02417fb9560560483,0x7f30ac0ac0907be59581,0x58120dfcc1b02b02417f,0x99854560482ff32ca8ac,0x907fc6055158120bfcc,0xc262b02417f9964c5604,0x833ff2bc22ec8867f657,0x845d910cffc9f08bb221,0x9fd93e1176442bfb2bc2,0x2ec8867fe17845d910af,0xfcab08bb2219ff856117,0x64433fb0ac22ec8876fe,0x11845d910ef7c9308bb2]) else (word80 [0x5c560e7e,0xbaac4b8ac1cfd7358971,0x5833fb22c3ceca857f64,0x7825d950cffc1b04bb2a,0x19fd8360976542bff22c,0x12eca867f653815d950c,0xfec9702bb2a15fd94e05,0x765433fb05c0aeca875f,0xe55815d950affca302bb,0x2a19ff84605765433fb0,0x8c0aeca8777e4d815d95,0xcffc1302bb2a19fd826,0x5765427fb23c12eca84,0xff653815d950affc8aec,0xb92a19fd9161f625433f,0xae2c3ec4a86df5c585d8,0x9509fecbb03b12a1bf57,0x1607625437f2e2c06c4a,0x84ff6478758950cfeb8f,0xeb12a13ff9161d62542,0xbfb23bb2c4a873f58d76,0x58950affc8aecb12a13f,0xd97e05625433fb28c36e,0x2a867f64986dc550cfec,0x32c5b8aa15fd949d9715,0x42bfb253b2e2a857fe51,0x765c550affc92ecb8aa1,0x5fd965c971543bdac4b9,0x2e2a867f65187d8550cf,0xeba30fb0aa1b7d746176,0x15427fb2ec26c2a86ef5,0xd184d8550dfcba301b0a,0xa13fd94e1d615433fae9,0xc3ac2a867f5cb8758550,0xafeca50eb0aa1b7f9561,0xd615427ff28c3ac2a867,0xf5d18758550defc9b0eb,0xaa19fd7261d61543aff,0x2ac3ac2a857fe5187585,0x50efbc8b0eb0aa15fd94,0xdd961542bff28bb2c2a8,0x4ff65f8458550cff43b0,0x8b0aa19fd8761161542b,0xfb31ba2c2a857f65b745,0x8550e7f43ac8b0aa1cfd,0x87591615439feecb22c2,0xa873f5d964585509fecb,0xf04b0aa19fe876096154,0x33fb0ec12c2a857f6637,0x258550e7ebb2c4b0aa1d,0xf5765c561543beae8b8a,0xc2a87bdd917158550f7a,0xb22e2b0aa1df5725c561,0x543ef72ac02c2a86fe61,0x18058550efdba300b0aa,0x1ef964601615437f304c,0x2c2a87fc5c58058550a,0xfecb50ea0aa15ff9661d,0x41542bfb31bb282a867f,0xe1b76505509fecc4eca0,0xaa15fd979d9415433fb0,0xf3b282a857fe61765055,0xcff4c2eca0aa19fd985,0xd9415433ff0cbb282a86,0x7f61976505509fecc2ec,0xa0aa19ff875d9415433f,0xb0ebb282a87ee5d16458,0x150dfcba706b02a17fb9,0x460d605437f308c1ac0a,0x877edd18358150f7cb23,0x6b02a1df984dcd60543,0xbf2e8b9ac0a87be59173,0x58150efdba2c6b02a1bf,0x98360960543bf6e6c12c,0xa87be60d6258150f7cb,0x1ac4b02a1bf974e05605,0x43ef72ac0ac0a85fee51,0x8158150dfcc2302b02a1,0xdfb7460560543df2c8c0,0xac0a86fe6098158150f7,0xcb1302b02a1df984dc56,0x543bf2c9b8ac0a877e6,0xb7158150efcb16e2b02,0xa1f79655c560543bf2e8,0xb8ac0a87bed917158150,0xf7cb22e2b02a1df9725c,0x560543df6c4b8ac0a87b,0xe5897158150efdba2c2b,0x2a1ff17158560542ff7,0x30a0ac0a85fe66141581,0x50bfdcba82b02a1dfa97,0x50560542ff32ea0ac0a8,0x77e65d4158150bfdcb28,0x2b02a17f99650560543f,0xe302a0ac0a857fe45835,0xd940efdc8306bb2815ff,0x95605765033fb0ac0aec,0xa076fe51815d940affc9,0xb02bb2819fd836057650,0x3bf720c0aeca067f5db8,0x158d40affcab0eb0a81d,0xbf9461d61503bdf24c3a,0xc2a067f61d8558540bef])))) else (if j<10 then (if j<8 then (word80 [0x3d333cf6,0x3cae3c663c343bec3baf,0x3b883b4b3b193af23a94,0x3a623a3039fe39e239b0,0x39893962393b38fe38cc,0x388f385d382037e337bc,0x37953758373136f436cd,0x36a6365e362c361035de,0x35a1357a3548352c34e4,0x34c834963464340633df,0x33b833863349331732da,0x329d326b3244321231e0,0x31ae3187316031393107,0x30e030b9309230553023,0x2ffc2fca2f982f712f4a,0x2f182ef12ebf2e8d2e5b,0x2e342e0d2dd02d9e2d61,0x2d242ce72caa2c622c0f,0x2bd22b952b632b1b2ad3,0x2a962a4e2a1129be296b,0x291828c5287d283527ed,0x27d127942757271a26d2,0x267f2642260525c8258b,0x2543251124b324762439,0x23f123bf238d23502313,0x22c0226d223b21f321b6,0x2184213c20ff20cd2090,0x205e1ff51fb81f7b1f3e,0x1f011eb91e871e551e23,0x1de61da91d611d241ce7,0x1c941c4c1c1a1be81bab,0x1b631b3c1aff1ac21a90,0x1a531a2119e419a71949,0x18eb18ae1871182917f7,0x17ba177d1740170316b0,0x16731641162515f315cc,0x159a1547152014ee14b1,0x147f1442141013d31396,0x1338130612d4128c124f,0x121211eb11b91187114a,0x111810d0109e10561019,0xfe70f940f620f250ee8,0xeab0e6e0e470e0a0dc2,0xd7a0d3d0d000cce0c91,0xc540c220be50ba80b6b,0xb2e0af10ab40a770a3a,0x9fd09c009830951092a,0x8f808b00873083607ee,0x7a6075e072106e4069c,0x66a0638060605c905a2,0x570053e050104cf0487,0x44a041803e603b40382,0x35b032902d602830251,0x1fe01b6016e012600de,0xac007a003d0000cfec,0xa30bb8ac59fd90617715,0x8abff2ab1ee0b157fe45,0x63dc162cffca303baac1,0x9fd94607755827fb23c2,0x2eab04ff653835d5609f,0xeca702baac19fd936177,0x45833fb22c2ee8b067fe,0x5581dd160cfecab03ba2,0xc19ff93607745833fb26,0xc0ee8b057fe4d755d160,0xaffc8aeaba2c1b7d54e1,0x573582bff28baae6b04f,0xf657845cd60cfebaf08b,0x9ac1afd65e11735827fb,0x23c22e6b067fe15745cd,0x60e7eb2ae8b9ac1aff85,0x591735839faeab22e6b0,0x67f5d3815cd60bfcca70,0xb9ac1df974e0173583d,0xf2c9c02e6b067f64d85d,0xc960cfec8b0bb92c19ff,0x95607725833fb2ac0ee4,0xb067fe4d81dc960cfec9,0xb03b92c15ff935d57258,0x2bff22baae4b057fe557,0x35c960e7eb2ae6b92c15,0xff915cd72583bf720b9a,0xe4b05bfe4d7558960b7f,0xc8aeab12c16ff955cd62,0x5839faeab9ac4b05bfe4,0x57358960f7dc82e6b12c,0x16ff9558d62582dff22b,0x1ac4b067f65185dc5609,0xfeca70ab8ac1d7f855d5,0x71582bff28baae2b079f,0xe15655c560b7fca2cab8,0xac13ff95e11715827fb2,0xbc22e2b067f5d7845c56,0xd7eb2f08b8ac19ff855,0xd1715839facaba2e2b07,0x6fe11745c560d7fc2ac8,0xb8ac1cfd7559171583d7,0xf08b22e2b04ff653835c,0x560cfeba706b8ac15ff9,0x45cd715833ff08b9ae2b,0x73f591735c560cffc2a,0xe4b8ac1cfd655c971583,0x3ff06b92e2b06bfe1562]) else (if j<9 then (word80 [0x880587ff,0x87f987f387ed87e787e1,0x87db87d587cf87c987c3,0x87bd87b787b187ab87a5,0x879f87998793878d8787,0x8781877b8775876f8769,0x8763875d87578751874b,0x8745873f87398733872d,0x87278721871b8715870f,0x8709870386fd86f786f1,0x86eb86e586df86d986d3,0x86cd86c786c186bb86b5,0x86af86a986a3869d8697,0x8691868b8685867f8679,0x8673866d86678661865b,0x8655864f86498643863d,0x86378631862b8625861f,0x86198613860d86078601,0x85fb85f585ef85e985e3,0x85dd85d785d185cb85c5,0x85bf85b985b385ad85a7,0x85a1859b8595858f8589,0x8583857d85778571856b,0x8565855f85598553854d,0x85478541853b8535852f,0x85298523851d85178511,0x850b850584ff84f984f3,0x84ed84e784e184db84d5,0x84cf84c984c384bd84b7,0x84b184ab84a5849f8499,0x8493848d84878481847b,0x8475846f84698463845d,0x84578451844b84458413,0x83f783c5839e8377835b,0x833f8323830782eb82cf,0x82a8828c824f821d81f6,0x81cf81b38181815a8133,0x810180e580be80ad807b,0x8054802d7ffb7fc97fa2,0x7f7b7f497f0c7ee57ea8,0x7e6b7e447e127de07db9,0x7d927d6b7d447d127ce0,0x7cb97c9d7c767c447c07,0x7beb7bc47b877b6b7b44,0x7b077ae07a987a5b7a3f,0x7a0279d0799e796c792f,0x78e778c0789978677835,0x77f877bb77687736771a,0x76f376c1769a76737636,0x760f75d275ab75797552,0x7536751a74f374c1748f,0x7468744c741a73f373cc,0x73a5737e735773307309,0x72e272bb7294726d723b,0x721471ed71c6717e7136,0x70f970c7707f704d7026,0x6ff46fcd6fa66f746f42,0x6f056ed36e966e6f6e3d,0x6e0b6dce6d866d496d0c,0x6ce56ca86c766c396bc5,0x6b9e6b776b506b136ae1,0x6aaf6a7d6a4b6a2469f2,0x69c069996972693568f8,0x68c66894686d68466809,0x67cc67a56773674c671a,0x66c76695666e66476620,0x65ee65bc658a65636531,0x64ff64cd6490645e6421,0x63fa63b26375634362f0,0x6292625561f761c56188,0x6156611960e7609f6057,0x60255fe85fb65f845f68,0x5f2b5ed85e855e535e16,0x5dd95d9c5d545d015ca3,0x5c5b5c295c0d5bd05b93,0x5b615b455b1e5aec5ad0,0x5a935a565a1959dc59b5,0x59835946591f58ed58b0,0x587e582057cd57a6575e,0x570056d956b2566a5617,0x55e555a8557655445512,0x54e054b95492546b5439,0x540753e053b953925360,0x532352e652a952825250,0x521e51f751c55188514b,0x510350d1509f50785046,0x501f4fed4fbb4f734f41,0x4f1a4ef34ec14e9a4e68,0x4e2b4df94dbc4d7f4d42,0x4d104cde4cb74c854c53,0x4c214be44bb24b804b59,0x4b1c4aea4aad4a704a28,0x49eb49a34966492948ec,0x48af48724840480347c6,0x47894741470446d2468a,0x464d461045de45ac457a,0x4548450044ad44704433,0x440143c4438743554318,0x42f142ca42a3427c423f,0x420d41d041a94182413a,0x410840c0408340514014,0x3fd73fa53f5d3f203ee3,0x3e9b3e533e0b3dc33d7b]) else (word80 [0x720381a,0xa038198390c1f60e81e,0xe44c1c0f807839100a0,0x1101c03c198a0588d58f,0x41c202200c264c7a0e06,0x6303970b039c78351411,0xe71e0cc40680381983,0x912c2d8f81c0cc413263,0xe070331010f0f41c1821,0x3fc3d070805010c1605,0xa2670710f1c110980530,0x5903f0f01c3822e1e038,0x19880588bc1440e26707,0x40f1c4ca1422f83a0380,0xf190a11280e03c0708d1,0x80b03413081f87c0e181,0xa09822f01e87a0e1846c,0x721e8384c1d01c07834,0x100900701e0381a0a044,0x380e01e0cc591cb91c5,0x91bf91b991b391ad91a7,0x91a1919b9195918f9189,0x9183917d91779171916b,0x9165915f91599153914d,0x91479141913b9135912f,0x91299123911d91179111,0x910b910590ff90f990f3,0x90ed90e790e190db90d5,0x90cf90c990c390bd90b7,0x90b190ab90a5909f9099,0x9093908d90879081907b,0x9075906f90699063905d,0x90579051904b9045903f,0x90399033902d90279021,0x901b9015900f90099003,0x8ffd8ff78ff18feb8fe5,0x8fdf8fd98fd38fcd8fc7,0x8fc18fbb8fb58faf8fa9,0x8fa38f9d8f978f918f8b,0x8f858f7f8f798f738f6d,0x8f678f618f5b8f558f4f,0x8f498f438f3d8f378f31,0x8f2b8f258f1f8f198f13,0x8f0d8f078f018efb8ef5,0x8eef8ee98ee38edd8ed7,0x8ed18ecb8ec58ebf8eb9,0x8eb38ead8ea78ea18e9b,0x8e958e8f8e898e838e7d,0x8e778e718e6b8e658e5f,0x8e598e538e4d8e478e41,0x8e3b8e358e2f8e298e23,0x8e1d8e178e118e0b8e05,0x8dff8df98df38ded8de7,0x8de18ddb8dd58dcf8dc9,0x8dc38dbd8db78db18dab,0x8da58d9f8d998d938d8d,0x8d878d818d7b8d758d6f,0x8d698d638d5d8d578d51,0x8d4b8d458d3f8d398d33,0x8d2d8d278d218d1b8d15,0x8d0f8d098d038cfd8cf7,0x8cf18ceb8ce58cdf8cd9,0x8cd38ccd8cc78cc18cbb,0x8cb58caf8ca98ca38c9d,0x8c978c918c8b8c858c7f,0x8c798c738c6d8c678c61,0x8c5b8c558c4f8c498c43,0x8c3d8c378c318c2b8c25,0x8c1f8c198c138c0d8c07,0x8c018bfb8bf58bef8be9,0x8be38bdd8bd78bd18bcb,0x8bc58bbf8bb98bb38bad,0x8ba78ba18b9b8b958b8f,0x8b898b838b7d8b778b71,0x8b6b8b658b5f8b598b53,0x8b4d8b478b418b3b8b35,0x8b2f8b298b238b1d8b17,0x8b118b0b8b058aff8af9,0x8af38aed8ae78ae18adb,0x8ad58acf8ac98ac38abd,0x8ab78ab18aab8aa58a9f,0x8a998a938a8d8a878a81,0x8a7b8a758a6f8a698a63,0x8a5d8a578a518a4b8a45,0x8a3f8a398a338a2d8a27,0x8a218a1b8a158a0f8a09,0x8a0389fd89f789f189eb,0x89e589df89d989d389cd,0x89c789c189bb89b589af,0x89a989a3899d89978991,0x898b8985897f89798973,0x896d89678961895b8955,0x894f89498943893d8937,0x8931892b8925891f8919,0x8913890d8907890188fb,0x88f588ef88e988e388dd,0x88d788d188cb88c588bf,0x88b988b388ad88a788a1,0x889b8895888f88898883,0x887d88778871886b8865,0x885f88598853884d8847,0x8841883b8835882f8829,0x8823881d88178811880b]))) else (if j<12 then (if j<11 then (word80 [0x30f81c08,0x4502d81c4cc0e61e282d,0x42881d87c0e90c360781,0xcc3c1a884690a20705a0,0x8e0b30f81c441604608a,0x730f150b40ea1e07303,0x8a0644ae0721f038198d,0x81c0750f066260701d43,0xc198807503c0e21e0cc5,0xe08814a0e90c2d8313,0x5c0b03480e838706a0,0x5ec183480e838198e01d,0x760f062204502861841,0x33c1e341440e0cc0b60,0xf141981413283c440fe0,0x819c1422e83c608a0500,0x3a0ec1e2833f0483c228,0x807103f8241e11450670,0x5a03a0f104c817829e13,0xc120706605a079305207,0xa0ec0e264582801e07a0,0xe132283382803d038401,0x42281400f03b078a10d0,0xb41440f03b078c05303c,0xe41e204502d03b07880,0x5c0b40ec1e202902e05a,0x760f150a20f81c26703,0x8a81c0b81430c83e070c,0x5c03816c1f038591b81,0xc0a40f81c281902d2370,0x381481f038742d05207c,0xe40f234608a05a0760f,0x100b81681d83c442801d,0x7c0e1322a0702e050c3,0x20f81c340ec1e28c3828,0x1e0740f0662c1481f03,0xb03833140a40f81c0cc4,0x3205207c0e0662a0781,0xf038198981e0a00e81e0,0xcc55040cd0a11781e281,0x922f01d0a28206605a07,0x91e13c103342826407c0,0x722e401480f03d071171,0x40bc0781e8390a0a4480,0xbc0730c83a078c45e03c,0xf41c221441c03e03a8d,0x160381481e45d070a052,0x380f41c0cc502501d0a,0x40f81c2a1680e1150a01,0x281f038702e05803c0f8,0x1c291280e03a0788c3c1,0xf85e0c4170107e241680,0xe838300f03a87831100b,0xa1682943e0720791a388,0x2a1e0fc302e05a87e0e1,0x1681702d43f070a2628,0x7a0ec0e201740e61887e,0xe141f83141d43c402e0,0x1c0b50fc1c2814c0e0c5,0x710f145109802fe17c1,0xa0702d0388c0ec3e0709,0x8130380e062c3c440e0d,0x1c1812131038691b81c1,0xf80ea1e2a16a1e81e074,0x8d144150f07e181702d4,0x3f070801d07098a1e201,0x740e61887e0e140ea072,0x1f838403b01ec1a8222e,0xfc680e45c87e0e110a0,0x3102f01d0710f180bc07,0x30c43f070a45e0390fc1,0xc20a2f0a263c1c0722e8,0x38780ea3487a0e100bc0,0x730c43f070a0748bc07c,0x1c43c507e85a03a0ea1e,0x281702c01e87e0e1603a,0xea1e184200f83d07034,0x142101100f83e0703418,0x21a1640e0d20760f180b,0x781d83c1a0a29003c0,0xf41c0d0502303d070341,0x20880741d03c198a0460,0x3c0f41c0d0580e83a078,0x341003c0e81e4481a0a1,0xc8940e81e0d0542301e,0x7c0e068281280f03e07,0x34140b00781d03c1a0a,0x44a0380e81e0d0522501,0xc07c0e068280781f0390,0x8833140801d81f038198,0xa01c1a40f81c0cc54230,0x1c0740f066281d038080,0xf89c3c13c1f0c0d416d,0x1f42840328500b30f073,0x3860668530710f07228,0x22432c3e07033140ca14,0x2cc3c1cc0e190ca1402,0xc0cf0710f1810a1942c0,0x530710f1b8270003521b,0x478bc138001a90da3c50,0x456140c016b1e8386069,0x606c783f100d02003a83,0x8400c0e407034100c016]) else (word80 [0x833128d8,0xea1e0cc442283a0b50f,0x100b20ea1e0d0442d046,0xc0d0f41c0d0604646ac0,0xa1682343d070e2600b00,0xea1e0d054220880750f0,0x66281441d03c1c880520,0x8a0e81e0cc50280e607c,0xe066282081f0381988c,0x6e0a00e81e0cc506b838,0xc7860d70718f0c1760e9,0x1e1821a1ca3c302e0868,0x708f05c281651e086870,0x82641230e11e084531e0,0x86070608547c0e0f0d02,0x13285447e0e180b28f0,0x43438486b097c2f83a11,0x25c613205c47b0e04228,0x9911e086870806e83681,0xd0bc38503205c1088fe1,0xc281604263e0709e0fc0,0x835042265070c0844ca1,0x631f8385706e05c2c0e0,0x66283570ae05c1c0e066,0x302302c46a0340e71e33,0x837020d41089981c3385,0x706e0410c0e06a3035b0,0xb60ec0a0e0663585b060,0x850709706a3021132858,0xc7e0e141181623481907,0x58f18118162348190758,0xf181681b61f4384c2f81,0xfc2f83b080cc623a8590,0x384321c282161f4383c2,0xf81fc2f8307e2a070820,0xcc8709839878290c2182,0x9c0e06f070050060fc80,0x44261070291011186c1c,0xa44044619070291014a,0xe0bc2f838520fc440e0,0xa507060a70750f0e4360,0xe61e182902e05b0750f1,0x422d0fc1c100422801c8,0x7e0e50c281d90c43f070,0x80508390fc1d21852284,0x1e0730f90c2829c1cc3c,0x30520fd07070a7c2f837,0x40fc507e0a50707c041,0xa41782c8385237c05070,0x610e8783f0c1689842e8,0x5a87e0e182189821f838,0x4a1e0fc261e062070291,0x14c1261f0384c0a0768,0x783f0c0e89821f8384a1,0xe0fc206885ec13834240,0xfc6c1f838200e01b0760,0xf100d81ac1f838413226,0x8b91601b83f07507201,0x2e0ea1e1c86c1cc3c308,0xb43f07040108a00721f8,0x39430a0764310fc1c201,0x420e43f07486148a1078,0x1cc3e430a08d87e0ea0e,0x2021c1cc3c30820d7075,0xf1020e0e21e0d4403a0,0xd70750f1087e0e0681b0,0xf043038361e086070628,0xc83c0e066240e61e0cc3,0xc1f838230683b078330c,0x8b81581f838198a05707,0xc0e046260f01c0cc300f,0x3b078331283c0e41e0c,0xc401d83c198607b07e0e,0xc0ee0ec1e0cc441c0cf,0x78687707c0e06620078,0x1c0cf07880760720f066,0x200ec1e0cc310543c1f8,0x607103f8221e1145a1e0,0x590702d130381613143d,0x70a01c0b20ea1e07058,0x2d81c4ca0ea1e2c1600e,0x2650750f141981782ce0,0xd03840180a784f040841,0x690f132384500e05a073,0xf17c181c81505b038a0,0x5987c0e052202942901d,0x87a8681c34070520650b,0x30f81c3016c0e2660730,0xf1416a1440ec3e074861,0xa0b60781c261878a8510,0x382d03105987c0e1e0b0,0x1202ee0d0389881c3f85,0xf060a41120701c260706,0x20b41483200d43e070e2,0x644c216a1f03b038c264,0xc6a16c0e43e070c260c6,0xa16c0e03a878d43c1f84,0x81fc110f068108502d43,0xd0702204c2a1603083a8,0x78221503e82149058878,0x34180c58342d81c0750f,0x68399340e43e0703414,0xb30f81c084128a0650b])) else (if j<13 then (word80 [0x320fa1,0xc0b4403225d07d0e100e,0x50e080181c12e43b0788,0xb410e0fa1c220fa1c08,0x416880c814806c1f8385,0x5a24907e0e1018806c1,0xf838168b83b078450c1c,0xd83b056058283f1b0a01,0xce0b02a0b0ac3c0b40e0,0x5a221401be0fc0e00032,0xfc7072263c1f8121b05,0x807031210a01121e0e42,0x10a0441d784f040cc0b1,0xf0724016a1e83811080,0x610b022a1e838560b038,0x19835100b30f04303816,0x8be060703307c2023235,0x590a30f81c3705f0305,0x80701c07c340e0720d41,0x98808087c0e0660f85a1,0xe0381f033110a41641d4,0x3c4a1e0fc242807203c1,0x621e289780fe13c10330,0x2c43c704205bc2782028,0x43d0c8e0500b50f41c20,0x16a1ea1907414140c216,0x82943d070a05a87a8641,0xd05050464690b414a1e8,0x386066053c278250c43c,0x168e0580a584b0406419,0x89721e401902c8180a10,0xf81c309842c03a878811,0x1f84e15c1b81c140845,0x70ae0dc082181c2b8570,0x20f01f8863c1f8483ac0,0x83f0ec2d830760fc4600,0xfc2d0ba0741821a1429,0x1af0be0e85497148d685,0xd0742a4b8a10c0d09761,0xd23c591e25d87060604b,0xc8f61c204303425d8748,0xf144bc8f61c181812f23,0xd870806a43704e01a3c5,0xb0b0520b20e101cc1601,0xbe0fc0818132838870ae,0xdc0834224062070e044,0x2120e0c12585b02046c1,0x83f1811024031616c081,0x6b06838802c63f070705,0xa03a0e0c1a017f0be0e0,0x383f1811585b060600b0,0x9741c389942c63f07080,0x600b20641d63c590c080,0xeb0e101048603ac3840,0x840e587d0e102103461f,0x4384042c3e870608587d,0xe0c1ce0f61c181b90d8,0x3d870806e4330e81e230,0xfc1c108361f838210661,0xa87e0e0cc350fc1c0bc4,0x3061b0710f422281642,0x2838c350f142103905f4,0x3f070a10b0750f0f0710,0xf0720bc4085c0c4c60e1,0x1c83441c18240734390,0x7880450a20fa1c0e4503,0x10454350e41e281950c0,0x8208d0e41e3011a1c83c,0x1a080601c83421c250e4,0x1e0cc305e08687e0e101,0xe0ea1e190fc1c084178,0x80830710f04221860406,0x6608e0e21e301dc1c084,0x878983d870340d8740f0,0x68181b90d83d8708a1b0,0x7d0e0c0dc8661d03c403,0x12198740f222291b61d2,0x1a078806088c8661d03c,0x502c4464310ec1e28180,0x2c4381160f1421026c1f,0x438404d43907834104bb,0xe81e182481ec381a084,0x4607b0e068202604383e,0x870805c0e821a1c83c5a,0x1c83c108261013092c1c,0x83c4c1f8382106060094,0xf41c0d0512403f07034,0x100c01641c08a878a044,0xb20ea1e0705c23e040e,0x40ae07058602c0e587c0,0xe05e2816429046072866,0x1e301942d0460730f140,0xb30f81c0981a0a0504c4,0xe61e0e4582c84587c0e,0x722c160722620703416,0x8183941c0d0402c0e408,0xa0e06828161300e50703,0x4140b30f81c0bc108a46,0x94ca16823039878c0598,0x7c0e042098581cc3c1a8,0x39101191a82c84587c0e,0x180883981c0d0198a045,0xb40ea1e070521f0381c]) else (word80 [0x5c425810862700044103,0x404920421080d1800240,0xd805830441d000441043,0x1081014200103a088109,0x708610390741016c0025,0xc306625c2029612c0886,0x40c2f05b028184309814,0xc26000c1201d12e1f042,0x361019015c10c0880e84,0x620a0c4bb83080182401,0x5c10c08960c1204480c2,0x8240c120205c05704706,0x2016c0025c323a6040b0,0x7c12c0a0610c200a10c8,0x1ac588617026000ec258,0x207e18146076101c8804,0x40391be06e105a06e081,0xf8601cc2503068058540,0x8a81982066283400e8,0x583434821c188b1140d0,0x6a0844503400108706,0x9409060c837080421a1a,0x90ac00383422540d0010,0x10897410e0c402e02381,0x60844b85808c08210f8,0x158140c0844234020432,0x6b162e02042111bc046,0x24323402043206b122e0,0x20421385e0005c306840,0xe412020662b011460cc3,0x43802dc1e8260e05c602,0x9c0419a821322d8207e1,0x1902c05180d84140c81,0x4b088584b09c040c8161,0x55857040fc4b0bc070,0x1802c2834048058c25,0x1022320a70406030676,0x81a8646c84c0840c201,0x96036081988092001826,0x20cc503281e41035066,0x2824044e0e002073040c,0xc702e01c0b40610c2701,0xb80b82038181608ae12,0xa09c05c101c0c8be852,0x24181902c6118081416c,0x10a30661819304c04198,0x14148b9120861a14a03a,0x148b88440198410c5183,0x3090a112090b21408a19,0x1770642f050845c85b83,0x80250122f82832124d8,0x230c07705383118748f0,0x8c1c8f61c1183044c3a4,0x7860898748f0f0718f06,0x61e0e31e0cc3c1cc3c19,0x87839878330e0730f066,0x1823c1c63c3047838c78,0x606e0b48f61c241691ec,0x38331f838228783a0b18,0xf0d8cb14706e07420331,0x98ca18839a11c2a16181,0x101742c838218a090478,0x390842611d07a1740d84,0x66302423043821080d8,0x1d10e0c1b01607443843,0x1f838228783a0b18f0c1,0xb20e0740cc470a08e070,0x331011c0e072a3c198aa,0x3e07039066201c02d23c,0x1a20e158748f08a19198,0x2d23d870806e0b30e91e,0x211943905f8008f170be,0x7d0ba0ec2033188c022,0x82fa04870a0680200261,0xe1145042c3e870685023,0x78321c0cc508a0c58750,0xf102291c432850878a48,0x30ce16707853c2782e01,0xc16c094c3f070450c11b,0xfc1c189b06a83832280,0x73c184641c282006b83a,0x87880830710f06a20460,0x6b83a878811b0710f06a,0x201ec1f838304183b078,0x33100f60f81c0cc461d8,0x3c228661b07d0e0c0ba1,0x441e61a870a058c360f2,0x1c850504283c8c82d101,0x986c1e0b4461d83c228,0x6a1b07d0e0c0c286a1c8,0x3c8a0a0588a48621d83c,0x513445020064504bb00c,0x1e270008b83c300e2688,0xa20f104de07f09e0a4ba,0xfa28382d90c46907884,0x6822a0f0f07d0e080189,0x721d83c308a0b707d0e1])))))
def g127H8 (j : Nat) : Nat := if 5 ≤ j then 0 else (if j<2 then (if j<1 then (word80 [0xc815000,0xb1e90000000,0,0xe42000000000000,0x4127907b30f0000,0x79bc42272096e12,0x2212000000000000000,0x21ab709a0000000,0xcca7000000000000000,0xd12,0xdb00a000000000000000,0xe073000071b6000,0x401c00000000987,0xbd11a1d75211450fa000,0xf1cb000,0xf038e2100000000,0xa861000000000000844,0x3fcdd00004009586381d,0x80000000000000000000,0x903360b5c8990000000,0x103110f70000000,0x3860000040bf0000900,0x3000000000000525f000,0xd092425d900,0x8000000000000801f000,0,0xf1f60000a0740000000,0x2004000,0,0x29e7500700002071522,0xd5847000000000000000,0x918b8caca13f00002c4,0x600000db4916f0000000,0x268708fa10a0000d84,0xa00000000012c0000000,0x406,0x30000000000000000d19,0xa0000000040260000000,0x81b9adf59cabd405000,0xd1c,0xf0000000000000000000,0x404100000000524c91d,0xc201300000000000051b,0xa90610000f16dc4f4000,0x6255000064a00000f08,0x6f018c0290000822a000,0x6046102214210171000,0x505ee150000,0xa0890000000,0xe12f90fe0000000,0x2188000,0x99e300002249000,0x304,0x80000826300000000000,0x12,0xb000041060000604b000,0x801000000000c257d45,0x50000000000000000000,0,0xe04f00000000000,0xd002041,0xe0000000000000000000,0x9eb645,0x60000000000000000000,0x710151b,0x80000dd86d0150000d87,0x750760000420f618e000,0x70000000a0a,0x45252899d000090c4000,0x625400006df,0x9e90d6152b0d5b10560f,0x181a99058341300007c3,0x8822f1a2a3cb8fcc2d46,0xf817b000000003043000,0x808724f0a2160000000,0xf108b237e194f24aa01,0xee41b416861770000a4b,0x4c091313b0000387d000,0x503a00000000000010a,0x60000000021440000d11,0x709090000000094fc41e,0x10000f86200000000422,0x40cd000000000000000,0xf21f00000000d099000,0x7e000000000000000,0xd0deb112000,0xe19,0xc886e0000300b0000000,0xa1d60000000,0xb03e0000ec170000000,0x21ae000,0x9079a0c99c1980e1213,0x80601620f0403003280,0x13206400210050403200,0x15000010702011515012,0x2716111011c0020d235,0xa1500006214010111102,0x21010010303102130005,0x30111021000000150410,0x4025014000110102500,0x1000401021106000310,0x30000e00105010100031,0x10000430003220016222]) else (word80 [0x3cad000,0xc24881adc52d000,0x4190e183000,0x41a8b1b40000000,0,0x1c100000000000004a,0xb00000000d805790ca54,0xde1f7000000003103000,0x4465000,0xcca90000000,0x422ce0ee6119000081a,0x1000021730000c225000,0x320ad01400000000000,0x704c0000b1fe903,0xbd1aff232b247c87c000,0x88e9c1530000906f000,0,0x384d0000a03d313c000,0x28240000304020a1d46,0xb885b0000320c000011f,0x900000000000060b96d2,0x841a5000000000000fd2,0x131f82070508d2590000,0xd990000f1610000000,0xc0e500006409113e324,0xb00d9d85500008c39a9b,0x30000dc1a1222b201000,0x6256346e1193e22e000,0,0xb1e,0xae1f20000f06b21aa41e,0x2b075a15bc4950000d17,0x8000000000000441f000,0xd9731c,0xe50470000817a01c0000,0x123b00000000158e000,0x4cc8809800004109000,0x30975226b0b,0x74077c1c700000000000,0x51240000000,0,0x820700002406088d646,0x300003ce700009c7a214,0xa000000000000015d8df,0xe000000000000c23d000,0x90780000000,0xfca20000000,0xc44200000000000,0,0,0,0xf245e1e30000000,0xe04200000000000,0x714d00000000000,0xe2080000000,0x9158000000000000158,0x90000b0ba0000117ea15,0xa0000000081265dc2000,0x62600000d4ac0000714,0x701bb000000000000000,0,0,0xe1d1ddbc0000f07,0xd1107408100000000000,0xf11,0x500000000fd310000000,0x11be0000a10d411,0xdb0d070ea00000000000,0x9e0,0xf281281578131f52f502,0x57469e87931d729ea105,0xd20bde005322be91451a,0x22e24e059802800ccd1b,0x56110d84e0000a1d5000,0x2156f21981005e0,0x10000e0350000000071c,0xa0000000000000000000,0x6cf6000000000000000,0xb223f84c00000000000,0x39b601b,0x419d00009ce6000,0xf000000000000000,0xb027000,0xd8cd2046209000,0,0x8200e0d6612ec1a0c21,0xb0000223f00000000000,0x1267a03051029c3c000,0x900e00000000a1de000,0xe05500002df,0xbe4ef000000000000000,0,0xc1e000000000000000,0xdbc253810e0000f06,0x60000c05c0000f241917,0x90000000000000000000,0xe00d549e00940199000,0xa062909c91d2980e000,0xf235000,0x54110000b8930000909,0xa1ef0000a8080000000,0xd4025809111,0x30000000000000000000])) else (if j<3 then (word80 [0xc1f,0x30000e20d9df4f9e1f11,0x600000000d0ff0000000,0,0xc09d0000442c0000f13,0xa000000000000411e000,0xe23,0xa0000303f00000000000,0x722980830000790,0xc13541c,0x20000d1410000f1c4a5c,0xe000021bf00000000e02,0xe742b00000000058d000,0x3d8520a3d931b4a,0x90000a15c00000000000,0xa5cbb85d00000000000,0xe181000,0,0xe0e4b25c0000000,0xd88,0xc000000000000c139000,0x208000000000000,0xfd8ac1d0e41a452,0x300000000c0690000940,0xa0000019611e4000031b,0x70000901dad8ef187a24,0xd00008827391a0000c03,0x70000b0840000a211000,0x10da59d70000000,0x346de1eb000,0x5198e8f,0xd0c83011785,0xf81a7000031300000000,0xe02ad80f0000000,0xfd0000000,0x70518c3fc1b2000,0x5ceed407000,0xb0ac3cead049b233c41,0x7980a000000000000000,0xf146000000000000000,0x30dd000000000000000,0x3cdc00000000e203e0e,0x9905400008416723e945,0xbfd834053000071cd90d,0x40000b2170000d8fb000,0xc1fd98e300003258000,0xc0e20000000021d,0xf0000b1c600000000000,0x3236000000000000000,0xf1e00000000,0xa555000000000000e26,0x2000000000000702c000,0,0x79150000000,0x6d6,0x81250000d45e54b8000,0xc16be0a94019c17,0x740b000000000000000,0x41bd00004cc70000000,0xc0064d0405320145000,0x61cc000084aac88,0x1000000002d3951c3000,0xf07a0000219e3155ccd,0x9e00c00000133f1ec60e,0xf0000000000000000000,0x825e000000000000000,0x186500000000c180000,0,0x91a40000a244000,0x7123013,0x40000000070329cfad23,0x811040000e0bce11ca13,0x8000000000000b128044,0x10000624281720000000,0x40b6380,0x37467a02100000000913,0xd0000518439b2525a462,0xa0000842aeca10000616,0xc18a708a0000a182690,0x3e848b1a60000b535209,0xb0000000000000000c24,0x30000000001590000000,0x520e153100000000000,0xe0f900000000c1db000,0xce23b17d00000000000,0,0x21e5f0f8000,0x5d88215400000000724,0xef536000000000000000,0x50856d8,0xf00008221ed700000000,0x326400000000026bb0d,0x8b05a00000000626a000,0xe0f300000000005,0x70000000000002259045,0xf0000e239000000007c2,0xb0000000000000000000,0xd4fbb23cb03,0x980e0000000000000000,0,0xd1f0000071d4d440b0d,0x200000000803c515e940,0x6458000004080000000]) else (if j<4 then (word80 [0xd01ed000,0xfe2,0xa621d50f500000000000,0x6e844670520000000,0x916500000000987,0xe0000c0c0000041f5000,0x31b1000044040000000,0xe13260ad0000000,0,0x195104eb1290000000,0x70fb000,0xb26c80c30000b06a000,0x20dc0000000051e,0x80000b49910b30000001,0xb00000000e11800003d9,0xb80000c0af824,0xf316a10bebc1d9122000,0x200100000000106d000,0,0,0x219b0000000,0x3065000000000000a1c,0x802400000a17c0000000,0x6148420,0x50000f20200000000e17,0x400000000c0cb0000925,0xb0000000000000000000,0xc10b0000709ed14,0xe8034000000000000000,0xe0e,0x64c3d626100000000000,0xc45d0000d072d0fc000,0x2cafd9ec00c5105,0,0xb1ee0000f192bcd4000,0x90d100000000000,0x716ee0ec0000623,0x4a09f000000000000000,0x80450000a04a60a5000,0x8c85000,0,0x20a231510000000,0,0xb137d0bb0000f07,0xc00000000a1fa0000000,0x807f000,0xb0173175a10c0000000,0x8c10c0c60000000,0x4189000000000000000,0,0x958f000,0,0x1460a1d30000b891000,0,0x61400000d0c7000,0xc1210000987,0xa80a8f0e3262d316769e,0x28470d0364c379907000,0xf17f00000000000,0,0x92667060000,0x358b514900000000000,0xc89700002450000,0x81c551850000340c720,0xbc1fbb0ae00000000000,0x8c8700000000c14,0xf0000000000000000000,0x3d260000000,0x418f000050a0a19,0x79169c0df0000000051d,0x9f49c00000000a143000,0,0x20b4000030240000726,0xdb19fd4f3788ee05f708,0xc0000000000000000000,0x4dfd0000000,0xa05b000031da0000b06,0x80000000000000000b02,0xf826500000000108b522,0x4044e904400000000000,0x216400000000000,0,0x3166000000000000000,0,0x720,0x60000000000b0c0c1000,0xa230000000000000000,0,0xa0230000000,0,0x10e710ed0000a23139d,0xa000000001e100000391,0x90000000000000000783,0,0x80f2000011630000000,0xb15f000,0xd4240000000,0x8ced0000d1a30000000,0x5cd7b16,0x245540000b0f40000000,0x158c0cec00000000000,0,0]) else (word80 [0xf093000000000000000,0xd250218d2213110,0xfb0b1000000000000b21,0x40000d49690c2dd89a25,0x100000000e1ac0000000,0x60d341ff00000000155,0xe0000000000000000000,0x8423000079050000000,0xf1dd7186e16ce9bd59c,0xf0000000000000c4441c,0x9000071f40000e0eb000,0xa42900008c3aa12a000,0xb1bc0000b0ca0000000,0xd414000000008228206,0x7d853f21c649a0000000,0xdcae0000000,0x401a000000000000000,0x102b0000e45c0000000,0xf89400000000000,0x69c600000000314b905,0x60000148600000000000,0x1418000,0xe0b20000014cb11f000,0xb21a0000a064000,0,0x2e0,0x70000000051117012208,0x2000000000000306c924,0x60000c21e00000000801,0x60000008800000000000,0x5c0b60cf0000144,0x80000b11b11fc0000000,0x10d700000000000,0x3215e48a204d11e,0x7000000000000cdf740a,0x7000000000000c0e8000,0x10f6000000007e03000,0xedef00000000a08e000,0xbceb0000000,0x5136b1e60000902,0xd218c000000000000000,0xe1f,0x10000000000000000000,0xd1b3b4154269d17,0x60000000000000000000,0x6468714200009020000,0x4912c0ab0000c095521,0x880aa00000000d0ce000,0x4191cd225c670000140]))))
def g127D9 (j : Nat) : Nat := if 10 ≤ j then 0 else (if j<5 then (if j<2 then (if j<1 then (word80 [0xf855d930,0x9ff845d9309ff825d930,0x9ff815d930dfb805d930,0xbfb805d9309fd86dd530,0x9fd84dd5309fd82dd530,0x9fd87d9530cfd76d9530,0xbdd83d9530bf980d9530,0xcfd76595309fd86dd130,0x9fd85dd1309fd81dd130,0x9ff865d1309ff815d130,0x9fd87d9130bdd83d9130,0xbf980d91309fd8759130,0xbdf8558d30ddf7558d30,0xedf6558d30edd6558d30,0xbdf8458d30ddf7458d30,0xddd7458d30bdf8258d30,0xfdb8058d30ddf7650d30,0xddd7650d309fd86dc930,0x9fd85dc930ddd63dc930,0x9fd81dc930bfb805c930,0x9fd87d8930bdd83d8930,0xbf980d89309ff8758930,0xbdf864c930bdd864c930,0xddf764c930ddd764c930,0xbdf854c930fcd624c930,0xfcd524c930fdb804c930,0x9fd86dc5309fd84dc530,0xddd63dc530ddd43dc530,0x9fd82dc5309fd87d8530,0xbdd83d8530edd63d8530,0xbf980d8530bdf8358530,0xedd6358530bdf8350530,0xdef7248530fcd3248530,0xbfb8558130dfb7558130,0xefb6558130ef96558130,0xdfb7458130df97458130,0xefb6458130ef96458130,0xfd96358130fd94358130,0xdfb7258130efb6258130,0xef96258130fd93258130,0xbfb8158130dfb7158130,0xbfb8654130bf98654130,0xdfb7654130df97654130,0xf796554130fd96354130,0xfd94354130f795254130,0xfd932541309ff855d920,0x9ff835d9209ff815d920,0xdfb805d9209ff865d520,0x9ff835d5209ff815d520,0x9fd87d9520bed82d9520,0xbf980d95209fd8759520,0xd7d75595209ff865cd20,0x9ff855cd209ff815cd20,0xdfb805cd209fd87d8d20,0xbed82d8d20bf980d8d20,0x9ff8758d209fd8758d20,0xddd7358d209fd8754d20,0xbef8558920ded7558920,0xded7358920feb8058920,0xbef8654920bed8654920,0xded7654920f6d6554920,0xded73549209fd87d8520,0xbed82d8520bf980d8520,0xdf97558120efb6558120,0xef96558120df97358120,0xfe96258120fe95258120,0x9ff845d9109ff825d910,0x9ff865d1109ff855d110,0x9ff835d1109fd87d9110,0xcfd76d9110bf581d9110,0xbf980d91109fd8759110,0xcfd7659110dbd7459110,0x9fd87551109ff865c910,0x9ff855c9109ff835c910,0x9fd87d8910bf581d8910,0xbf980d89109ff8758910,0x9fd8758910ded7258910,0xbfb80589109fd8754910,0xded7254910bfb8054910,0x9ff874c9109fd874c910,0xbfb804c910bfb8558110,0xdf97558110efb6558110,0xef96558110bfb8458110,0xdf97458110efb6458110,0xef96458110bfb8358110,0xdf97358110df97258110,0xefb6258110ef96258110,0xff16158110bfb8654110,0xbf98654110df97654110,0xf796554110bfb8454110,0xf795454110f795254110,0xff16154110ff14154110,0xbf98650110df97650110,0xbf98550110fb96450110,0xfb95450110ff16150110,0xff15150110bfb864c110,0xbf9864c110df9764c110,0xbfb844c110bf9844c110,0xfd9634c110fd9434c110,0xfd9324c110ff1614c110,0xff1414c110ff1214c110,0xe7965581509ef825d940,0xeb96458140ee96258120]) else (word80 [0x64c520fe,0xd624c520ff98558120ff,0x96558120ff98358120ff,0x96358120ff95358120ff,0x98158120ff96158120ff,0x95158120ff93158120df,0xf845d910dfd845d910df,0xf825d910dfd825d910df,0xe865d110dfd865d110df,0xd855d110dfd835d110bf,0xd85d9110dfd75d9110bf,0xd83d9110dfd8759110df,0xd7659110bff8559110df,0xd7559110bff8359110ff,0x58159110ff98059110df,0xd7655110dfd655c910bf,0xd85d8910dfd75d8910bf,0xd83d8910dfd7658910bf,0xf8558910dfd7558910bf,0xf8358910dfd7358910ff,0xb8058910bff8654910bf,0xd8654910dfd7654910f7,0xd6554910fed6254910bf,0xf864c910bfd864c910df,0xd764c910fed624c910ff,0x98558110ff96558110ff,0x98458110ff96458110ff,0x95458110ff98358110ff,0x96358110ff94358110ff,0x98258110ff96258110ff,0x95258110ff93258110ff,0xa8654110ff98654110ff,0x98454110ffb6454110ff,0x96454110ff98254110ff,0xb6254110ff96254110ff,0xb6550110ff96550110ff,0xb6350110ff96350110ff,0x9644c110ff9624c1109f,0xf815cf629ff805cf629f,0xd81dcd629fd80dcd62af,0xf865cd62bef8258d629f,0xd85dc5629fd84dc5629f,0xd83dc5629fd80dc5629f,0xd85dc1629fd83dc1629f,0xd81dc1629fd80dd9329f,0xd879d932cff769d932be,0xd829d932def825d9329f,0xf805d932cff765d932be,0xf825d9329fe871d932cf,0xd761d932bf9801d932ee,0xf7658932eec7658932fc,0xf8358932fcd6358932be,0xf81589329fd86dc1329f,0xd85dc132ddd63dc132de,0xd62dc1329fd81dc1329f,0xf855cf609ff845cf609f,0xf825cf609ff815cf609f,0xf855cb609ff835cb609f,0xf815cb60aff8558b609f,0xf874cb609fd874cb60dd,0xd734cb60ded724cb60ee,0xd624cb609fd84dd5609f,0xd83dd5609fd82dd5609f,0xd81dd560afd84d9560af,0xd82d95609fd85dd1609f,0xd83dd1609fd81dd160be,0xf825d160afd85d91609f,0xd85dcd60cfd65dcd609f,0xd84dcd609fd82dcd609f,0xd81dcd60bfb8058d609f,0xd85dc9609fd83dc9609f,0xd81dc960afd85d8960af,0xf8558960efb8058960bf,0xb80589609ff874c960ee,0xd624c9609fd85dc560cf,0xd65dc5609fd84dc560cf,0xd64dc5609fd83dc5609f,0xd82dc5609fd82dd9509f,0xd81dd9509fd879d950bf,0x9809d9509ff825d9509f,0xf815d9509fd86dc9509f,0xd83dc9509fd81dc9509f,0xd87d8950b7d85d8950bf,0x980d89509ff87589509f,0xf874c9509fd86dc5509f,0xd84dc5509fd82dc5509f,0xd87d8550b7d85d8550bf,0x980d8550f796558150df,0xb7458150efb6458150ef,0x96458150bfb8358150df,0xb7358150dfb7258150ef,0xb6258150ef96258150bf,0xb8158150dfb71581509f,0xf835d940def825d9409f,0xf815d9409fd87d8d40bf,0x980d8d409ff8758d409f,0xd87d8540bbd84d8540bf,0x980d8540efb6558140ef,0x96558140fb96458140bf,0xb81581409fd85dd9309f,0xd84dd9309fd82dd9309f,0xd81dd9309fd879d930bd,0xd839d930bf9809d9309f])) else (if j<3 then (word80 [0xc560bff8,0x45c560dfd745c560efd6,0x45c560bff835c560dfd7,0x35c560dfd725c560efd6,0x25c560efd6458560efd6,0x258560bfd829d950bfd8,0x19d950dff825d950dfd8,0x25d950dff815d950dfd8,0x15d950bff825d950bff8,0x15d950dfd765c950bfd8,0x7d8950bfd83d8950bfd8,0x1d8950bff8758950bfd8,0x758950dff7658950dfd7,0x658950bff8358950dff7,0x358950fed7258950bff8,0x158950bfd864c950dfd7,0x64c950fed624c950dff6,0x2dc550dfd62dc550dfe7,0x65c550dfd765c550dfd7,0x45c550dfd725c550bfd8,0x7d8550bfd84d8550dff7,0x4d8550bfd82d8550bff8,0x758550dfe8758550bfd8,0x758550dfd8758550dff7,0x658550dfd7658550bff8,0x458550dff7458550eff6,0x458550efd6458550bff8,0x258550dff7258550ff57,0x158550ff98058550dfe8,0x750550dfd8750550dff7,0x650550dfd7650550ff98,0x458150ff97458150ff96,0x458150ff98358150ff97,0x358150ff96358150ff98,0x258150ff97258150ff96,0x258150ff93258150ff98,0x158150ff97158150ff96,0x158150ff94158150dfd8,0x35d940dfd815d940bfd8,0x1d8d40dfd7658d40bff8,0x158d40bfd85d8540bfd8,0x3d8540efd63d8540dfd8,0x758540dfd7658540bff8,0x558540eff6558540efd6,0x558540bff8358540eff6,0x358540efd6358540ff98,0x58540dfd7654540ff98,0x558140ff96558140ff98,0x358140ff96358140ff98,0x158140ff96158140ff95,0x158140bfd849d930bfd8,0x29d930dff845d930dff8,0x25d930bff845d930bff8,0x25d930bfd84d9530bfd8,0x2d9530dff65dd130dfd6,0x5dd130dfe8759130dfd8,0x759130dff7659130dfd7,0x659130bff8559130dff7,0x559130fdd8359130bff8,0x159130fdf8458d30fdd6,0x458d30fdf8258d30dfd6,0x5dc930dff7658930dfd7,0x658930bff8558930dff7,0x558930fdd6358930bff8,0x158930dfd7654930fed6,0x254930dfd64dc530dfd6,0x2dc530bfd84d8530dff7,0x4d8530efd64d8530bfd8,0x2d8530dff7458530efd6,0x458530dff7258530dfe8,0x750530dfd8750530bff8,0x650530bfd8650530dff7,0x650530dfd7650530fbd6,0x450530fdd6350530ff56,0x150530dff7648530dfd7,0x648530fed6248530ff98,0x558130ff98458130ff96,0x458130ff98258130ff96,0x258130ff95258130ff98,0x158130ff94158130ff92,0x158130ff98654130ff98,0x454130ff96454130ff96,0x254130bfd83d9520bfd8,0x1d9520dfd8759520dfd7,0x659520bff8359520fed8,0x259520bff8159520bfd8,0x5d8d20efd65d8d20bfd8,0x1d8d20dfd7658d20bff8,0x558d20dfd7558d20eff6,0x558d20efd6558d20bff8,0x158d20dfd7654d20fed6,0x558920fed6358920fed5,0x358920fed6354920bfd8,0x5d8520efd65d8520bfd8,0x3d8520efd63d8520dfd8,0x758520dfd7658520bff8,0x558520dfd7558520eff6,0x558520efd6558520bff8,0x358520eff6358520efd6,0x358520fed6258520fed5,0x258520bfd8654520dfd7,0x654520f7d6554520fed6,0x254520ff56154520dfd7]) else (if j<4 then (word80 [0x1837ea37,0xb2377a374c370036b436,0x863658362035e835ba35,0x96355e3530350234ca34,0x7e343c340e33cc339e33,0x7a334c331432dc32a432,0x6c323e320631d831b431,0x72313a310230ac307430,0x322ff02fb82f802f482f,0x62eba2e822e4a2e1c2d,0xe42dc02d922d642d402d,0x82cd02c982c602c1e2b,0xd22b9a2b6c2b482b1a2a,0xec2aaa2a682a3029f829,0xb62992295a292228f428,0xbc2898286a2832280427,0xc2278a275c271a26ec26,0xbe269a26762648261a25,0xec25be25902562252a24,0xfc24ba2478244a241223,0xe423c02392236e234022,0xfe22d02298226a223c22,0xe21e021bc218e216a21,0x3c211820ea20bc208420,0x4c20281ffa1fd61fa81f,0x701f2e1ef61ebe1e7c1e,0x4e1e2a1e061dd81daa1d,0x721d3a1d0c1cca1c9c1c,0x6e1c181be01bb21b8e1b,0x601b001ad21aa41a621a,0x3e1a0619e219b4198619,0x58192a190618d818a018,0x72183a17ee17c0179c17,0x6e1740171216e416ac16,0x6a163c161815f415b215,0x8415561528150414d614,0x9e147a1442140a13d213,0x901362133412fc12ce12,0xaa127c124e122011de11,0xa61164112c10e010a810,0x701042100a0fdc0fb80f,0x800f3e0f060eba0e820e,0x400df40da80d7a0d4c0d,0x280cf00cb80c6c0c340b,0xfc0bc40b780b540b300b,0x20ad40ab00a820a4a09,0xfe09c6098e094c090008,0xbe087c0844080207ca07,0x88073c06f006b8067606,0x3405fc05ce0596055405,0x1c04da048e0456041e03,0xdc03ae03760352031a02,0xec02b402860262023402,0x601d801aa0168011200,0xd0008e004c0000ffd845,0xd560ffd835d560ffd815,0xd560fff855c560ffd855,0xc560fff845c560ffd845,0xc560fff835c560ffd835,0xc560ffd825d950ffd815,0xd950ffd7658950ffd635,0x8950fff625c550ffd625,0xc550ffd74d8550ffd875,0x8550ffd7658550ffd745,0x8550ffd7258550ffd875,0x550ffd8559130ffd815,0x9130ffd8650530ffd835,0x9520fff8558d20ffd855,0x8d20ffd6558d20fff815,0x8d20ffd8559110ffd835,0x9110ffd8458550ffd645,0x8550ffd8258550ffd625,0x8550ffe7650550ffd765,0x550fff8158d40ffd815,0x8d40ffd8558540ffd655,0x8540ffd8358540ffd635,0x8540ffd8159520ffd815,0x8d20ffd8558520ffd655,0x8520ffd8358520ffd635,0x8520ffd6559110ffd655,0x8910ffd6358910bfd81d,0xcd62bff815cd62dfd85d,0xc562dfd83dc562dfd63d,0xc562bfd85dc562bfd83d,0xc562dfd73dc562bff855,0xc562dff755c562bff835,0xc562dff735c562dfd63d,0xc162fef8158932bff845,0xd560bff835d560bff815,0xd560dfd755d160efd655,0xd160efd8159160bff855,0xcd60dfd755cd60efd655,0xcd60bff845cd60dfd745,0xcd60efd645cd60bff815,0xcd60ffb805cd60bff855,0x8d60bff8458d60efd645,0x8d60bff8158d60dfd755,0xc960efd655c960dfd735,0xc960efd7558960efd735,0x8960efd6558960efd635,0x8960bff854c960efd654,0xc960bff814c960bff855,0xc560dfd755c560efd655]) else (word80 [0x7c3e0e1,0x4140c6070390f1434e0c,0x98c3e070386236070390,0xf103445c0743e0e14074,0x3e0e0c1181e0e83c3416,0x783a0f0d040580783a0,0xf0d0581c1103a0f120f0,0x38340e0e81c0f0d0401c,0xf03834100703c0e0d04,0x8380703c341211448070,0xd00e03c60401d0721144,0x703c0e201905200059,0xf838606a86e1783e060,0xa181805b85e0f8103860,0x191ae1783e0435038798,0xda98d498ce98c898c298,0xbc98b698b098aa98a498,0x9e98989892988c988698,0x80987a9874986e986898,0x62985c98569850984a98,0x44983e98389832982c98,0x2697e497989760973297,0x496cc96949666962495,0xf695be957c953a950c94,0xca9492945a942c93f493,0xb2935c932e930092dc92,0xb8928a925c922491f691,0xc8919a916c913e90fc90,0xce908290408ffe8f8a8f,0x348ed48e888e288dd28d,0x908d308cee8cac8c568c,0x148bf08ba48b628b168a,0xde8a928a508a0e89c289,0x76893e891088d8888c88,0xe87b8876c870c86ca86,0x88863285e6859a853a84,0xee84a28460841e83c883,0x86833082ee82ac827482,0x32820481d6819e816681,0x1a80ce80a08068803080,0x27fca7f927f5a7f2c7e,0xea7e947e207dde7d927d,0x507d227cf47cc67c847c,0x427bec7ba07b4a7ad67a,0xa87a707a4c7a1e79f079,0xc27976792a78e8789c78,0x64781877cc7776772076,0xc0767e7646760e75e075,0x80754874f2749c745074,0x1873e0739e737a732e73,0x72dc72a4726c721671,0xc0719c7178714a712671,0x270c07074703c6fe66f,0xa46f4e6f026ec06e7e6e,0x5a6e2c6dfe6dd06da26d,0x746d326cfa6cb86c8a6c,0x5c6c1a6be26bbe6b906b,0x586b2a6af26aba6a8c6a,0x546a2669f869d469a669,0x6e6940690868d0689868,0x56681e67e667ae678067,0x52671066e266aa667c66,0x44660c65d46588655a65,0x2c64f464bc648e645664,0x1e63e6639a6358631662,0xd46292625a620e61d661,0x9e6166612e610060c860,0xa46080602a5fe85fba5f,0x6e5f405f1c5ef85ed45e,0x925e645e2c5e085dc65d,0x985d605d1e5cdc5ca45c,0x805c5c5c385c145bf05b,0x9a5b585b2a5af25ace5a,0xa05a725a4e5a0c59ca59,0xa65964592c58fe58c658,0x985860582857f057ae57,0x6c572a56fc56c4568256,0x54562655da5584553854,0xd854965454540853b253,0x84534252f652a0524a52,0x1c51d051a2514c510050,0xb4507c504e500c4fc04f,0x744f3c4ee64eb84e804e,0x484e1a4de24da04d4a4d,0x124cd04c984c564c1e4b,0xbe4b724b264ada4a984a,0x3849e249a04968491248,0xd0488e484247ec47aa47,0x68472646ee46ac465646,0x2845fa45cc458a455245,0x644d844b44490446244,0x2a43f243a6436e434043,0x842d042a2426a423c42,0x441d6419e415c412e40,0xf640be40904058402a3f,0xfc3fce3f963f5e3f1c3e,0xee3eca3e923e643e403e,0x123dee3dca3d923d5a3d,0x2c3cf43cbc3c8e3c603c,0x323bfa3bcc3b943b5c3b,0x2e3b003ac83a903a583a,0x2a39f239ba3982394a39,0x1238ee38c03888385038])))) else (if j<7 then (if j<6 then (word80 [0x801d438,0x22101b8460f43833150e,0x802407440e4340a8308,0x81d0820e130f0860e0c0,0x643e0e0bc408c200750f,0x860e180643e0e098404,0x4220801d07852181d082,0xe10202181d83840e416,0x383410220801d83840e,0x43409c3088200760e103,0x90d0270c220742083840,0x3e0e0e43070340383910,0x110380f0cc4078200381,0xd070506b0083f0e0d058,0x3d0e0d030440fc383410,0xf438340e0f0841d4384,0x681606f0e83c50841c2,0x1b0e06c0f18212180fc3,0x81d14210590e08a0f141,0xc0001bc380f25c6c030e,0x3c34100f08a0e0c0e08,0x60f0c110380f0cc48381,0x643c3912160460e43c39,0x1421838160890f141683,0x90f0e440e43485b0f044,0xe18060d00e0e44c0c39,0x38341381c0c98844160,0x8b0f03880ce0e0e4160d,0x50583903834130f0383,0x30c340580e0e4405b03e,0x41c844220d70f038905,0x83403839120e0590f0d0,0x4858116060e43c341a0f,0xe43e0c160520e83c391,0x60f0e43e0c3e83a0f0e4,0x48383e03c39103e8380f,0xe440500f03839100f03,0x83e0c1403c0e0e4406d8,0x58398f0d4560c1d0820e,0x101b6060e63c35141606,0xb85e0f81038351e8f838,0x210b8423c22838301a0e,0x23c2e101a43a8f0d4421,0x81aa3d0e1021a3c16438,0x406e85a3c21438508806,0x2648f0850e1a8f838210,0x9c423e0e0e4323c3409c,0x30441e0800e0741c181a,0x43a8f0d440690ea3c351,0x21a3c1643840e90e0d8,0x30841d0810e10060801d,0x43821150e23c210c3961,0x60e63c3514220198f038,0x2114340181a038391785,0xe0f8108c0e0706a168f0,0x860e1285a3c218384080,0x5a3c0e08452648f0860,0xe100e0848f0c1a43a8f0,0xd440690ea3c351021a3c,0x164384088066140e63c3,0x319850858f05a0e14392,0x65850598f83860d0060c,0xc0e0e4501b8508783e04,0xe0d470558563c0e0cc5,0x6e8681f0f438506f0f0,0x850e101b61b0f8382914,0x68390f0a4443c228383,0x583405f0f83850a4160,0xd30f05e0e183443d0705,0xe0e142207783c3c16039,0x71c1b0a43fc3e0e1417,0x2601641f0f8386048220,0xa49841f0f03870c8310b,0x42901a0f8387c3e0e084,0x2510068390f094443c22,0x83830583405f0f83850d,0x10f41c1783850881de0f,0xf0580e41c706f01c3c2,0x3838506f01c3c2183850,0x8806c3c0e0845e0c1d28,0xc1cc3d07038783a0f084,0x303a0f084341c9503a0f,0x100607a0f838483a0f08,0x4341c0e83c28103381e0,0xe0590f141401c210b616,0x8390f1c3383a070590f1,0x49905a0e81d0f141de0f,0xf81c1603860182201c2,0x985b0f038708b83c3c16,0x3a071b8326016c3e070,0x3860ce078381643c5084,0x685a0e0890f182201b0,0xf038331422e0f0f81c16,0x386e0c1607035c3e070,0x3870d0338381701d0f05,0x876181481e0e83c50641,0x60520783a0f181685007,0x45e0e83c60509983a070,0x3c581c1403a0f1014234,0xf03a0714150503381c0,0xf03868511701e0e03c52,0x36144480703c0e1816e0,0xc1d0ff0f81c0e1c34058]) else (word80 [0x3c351000,0xa3c1f0781c143a0001f0,0x70361438057020d446c3,0x88f1c1ba050ea3c38170,0x2c382223c406e8143a8f,0xd4506d858398f0cc508,0x8200760e101b6060e63c,0x33170f4382109c421820,0x7c1d070507c1d0781c1,0x2007c860741c1421000,0x2007c1d0706c0d0ec3c3,0x3100007c1d0781c17030,0x810e07421170f0b02109,0xc4c081c2181d07c5c3c2,0xc08427130f07c1e0704c,0x3c1f0701e110f07c1c08,0xc211439018370d033143,0x8068358390f0d06c0e0e,0xc3c33120e43c330c2007,0x50f83833170303b0f0cc,0x48390f0cc30830e0908f,0x103a438360c3a438360f,0x770e0908f15850e58,0xf08e0e14208181d83846,0x43463c2383850e58563,0xc23838507a8f0860e110,0x60801d8384075060820e,0x10030e41a03834143407,0xe0e4406e8500a8f0fc,0x50681b05b0e23c50690e,0xa3c35103305b0e23c4a1,0x41805a8f4385a1416072,0x8f43851141b0598f8385,0x58200760e118106c166,0x3e0e1785e0f81a103314,0x3963c160660e14160cc2,0xc388f1433c008fc3839,0x1683a3c3f0c1a43a8f0d,0x440cc1dc381623c50cd0,0xe0d8160e851141b0598f,0x8385058200760e118106,0xc1663e0e143963c16066,0xe15858398f0d4401b85,0xe0c23e040e0cc705b850,0x8f83e040e0cc70703083,0x8281283a3c0e0cc41143,0x305b0e23c546433c3816,0x23c506e81a3c3f1281a3,0xc3f0c1ac381b0588f141,0xa43a8f0d44c3d0e0842e,0x101aa1b0e43c2d144521,0x8390cf0fc38141c390cf,0xf43816050606f0f0850,0xe101406b001170e43c60,0x6f0f0860e10228390f0c,0x643e0e0b441143905b0,0xf83854503943c1983854,0x5039c3c0e058506f05c3,0xc2383850181e83e0e101,0xa11414c3a0f140643a0f,0xc440860f4383114190c,0xc16c3a0f19140cf0e03c,0x1915140cd0e05a0f1600,0x64140cc398390f05880,0x8a16c3c140385c16140e,0x70f0580e181685098437,0xf0386850338381643c5,0x86168382243c508b05c,0x3c0e0cc5c16140e70f05,0x80e18160703ec1435c3c,0xe1e140ce0e0590f1421,0x858148390f15830801d8,0x38400b85e0f810fc506d,0x8f0fc3a0c02a3c3f1283,0xa3c1643840e90e0d8306,0xc02a068f0fc508a81a3c,0x18438508a81a3c164385,0x898563c1683850e4996,0x141663e0e1822e1783e0,0x4180580e1c346058f05a,0xe170e43c220bc40e50e,0xd03c3d0e08427130e43,0xc22098406b032181dc38,0x20181cc3886074110806,0x450e07416080506b004,0x3f0e0e450e41110834c3,0xd0e1b0f0850e0c1ac010,0xfc383414160750e09020,0x141d43820090406b0083,0xf0e0e4583d0e0e4383c2,0x10810e101a0581bc3a0f,0x170e0801683c40841c21,0xb0e06c0f18210590e08a,0xf1700c3a0f0e440e434,0x10811c3e0e180643e0e0,0xbc40190f8382610390d0,0x2a0d0f0d02a0c8607420,0x8384080860760e103905,0x80e0d04088200760e101,0xc03f0e0e440440fc3839,0x10212180fc3820170003,0xf0e0e440da1183c3a0d1,0xe181883c39044344386])) else (if j<8 then (word80 [0xe83c331,0x4100760e83c331511088,0xe83c331414e13820cc1,0x643c391e116178103b03,0xfc605b0326039038341,0xa11e0703038330d46047,0x30e40e0cc3418228440,0xe43c331407e13820cc16,0x43c341c110580e43c341,0x4228440e43c331416e12,0xf0e43e15860bc0e83c3,0x1141403a0f0e440720f0,0x38390f850848fc383084,0x8fc3830d42e08383e042,0x12650e2283a042143899,0xd460689923f0e103505,0x783e04212650e1c1a23c,0x99c38423c21c38323f0e,0x8430848fc383a1681a0,0xc214383518200908fc38,0x40901b4388f084523f0e,0x8430908608099c388f1,0x81d0908fc3844581a0d5,0xea3c560d810860e2643,0x51985605830860e0d460,0x8c1a8198f83850848f83,0x8323c21c38323f0e0843,0x848fc38323f0e08430d,0x42507785e0c970850e22,0x85a0c21438970d460689,0x723f0e102e05d0e23c21,0x142123f0e0c9925f0e23,0xc40689723f0e108fc382,0x10c242181d25f0e23c6a,0x16830850e25c35182123,0xd0e0c1a264971008fc38,0x64581a0d50ea3c508499,0x23f0e102306906a3d0e1,0x42125f0e23c44581a0d5,0xea3c508c1a41a8f4385,0x60d810520e0cc505b83e,0x4212660e19836158104,0x60e0cc60598560583086,0xe18218598f838461583,0x1e0e0cc50598560c212,0x5e0e18218598f8384086,0x168398f103485e16e178,0x381d0e1e170d03f0a785,0xe0e0743880d21781f85e,0xc3343870d4340961781,0xf85e0c33438908b85e0e,0xe618291a07e17830fe0,0xe0a460c8310b5868390f,0xa470882b0a82661a0e4,0x3c29210f83899c1c4451,0x70b50f83a86182460f0,0x72190f8381d1c430a422,0x83b85e0d070fc8260164,0x1f85e0c3405e0e220e43,0xc98c1c445107a182d061,0xf83878390f263071043,0xe141704b8341c9883880,0xd016e140ee0d070fc745,0xd1641c8683e0ea347094,0x1943e0e084543e0e2670,0x7111441c2d43e0ea1860,0x9183c1c8643e0e074741,0x5030d5070d20e0cc7a0b,0x78390f0d45451070b68,0x60682343e0e230743e0e,0xd0408c1a43e0e0885e0,0xf01038a3070583a0f254,0x331282c1e0e83c331517,0x41c1583a0f0cc6064152,0x1a82c1c0f838332015c1,0xc0e83c3314330a20f838,0x3409c60770783a0f0cc5,0x41c3407a0e83c331834c,0x1c0e83c3314450641481,0xf84e08330590f2784e08,0x3381c162650f1c340580,0xee178381c3f1f85e0c34,0x580e81c981c168590f0,0x3a07634609011e13820c,0xe070590f0d0960e820cc,0x1643e070d834218385a0,0x743c0e0d06e0c3303a07,0xd4521b850d3830d40e8,0x1c332086256070390f0c,0xc60742881c0e43c33198,0x40ce07e081461a0f1c45,0x6784e081681c1483c80,0x518681c0e83c311a1405,0x2070398683c685186052,0x703a0f198681c0e83c2,0xe1614052070398683c68,0x50a3071860520703a0f2,0x2076190f838461a0743e,0xe12076190f838460d86,0x760743e0e181181e0f0,0x383414a30701181e0f03,0x8341c1dc382423c40d90,0xe0e8323f0e0d03a0d0ea]) else (if j<9 then (word80 [0x9743c60e,0x783e0433438451839864,0x350bb83e050e0cc80cc1,0x9e138243c451a1611433,0xe13821002d43c8a1b05e,0x50e0703e181c06784e0,0x90f114646581838330f8,0x505b83e043983845190f,0x820e0e840510f838971,0x1ce060e0d43e1435e06,0xe0cc3e1503404390d51,0x40ce0e1d1440d010e435,0x838331e0e43c350f8408,0xc1a43c22838505781038,0x330f850520e43c351020,0x83e0e0cc3e143983e0e0,0xcc3e143983c0e0cc3e16,0xf43986850408c1a61a0,0xf43a141821a1184a0982,0x83d860b481143346684a,0xb006118245a0f0b4ba1,0x98683d0e0c42d1915a19,0x8683d0e0b82d1c19e138,0x20ce0f11460510e83c98,0x110e83e8645044381c83,0xc35101ce13824509783c,0x608784e08974520f1845,0x81c1ce13821020f0b48c,0x2183f84e082d1007a1,0x104a09020cc974520f20,0x4506684a090440897450,0x3305a0f2c1483d0e25c4,0x5e8643a0f450583d0e2,0x5c32609783d0e101483d,0xe25c405d0e83c211033,0x1f84e089703c2d1d14e,0x13820580725e0f1c4541,0x8924520f83860c831418,0x2d83a0f0a47048864520,0xf8385465164504504a0f,0x83870e61460d8103b050,0xfc70e414e0f814361603,0x8312214e0f8105839039,0xd2608850110eb84e083,0x30590f0e4985811e110f,0xe43e1a140cd0f0e8391,0x614c140e0cc351781038,0x330f8485086e0f810e40,0xec14350cc90810f03833,0xf858500725f84e08330,0x590f203305007e138285,0x90f0b480598460a140cc,0x9743c7052148580e43c5,0x83b85e042a0fc56060ee,0x17830a43f189723f0e0d,0x540901a1681a0c3f1c1,0xd0908fc3842648fc3830,0x901b2188fc3850901d21,0x88fc38510c3f0a41de17,0x8325d0e201da1505a0d0,0x3408970fc825c8fc3832,0x5c8fc38326497c388f10,0x9723f0e0c9723f0e0c24,0x2181d25f0e23c60d385e,0xc1601c974387461160f,0xd0ea3c51141460d810e5,0x8505a0e2022e0f810589,0x98386108240458560583,0x5a0e202209185605830,0x5a0e1c34e178301c1683,0x860898560c1625e0e1a1,0x663e0e0c860801d43842,0x18200750e10220750e08,0x40881d0810e10220801,0xd438407303844200750e,0x18112610e83c22141b04,0x48643a0f07068390f61a,0x11121143e0e0e4408b85,0xe04984460e18370a8398,0x38341434838390d110d2,0xe0e440449843e0e0e45,0x4450f83839101804c398,0x383414112610f8383414,0x204381d090400c980e50,0xe0d050810e0742412114,0x3e0e0e440d20e0e43068,0x348383910118390f0d43,0x9151143e0e0e44044398,0x38340cc50443543e0e0d,0x50560f838200cc586c1,0x50800e83c331a818460f,0x4383416818460f438341,0x4112610e83c22150e83e,0x8644442610e83c22101b,0x448643a0f07064460f4,0x383412812620f4383414,0x2183d0e0d040d20f8391,0x124850a82683e0e0d050,0x449283e0e0d0510c9824,0x81183e0e0d074460f838,0x34101283e0e0d0426092,0x83c0e0d050449203e0e0,0xd052480f838341010446]) else (word80 [0x43263004509225c6851,0x14a0705c009825c70d44,0x12403325c5850170d433,0x10432191424841151945,0x89245052188360424074,0x525c8906cb6104026583,0x25c8bc286a0499c28971,0x1d25f0a224b61424074,0x8660f0a25c625d830849,0x922f0818972241b2d842,0x65830848bc2097189961,0x497c2021141d25f08224,0xb61583c202125c4a1207,0x41c992605a0a0041c990,0xd433182408e0741d83a0,0x8340cc845c3823c35102,0x10708f07c40d48f0e030,0xd48f0e030d03523c3811,0x190e08f0d440881a0e08,0xf0d450841f23c1c10210,0x7c1c23c40841f23c1c10,0x2107c1c23c40841f23c1,0xc11856058308e0e0cc60,0x7d0f07023102206414e0,0xf81438451c1ce1382858,0x2223c607019e138223c4,0x518450e51945283a0a81,0x60d816143f2c3946418a,0xe81839850fc810e1605,0xd8560c92604188389090,0x11e13820e48f10874528,0x4a0984608330588f0e49,0xe811e13820cc8f05839,0x202404785e050e108610,0xa116158260685a06830f,0xc910a85a0411a0c3f182,0x4e13820d08f10860cc11,0xe13820d0160e4422304c,0x82423e160e460e90e0d,0x8309285a041805a83438,0x7c130223c24858341919,0x451836060e0cc351d196,0x160e0cc35151160d8560,0x60e0cc351c1960d81616,0xe0cc60d585605838383,0x31983604390ce0e06435,0x1c240d58560583838331,0xc1e23e0e0e433148f838,0x390cc4078348388f0cc5,0x721781f84e0a1623c71,0x151985d1481e84612826,0x8330588f311905e07e1,0x3820cc1623c808a17e17,0x8381e1643870d2176158,0x360a85a0e070fc905c16,0xe178381c3f181ce13828,0x582223c661182a12820c,0xe0723c34221781e85a0d,0xe0cc351c3505e85a0e8,0x1438331f05a1703a0c18,0xd01605d0e2435a16830,0xd10e05c331f83e043943,0xa14070351f84e0833850])))))
def g127H9 (j : Nat) : Nat := if 7 ≤ j then 0 else (if j<3 then (if j<1 then (word80 [0x240a46,0x22c000066a6800000000,0x1049e406,0x100003354841c800007e,0x15a580a0000000000001,0xc4802b1a000000003909,0x512120000000030538c4,0x4c15d500000f2d722598,0xd9d80000000000008d5d,0x10150000000000000000,0x285254018a1f8792700,0,0xd0b0000256152a7,0x6a42080002818fe20d20,0x83321900001a8a000000,0x7240001c488000078bc,0x8015fc2b080fc8eaf521,0x5949c3d22fa814d04060,0x4ab79c3440000,0x31280000000000000895,0xa108ba55aa22a0000000,0x485ac,0x924300000000,0xe3f6f1d2803c6892058,0xf9b220800840000c3fbb,0x9e9e01bc7757a1b2d57e,0x8224e8ba7093000,0x12249000016abc0,0x889351670911d043e,0x9b6a0000005d488c4e0a,0x422500002435789c421,0x3a800007266000000000,0x8f,0x7c3910aa400,0x10830520f9010400007,0x8acdc2300003a2aac3bc,0xa9e4309e400018313310,0x900000000178ce31bf4c,0x50484a20000000000000,0x5ee00004e2fc8cfc000,0x143222103b64a046b461,0xa8000060898000120c80,0xe320530000103bb0000,0x5895d40b5d82541f3000,0x16216f1c0887fd4,0x70fd817440230ea707d5,0xa2220000306ec000182e,0xb10c7b874484da0000f0,0x3490ddc82fb10ed00001,0x580000000000000000,0x66dc2e200004c95c48,0xe43aaec9ca00003c1a60,0x442d000000001a1fa,0x4496d4a18873f7b7f80f,0x780002171282f5d0f9ca,0x2f000012b56d01354bf4,0x495e5c1ea240a8d80c2e,0x40000510e0000000002b,0x5b000000000471eebff0,0x686684429da64a1dd,0x82f80000000000004c1,0x49419a43b10000704da4,0x8785c000082c08104086,0x81080141802180040000,0x42b3a043860e2050c124,0xc18506344230c0c98148,0x30c20182991e040004,0xc682003c38c04180c000,0x200d830800284200020,0x812c4007260880220080,0x846210007060c7b41009,0xd0444542031a6c280025,0x1c803404301001458704,0x21016021808704143071,0xe140850004097004cc19,0x20043001e00203320010,0x20105000070000000,0xa0200186041c180021c,0xa22203003e101810a2,0x828900180820a0000120,0x300800e0c20108c01050,0xe1820f02102843e00280,0xa2c0800c00086042c00,0x24014a029a0c1900e080,0x80046c3130a2021b0830,0x8080828c0200088001,0xc70002002000e7400500,0x4a002610080000809f0,0xc0038904000000610110,0x81480d0200681000918,0x400000000023e041,0x540810e0c1000000,0x3030c3c3802610701160,0x83022418c92026020004,0x10295001810804002010,0x504000071a08001,0x54041800010704000020,0x1008c0010182320c0,0x100022c0c5800a38,0x60224581824c080040,0xc6800e04281200408100,0xf080020b0a200010,0x290206021c500082c001]) else (if j<2 then (word80 [0x1d00006e,0x6d4000000000000290e4,0x7de122f5215c8981738,0xe01eb000012d8433ac60,0x7c0000200ac00007a32c,0x4cc0ff640fe29e410d,0x800023481705f7c6ee4b,0xa088ff04a400000c1400,0x232f000000001c27f,0x5b5b00007a8fb0212000,0x3e48800006b4c61,0x446a36c00005a9c85de8,0,0x2c0840000d2012213787,0x46000022298000103944,0x368a81ec8dc0455e4270,0x2c3258a6d87006463053,0xf800024725241e000031,0xf4000061d8087580001,0x47eaa248c0c2c0ee4000,0x140b5f18d00001833058,0x1600007872c000051973,0xc90907a7920a0000e238,0xf303695601c0e9005fa4,0xd008d224c1c08f89874,0x669c153e1fe391f001bd,0xaa988e106461cc7d6000,0x111a7444fdc1f40,0x1f98d66046a00008c8d7,0x9bd828be34e7251c047,0x40001ac01e829be47400,0x1519070bb521eb00a00,0x416850c08e73c6f221d5,0x11374029fc75e1280a9e,0x93861140210231a06908,0x91ac07ce09f6d3280000,0x96640000000000002f4c,0xc0000000059160c7ab88,0x5c3184a088f723000000,0x238710d0b6bda40c0000,0x8700844800000000000,0x242a3e2691d7a800000,0xd871000000003b0d0,0x6ef899171211,0x3f09080002424e0a7875,0x5b80000d75623aee1945,0x854000000000443386dd,0x40001a45a41435a91ac3,0x5cc846d91b39231403da,0x14e000028350000081cd,0x211d0aefb8410b9db000,0x6819000000000545600,0x2822ae08c000000000,0x6139820d80000000,0x19aa2609b8000061dd21,0x444127e83af632de048d,0x1ef40d7c00018bd32433,0x6643681ac0000000040d,0x880001c18a0000000038,0x236044420d7a026d650f,0xa0fa8017d059cc912000,0x3ab14963e000092,0x4e90a9203280000c13d8,0x730000069366011,0x787c400006db37062c74,0xad73bd00000000046f40,0x255ac225a032e40f6,0xdcf9d0fd04193034d014,0x1712a951880000000000,0x4055000050cfa,0x41060000000009184000,0x1e42900006095887cae0,0xb20000303e481c0c1dd0,0x3885fc82f60309034,0x511f9877ee331224940e,0xd8000000008daa000000,0xb04d000060f3743f1,0x800e803a010da43f7604,0x900000637800011be5f1,0x7c885789781e3a6f82ea,0x47e7b6720000c1bc50f0,0x60832639681ab48a43c6,0xd9796500006ab27840cc,0x847613a00000060f23ab,0xf00f90cd54588222a812,0x2784640001425d911f00,0x5cc311a0000000000001,0xc58e0000000000001089,0x63fd402f00001076000,0x9192c4a6e1709,0x5691101f820a000084cf,0x800000001a2c6100ab2a,0xc000132babc49000004,0x6d2605181b5300080000,0x242ddc3d6817705f9413,0x80000446080000427841,0x49aa1a648bc000000004,0xc1080001644600006adb,0x8260229600004a9d701,0x1c00000000000028361a,0x1fe2960c003181aaf98a,0x7047e44ee0000000,0]) else (word80 [0x1d0d041,0xfe1c24816df22c44355,0x2fd67a4000118c90000,0x300f6861400005108087,0xd181e4a31560b70a9200,0x8cf5a23160865,0x612d000014eec80f6000,0x246f02f080001a26ac0,0x62d0ee246a4a83d00000,0xf214f445122c,0xc00000000055b4816010,0xb00000e4167b04000000,0x91438000000000000,0x8d2000000000f23,0xd8000000000000553e80,0x1b5846d00002,0x46a02405000008e92d5f,0xf02c3108f3023c064644,0x3ac03bf870403b56418b,0x12f4a294000042430000,0x405d000000000cd1a191,0xd0753624a9223cb0647c,0x7e2204300004a8680000,0x2178000000557203,0xb0000222230813f88500,0x76a6705900000609a8,0x8887ca17f5090000,0x1d770000000000000000,0xd18a000000000c05c3,0x86300ad0000000000000,0x452,0x800001b0b982cb856c80,0x377eb43ccd222d6a94,0xc64,0xa4371895f00468873a00,0x703750450000023040,0x56c000000000,0x6195aa4,0x701cc1540000381d40,0x14076000000002b01e,0x62ca210986219c616000,0xc929faa6f092ce31e04,0x44c08cb07c84b59bc5cd,0x3b00000627f882dc116,0x40000610c00001913655,0x64000000007832800000,0x8b5347ac0000,0x605e3604e60d96db,0x8f8440c7458400910148,0x2ee4821246700003439b,0x5de00006172a0e52c71,0x480ef000010fb9461ee0,0x8500003eb1dc4d65183e,0x1b1c66ce90d9c1d991c2,0x8000300fe01d430148a4,0x2d23c200007203107700,0x102bb,0x123000005009c45354b5,0x38484183ec0001a2feb5,0xa58000000018063216b0,0x3354c0000615e7e08,0x1030e690c1228d86b197,0x8d49c8c03020e41c8a52,0x32e621000003821c0000,0x216be921e0208c09d710,0x77039c019828a3a0c6c1,0x29c0000000074e4cab5b,0x54d3883b5e900000086,0x7c2f8a10088798000000,0xb07178234a14663e74,0x13b5c7d1123240bf21f9,0x690ed812400000000000,0x1b87cc0658de1688e34,0x3ca00001c5d0000217a2,0x41bd800000000722,0x30000000000000c3e000,0x22100000144a1d2570,0x183c500000000,0xd17288d100001e6c400,0xa426000071096c34e0,0x44048000216920000,0x3621d9066000061c,0x98000080468836f026cc,0x29887c00002003f0401,0xd6ce0000395da0624d4a,0x468a2a12ffb1f4f01040,0xd8517060cb28363bb3c0,0xe26407b460dab035,0x18563e009e00ab0d308e,0x36494c0000845a56269d,0x779c2d2d51530b6fb6b9,0x4b5210a0e825c41b9c0a,0x424c7a855fd65e202a00,0x3e039e09e94c90,0x68aff0498000,0x1866128a600001003400,0x408b00000b6e08,0x1bfc3980003a0968437,0x439620b80000000,0x491398414a1df000000,0x207540000107fc602f,0x820361e8a05d0a84dc6f,0x902a3a12120ac4c2c783]))) else (if j<5 then (if j<4 then (word80 [0x51aa885,0x1c00006245f00ed04cc0,0x2d964a5f53d50c988803,0x4b5a0000100880001d3d,0x7000070e22166363e3a0,0xe20a240000000090d08,0x6b20089682bdd0d250f2,0x4000061bc0da20000000,0x1e0b93da9de4a4c7410,0x31f816cb0bf4454f636e,0xe1a880000000144a2c42,0x7000000001c096711b80,0x196b000000000622f8,0xc428219d9e690000,0xbaa7d0c180003814cc3,0x375068ee464245a6a5d0,0x15ff892bf130187f50ad,0xa0b7a82ab101d8234410,0x4590849b50951d000018,0x8cc00000000000000000,0xe05a5102b77ac022,0x9000000000000090ab6d,0xd8000004c8830c00005,0x84ec000130e75156a61b,0xc0000640bb4438000104,0x2363e89d2c80003468e0,0xba4a800000001414f,0xe43,0x280003a56b098d417f90,0x8ac481a0000204886da5,0x70dc088a0f000000000,0x840400002af51144921,0x2118b5a0bc000000009,0x1b6c8df502140000d42b,0x800008264000030ce492,0x2e5053084300006c2cc0,0xb09782d7af6ec,0x2c6241069e0f,0xc000078489f0fbc0a96c,0xda1c113c82498825147c,0x11adc53b443000000000,0x2c7c24344b14c22d39c4,0x7ec373cce3109ce86796,0x34bddc1470b3077b3aa0,0x6036f6a5f6578a032201,0x2f27ca0950825ab4fb00,0x2a1429a32653c55a870a,0xc47ae24dbc48c92b043e,0xcf865cda8f0ca5471c04,0x953076c0d7236f1f9bf0,0xab284f244a9d1e00000,0xa00000000530,0x38c473007a18c6aa90a4,0x60a403950fee8ad00001,0x209c620e8256b315e40c,0xb083800000000000061,0x80689480000000000000,0x1e1dee0c00000,0x1879da0aa901896872c2,0x8600002cdb00003c9400,0x682c000014089,0xa0c3205aa0719a13aa0d,0xb8883c00010301bcdd18,0xdca888000000dfe4a2f4,0x310200001227f8f46132,0x19c770d102cba40001c4,0x73000040997868c83110,0x417bb50a,0x8000342b9021ee022620,0xff87a800000000000038,0x631886d314bd84340001,0x44851d4c28c84c024ab0,0x9012e1ee1e2326cb3090,0x6580d4fd451dc56107e9,0x8fb0000160ea90c1049f,0xe86b0638331746860400,0x28cef88bf472aa,0x48d00bd584f41097d86c,0xb0481c13a427c0000a14,0x590d6f077d73cfb1c8a2,0xd340000a01af18330b14,0x82de000085218000060c,0x2042ab09700001410400,0x8c893e5de44508a859,0xf80857c000002fa0000,0x70a00c34a0000fd4f000,0x1003a293e986200,0x42df30d680000b70c,0x31b70b480a9682a5d8c,0xb000028ace03c6326d00,0x764b08544000000000,0x1348c0000000028b0,0x7b0fc000000000000000,0x219d91da8000348aa0,0x54190082c00000000,0xa15,0xf7821cc811eb1c000000,0x14b57000000001,0x832c0424f1a780000000,0x3df00000000308ee00,0xb4859b82ba2,0x11a38b3d8507fa630000,0x50f3c80c583d20000000]) else (word80 [0x1405,0x7f0e600000d715e00fa2,0x3c5e1500000000090780,0x202160000000028a6,0x40001432a0000491b848,0xb8817761e40804644080,0x90db4af1000000000,0x67054742aeb55016,0xd249f3c7da0000024c80,0x830c53e43f800004e46c,0x85c70952000052b28000,0x1c038b89f864ac000103,0x322074000000332a33da,0x24d2a7e9500440f55131,0x74959b19ed057522db00,0x828580f3d03562682e00,0x1a00000e0f9188c395a7,0x43acdd7900001c4aae27,0x205ff38a45c22e807800,0x70bdb5056000000001,0xe19c0000000000002a0b,0x8353e000000000000120,0x2a19e4c108000000016,0x3d7000000003c7f40000,0,0x2f7c3f8f511e200,0x6fa17f000000002,0xb43d1a33209a00000000,0x1d21c0ad4440b79,0x35642c8cbe845aa32e63,0x12007400001f3d57db6,0x80000000000002d0c800,0x63c21874363200,0x4a682cc,0x37cab2,0x18790000039a000,0x290d6000040fe0,0x349260000b0a30000,0xe46a00002879fd7,0xaf8215b201868f302f28,0x19f000000000a49a0000,0xe19d00000000008453db,0x9149e682492427341c00,0xa498851ebc98c,0x81148072c0a07ed55403,0x2e30dc133329f8000164,0x236e0b985f3002fe220a,0x52aa525478d036f024a,0x7eb390686e3a8000030b,0xb2c7ffdbd4000044c000,0xc14b00000000068dc,0x99100005c96541ba61c,0x3e87b8000283ee000061,0xda000000000c308115ce,0xe696e5d4828e0000481e,0x487a70abc00000000151,0x39e34021a57875800000,0x51bb600a000000000,0x985128868942ce31cf23,0xd08adc00000000000030,0x9f400000000000000000,0x44b1e27e000000003074,0x30414a1b3290724371a2,0x1971af049a8000000000,0x10b77d47200000000,0x723c000064615e3,0x3400000000121f800036,0xa250602207000000000,0x6449000000000c1b7300,0x500000000081000000a5,0xec8256003c4e284d0308,0xdd40000000000000000,0x3c937d0b0b1ff0000355,0x9de3dd00000000285580,0xf8760000000000000,0x1a1ba000,0x391bc000042d0000048,0xbb800010268bdb7c90b8,0x52213a16d462,0x4000000000000314c000,0x916480002b6e919a19,0xe98a02d65036450dc3a,0x30d60000000,0x3d091c39e709560c080,0xc16d0000183980000,0x830,0x300002e0900000800045,0x22800039833ebb9c4308,0xa2514116000080fa806d,0x10af1c22e8000088,0xaea389e06b80003b48e8,0x3ca51948cb40001e164,0x2016002b800000000507,0xc0cafc000000007db980,0x10269,0x1ee000000006ee00000,0x1505620671812b717682,0xf131ba6a0b547b3e2710,0x91d400000000619c,0x8000000012a110000000,0x4b1100000b12080003c,0x9091b4f10a448ba70262,0x3f700006800c0000000])) else (if j<6 then (word80 [0x682c0000,0xda2221aa40c6694,0x66000000000000286283,0xb83000000002384a0000,0x60b7000000000c11,0xe05fb11a58111b0d98c,0xc0805da01eab1b582cb8,0xe0427e6b9862,0xee0b600000000125da00,0x63c01,0x89e00001470480950000,0x70312408ff8f8000040f,0xcc0000848fc0cd800027,0xe000058a500003919b,0xabbb6067800000001024,0xb5193800037826000000,0x22c40000000000000,0x2c57600000199ec15,0x40000000000000000000,0x91738000051495,0x8cc00001a46141627c26,0xf0358000000012236617,0x230a2836fde192000070,0x682983c58131d2d00003,0x91fb00a381870000341c,0x3e0816050802ce890664,0x1a510032bcfc796e3db2,0x1d680001354362b8113d,0x3eb4c15e9bb680000000,0x378fc000000004804de,0x4f1e42251e878f600001,0xe895457d8000245290b5,0xdd081e915b81c8eaf050,0x1b5065647b8e23b00000,0x344300000e0c61ede,0xb64b5a48e00007013841,0xc73c61c1cd382ac00000,0x61e50623dc09e0000,0x82188000008cb22a8000,0x70a1400000000000000,0x10000018c29697782a13,0x33791276a1d9c46e797b,0x42c201cbb49f8000000,0xed6a4030d06ae0000d,0x20a8aff583558b48606f,0x9091d54712bbf80def81,0x2d88fab19b0000683074,0x1d28365a0a4b416b1429,0x2f3702e0eb480000026,0x73038861c3c74e79a7c0,0xe7800000000ea3bb17a0,0x302b381ec0000700d,0x2c5c2a3b781a1729de43,0x260855707f48d3343c3e,0x8bb00e700003f878ba93,0x2230512ae42c3c056508,0x40000200fce2b6e5aa48,0xfa400000000793d18642,0xd6360000fdb72019ec28,0x40000000000001338a03,0x8bc00239228d1f52c170,0,0xd08c000,0x365e0a2a1d1b3800029,0x89e39b850820b47417a,0xbd,0x5000004bb104d9242140,0x300001c1ddfb7df4c00,0x188da000000000000,0x2e339f5000008f1c00,0xc09800007848106fe6,0x8f100000000254a60000,0x60366c2b74294aa6e000,0x35295fb3e00003a,0x21b8692000002363e224,0x84260000186c,0x979b950b2890bcc466ea,0xfe98b3182b5c0e60000f,0x79800038565c42c2063,0x5a02003afec223821800,0x1081fe32000001c7f80,0x60aa80000,0xc89ee1b0d0bab0346a48,0x200003aaf54128000045,0x76682f000000000bdf99,0x2b5d437e02cc205628be,0xfd0c72324dc7b784a183,0xa4000000000000000000,0x1eea24fe62e145a789c5,0x1aeb1152d1376125000,0x1104c09008035000022,0xb51b671b3c2c19c485a1,0x500f807ddda72021bc0b,0x20000210e80002c2c123,0x45314aa26800001e281b,0x4a898b9b0259880150d4,0x8000395a3428db12d800,0x2862184ad7cd4000000,0xc0c74e08f00cc,0xc5d600002c2c5e22,0x500003071584c74209b0,0x198000345b1049100007,0x2f04000002ae70e27691]) else (word80 [0x61e1d4b9c,0x12070bd3380001b6c,0x720e55d315893ac3e3c0,0x99c21c7edf1e20661c7f,0xdbb80002c3728497557c,0x80000000120a200005a8,0x6400000000713e000035,0x5046341a00a04f2af370,0xd0f6b848ec518000,0xe561344bbb195a11ce0,0xed80e64000000006424c,0x435c000030e9b5e1dc9e,0xd4010a3b2000048fe540,0x9840b7b07a32b05531c9,0xa9d4116984af88eccb26]))))
def g127D10 (j : Nat) : Nat := if 2 ≤ j then 0 else (if j<1 then (word80 [0x11f0e0b8,0xa8519c391e1614668587,0x23c2c28642c858723e00,0x361707810b0385c2e0f0,0x216070a180b617078107,0xc8319c391e16170b83c,0x8581c2e1707810b0385,0xb0183985c1e046a0e20,0x66818723c2c28f90d0f8,0x705050c8520a168043e1,0xc3818430f0a038503438,0x1e141029050b03a1e286,0x2d85c1e047e0e1f0b83,0xc08581c28f8723487c38,0x223058721181c021f0e1,0xa10061cc38220f140d0f,0x704440984606390343c,0x680e20720608c001f0e1,0xa0e13088e41e34070c06,0x10c3c220e142239078d0,0x1c28186881870441e343,0xf02111c85a060e1a1014,0x88e41c3e078c160d617,0x7811a83870a8505c064,0x28851e0e2022831c8191,0xe34070e060d61707811a,0x838742854428f070b85c,0x1e042c0e142e1687c380,0xe28480c2903c3c1c3040,0x4a06038861e0e1f06168,0x78380e28500e0e078983,0x8781c1c204468070703c,0x58005fc57db9f3b7bb5e,0xa8798de2777d1db874f5,0xd1c7381cad717dc236f7,0x9ba26d51b0f6b29a7c69,0x25a0d672198c64d58f06,0x2ad85d60857e55e81752,0x5c116da5a7966b58995f,0xc572558d554550c53414,0x9451854014f3939b4d11,0x2ff4b0d27e48e51eb462,0xd158444d0e0429107a41,0x1d0023f60fae3dc8f2d3,0xbc4eb5399ce103708d7d,0x3528d173324c8d3144bf,0x12e8cb552c64ae62acca,0x6e28a49e426c497e252c,0x90f23708a921b483a201,0xc7d41e187531c806db1a,0xa067e192c606174c5971,0x52451613b049e116441d,0xfa83b70dec32d0bc42a,0xc097821907501a105b81,0x3b03fc0ba021c05d00cc,0xffee6b17fd7358bfe,0xb1ac5ffdc562ffae2b17,0xff7058bfeb82c5ffdd93,0x2ffcec997fd764cbfe3b,0x265ffdc132ffae0997fd,0x32d83febaac1ff59560f,0xfae8b07fd64583feb9ac,0x1ff58d60ffae4b07fd62,0x583fe992c1ff5c560ffa,0xc2b07fe76543febb2a1f,0xf5c950ffec4a87fd6254,0x3fe992a1ff5c550ffec2,0xa87fd61543fea0aa1ffd,0x8d40ffac6a07ff61503f,0xeb0a81ff54540ffcec98,0x7fd764c3febaa61ffd95,0x30ffaca987fd744c3ffb,0x2261ff59130ffae4987f,0xf624c3feb1261ff54930,0xffae2987ff614c3feb0a,0x61ff50530ffa42987ff6,0x5483feb2a41ffd8d20ff,0xac6907fd53483ffb0a41,0xff58520ffaa2907fd314,0x83ffb2221ff59110ffaa,0x8887ff62443feb1221ff,0x54910ffa64885fd73d8a,0xfeb8ec57f5c362bfee6b,0x15ff7158affb82c57fdd,0x932bfaec997ed624caff,0xb82657f5d760bfae9b05,0xfd73d82feb96c1bf58b6,0xbfae3b05ff755837fb2,0xac1bf59560bfee8b06ff,0x645837eb22c17fdcd60b,0xfee4b06ff625837eb12c,0x17fdc560bfeeca85fd76,0x542ffb92a17fdc550ff2,0xc0a85fd76503fcb02817,0xfdd930bfaec985ff754c,0x2ffba2617f5d130fbac6,0x987dd434c2ffb9261f74,0xc930bfee2987f9604c3f,0xca82617f5d920bfaea90,0x5fd73483f6b1241fb549,0x20ff2c0905fd76442feb,0xa2217f5c910ff2c0887f,0x950443fca0221fe4c110]) else (word80 [0x320c708f1a8,0xb02418843e8f0e0c2210,0x8904683034091f0e240c,0x811c23c6a285c2102408,0x843e8f0e1006c2e0f020,0xe1187070b61707810d03,0x86a381a042c878844e30,0x803e860e870503084401,0xf0e8706180a00c854220,0x500030143c5821139a0e,0x198a03088803b0f07084,0x601818680e1c8a190a11,0x50a338723c2c40e4668f,0x870642c30602c0ec2e0f,0x23f1f0b83c08602c0e1,0x88411418d0670e478588,0x1109066838723c2c3858,0x6b85c1e041c331c2c061,0xae170781070cc80b20d1,0xe0e198a17038ce1c8f0b,0xd001a0cd1f0e0b85871,0xc8ce1f0e4305061f4160,0x192285a1f0e0a12150a,0x2186781070f878a41428,0x3987a181c38510c3e828,0x706b0f071106430501e0,0xe1f0c1403a1a1c0f168d,0x1480050670e4303c70b8,0x510d148025e1c0f20281,0x28321a289207838841a3,0xd0d0e10481b41a191f0e,0x18448147a1a1c28d02e8,0x64ba051f0e1e0c8647c3,0x84434383a11100a16114,0x383a11100c1408c381e2,0x2178c210881a010e0788,0x8708866010e078e46098,0x443a2207080603044720,0xe1a0a390c606221181a6,0x21e340714110e8881c20,0x140c111c838682e04730,0x3088d4390f1a03890ac1,0x90c11078387c38440f0e,0x78884c30840d0008c38,0x1e221c2e8108c021c0f1,0xa0e1288c1822921a0381,0xe4044210643074391148,0x3c1c50190a8f10c3851,0xc8650c9942a3e1c38190,0x68f10c3851206d068647,0xc386832191f0e100c814,0x78861c28d02e9740a191,0xf0e1e0c8647c3848321a,0x1c8f13063487a181d071,0xb0618432621e0e838f06,0x4303c1c8d838d831a43d,0xc0e838d834121838358,0x783a0e40560c82430712,0xa0f0741c9144190c1c13,0x83c1d072204240ea0c0c,0x8f870e348123e1c17170,0xb83c08581c2a0c72381a,0x40a1c8f1a903840c3a04,0x8f1a8c1cc2e0f0223070,0xc3e1c8dc69028743e063,0x31e94391b8d205038743,0xc6640e468370303a070f,0x19901e0340c670f070d0,0x1ca3e1c19170b83c086,0x1c2c00481d418191f0e,0x1c461ac2e0f0206070e2,0x30e61707810303871a40]))
def g127H10 (j : Nat) : Nat := if 4 ≤ j then 0 else (if j<2 then (if j<1 then (word80 [0x961c2509,0x18058e957bb13e01190,0x31e1b4620000a4dd5,0x94129867a1012bb562b2,0x222c137cdbbfd4180e4e,0x56e014c768e3e46e5c8a,0x290f13bd42de29d00007,0x96514940a0720170feb,0x5ab40f860aa38d700006,0x277bd8561066d5e5e426,0x1977c682632000020e90,0xe11bd9ebd8250000f,0xc1b524fcce8000060140,0x31b561216a6cfc699,0x22c0000820b90fbb60c7,0x5178a0145e006b50bd4,0x1ccb5a1f53a781651d19,0xd1d17762c4545d712b9,0xcc38a46f040a2ad10cf7,0xeb51631404491d0607e3,0x8fd982160f9062b614d,0xc1eb5aaee2815a46c293,0x18230e1102b61ffe2624,0x20d609cb206922b00000,0x413ce4510000fd792,0x1a4b22aa4ad715600004,0x286341cfc1d8a8610332,0x25400000000f0422aa90,0xdc07a92ba0d92c3c58b0,0x316b6e5aa0d08e43d,0xc411362aa00000e1233,0x227b61540520a1792393,0x25cb2b6708dd1b8be252,0x4bc1e0f15fc090d154d,0x1c229517175516561e6f,0x12231d3625b0000b0a51,0xdac989c0000924481465,0x96bd4a1a840f18bf234f,0x60aeca1202c894bfe349,0x17da2b16c30b086d1809,0xead948fba0854178cb10,0x5131f2050,0x94930000f920f046a,0x89492112cf97a00003,0xe3640a9a0c3a087209ea,0x1e5dc6735a3f575e05a0,0xd97dadc5aa6321422,0xeacf011a0aca001a0174,0x5cd0b900000e58169f5,0x16916990000e02e20cd9,0x1d7360eb212323c70c2f,0x85ba066c59dd5a821c50,0x61200007032e1fac4ec7,0x1c6c96491f0717ea1ee7,0xdba36a7f07d307cacb21,0x1590686d18f283ea1c04,0x25832b40000f29efc574,0x63ed19b3db6129facb3f,0x347969c62a0189e065f,0x85e41b341fb462cfe5c1,0x112d25d91bb3e7550cb9,0x42a6049d198be8e22a37,0x1245d64f97f3411c1dce,0x221280ab1a1a1c75d939,0xda6e0d601395d5cfdbc2,0xa121260a053b419c12a1,0x844e08a224821ed311a7,0x42b6e715a8e04904111e,0x59145d1041244231dd18,0x804807d8900201038d41,0xe320100805a91a01c142,0xf020267c170285412000,0xda0e0800040045005040,0xcb80b060080a5838814,0x34000090c6a000400408,0x16f86c160202800040d,0x70d802090103ce26e00,0x600023f896011057,0x41c120791014039980cb,0xc483f800043000048080,0x37983048221813c7e430,0x88bc2a070280c4238058,0x186a4900018000113800,0x8631009b01a170100044,0x790a8201c015c0380001,0x198281e000281c0a3907,0xe846332883c60010001,0x1e2919038000a0782c0,0x3c1208076300084c481,0xc0003c000002008e6100,0x83cfa080100d82602c1,0x749a0302930a26c0b800,0x782e0101054040180800,0x6000020f008080c02,0x20440a0400884040201,0x90d9c04028283c0e109c,0x812000680cec08030000,0x40004028560600000141,0x7000000c050295068090,0x980c1844418604003078,0xba07008d4002c050f0,0x8004600c4026020d804,0x5048683603010e80000]) else (word80 [0xc5d52c10,0x53df40c000008dec40d6,0x28d0000949e4974843f0,0x61700000000665d00009,0xb6ade6f050000000001,0x40611940000617600007,0x2a8905b6224000098b73,0x1bc68751d1ba235e0b59,0x10dec56556278b88cfac,0x109d10bf0411a27520c6,0x94dd0137283340ab5670,0x281a252d8dc6deed1aca,0xcbf720339e0a029c0fa8,0x2dacc2c58dde6de082c,0x28b0d757280ca0c6d9e1,0x1e9145002751d2a2b8a,0x1a288a172c571d938121,0x6a59449d1cfa08084910,0x194e000000001e577,0x59a7d70e1f4d1c8380f2,0x63691554d13209f6054f,0xaaf90afc2ba11bae0374,0xce0cfe21343e7cf1588,0x2ac902405e2316e822d0,0xc114408505b361274,0xe4e663ce20e08ace0779,0xdb40000bc5ae90256a6f,0x166cc0fe27919d301dc,0x2b268f3d1b67407809df,0xda46e4d517f9db59199e,0x3b56fdd044981a19f3,0x26f8061a14b2202a21fe,0x69cae4f78136143c9373,0xc5e696612d60f60965e,0x285dc4d0536558559848,0x92501014105124c469e7,0x2991dbe6859a29200004,0x6989d67d4523c5440ed1,0x2a105c7d1619dc2a1a98,0xb0a0b2cd6e29f225d2e,0x2b7000050a1f2b051bd2,0x26800001097bd3c14312,0x45314485d0000054350,0x4ccc6a0000b17200000,0x7c5fe5739a7f6d2f5,0x808da9588ab0000003bd,0x128000025991266a45f2,0x6330000b12fd0b429f7f,0xe4bf27fe5b8519e92595,0x192a204d0c8421ec2565,0x2980000503a100ea0744,0x297000000001284e2a26,0x4238035bdc409769dae5,0xab0c14d2413000050bb5,0x282696c1073f6a4416c2,0xf284ed610721a552c2f,0xd9fe29bd0f40c3191704,0x4d7dbdc932b1eb6099b,0x23de24171aa20ffc0564,0x6a210430000e232c55dc,0x17ad0d5f059828852890,0xaa8621b228ca0b3c1a81,0xfca2c6a267a15cfcb59,0xde510d412870000f884a,0x36e058805511f58a030,0x419a51df40c12d5bc,0x148f23edc4a3133458f0,0x65e809ef08a50,0xa5da602f7570b,0x1afc12e28ba0eb4c006c,0x1689021000041da00004,0xab16461ac1a2030269dd,0x181c069c9d57de800000,0xdbf269700ee424202255,0xc5e4569d249b408d11e0,0x124ade39b2407,0x1b7d2573e86928a917c3,0x262df08d59367331bf0,0xfd9dd01b784100003,0x9dd1208290740dc85b08,0x4dac598dc78000000005,0x14ead07b4ae00f5f0ef6,0xb1103ea9d9b1aeae762,0x5df01cba554859e0000a,0x1ad352f61cd0079e0818,0xc1384294009b07240470,0x552f,0x8e00002e08195300006,0x2ab308b0000e00400000,0xd51525228e1d5f8820,0xc1935db1ee94d2070,0x5580110fb616b,0x1645448b5ad0000d0230,0x4d9b761d0000b21cf,0xd31e03009400000561f,0x29600006648c9d800009,0xd8e9b010ca0e54ccae2,0xeaa537a1b90000e8e82,0x5ebe1fc853e80e7f2706,0x147b215f1d8413248157,0xaee0d7018331736120f,0x11381a7fc9e307681be2,0xc6b81c1529ae5a9820ad])) else (if j<3 then (word80 [0x8a2b26be,0x4f316aaa5e000092007,0x97e54c8b210000000000,0x3dfb7d37348da1024,0x2be0000690a766c0000d,0x19082b5000065a000000,0x54972b9d5b9a06cf2b38,0x752535614a000041a3b,0x24e306321b4210c515de,0x2a7cc5572610dc610685,0x59bee6c1ebd026e2983f,0x220000911d000000000,0x528fc4323246d,0x70300cc1871e3762793,0x216923a0000ccea82a9f,0x2338012ba060000829c4,0x1e988f5bc18b06440480,0x40a7c94c00e5c141c,0xd5871dbb9f5a1f30000a,0x9f1255100005d9ce1e87,0x2aab5820000816db1031,0xeb7a6afd619f07800009,0xd6f000021cee05dceabf,0xa9c5440b18a0000c28e8,0x158130000012236a1af,0x3fa22f92953219d0cc8,0x44300000000d27b3c622,0xe988093015ae2650000d,0x167b21869b8615b00003,0x60b0000983fe230f0f77,0x2384cfc00000000c1531,0x211ad6d2e6631f1b8867,0x1b2f255e2a0000000008,0x2718638edb74ebcc21aa,0x6fc0dd61b1b14f506a7,0x126a4141188d4db00005,0x41b5038b1ec2610f1a0b,0x4a060bf000000000000e,0x2be5500005cffc0e29,0x16330570171106d11502,0xa8911f6e507000041176,0x5d4f08c6c4f7debc410e,0x9e33c04acc3232944,0x2200000d01acc76f209b,0x20e26cb00f100500000,0x716f20e6e0f1893cb,0x2a4641d7196f0da21291,0x2591f7000061fd7e240,0x6c9d827dc1c910eb5,0x5d9427485a210c9a02a0,0x1910000b26af8a40,0x60c6450f78d6cca05,0x21d127271de04d901dd9,0x15e34d8bd5a0000a6a13,0x450592eca14e1158083f,0xd80e10071ea712582690,0xe89ebbe613c110103c0,0x9b0000f264d15730fde,0x53c80d98915f2c08a79e,0x1f900b711e2824b3aa11,0x494b20fea52000000009,0x6350000855300000dfc3,0x2379253b088c0a490a63,0x69a00f9b178a6aa8896c,0x65e710aa669e140207b6,0x151c0a84d1a103d55774,0x24794ee2071342210b88,0x60d60d21564000090312,0x5e5e80109536a051f8a,0x1971628067948e1e6ba,0x1c3c23b06bad0391db81,0x9e8b4343104f0a35db2e,0xcfba11cc18e01c4a0607,0x5d306114dca4a8bdc775,0xa9100008226897c4c611,0x166a0e362af41ef52312,0x5a512a6c0bc505f627e6,0x18d2c5320e0407a30c0a,0xdafd293225fe5dd7ce9e,0x2ae29cd523611388263d,0x5790000161c0eae0409c,0x95400004c88f27c05a70,0xc1a60000ace6f01f6,0x24500ada09aee5900000,0xd9785a4c31955,0x5ee0952000030db00000,0x611fc2bd81f2323f0,0xbe25d6719c02296db0f,0xa9301b02a19000041790,0x42a504dcc,0x11800000000600a96a30,0x184a27800004541bc7b9,0x275d13dd90611ab813fe,0x920d9690ab6a8536940,0x460404e40ec7116b18c2,0x9eaf273025ae18575d83,0xc73a62dd1862174dc7a8,0x1d60e3d200769f4500bf,0x1e77427590b00009dc1e,0x10fe9b98f6101c51080,0x6ea1fe10283135b0dfe,0x2170000ee200000417b3,0xe5b60de0000322e02bc0]) else (word80 [0xc07f2,0x160784230a2b13ae6041,0x21381e342bf6a87710e9,0xcc1e1e4b1d4d0c720847,0xd710214d24dba1cecd60,0xb405d603d590b2513,0x25e00008291b08980f34,0x26d40bab58c1e56d27ab,0xf0e8b96091a09812764,0xe1c72430000b62ea1caa])))
def g127D11 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0xa160e04381860685838,0x1020e18180c083c38500,0x8583810e06181a160e04,0x58387061405000f0e1,0x81a160e0438581061100,0x30f0e1c1a160e043850,0x683820f0e071bbda8bd5,0x120cd0511906c00ffd8b,0xfd62ff4cbff60ff583fd,0x50ff503fd30ff483fd10])
def g127H11 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x3313e1da45,0x281f622289fa80c70f71,0x78f041c0504f8000b01f,0xc6f758aa39740b812000,0xa19fdd8c34d0bc000e5,0x8dc18644c00051e18164,0xd2000071ddc6d0002729,0x11578113104000d184e3,0x138b2817d954036f1c74,0x50453500651ec000216b,0x67445e970c094027695,0x3465c175c2e800583f00,0x27ff517a3e000341ff,0x946a380998828a530000,0x11ac82d413614440e0b1,0x740ae826c93087f00008,0x470c187c2089f1ce02f,0xe3b712c96080cc000000,0x3414c1971880005c,0x358830000000b500000c,0x9d9882cc0b42aa133880,0xf0f317605dfc090c2800,0x3d0e468000385ffd2a6,0x6ec2040006410000b04d,0x44a000136db0f8000c0e,0xc072e192d3c1de381b61,0x46037350d201611ec0f9,0x842c0eb53ac4670d4710,0x7180547389871bf12126,0x70c20c6ed14db620000c,0x31d83000099040008080,0xc5431c2349281440dd97,0xb90a51f990171a940a55,0x9474790510790c2e4663,0x7982ca4c7d5fb9f4b67,0x5884e5281d60599d9ad1,0x882ac3a8a0355ea076a,0x36f5b400000004560001,0xa78910ef1d0000c5b657,0x6f68000301590c845ce1,0xa48452d62e3d64cb84ff,0x87403c092849a17ac7a,0xdd90000d0a5c23290000,0x1458a9df41ca0e4f,0x7741105034d8ea352975,0x440ecc50630000c02000,0x1d3d650641a602114891,0xb1209e1cc44e915d8740,0xdc3a6d5402c425cf2b57,0x303e0046510004511c01,0x513a9805010013013c36,0x21005e0e000c011c180a,0x24102b5a0425000b0d00,0x304420160d10012201,0x1e1d0c190c09050812])
def g127D12 (j : Nat) : Nat := if 1 ≤ j then 0 else 0x5080c1010037f
def g127H12 (j : Nat) : Nat := if 1 ≤ j then 0 else (word80 [0x9832,0x5474200000486a536498,0x502205500664904dda89,0x121010019551471ad693,0x55807289430016b02459])
def g127L : Nat → Packing
  | 6 => (32,6,7,0,0,9,0,g127D6)
  | 7 => (622,5,7,0,0,13,0,g127D7)
  | 8 => (1200,4,7,0,0,16,0,g127D8)
  | 9 => (711,3,7,0,0,16,0,g127D9)
  | 10 => (132,2,7,0,0,14,0,g127D10)
  | 11 => (10,1,7,0,0,9,0,g127D11)
  | 12 => (1,0,7,0,0,0,0,g127D12)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 8 53 3 10 5 1 g127H7
  | 8 => lookupWord 223 2237 4 16 10 2 g127H8
  | 9 => lookupWord 467 2767 7 17 11 2 g127H9
  | 10 => lookupWord 308 1409 9 16 10 2 g127H10
  | 11 => lookupWord 60 277 8 14 8 2 g127H11
  | 12 => lookupWord 6 31 5 10 4 2 g127H12
  | _ => fun _ => none
def g127 : Forest := ⟨127,12,fun i => g127Y[i]?.getD (0,0),g127C,g127A,g127L,g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P6_0 : CutRow g127 6 0 2 := by
  apply checkedRow
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P6_2 : CutRow g127 6 2 30 := by
  apply polarBlock (data:=fun _ => (word80 [0x2000008142214420040,0x8200a4840a1002000201,0x10a01442020000081422,0x14420040820120460a10,0x200020110a014420483,0x2010888344001020018,0x4c162862040020c06470,0x2262040020c064702262,0x4830201048834200102,0x200cc90282104001030,0x1c4c213200c030804428,0x730008010c0e0380530,0x10200301c1c282100c0,0x30c0e038072000410201,0x80821253002202014082,0x21430800110084a04132,0x220201408221430102,0x2010490283100c030c0,0xe0380730008012014088,0x5300102020108902831,0xc03200448807200021,0x2014082114300420201,0x40822242008102010488,0x143000c0320104880730])) rfl
  decide +kernel
theorem g127B6 : CutRow g127 6 0 32 := (@joinRow g127 6 0 2 30 g127P6_0 g127P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_0 : CutRow g127 7 0 48 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_48 : CutRow g127 7 48 15 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_63 : CutRow g127 7 63 16 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_79 : CutRow g127 7 79 48 := by
  apply polarBlock (data:=fun _ => (word80 [0xc03200,0x4488074100c032010488,0x74100c0320104880741,0x4830008440a345100c0,0x32014088076100c03201,0x4088075000c032014088,0x750040010c064702142,0xc03201408807500800,0x108044a0414300810201,0x488145100c032010488,0x7510483020104883441,0x1020010881428320400,0x20c064702253040020c0,0x64702273040020c06470,0x22420400020120c02872,0x4830201408834200200,0x11209468114200c03201,0x4088074004830008440a,0x34200200120104a01142,0x20011209468114200c0,0x32014088074000c03201,0x4088074000c032014088,0x740040010c064702142,0xc032014088074000c0,0x32014088075000210201,0x40821164002102018084,0x11630021020180841163,0xc03201408807400200,0x120104a0114200c03201,0x408807400200120104a0,0x11520204000904225031,0x810201048814400400,0x220108c0224204002201,0x8c0224200c032010488,0x74000c0320140880740,0xc03201408807400081,0x9040a145103030201,0x80903831008102010888,0x14500303020180903821])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_127 : CutRow g127 7 127 48 := by
  apply polarBlock (data:=fun _ => (word80 [0xc030c0,0xe038075000c030c0e038,0x77000c030c0e0380770,0x2202014084216300c0,0x30c0e038074000c03201,0x808807400400120104c0,0x21430120312190580b51,0x400120104c021530204,0x110824504204040009,0x4426043080010301c8c,0x415400c0320180880750,0x120320140900b610404,0x90442604304001201,0x4c02153008102010888,0x14500303020180903821,0x400120104c021420400,0x120104c0214204001201,0x4c0214200c032010488,0x74000c0320180880740,0xc032018088074000c0,0x30c0e038074001203120,0xd0580b510602020110a0,0x34620300820110a01c62,0x810201048814510483,0x2014088343101020010,0x88142832010200108814,0x28320200112094681173,0x4830201408834710602,0x420110a0347201002100,0x84500a51010200110814,0x28520081020104881441,0xc03201048807410483,0x8440a343102001120,0x94681152020011209468,0x114200c0320140880750,0xc032004488074100c0,0x32004488074100c03200,0x4488074100c032004488,0x74100c0320044880741])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_175 : CutRow g127 7 175 48 := by
  apply polarBlock (data:=fun _ => (word80 [0xc03200,0x8488074100c032008488,0x74100440048a4164250,0x60920120840b2000c0,0x32008488074100609201,0x20840b2000440048a416,0x425000c0320104880741,0xc03201808807500483,0x2014088342000810201,0x40881431008102014088,0x142000810008440a1431,0x810008440a14310102,0x301c1c284200c030c0,0xe038074100810009040a,0x14510044004864164250,0x3030201809038310400,0x10c06470215300c030c0,0xe038075000c030c0e038,0x7710100220104900a41,0x100210084500a410102,0x301c1c285200c030c0,0xe0380751030300301c1c,0x384200810008440a1431,0x60920120840b200100,0x220104900a4101002100,0x84500a41012201804470,0x286204830008440a3420,0x30302018090383100c0,0x32018088074001203101,0x80500b51012031018050,0xb510120310180500b51,0xc03201808807400081,0x2014088142000810201,0x40881420030302018090,0x3831040010c064702143,0xc030c0e03807400044,0x120d04a426304001201,0x4c021430400120104c0,0x214300c0320180880740])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_223 : CutRow g127 7 223 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x1020201,0x8090283200c030804428,0x74100c0308044280741,0x840080442844510084,0x804428445100801081,0x4028055100c030814028,0x7500100220104900a41,0x410048641612300800,0x118044a0414303030019,0x816387200c030814028,0x74000420048a4162230,0x810009040a14610041,0x4864161260040020c0,0x647022530400220104c0,0x22430200020110a01472,0x400220104c0224300c0,0x30814028074000609100,0xa0440b20010022010490,0xa4100420048a4162230,0x2002120986812420060,0x9100a0440b2002002120,0x98681242010202018090,0x2831040010301c4c2143,0x4830008440a34200483,0x2014088342004830019,0x40e3470040010301c4c,0x214300c0320140880761,0x3030201809038420044,0x492416425000c03201,0x8088077100c030c0e038,0x76100c0320140880771,0x800210084c042540800,0x210084c0424300c03201,0x40880761010021008450,0xa510100210084500a51,0x4830008440a34610100,0x210084500a5101002100,0x84500a51010200301c1c,0x285200c0320084880741])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_271 : CutRow g127 7 271 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x606080,0x50220760010200188c16,0x283201020030981c2831,0x810009040a14520060,0x60805022072001203201,0x80900b62020400190422,0x50420060608050220720,0x210030580e11600060,0x60805022072000606201,0x1082072000240031180e,0x41700060608050220770,0xc03080442807710081,0x8440a144200c02201,0x4880751010200110814,0x28530800310084c04143,0x200120104a011420100,0x2180c8700a5101002180,0xc4700a5100c03180c468,0x74100c03180c4680741,0xc03180c46807410060,0x9100a0440b2000c03181,0xc0680750048302014088,0x34200081020140881431,0xc03180c46807410060,0x9100a0440b2002000201,0x10a014620200020110a0,0x14620200000814221462,0x200020110a014620041,0x486416123000c03080,0x4428074100810009040a,0x14610100220104900a41,0xc03081402807410042,0x48a416223000c03080,0x4428074100c030804428,0x7410041004864161250,0xc030804428074100c0,0x30804428074100c03181,0xc068075000c030814028,0x75000c0308140280750])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_319 : CutRow g127 7 319 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x1203201,0x8900b50004202018084,0x22300040820120840a10,0x40820120840a100060,0x9100a0440b7102000008,0x14221463020000081422,0x14630200000814221463,0x12080c070320d600200,0x81422146302000008,0x142214620200020110a0,0x14620200020110a01462,0x801180c46805610080,0x1181c068055101020018,0x8c16283200801180c868,0x55000800008440a1462,0x800008440a14620080,0x8440a146200800048,0x641a146200800008440a,0x146200800008440a1461,0x800201408814610080,0x2014088146100c03201,0x4880761020011209868,0x11520060608050220720,0x4830008440a34420060,0x60805022072000606080,0x5022072000210120d04a,0x11300060608050220710,0x410120d04c12300021,0x30580e117000210030,0x580e1170010200108814,0x28320800000814824465,0x8000008148244640800,0x81482446500810008,0x440a144200810008440a,0x14420060608050220720,0x210030580e11700602,0x81422346300606080,0x5022076001020030981c,0x2832012080c070320d60])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_367 : CutRow g127 7 367 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x2000018,0x1c26146200410060701c,0x12600200020110a01472,0x810009040a146100c0,0x30804428074101040018,0x8c164852006091018044,0xb500040020120840a71,0x200020500a11600020,0x20500a116000200020,0x500a116000200020500a,0x116000200020500a1160,0x200020500a11600060,0x1120b04c0b6100400100,0xa0440a6100400100a044,0xa6100400100a0440a60,0x204180d06205100020,0x42011082051006024201,0x10a03432002042011082,0x5100041020140841230,0x410048641612200080,0x1180c468054100400100,0xa0440a7000c242018084,0x26300041004864161220,0x410048641612200041,0x60701c122000410120,0xd04c122000410060701c,0x122000410120d04c1220,0x410048641612200041,0x120d04c121000410201,0x4084122000410120d04c,0x12200041004864161220,0x410201408412100041,0x120d04c122000410048,0x641612200602420104a0,0x343200609100a0440b10,0x60920120840b100060,0x920120840b1006024201,0x4a03432012032010890,0xb5100420048a4162230])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_415 : CutRow g127 7 415 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x1020018,0x8c162843010200188c16,0x2842010200188c162832,0x10200188c1628430102,0x188c16284201020018,0x8c16283200602180d062,0x7600020008050220560,0x200080502205600081,0x2010488145104830201,0x4883441048302010488,0x344100400100a0440a70,0x410120d04c12500041,0x120d04c124000810201,0x488145100609100a044,0xb200060920120840b20,0x420049241622600040,0x8100a0440a2000810201,0x4881451008102010488,0x14510081020104881441,0x609100a0440b200060,0x920120840b2000609201,0x20840b20012032010890,0xb5100420048a4162230,0x120320108900b510042,0x2018084223000609180,0xe0640b31006092012084,0xb310060608050220720,0x3030010881438530120,0xc20110820d2003030201,0x80903842030302018090,0x38420120c08050220d10,0x120c08050220d100060,0x60805022071003030010,0x88143831030302018090,0x38320060608050220710,0x606080502207100200,0x20110a0146202000201,0x10a014620200020110a0,0x14620200000814221462])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_463 : CutRow g127 7 463 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x408201,0x20840a20004082012084,0xa200040820120840a20,0x810008440a14310060,0x9100a0440b2000810008,0x440a143100c03180c468,0x7410081020140881431,0x810201408814200060,0x920120840b2000410048,0x6416123000609100a044,0xb2000c0308044280741,0x4100486416123000c0,0x30804428074101203201,0x8900b51004102014084,0x12300041020140841230,0xc03080442807410400,0x10301c4c214301203201,0x8900b51006092012084,0xb200200120104a01173,0x6020c0703207600602,0x181c26346300609180,0xe0640b21012080c07032,0xd60012080c070320d60,0x602080502207600042,0x48a416223000210201,0x40821170002102014082,0x11700602000814223463,0x602080502207600102,0x1088142832012080c0,0x70320d60006020805022,0x760010200188c162831,0x60920120840b200020,0x805022056000200080,0x50220560002000805022,0x5600020008050220560,0x200080502205600020,0x805022056000200080,0x50220560002000805022,0x5600020008050220560])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_511 : CutRow g127 7 511 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x606180,0xd062071000810008440a,0x144200810008440a1431,0x810008440a14310041,0x120d04c123003030201,0x80903842002200c0e032,0x21400060608050220710,0x220030980e21300303,0x108814383100210120,0xd04a113000410120d04c,0x12300200020110a01462,0x40820120840a100200,0x20110a0146200408201,0x20840a10008102014088,0x142000810008440a1431,0x40820120840a200060,0x9100a0440b2000609100,0xa0440b20030302010490,0x38420303020104903842,0x410060701c12300042,0x2010484227000420201,0x4842240004100486416,0x123000410120d04c1230,0x60920120840b200041,0x120d04c123000410060,0x701c123000810201404a,0x143100810008440a1431,0x609100a0440b100040,0x8100a0440a2001020201,0x4902852010202010490,0x28520102020104902842,0x1020201049028420081,0x8440a143100609180,0xe0640b20006092012084,0xb2000c0320084880741,0x40820120460a200040,0x820120460a2000408201,0x20460a20004082012046,0xa200040820120840a20])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_559 : CutRow g127 7 559 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x810009,0x40a145200410120d04c,0x12500041020140841230,0x10200190c1628630102,0x190c16286301020019,0xc162852010200190c16,0x28520200000814221463,0x2000008142214630200,0x814221463012080c0,0x70320d60020000081422,0x14630200000814221462,0x810009040a14620081,0x9040a146200810009,0x40a1451006060805022,0x72000c02180c4680761,0xc02180c46807610022,0x2018082217000220201,0x8082217000400180e064,0xa6100400100a0440a61,0x40020120840a610040,0x120b04c0a6100400100,0xa0440a61004002012084,0xa610483020140883431,0x840009040a44510040,0x8120b04c0a2100609201,0x20840b31004400492416,0x42510044010180444250,0x440049241642400044,0x492416424000810018,0x4c0e1442006060805022,0x7200060620110820720,0x220201808221400022,0x2018082214000440081,0x40244251004102014084,0x12410040020120840a61,0x40020120840a610040,0x20120840a6100400201,0x20840a6100220030980e,0x21400060608050220710])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P7_607 : CutRow g127 7 607 15 := by
  apply polarBlock (data:=fun _ => (word80 [0x12080c070320d600060,0x2180d062076000801081,0x40280551008010814028,0x55100609100a0440b31,0x420049241622500041,0x2014084123002000008,0x14221463020000081422,0x14630200000814221463,0x2000008142214620060,0x20c07032076002000008,0x1422146200410120d04c,0x126100810009040a1462])) rfl
  decide +kernel
theorem g127B7 : CutRow g127 7 0 622 := (@joinRow g127 7 0 271 351 (@joinRow g127 7 0 79 192 (@joinRow g127 7 0 48 31 g127P7_0 (@joinRow g127 7 48 15 16 g127P7_48 g127P7_63)) (@joinRow g127 7 79 96 96 (@joinRow g127 7 79 48 48 g127P7_79 g127P7_127) (@joinRow g127 7 175 48 48 g127P7_175 g127P7_223))) (@joinRow g127 7 271 192 159 (@joinRow g127 7 271 96 96 (@joinRow g127 7 271 48 48 g127P7_271 g127P7_319) (@joinRow g127 7 367 48 48 g127P7_367 g127P7_415)) (@joinRow g127 7 463 96 63 (@joinRow g127 7 463 48 48 g127P7_463 g127P7_511) (@joinRow g127 7 559 48 15 g127P7_559 g127P7_607))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_0 : CutRow g127 8 0 41 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_41 : CutRow g127 8 41 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_89 : CutRow g127 8 89 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_137 : CutRow g127 8 137 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_185 : CutRow g127 8 185 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_233 : CutRow g127 8 233 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_281 : CutRow g127 8 281 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_329 : CutRow g127 8 329 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_377 : CutRow g127 8 377 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_425 : CutRow g127 8 425 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_473 : CutRow g127 8 473 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_521 : CutRow g127 8 521 7 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_528 : CutRow g127 8 528 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_576 : CutRow g127 8 576 46 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_622 : CutRow g127 8 622 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x40010c0,0x647021640400120104c0,0x21640400120104c02164,0xc032010488076100c0,0x30c0e038076100c03201,0x8088076104830008440a,0x347100c030c0e0380761,0x4830008440a34310483,0x8440a343104830008,0x440a343100810008440a,0x143104830008440a3431,0x840181c06844510400,0x120104c0216404001201,0x4c02164006092012084,0xb200602400814223472,0x810008440a14200081,0x8440a142004830008,0x440a342004830008440a,0x34200303020180903842,0x3030201809038420044,0x492416425000440049,0x24164250004400492416,0x42500044004924164250,0x4830008440a34310483,0x8440a343102001120,0x946811630200120104a0,0x116300c0320104880761,0xc032014088076100c0,0x32014088076100c03201,0x4088076100c032014088,0x7610200120104a01163,0xc032010488076100c0,0x320140880761040020c0,0x64702253004400492014,0x42500044004920144250,0x440049201442500044,0x492014425003030201,0x80903842018090804828,0xd500180908048280d50])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_670 : CutRow g127 8 670 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x606201,0x1082072000810048641a,0x14420303020180903842,0x420048a41622400042,0x48a416224000c03181,0xc0680761048302014088,0x343108001180c4e04165,0x420048a41622400102,0x2018090284200410048,0x64161230004100486416,0x12300041004864161230,0x4100486416123000c0,0x30814028076100c03081,0x4028076100420048a416,0x224000c03181c0680761,0x4830201408834310483,0x2014088343103030201,0x809038420300920104a0,0x19630041004864161230,0x4100486416123000c0,0x30c16038076101818201,0x40881c310800112094c8,0x416500420048a4162240,0x180920104880d610042,0x48a416224004040009,0x4426054048302014088,0x34310404000904426054,0x4830201408834310044,0x492416425000440049,0x24164250004400492416,0x42500044004924164250,0xc03201808807610483,0x2014088343104830008,0x440a343104830008440a,0x343104830008440a3431,0x4830008440a34310081,0x8440a143104830008,0x440a3431030302018090,0x38420204012190685053])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_718 : CutRow g127 8 718 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x606201,0x10820720006062011082,0x7200060620110820720,0x606201108207200060,0x6180d062072001020010,0x88142843030302018090,0x385300606180d0620720,0x606080502207200204,0x90422506400606201,0x1082072000606180d022,0x72000606180d0620720,0x606080502207200060,0x62011082072000606080,0x50220720006060805022,0x7200060608050220720,0x606080502207200060,0x60805022072003030201,0x80903842030302018090,0x38420303020180903842,0x3030201809038420060,0x60805022072000606080,0x50220720006060805022,0x7200060608050220720,0x606201108207200483,0x8440a344200606201,0x10820720006062011082,0x7200483020140883442,0x810008440a14420081,0x8440a144200810008,0x440a144200609100a044,0xb3100606180d0620720,0x840009040a44620060,0x920120840b3100609100,0xa0440b2100609100a044,0xb310060920120840b31,0x609100a0440b310400,0x10c06470216400606201,0x1082072001020030981c,0x28530060920120840b31])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_766 : CutRow g127 8 766 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x606080,0x50220720006060805022,0x7200060608050220720,0x606080502207200060,0x62011082072000606180,0xd062072004830008440a,0x344200606180d0620720,0x606180d06207200102,0x108814284301020030,0x981c2842010200188c16,0x28420060920120840b31,0x609120b04c0b3100c2,0x4048a416265100240061,0x301a416004830008440a,0x34420060620110820720,0x606201108207200120,0xc20110820d2000606201,0x10820720006060805022,0x7200060608050220720,0x606180d06207200102,0x2018090284301218030,0x580e194001020030981c,0x2842010200188c162842,0x606080502207200060,0x60805022072000606080,0x50220720006060805022,0x7200060608050220720,0x810008440a14420081,0x8440a144200810008,0x440a144200810008440a,0x144200810008440a1442,0x606180d06207200060,0x60805022072001218030,0x580e1940006060805022,0x72000606180d0620720,0x606080502207200102,0x108814284300606080,0x50220720006062011082,0x7200060620110820720])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_814 : CutRow g127 8 814 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x204201,0x108205200602420110a0,0x34530020420110820520,0x204201108205200020,0x42011082052002002120,0x98681263002042011082,0x5200200212098681273,0x204180d06205200042,0x2018084224100204201,0x10820520008012010488,0x5810020420110820520,0x204201108205200602,0x420110a0345300420201,0x808422410200120110a0,0x11520020420110820510,0x204201108205100020,0x42011082052000801201,0x4880581004082012084,0xa210200120110a01152,0x410060701c12300041,0x60701c123000410060,0x701c123000410120d04c,0x123000410060701c1230,0x410060701c12300041,0x120d04c123000410120,0xd04c123000410060701c,0x123000410120d04c1230,0x410060701c12300041,0x60701c123000410060,0x701c123000410120d04c,0x122000410120d04c1220,0x410201408412200060,0x9100a0440b2000609201,0x20840b20006092012084,0xb200060920120840b20,0x420201808422400042,0x2018084224001203201,0x8900b71004082012084,0xa200040820120840a20])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_862 : CutRow g127 8 862 48 := by
  apply polarBlock (data:=fun _ => (word80 [0xc03201,0x4880761004202018084,0x224000410120d04c1230,0x410201408412300041,0x2014084123003030010,0x8814384200410060701c,0x12300483020140883431,0x410060701c12300041,0x60701c123000410060,0x701c123004830008440a,0x343104830008440a3431,0x4830008440a34310483,0x8440a343102040121,0x90685053018092018088,0xd6104830008440a3471,0x4830008440a34210041,0x486416124100606180,0xd0620720004102014084,0x12410041004864161231,0x204180d06205200020,0x4180d062052000400100,0xa0440a8104040031184c,0x60540041004864161241,0x410120d04c12410041,0x486416124100410048,0x6416124100410120d04c,0x12410041004864161231,0x410120d04c12410041,0x486416124100410048,0x6416123000410120d04c,0x12310041004864161231,0x410120d04c12310041,0x486416123100410120,0xd04c1221004102014084,0x12200041004864161231,0x4830008440a34420020,0x42011082052004000010,0x28442884006062011082,0x72000204180d0620520])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_910 : CutRow g127 8 910 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x210201,0x4082114000c032010488,0x76100c0320104880751,0x1020010881428320044,0x492416425000c03201,0x488075100420048a416,0x22510021020140821140,0x210201408211300060,0x9100a0440b2000609201,0x20840b20006092012084,0xb2000609100a0440b20,0x60920120840b200060,0x920120840b2001020010,0x88142832006092012084,0xb200042020180842240,0x420201808422400120,0x320108900b7100410120,0xd04c1241030300188c16,0x385300410120d04c1241,0x810201408814420060,0x920120840b3100609180,0xe0640b31030302018090,0x38530120c08050220d20,0x3030201809038530060,0x6080502207200120c080,0x50220d20006060805022,0x7200060608050220720,0x3030201809038430060,0x60805022072000606080,0x50220720030300108814,0x384200410060701c1230,0x8001180c4e041650042,0x2018084224000410120,0xd04c1230018090814028,0xd610180908140280d61,0x410060701c12300041,0x120d04c123000410060,0x701c123000410060701c,0x12300081020140881431])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_958 : CutRow g127 8 958 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x810201,0x4088143100609180e064,0xb200060920120840b20,0x810201408814310060,0x920120840b2000c03201,0x4880761006092012084,0xb200040820120840a20,0x40820120840a200040,0x820120840a2000408201,0x20840a2000810008440a,0x143104830008440a3431,0x810008440a14310060,0x9100a0440b2000c24048,0xa416264000810008440a,0x143100609100a0440b20,0x810201408814310081,0x2014088142000609201,0x20840b20004102014084,0x123004830008440a3431,0x3030010881438420041,0x120d04c123004001030,0x1c4c2164004102014084,0x12300041020140841230,0x120320108900b710021,0x2014082114000420048,0xa416224000609100a044,0xb3100609180e0640b31,0x1020010881428430121,0x82014082194000609180,0xe0640b31010200188c16,0x28420021020140821140,0x4830008440a34420102,0x108814284301020030,0x981c284200210030580e,0x11400400001028442884,0x210030580e11400021,0x2014082114000210030,0x580e114000210030580e,0x11400400204120502264])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1006 : CutRow g127 8 1006 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x220201,0x80822150002202018082,0x215000c0c20120840e31,0x606201108207200022,0x30980e215000810018,0x4c0e1442002202018082,0x21500081020140881431,0x4830008440a34310081,0x8440a143101203100,0x88500b6200220030980e,0x214000810008440a1431,0xc03201048807610081,0x2014088143100c03201,0x488075100c032010488,0x7610081020140881420,0x606080502207200022,0x2018082215000840019,0xc0e4462002202018082,0x21500041020140841241,0x220201808221500060,0x60805022072000606080,0x5022072000609100a044,0xb310041004864161241,0x220201808221500022,0x2018082215000410201,0x4084124100609100a044,0xb310041004864161241,0x40820120840a200040,0x8100a0440a2000410120,0xd04c1230006092012084,0xb2000410060701c1230,0x60920120840b200040,0x820120840a2004830008,0x440a343100609100a044,0xb2000410060701c1230,0x410120d04c12300040,0x820120840a2000410120,0xd04c123000410120d04c,0x123000408100a0440a20])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1054 : CutRow g127 8 1054 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x810008,0x440a144200810008440a,0x144200810008440a1442,0x810008440a14310081,0x8440a143104830008,0x440a344200840009040a,0x4462008400190c0e4462,0x609100a0440b310041,0x120d04c124100410060,0x701c124100408100a044,0xa3100606180d0620720,0x40820120840a310040,0x820120840a3100606180,0xd062072000609100a044,0xb3100609180e0640b31,0xc24048a41626510084,0x9040a446200609100,0xa0440b2100408100a044,0xa3100408100a0440a31,0x408100a0440a310040,0x8100a0440a3100408100,0xa0440a3100408100a044,0xa2000609100a0440b31,0x440049241642610044,0x492416426100606201,0x10820720008102014088,0x14420044008140244261,0x440049241642610081,0x48641a143200440049,0x2416426100810008440a,0x14420303001088143853,0x8100184c0e14310021,0x120d04a114003030018,0x8c16385300810008440a,0x14420060620110820720,0x220030980e21500081,0x184c0e144200810201,0x40881442006062011082,0x72000220030980e2150])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1102 : CutRow g127 8 1102 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x410120,0xd04c124100606180d062,0x7200041004864161241,0x810008440a14420303,0x188c16385300810008,0x440a144200810008440a,0x144200609100a0440b31,0x420048a41622510060,0x9180e0640b3100609180,0xe0640b3100609100a044,0xb310060920120840b31,0x1020010881428430060,0x9100a0440b3100609201,0x20840b31010200108814,0x28430041020140841241,0x1218201408219400303,0x188c16385300609201,0x20840b31006092012084,0xb310060620110820720,0x606201108207200120,0xc20110820d2000609100,0xa0440b31006092012084,0xb310060920120840b31,0x810008440a14420081,0x184c0e144200410048,0x64161241004100486416,0x12410022020180822150,0x606180d06207200041,0x60701c124100408180,0xe0640a3100410060701c,0x124100810008440a1442,0x609180e0640b310060,0x9180e0640b3100609100,0xa0440b3100810048641a,0x143200c24048a4162651,0x606180d06207200081,0x184c0e144200408180,0xe0640a3100410060701c,0x124100810008440a1442])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1150 : CutRow g127 8 1150 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x410120,0xd04c124100410120d04c,0x12410102001088142853,0x1020010881428530081,0x184c0e144200408180,0xe0640a3100408180e064,0xa3100410060701c1241,0x609100a0440b310081,0x184c0e144200810018,0x4c0e1442008100184c0e,0x1442008100184c0e1442,0x1218201408219400024,0x181c062416000609201,0x20840b3100410060701c,0x124100410120d04c1241,0x410120d04c12410041,0x120d04c124100810018,0x4c0e144200609100a044,0xb310060920120840b31,0x609100a0440b310060,0x920120840b3101218201,0x4082194000420048a416,0x224000420040a0142240,0x420048a41622400041,0x60701c124100609100,0xa0440b31008100184c0e,0x1442008100184c0e1442,0x8100184c0e14420081,0x184c0e144200410048,0x6416124100410060701c,0x124100410120d04c1241,0x410048641612410041,0x120d04c124100410120,0xd04c1230004100486416,0x124100410060701c1241,0x410120d04c12410041,0x60701c124100410120,0xd04c124100410120d04c,0x123000410120d04c1241])) rfl
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_1198 : CutRow g127 8 1198 2 := by
  apply polarBlock (data:=fun _ => (word80 [0x606180d062,0x72000408100a0440a31])) rfl
  decide +kernel
theorem g127B8 : CutRow g127 8 0 1200 := (@joinRow g127 8 0 576 624 (@joinRow g127 8 0 281 295 (@joinRow g127 8 0 137 144 (@joinRow g127 8 0 41 96 g127P8_0 (@joinRow g127 8 41 48 48 g127P8_41 g127P8_89)) (@joinRow g127 8 137 48 96 g127P8_137 (@joinRow g127 8 185 48 48 g127P8_185 g127P8_233))) (@joinRow g127 8 281 144 151 (@joinRow g127 8 281 48 96 g127P8_281 (@joinRow g127 8 329 48 48 g127P8_329 g127P8_377)) (@joinRow g127 8 425 96 55 (@joinRow g127 8 425 48 48 g127P8_425 g127P8_473) (@joinRow g127 8 521 7 48 g127P8_521 g127P8_528)))) (@joinRow g127 8 576 334 290 (@joinRow g127 8 576 142 192 (@joinRow g127 8 576 46 96 g127P8_576 (@joinRow g127 8 622 48 48 g127P8_622 g127P8_670)) (@joinRow g127 8 718 96 96 (@joinRow g127 8 718 48 48 g127P8_718 g127P8_766) (@joinRow g127 8 814 48 48 g127P8_814 g127P8_862))) (@joinRow g127 8 910 144 146 (@joinRow g127 8 910 48 96 g127P8_910 (@joinRow g127 8 958 48 48 g127P8_958 g127P8_1006)) (@joinRow g127 8 1054 96 50 (@joinRow g127 8 1054 48 48 g127P8_1054 g127P8_1102) (@joinRow g127 8 1150 48 2 g127P8_1150 g127P8_1198)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_0 : CutRow g127 9 0 4 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_4 : CutRow g127 9 4 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_52 : CutRow g127 9 52 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_100 : CutRow g127 9 100 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_148 : CutRow g127 9 148 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_196 : CutRow g127 9 196 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_244 : CutRow g127 9 244 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_292 : CutRow g127 9 292 43 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_335 : CutRow g127 9 335 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_383 : CutRow g127 9 383 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_431 : CutRow g127 9 431 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_479 : CutRow g127 9 479 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_527 : CutRow g127 9 527 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_575 : CutRow g127 9 575 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_623 : CutRow g127 9 623 36 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_659 : CutRow g127 9 659 21 := by
  apply checkedRow
  apply cellsBlock (ar:=10) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_680 : CutRow g127 9 680 31 := by
  apply polarBlock (data:=fun _ => (word80 [0x408100a0440a31,0x410060701c12410081,0x8440a144200810008,0x440a144200810008440a,0x14420102001088142853,0x1020010881428530081,0x48641a144200810008,0x440a1442004082012084,0xa310081020140881442,0x408100a0440a310041,0x120d04c124100810008,0x440a144200609100a044,0xb3100408100a0440a31,0x810008440a14420081,0x8440a144204830008,0x440a344204830008440a,0x344200840009040a4462,0x120c0c070320d200120,0xc0c070320d200120c0c0,0x70320d20004100486416,0x124100410120d04c1241,0x410120d04c12410041,0x486416124100410120,0xd04c1241030302018090,0x38530303020180903853])) rfl
  decide +kernel
theorem g127B9 : CutRow g127 9 0 711 := (@joinRow g127 9 0 335 376 (@joinRow g127 9 0 148 187 (@joinRow g127 9 0 52 96 (@joinRow g127 9 0 4 48 g127P9_0 g127P9_4) (@joinRow g127 9 52 48 48 g127P9_52 g127P9_100)) (@joinRow g127 9 148 96 91 (@joinRow g127 9 148 48 48 g127P9_148 g127P9_196) (@joinRow g127 9 244 48 43 g127P9_244 g127P9_292))) (@joinRow g127 9 335 192 184 (@joinRow g127 9 335 96 96 (@joinRow g127 9 335 48 48 g127P9_335 g127P9_383) (@joinRow g127 9 431 48 48 g127P9_431 g127P9_479)) (@joinRow g127 9 527 96 88 (@joinRow g127 9 527 48 48 g127P9_527 g127P9_575) (@joinRow g127 9 623 36 52 g127P9_623 (@joinRow g127 9 659 21 31 g127P9_659 g127P9_680)))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_0 : CutRow g127 10 0 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_48 : CutRow g127 10 48 11 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_59 : CutRow g127 10 59 48 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_107 : CutRow g127 10 107 25 := by
  apply checkedRow
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B10 : CutRow g127 10 0 132 := (@joinRow g127 10 0 59 73 (@joinRow g127 10 0 48 11 g127P10_0 g127P10_48) (@joinRow g127 10 59 48 25 g127P10_59 g127P10_107))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P11_0 : CutRow g127 11 0 10 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B11 : CutRow g127 11 0 10 := g127P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P12_0 : CutRow g127 12 0 1 := by
  apply checkedRow
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B12 : CutRow g127 12 0 1 := g127P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127T : mixedTables g127 12 := by
  intro k hk
  interval_cases k
  · exact mixedEmpty g127 0 0
  · exact mixedEmpty g127 1 0
  · exact mixedEmpty g127 2 0
  · exact mixedEmpty g127 3 0
  · exact mixedEmpty g127 4 0
  · exact mixedEmpty g127 5 0
  · exact g127B6
  · exact g127B7
  · exact g127B8
  · exact g127B9
  · exact g127B10
  · exact g127B11
  · exact g127B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 13 := mixedLower (g:=g127) (i:=0) (hints:=4146) (before_sound K119 V119) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K119 13 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V119 low127 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 13 sevenInputs.toFinset := by
  change Impossible true (graphGoal 255) 13 sevenInputs.toFinset
  exact cut_root (m:=255) (before_sound K127 V127) (128,0,127,0,13) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_121998

open PEqualNP.Outside.L_meta_121998 in
theorem PEqualNP.Outside.L_meta_121998 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
