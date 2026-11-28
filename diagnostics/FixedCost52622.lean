import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_52622.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_52622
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
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xfffffffffffffffeffff,0xfffefffffffefffffefe,0xfffeffeefefaeca0ffff,0xfffffffffffffffffffe,0xfffffffefffffffeffff,0xfefefffeffeefefaeca0]))
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 9 => inputs.getD j.val zero) = inputs := rfl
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 6 &&& x 7)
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 6 &&& x 7)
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

def closeChild (u : Bool) (pools : List BoundPool) (links : Nat → List Sig → List (List Sig)) (k : Nat)
    (rest : List Sig) (op : Choice) :=
  let ws := choiceVal op::rest
  (links (keySet ws) ws).any (sameWords ws) || pools.any (fun p => scalarPoolCut u p k rest op)

theorem closeChild_sound {u raw T pools links k rest op}
    (pValid : ∀ p ∈ pools, ValidPool u raw T p)
    (lValid : ∀ tag query xs, xs ∈ links tag query → Impossible u T k (List.toFinset xs))
    (nd : (choiceVal op :: rest).Nodup)
    (h : closeChild u pools links k rest op = true) :
    Impossible u T k (choiceVal op :: rest).toFinset := by
  simp only [closeChild,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨xs,hx,ok⟩ | ⟨p,hp,ok⟩
  · rw [sameWords_sound ok]
    exact lValid _ _ _ hx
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

abbrev NodeContext := Nat × Nat × List Decor × CovPair × List BoundPool × (Nat → List Sig → List (List Sig))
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
    (lv : ∀ tag query xs, xs ∈ links tag query → Impossible u T (cap-1) (List.toFinset xs))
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
    (lv : ∀ tag query xs, xs ∈ links tag query → Impossible u T (cap-1) (List.toFinset xs))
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

abbrev SixBits := Bool × Bool × Bool × Bool × Bool × Bool
abbrev SixRows := Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 512 × Fin 512
def readSix (r : SixRows) (v : Sig) : SixBits := ⟨bit r.1 v,bit r.2.1 v,bit r.2.2.1 v,bit r.2.2.2.1 v,bit r.2.2.2.2.1 v,bit r.2.2.2.2.2 v⟩
def sixCost (x : SixBits) : Nat := (#[0,2,1,1,1,1,2,0,2,2,2,2,2,2,3,2,1,2,1,2,2,1,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,1,2,2,1,2,1,2,3,2,2,2,2,2,2,0,2,1,1,1,1,2,0] : Array Nat)[1 * x.1.toNat+2 * x.2.1.toNat+4 * x.2.2.1.toNat+8 * x.2.2.2.1.toNat+16 * x.2.2.2.2.1.toNat+32 * x.2.2.2.2.2.toNat]?.getD 3
def crossOp (d : Nat) (a b : Bool) :=
  if d=0 then a && b else if d=1 then a || b else if d=2 then a && !b else !a && b
def applySix (d : Nat) (a b : SixBits) : SixBits := ⟨crossOp d a.1 b.1,crossOp d a.2.1 b.2.1,crossOp d a.2.2.1 b.2.2.1,crossOp d a.2.2.2.1 b.2.2.2.1,crossOp d a.2.2.2.2.1 b.2.2.2.2.1,crossOp d a.2.2.2.2.2 b.2.2.2.2.2⟩
theorem readSix_bin (r : SixRows) (d) (a b : Sig) :
    readSix r (bin d a b) = applySix d (readSix r a) (readSix r b) := by
  simp only [readSix,applySix,bit_bin,crossOp]

private def flipSix (v : SixBits) : SixBits :=
  ⟨!v.1,!v.2.1,!v.2.2.1,!v.2.2.2.1,!v.2.2.2.2.1,!v.2.2.2.2.2⟩

private theorem flipSix_cost : ∀ v : SixBits, sixCost (flipSix v) = sixCost v := by decide +kernel
private theorem capSix_cost : ∀ v : SixBits, sixCost v ≤ 3 := by decide +kernel

private theorem orSix_eq (x y : SixBits) :
    applySix 1 x y = flipSix (applySix 0 (flipSix x) (flipSix y)) := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  obtain ⟨g,h,i,j,k,l⟩ := y
  have dm (v w : Bool) : (v || w) = (!((!v) && (!w))) := by cases v <;> cases w <;> rfl
  change (a||g,b||h,c||i,d||j,e||k,f||l) =
    (!(!a && !g),!(!b && !h),!(!c && !i),!(!d && !j),!(!e && !k),!(!f && !l))
  exact Prod.ext (dm a g) (Prod.ext (dm b h) (Prod.ext (dm c i)
    (Prod.ext (dm d j) (Prod.ext (dm e k) (dm f l)))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd000 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨false,false,false,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨false,false,false,x,y,z⟩ b) ≤ sixCost ⟨false,false,false,x,y,z⟩ + sixCost b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd001 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨false,false,true,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨false,false,true,x,y,z⟩ b) ≤ sixCost ⟨false,false,true,x,y,z⟩ + sixCost b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd010 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨false,true,false,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨false,true,false,x,y,z⟩ b) ≤ sixCost ⟨false,true,false,x,y,z⟩ + sixCost b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd011 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨false,true,true,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨false,true,true,x,y,z⟩ b) ≤ sixCost ⟨false,true,true,x,y,z⟩ + sixCost b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd100 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨true,false,false,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨true,false,false,x,y,z⟩ b) ≤ sixCost ⟨true,false,false,x,y,z⟩ + sixCost b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd101 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨true,false,true,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨true,false,true,x,y,z⟩ b) ≤ sixCost ⟨true,false,true,x,y,z⟩ + sixCost b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd110 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨true,true,false,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨true,true,false,x,y,z⟩ b) ≤ sixCost ⟨true,true,false,x,y,z⟩ + sixCost b := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem sixAnd111 : ∀ (x y z : Bool) (b : SixBits),
    sixCost ⟨true,true,true,x,y,z⟩ + sixCost b < 3 →
    sixCost (applySix 0 ⟨true,true,true,x,y,z⟩ b) ≤ sixCost ⟨true,true,true,x,y,z⟩ + sixCost b := by decide +kernel

private theorem sixAnd_all (a b : SixBits) : sixCost (applySix 0 a b) ≤ sixCost a + sixCost b := by
  by_cases h : 3 ≤ sixCost a + sixCost b
  · exact (capSix_cost _).trans h
  · obtain ⟨p,q,r,x,y,z⟩ := a
    cases p <;> cases q <;> cases r
    · exact sixAnd000 _ _ _ _ (by omega)
    · exact sixAnd001 _ _ _ _ (by omega)
    · exact sixAnd010 _ _ _ _ (by omega)
    · exact sixAnd011 _ _ _ _ (by omega)
    · exact sixAnd100 _ _ _ _ (by omega)
    · exact sixAnd101 _ _ _ _ (by omega)
    · exact sixAnd110 _ _ _ _ (by omega)
    · exact sixAnd111 _ _ _ _ (by omega)
theorem six_cost_binary (d : Fin 4) (a b : SixBits) :
    sixCost (applySix d a b) ≤ sixCost a + sixCost b := by
  have lim := d.isLt
  have h : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 := by omega
  rcases h with h | h | h | h <;> rw [h]
  · exact sixAnd_all a b
  · rw [orSix_eq,flipSix_cost]
    simpa only [flipSix_cost] using sixAnd_all (flipSix a) (flipSix b)
  · change sixCost (applySix 0 a (flipSix b)) ≤ _
    simpa only [flipSix_cost] using sixAnd_all a (flipSix b)
  · change sixCost (applySix 0 (flipSix a) b) ≤ _
    simpa only [flipSix_cost] using sixAnd_all (flipSix a) b

theorem measure_live_tree (w : Sig → Nat) (hb : ∀ {d u} (a b), allowed u d →
    w (bin d a b) ≤ w a + w b) {u T k S} (h : Live u T k S) :
    S.card = k+1 → w T ≤ ∑ s ∈ S, w s := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb' ab fr tail ih =>
    intro saturated
    have zU : bin d a b ∉ U := fun m => fr (by simp [m])
    have bound := live_size tail
    rw [Finset.card_insert_of_notMem zU] at bound
    have bc := Finset.card_insert_le (a:=b) (s:=U)
    have ac := Finset.card_insert_le (a:=a) (s:=insert b U)
    have aU : a ∉ insert b U := by
      intro p
      rw [Finset.insert_eq_of_mem p] at saturated
      omega
    have bU : b ∉ U := by
      intro p
      rw [Finset.insert_eq_of_mem p] at saturated ac
      omega
    rw [Finset.card_insert_of_notMem aU,Finset.card_insert_of_notMem bU] at saturated
    have tp : (insert (bin d a b) U).card = k+1 := by rw [Finset.card_insert_of_notMem zU]; omega
    have step := ih tp
    rw [Finset.sum_insert zU] at step
    rw [Finset.sum_insert aU,Finset.sum_insert bU]
    have price := hb a b hd
    omega

theorem six_cut {u T k S} (r : SixRows) (size : S.card = k+1)
    (cost : (∑ s ∈ S, sixCost (readSix r s)) < sixCost (readSix r T)) :
    ∀ t, t ≤ k → ¬ Live u T t S := by
  intro t ht live
  have wid := live_size live
  have eq : S.card=t+1 := by omega
  apply Nat.not_lt_of_ge (measure_live_tree (fun a => sixCost (readSix r a)) (by
    intro d v a b h
    rw [readSix_bin]
    obtain h|h|⟨_,h⟩|⟨_,h⟩ := allowed_four h
    all_goals subst d
    · exact six_cost_binary 0 _ _
    · exact six_cost_binary 1 _ _
    · exact six_cost_binary 2 _ _
    · exact six_cost_binary 3 _ _) live eq) cost

def cubRows (word : Nat) : SixRows := ⟨Fin.ofNat 512 ((word >>> 0) % 256),Fin.ofNat 512 ((word >>> 8) % 256),Fin.ofNat 512 ((word >>> 16) % 256),Fin.ofNat 512 ((word >>> 24) % 256),Fin.ofNat 512 ((word >>> 32) % 256),Fin.ofNat 512 ((word >>> 40) % 256)⟩

def inlineSix (T : Sig) (k : Nat) (ws : List Sig) (word : Nat) : Bool :=
  let S := ws.toFinset
  let r := cubRows word
  decide (S.card = k+1) && decide ((∑ v ∈ S, sixCost (readSix r v)) < sixCost (readSix r T))

theorem inlineSix_sound {T k ws word} (ok : inlineSix T k ws word=true) (u : Bool) :
    Impossible u T k ws.toFinset := by
  simp only [inlineSix,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact six_cut (cubRows word) ok.1 ok.2

def closeSix (T : Sig) (k : Nat) (marks : List Nat) (ws : List Sig) : List (List Sig) :=
  if marks.any (inlineSix T k ws) then [ws] else []

theorem closeSix_sound {T k marks ws xs} (h : xs ∈ closeSix T k marks ws) (u : Bool) :
    Impossible u T k xs.toFinset := by
  unfold closeSix at h
  split at h
  next e =>
    obtain ⟨word,_,hw⟩ := List.any_eq_true.mp e
    have same : xs=ws := by simpa only [List.mem_singleton] using h
    subst xs
    exact inlineSix_sound hw u
  next => simp at h

private def sixWordsP0 : Array Nat := #[150094074742794,88254062006292,158898757832724,37426383315048,44023549132834,114771726829578,88254062137878,37426379104296,158898757964310,88047098282052,211675315978308,83623214727234,145427663978688,145691733197829,90254745026628,211726856372304,145962320266308,158415842476164,149576665432194,22063515501573,211675316504652,154258250956992,145221502402704,246738892390536,22608984671364,211450904739984,96869095194690,158898757828628,211399364345988,22334102570052,211450904708116,75047037371397,150094075005966,150094074808587,75111462863892,143082576152616,74852758208592,150094074740746,211666725912642,75387414512660,88254062002196,22815948411024,75387414528080,211726856356884,108200427258378,15719785824834,145756158821910,114771727092750,22011774566417,158673544446144,211390774280322,143082580363368,142979495395464,44023549141026,22817017955396,160623489220740,74788332716097,150094075795482,11141185030248,44127031001098,96877685770316,211726856488470,15719785857216,77060404953168]
private def sixWordsP1 : Array Nat := #[90254745552972,153991958921346,18777865715973,18713189548052,141910032285840,97084648980500,22817017958480,97084648984596,41841672593448,71541288091728,71761387585797,88241176907793,145691733329415,158885872734225,143505595582540,193729600323714,22815948407940,158415842476100,158673544446020,88579682353344,22557243736208,211726856898648,82224070263426,75592506541188,55087553060904,77541448630464,5789687218497,71489747697732,18713189552148,18777865715717,6064569319809,141858491891844,8272216064642,145157076910209,115312900966536,75333801885888,30898405785792,28682101997760,108200427290760,75111462995478,22282361634896,114771727882266,22011774570513,20985512591879,19245773619344,145691733724173,24219421442579,145165700530305,150680488804482,147364723654785,6064569323664,246738892390410,73136851404876,110140745482370,211399364345876,158632469860372,149912747508756,88047098265668,193755370520712,88254062532636,145756158690324,167504131424448,143522775434766,77060405479512]
private def sixWordsP2 : Array Nat := #[84164388864192,167237839388802,11553503971464,145565641875648,145359480299664,5841428153412,5842230313233,88034213183493,5842230314004,71812927980564,88034213183553,71541288076308,145221502370065,141910032253972,158424466096260,7791172518419,147394788884616,160640669352072,8272216068240,7756812157064,142457623806996,142406083412229,14877917774853,30842362071065,160610604122241,142116193861824,211726855373829,142457623806225,143763297010756,145962320265284,211537342242948,48434547597345,180483719856258,211675315978260,83683345696856,211450904739860,108200427521550,15513624281232,73154031257102,90729036910612,154258250956866,57415932870792,220350212211234,74861382223960,180509490053256,143220017234112,143522776224282,29240548393602,96877685786700,147429149147280,114668244967458,97084649510940,31985695328266,80311744610370,84774467289154,5841428152641,88047098281989,5583525642513,71834402029588,19035567685953,18970891518032,74852758192401,11081050359834,19260781101076]
private def sixWordsP3 : Array Nat := #[150115549579274,22063247065105,6116310253953,6116310254724,22011774571025,24262572312069,145221502533776,142996742373512,21518096532612,8259280831106,19310449787265,24816631415169,8259280834704,7743876923528,143048483307656,141944526241936,22011774698003,22011775092761,158402957377665,27543776526356,158415876030596,158411580997761,21518096532098,24219421315089,144117679030416,150740619264144,144083318767752,158885872865811,153987663888513,88241176907781,158885872734213,88254062006277,158898757832709,142663785382209,5776751985732,6051634090128,211675315769361,158885872943172,145691734196304,145210696860677,211399364120593,71812927979793,6051634102464,6064569336000,73393483285636,220229951324292,211673705365572,41811607363617,185274151804961,211450904839702,90254745043076,30846664851648,123386625949826,28965666324672,211726856372244,28707968286912,24249490243776,24301231177920,72912439640208,143557135450192,73188391798872,167504131424322,77060404969616,211666725896258]
private def sixWordsP4 : Array Nat := #[48808620720770,147429149130832,75111462862868,72713832238124,37426379367468,158898758359068,72713833027640,88055722297420,97410269331648,15994667926146,90787329097920,41841672856620,55087554113592]
private def sixWords : Array (Array Nat) := #[sixWordsP0,sixWordsP1,sixWordsP2,sixWordsP3,sixWordsP4]
private def sixMenuStartsP0 : Array Nat := #[0,1,22,118,210,242,273,289,308,373,452,515,565,642,678,770,804,866,900,962,993,1009,1026,1059,1105,1121,1137,1154,1185,1201,1217,1233,1249,1265,1281,1299,1345,1363,1412,1476,1537,1554,1586,1620,1682,1713,1730,1762,1795,1847,1957,2034,2066,2099,2147,2196,2261,2338,2370,2402,2437,2514,2550,2645]
private def sixMenuStartsP1 : Array Nat := #[2721,2737,2753,2771,2818,2851,2900,2961,2979,3025,3045,3121,3137,3155,3205,3282,3313,3330,3362,3393,3410,3441,3457,3475,3522,3556,3621,3698,3730,3764,3827,3874,3908,3972,4036,4100,4161,4178,4210,4242,4277,4357,4436,4504,4629,4710,4805,4884,4952,5076,5139,5192,5313,5330,5363,5412,5474,5505,5523,5569,5586,5619,5665,5681]
private def sixMenuStartsP2 : Array Nat := #[5698,5731,5779,5828,5892,5956,6021,6099,6146,6179,6227,6276,6339,6391,6498,6530,6562,6593,6609,6626,6657,6673,6689,6705,6725,6806,6898,6930,6962,6994,7027,7076,7140,7204,7266,7301,7382,7473,7492,7556,7621,7697,7714,7747,7795,7841,7857,7873,7889,7905,7921,7937,7953,7969,7985,8001,8017,8034,8065,8081,8097,8113,8129,8145]
private def sixMenuStartsP3 : Array Nat := #[8161,8177,8193,8210,8241,8257,8273,8289,8305,8321,8337,8353,8370,8401,8422,8517,8598,8693,8771,8818,8852,8919,9031,9139,9191,9300,9362,9395,9446,9537,9555,9602,9635,9682,9713,9730,9763,9813,9892,9954,9986,10020,10081,10098,10130,10161,10180,10241,10258,10289,10306,10338,10369,10385,10401,10417,10434,10465,10481,10497,10513,10529,10546,10578]
private def sixMenuStartsP4 : Array Nat := #[10609,10626,10661,10738,10771,10818,10849,10866,10897,10914,10946,10978,11010,11045,11121,11139,11187,11235,11284,11346,11381,11459,11507,11555,11603,11650,11682,11714,11747,11793,11809,11827,11876,11938,11969,11985,12002,12034,12065,12081,12097,12113,12130,12161,12178,12209,12225,12242,12275,12322,12353,12369,12385,12401,12417,12434,12467,12513,12529,12545,12562,12593,12609,12626]
private def sixMenuStartsP5 : Array Nat := #[12657,12673,12689,12707,12757,12834,12867,12916,12980,13042,13073,13092,13157,13237,13315,13365,13445,13523,13572,13634,13668,13732,13794,13829,13910,14003,14053,14131,14182,14275,14325,14402,14434,14466,14500,14563,14610,14644,14709,14787,14835,14882,14915,14965,15044,15106,15140,15202,15238,15331,15377,15396,15458,15490,15522,15557,15634,15665,15682,15719,15833,15969,15987,16034]
private def sixMenuStartsP6 : Array Nat := #[16066,16100,16162,16196,16258,16290,16322,16356,16422,16514,16546,16580,16643,16690,16724,16788,16852,16917,16998,17094,17189,17266,17299,17346,17378,17410,17446,17540,17602,17635,17686,17783,17890,17922,17955,18004,18067,18118,18210,18246,18341,18420,18482,18514,18548,18610,18643,18690,18725,18803,18852,18915,18963,19009,19026,19060,19122,19154,19187,19236,19300,19363,19412,19474]
private def sixMenuStartsP7 : Array Nat := #[19507,19556,19623,19734,19826,19858,19893,19974,20071,20178,20212,20275,20325,20402,20434,20466,20502,20593,20609,20626,20658]
private def sixMenuStarts : Array (Array Nat) := #[sixMenuStartsP0,sixMenuStartsP1,sixMenuStartsP2,sixMenuStartsP3,sixMenuStartsP4,sixMenuStartsP5,sixMenuStartsP6,sixMenuStartsP7]
private def sixMenuWordsP0 : Array Nat := #[180,11,90,133,181,182,183,19,134,135,136,184,185,133,134,66,136,67,186,11,26,73,91,66,73,92,137,187,19,31,92,106,19,48,66,19,31,56,74,91,26,31,1,9,75,138,139,189,75,138,31,56,75,90,1,9,19,31,36,73,31,48,188,31]
private def sixMenuWordsP1 : Array Nat := #[31,67,31,137,139,26,190,0,0,19,48,191,107,93,192,193,37,94,194,195,199,0,32,33,0,48,110,151,2,17,140,141,2,142,196,197,198,92,93,107,143,32,142,32,144,145,2,17,0,66,67,66,68,92,96,148,202,203,13,19,95,97,149,0]
private def sixMenuWordsP2 : Array Nat := #[13,48,67,0,13,48,0,48,108,0,13,76,109,0,110,151,208,209,19,152,0,140,0,210,0,27,67,110,211,33,212,13,77,96,111,213,214,13,77,94,97,111,27,141,143,93,144,145,2,93,27,57,95,68,95,146,200,147,13,96,201,96,19,22]
private def sixMenuWordsP3 : Array Nat := #[68,146,204,108,13,97,108,150,147,150,205,206,207,37,48,111,13,67,13,148,33,0,33,19,113,0,33,97,2,33,2,17,32,215,13,19,33,57,112,13,19,33,112,0,57,216,217,0,112,218,13,77,32,33,57,76,76,113,152,219,0,33,76,109]
private def sixMenuWordsP4 : Array Nat := #[0,33,113,220,4,0,18,4,27,0,4,31,90,153,225,226,31,74,94,114,227,154,228,229,230,12,13,31,153,221,222,223,224,12,135,154,231,232,12,13,16,68,94,155,10,74,90,91,114,31,68,74,95,1,13,19,31,56,66,75,106,1,31,56]
private def sixMenuWordsP5 : Array Nat := #[75,19,56,91,10,12,15,49,74,149,155,233,114,56,106,56,234,235,13,15,19,73,68,73,156,20,45,115,20,20,44,45,78,116,78,236,3,10,18,20,21,11,21,98,0,3,5,11,3,5,10,18,3,7,45,78,20,23,38,50,78,11,20,45]
private def sixMenuWordsP6 : Array Nat := #[38,237,10,18,38,3,20,58,4,5,21,157,5,11,23,3,5,18,20,50,51,78,7,28,7,10,28,53,238,59,59,158,158,159,239,240,24,41,79,80,160,9,34,39,42,81,82,41,54,39,41,24,42,1,39,12,22,79,1,2,9,36,22,24]
private def sixMenuWordsP7 : Array Nat := #[29,36,25,28,79,160,9,29,1,9,25,43,83,1,9,10,12,16,28,79,12,15,16,99,1,2,12,49,1,9,10,22,25,84,16,40,16,30,43,27,40,69,1,60,69,241,242,61,14,62,45,115,44,119,6,51,102,11,7,24,80,161,54,39]
private def sixMenuWordsP8 : Array Nat := #[29,26,118,34,258,42,9,81,82,157,35,15,35,15,1,2,8,45,62,115,1,8,9,14,46,1,9,43,46,100,117,2,6,8,14,46,8,14,63,117,244,20,62,85,245,0,2,24,41,80,161,246,1,5,29,54,70,118,163,1,60,162,5,9]
private def sixMenuWordsP9 : Array Nat := #[34,39,42,81,82,2,17,30,101,5,30,24,41,80,1,29,54,70,118,163,6,11,44,102,6,164,7,165,250,8,166,251,2,35,3,6,164,6,8,119,166,167,6,8,119,167,44,116,44,168,116,168,252,253,103,5,11,5,169,47,11,26,120,169]
private def sixMenuWordsP10 : Array Nat := #[17,30,120,254,7,50,27,69,3,100,121,255,32,46,43,40,165,10,257,1,35,27,40,170,0,52,11,26,29,54,70,3,5,3,5,101,1,60,5,3,30,30,7,30,35,61,6,61,60,62,1,44,62,100,243,117,20,40,44,43,44,62,4,41]
private def sixMenuWordsP11 : Array Nat := #[54,4,39,41,247,101,162,4,5,34,70,101,2,248,249,4,24,42,4,29,42,1,4,39,34,70,29,42,51,102,45,51,102,51,120,6,32,61,6,46,61,256,27,44,25,55,3,173,122,123,8,18,21,98,6,8,259,8,50,38,23,1,71,7]
private def sixMenuWordsP12 : Array Nat := #[72,88,6,38,22,124,12,16,36,26,87,1,53,60,53,28,83,26,28,49,104,2,26,58,130,178,3,23,58,3,23,25,58,171,171,172,3,7,23,14,15,86,174,14,15,86,175,174,175,86,1,2,3,8,1,8,9,10,46,2,6,8,10,46]
private def sixMenuWordsP13 : Array Nat := #[8,10,15,0,12,16,22,124,5,12,34,36,87,2,18,21,1,11,21,98,1,34,0,3,5,18,1,2,17,22,2,124,0,10,15,25,28,0,1,9,25,43,83,1,10,16,5,10,15,25,28,10,17,24,2,5,15,17,30,49,2,28,87,5]
private def sixMenuWordsP14 : Array Nat := #[12,15,16,99,21,125,0,5,12,22,12,34,36,87,1,9,36,25,28,10,15,25,28,2,15,17,30,49,3,7,45,6,7,64,8,126,3,64,127,2,8,14,63,126,2,8,14,63,6,71,3,6,123,260,5,26,1,2,6,23,38,50,11,26]
private def sixMenuWordsP15 : Array Nat := #[45,123,5,7,11,50,5,38,1,6,11,103,2,6,17,55,103,11,26,261,8,55,1,6,8,55,103,176,262,1,6,11,47,52,55,64,105,263,122,6,122,172,105,176,6,47,6,7,52,64,8,47,2,6,55,177,6,58,23,52,3,52,2,3]
private def sixMenuWordsP16 : Array Nat := #[6,47,2,3,47,55,105,177,5,20,5,128,20,85,128,264,1,2,71,64,127,1,7,72,88,7,8,47,64,11,47,50,72,1,3,6,47,105,11,26,64,71,127,173,1,2,8,23,35,51,0,2,8,18,38,7,23,0,7,18,1,121,2,8]
private def sixMenuWordsP17 : Array Nat := #[46,65,1,8,9,14,35,46,0,8,14,18,10,14,6,10,14,2,14,32,57,65,126,2,6,8,14,65,129,265,57,129,8,32,6,7,32,1,8,14,63,1,8,32,1,14,32,57,63,86,1,8,1,14,63,65,86,129,2,6,8,14,18,8]
private def sixMenuWordsP18 : Array Nat := #[14,18,63,7,20,7,21,20,21,85,125,32,65,12,26,36,3,58,11,18,51,58,130,3,5,50,3,5,21,23,52,130,178,3,23,98,52,0,3,10,11,15,26,5,7,89,266,3,5,89,5,7,20,89,5,7,21,89,5,20,21,3,5,21]
private def sixMenuWordsP19 : Array Nat := #[128,5,12,3,5,12,1,3,20,85,1,2,4,5,12,21,49,1,4,9,10,22,25,4,84,4,104,4,5,16,21,40,4,5,16,21,30,43,3,5,18,23,50,51,60,0,2,0,2,8,35,0,14,65,0,8,14,35,65,179,267,3,7,6]
private def sixMenuWordsP20 : Array Nat := #[268,2,7,71,72,88,179,131,132,59,131,59,132]
private def sixMenuWords : Array (Array Nat) := #[sixMenuWordsP0,sixMenuWordsP1,sixMenuWordsP2,sixMenuWordsP3,sixMenuWordsP4,sixMenuWordsP5,sixMenuWordsP6,sixMenuWordsP7,sixMenuWordsP8,sixMenuWordsP9,sixMenuWordsP10,sixMenuWordsP11,sixMenuWordsP12,sixMenuWordsP13,sixMenuWordsP14,sixMenuWordsP15,sixMenuWordsP16,sixMenuWordsP17,sixMenuWordsP18,sixMenuWordsP19,sixMenuWordsP20]
private def sixMenuAtP0 : Array Nat := #[0,1,2,3,0,4,0,5,6,7,0,0,0,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,0,22,23,24,0,0,0,0,25,26,26,26,0,27,26,0,26,28,0,26,0,0,0,29,0,30,31,32,33,34,35,34,0,0,0,0]
private def sixMenuAtP1 : Array Nat := #[0,0,0,0,0,0,36,0,34,0,37,0,0,0,38,34,39,40,0,41,42,43,0,44,45,46,45,47,26,26,26,26,26,26,26,48,26,34,49,50,51,0,26,26,26,52,26,26,53,0,54,26,55,56,53,26,26,0,26,26,34,34,57,26]
private def sixMenuAtP2 : Array Nat := #[58,59,26,26,60,26,0,26,61,62,63,40,64,65,30,66,67,68,0,69,34,70,34,0,71,0,72,0,0,73,74,75,76,77,78,79,0,34,34,34,0,0,0,0,76,0,80,81,82,0,0,0,0,0,0,0,83,0,83,0,84,0,85,85]
private def sixMenuAtP3 : Array Nat := #[0,55,0,76,26,86,37,26,87,0,0,26,83,0,0,0,88,89,90,91,92,93,26,94,26,95,95,96,97,26,26,98,99,26,95,0,0,0,0,0,0,0,0,0,0,100,0,0,0,64,0,0,40,40,40,0,40,0,0,101,100,102,103,0]
private def sixMenuAtP4 : Array Nat := #[0,0,40,0,0,0,0,0,104,105,106,0,107,0,108,0,0,0,109,110,111,112,113,114,115,116,0,117,118,0,85,85,119,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP5 : Array Nat := #[26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,26,0,0,0,0,0,0,26,26,0,0,0,0,0,0,0,0,0,0,0,0,26,0,26,0,0,0,26,0,0,0,0,0,0,0,0]
private def sixMenuAtP6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,26,0,0,0,0,0,0,0,0]
private def sixMenuAtP7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,26,26,26,26,0,0,0,26,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,26,0,26,26,0,0,0,0,0,0,0,0,0,121,122,0,123,124,0,125,126,127,121,0,0,0,100,0,0,0,0,0,0,128,129,130,131,132,133,134,135,136,137,138,100,100,139,0,140,141,0,0,0,0]
private def sixMenuAtP9 : Array Nat := #[0,142,143,0,0,0,144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,145,0,0,0,146,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,147,148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP10 : Array Nat := #[0,149,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,150,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,151,0,0,0,0,0,0,0,0,0,0,149,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,152,153,0,154,155,156,157,0,158,159,160,161,162,163,164,165,166,167,168,169,170,171,0,165,0,0,0,0,0,100,100,100,0,0,0,172,0,0,0,0,0,0,173,0,0,0,0,0,0,0,0,64,0]
private def sixMenuAtP12 : Array Nat := #[0,0,100,174,100,0,0,0,175,0,0,0,0,0,0,0,0,0,0,0,176,177,0,0,178,0,0,0,0,0,0,179,0,0,0,0,0,0,0,180,181,182,183,0,184,0,185,186,187,188,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP13 : Array Nat := #[0,189,40,190,191,0,192,193,0,194,173,195,196,0,197,0,0,0,0,198,199,200,201,202,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,203,0,0,0,0,204,203,205,203,205,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,206,207,208,209,210,211,0,212,213,100,214,100,215,100,100,100,100,100,100,216,100,100,100,100,100,100,0,217,100,100,100,100,218,100,0,219,220,153,0,221,221,188,222,188,223,224,40,0,225,0,226,0,0]
private def sixMenuAtP15 : Array Nat := #[221,227,228,229,230,231,232,233,0,234,0,0,0,235,236,0,0,40,173,0,237,238,0,0,239,240,64,0,0,241,242,0,0,0,0,0,0,0,0,243,244,0,0,172,0,0,0,0,0,101,0,245,0,246,0,0,173,247,246,180,40,0,248,0]
private def sixMenuAtP16 : Array Nat := #[0,199,0,0,249,250,251,252,0,0,0,0,0,188,0,253,0,0,0,0,0,0,0,0,0,0,254,0,0,0,0,0,0,0,255,256,0,0,0,0,0,0,0,0,0,0,219,257,0,0,258,259,260,196,0,0,261,0,40,0,173,173,0,0]
private def sixMenuAtP17 : Array Nat := #[0,0,153,262,259,0,0,0,0,0,0,0,0,0,263,239,264,0,265,0,0,0,0,0,255,0,0,0,0,0,0,172,255,0,0,0,0,178,266,0,0,0,267,203,267,203,245,268,0,269,270,0,0,271,272,0,0,273,274,275,276,277,0,278]
private def sixMenuAtP18 : Array Nat := #[279,0,280,0,100,0,0,100,64,264,154,155,281,156,282,157,0,0,283,284,0,285,0,0,244,0,175,286,0,183,0,287,288,256,0,289,183,0,154,155,281,0,156,282,157,0,0,0,0,0,0,0,0,264,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP19 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,244,0,244,290,0,0,0,244,291,290,292,0,0,0,0,0,0,0,0,205,0,0,179,205,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP20 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,293,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,294,244,100,100,100,0,295,296,0,187,297,100]
private def sixMenuAtP21 : Array Nat := #[262,262,0,0,26,0,26,244,40,0,221,298,181,188,299,244,0,0,0,0,0,0,221,300,301,302,0,0,187,301,40,0,0,188,303,0,301,304,0,262,0,0,188,0,0,0,0,188,0,0,0,0,0,285,0,302,295,203,302,0,305,304,188,173]
private def sixMenuAtP22 : Array Nat := #[0,188,0,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP23 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,306,307,308,309,0,0,310,196,311,312,313,0,0,0,0,0,0,0,0,0,173,40,173,308,0,0,40,0,0,173,0,0,173,0,0,40,0,0,0,0,0,0,0]
private def sixMenuAtP24 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,194,189,0,0,0,0,0,0,0,0,0,314,252,0,252,0,0,0,0,199,199,249,315,0,169,0,309,0,252,252,199,0,0,173,0,0,0,0,0,0,0,0,0,316,0,0,239,252,264,317,0,318,0,0]
private def sixMenuAtP25 : Array Nat := #[319,0,320,244,244,0,0,0,0,0,0,0,321,0,0,0,0,244,0,0,262,0,0,0,322,0,0,0,0,313,0,244,0,0,0,0,0,0,0,0,0,0,250,301,0,205,0,0,0,0,0,0,0,244,323,324,325,326,0,0,327,328,329,0]
private def sixMenuAtP26 : Array Nat := #[330,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,331,332,333,334,335,336,337,338,131,159,339,340,341,342,160,17,343,162,344,26,164,345,47]
private def sixMenuAtP27 : Array Nat := #[346,347,348,262,349,350,351,352,353,354,355,339,341,0,160,356,162,163,164,0,357,347,358,349,166,244,359,360,361,0,362,363,364,244,0,221,0,221,0,221,365,0,221,0,0,366,367,368,369,370,0,0,140,371,372,40,40,173,373,374,375,376,377,235]
private def sixMenuAtP28 : Array Nat := #[239,291,378,379,380,381,382,383,0,0,384,385,386,0,387,173,388,389,390,391,392,393,394,395,0,396,237,397,398,399,400,401,402,0,0,0,101,403,404,405,406,173,407,40,408,409,410,411,101,199,412,413,209,414,415,294,0,416,417,294,0,418,0,0]
private def sixMenuAtP29 : Array Nat := #[0,0,0,419,420,421,0,422,423,422,424,425,426,427,428,0,173,429,0,0,0,0,0,0,0,0,353,257,0,430,259,0,355,341,431,432,0,0,433,40,40,434,262,435,173,173,436,0,0,0,0,0,0,0,160,356,162,163,164,0,437,257,199,0]
private def sixMenuAtP30 : Array Nat := #[0,0,26,438,0,0,0,439,347,358,24,244,259,239,0,0,0,440,259,0,166,0,441,0,442,442,0,0,0,0,0,443,444,0,0,428,188,0,0,0,445,0,427,446,0,0,447,448,0,449,0,450,100,100,451,100,452,100,453,454,455,167,0,168]
private def sixMenuAtP31 : Array Nat := #[169,0,318,170,171,140,456,457,458,459,460,167,174,0,168,169,0,318,170,171,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP32 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP33 : Array Nat := #[0,0,0,0,0,0,0,0,461,462,244,463,221,244,464,0,188,0,188,0,0,0,0,304,188,0,0,0,0,0,0,0,0,0,313,313,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,301,0,0,301,0,0,0,0]
private def sixMenuAtP34 : Array Nat := #[0,0,313,0,0,313,303,0,0,0,173,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP35 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP36 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,146,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP37 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP38 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP39 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP40 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP41 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP42 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,146,465,0,173,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP43 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,466,0,0,0,0,0,146]
private def sixMenuAtP44 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,173,0,173,0,0,0,0,0,0,0]
private def sixMenuAtP45 : Array Nat := #[467,465,468,466,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP46 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP47 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP48 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP49 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP50 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP51 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP52 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP53 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAt : Array (Array Nat) := #[sixMenuAtP0,sixMenuAtP1,sixMenuAtP2,sixMenuAtP3,sixMenuAtP4,sixMenuAtP5,sixMenuAtP6,sixMenuAtP7,sixMenuAtP8,sixMenuAtP9,sixMenuAtP10,sixMenuAtP11,sixMenuAtP12,sixMenuAtP13,sixMenuAtP14,sixMenuAtP15,sixMenuAtP16,sixMenuAtP17,sixMenuAtP18,sixMenuAtP19,sixMenuAtP20,sixMenuAtP21,sixMenuAtP22,sixMenuAtP23,sixMenuAtP24,sixMenuAtP25,sixMenuAtP26,sixMenuAtP27,sixMenuAtP28,sixMenuAtP29,sixMenuAtP30,sixMenuAtP31,sixMenuAtP32,sixMenuAtP33,sixMenuAtP34,sixMenuAtP35,sixMenuAtP36,sixMenuAtP37,sixMenuAtP38,sixMenuAtP39,sixMenuAtP40,sixMenuAtP41,sixMenuAtP42,sixMenuAtP43,sixMenuAtP44,sixMenuAtP45,sixMenuAtP46,sixMenuAtP47,sixMenuAtP48,sixMenuAtP49,sixMenuAtP50,sixMenuAtP51,sixMenuAtP52,sixMenuAtP53]
private def atSix (v : Array (Array Nat)) (i : Nat) : Nat := ((v[i/64]?).getD #[])[i%64]?.getD 0
private def sixOffset : Nat → Nat → Nat
  | 95, 5 => 0
  | 95, 6 => 2
  | 95, 7 => 14
  | 95, 8 => 31
  | 95, 9 => 34
  | 159, 5 => 35
  | 159, 6 => 37
  | 159, 7 => 70
  | 159, 8 => 177
  | 159, 9 => 227
  | 159, 10 => 233
  | 190, 6 => 234
  | 190, 7 => 237
  | 190, 8 => 255
  | 190, 9 => 263
  | 213, 5 => 264
  | 213, 6 => 273
  | 213, 7 => 285
  | 213, 8 => 290
  | 213, 9 => 291
  | 223, 7 => 292
  | 223, 8 => 318
  | 223, 9 => 423
  | 223, 10 => 503
  | 223, 11 => 526
  | 223, 12 => 531
  | 238, 5 => 532
  | 238, 6 => 533
  | 238, 7 => 543
  | 238, 8 => 572
  | 238, 9 => 583
  | 239, 7 => 584
  | 239, 8 => 587
  | 239, 9 => 622
  | 239, 10 => 698
  | 239, 11 => 712
  | 246, 5 => 713
  | 246, 6 => 715
  | 246, 7 => 723
  | 246, 8 => 737
  | 246, 9 => 740
  | 254, 6 => 741
  | 254, 7 => 742
  | 254, 8 => 784
  | 254, 9 => 1206
  | 254, 10 => 2004
  | 254, 11 => 2190
  | 254, 12 => 2208
  | 255, 8 => 2209
  | 255, 9 => 2212
  | 255, 10 => 2324
  | 255, 11 => 2884
  | 255, 12 => 3343
  | 255, 13 => 3444
  | 255, 14 => 3455
  | _, _ => 3456
private def inlineMenu (m k i : Nat) : List Nat :=
  let off := sixOffset m k
  if off < 3456 then
    let mnum := atSix sixMenuAt (off+i)
    let offsetCode := atSix sixMenuStarts mnum
    (List.range (offsetCode % 16)).map (fun j => atSix sixWords (atSix sixMenuWords (offsetCode / 16 + j)))
  else []

def nodeVerified (g : Forest) (k i : Nat) :=
  let raw := wiresOf g
  let (num,depth,cw,iw,pw,offw,lw,data) := g.levels k
  let (ops,bank,ws) := readNode g k i
  let values := ws.map Prod.fst
  let rules := (forestHints (g.levels k) raw.length i).filterMap (fun (a,b) => buildRule g ops depth bank a b)
  let ls := fun tag query => ((g.index k tag).bind (linkedSet g (k-1))).toList ++ closeSix (targetOf g) (k-1) (inlineMenu g.mask k i) query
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
  · intro tag query xs hx
    rcases List.mem_append.mp hx with old | extra
    · have e : ((g.index k tag).bind (linkedSet g (k-1)))=some xs := by simpa using old
      obtain ⟨pair,_,h⟩ := Option.bind_eq_some_iff.mp e
      exact linkedSet_sound g _ names (prior (by omega)) h
    · exact closeSix_sound extra g.mode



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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ xs ∈ c.2.2.2.2.2 tag query, ys=xs.map BitVec.toNat)
    (hi : i<c.2.2.1.length) (hj : j<c.2.2.1.length) (hij : i≠j) (h : linkAt fl (laneOf c) i j op ka kb=true) :
    (c.2.2.2.2.2 (keySet (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)) (choiceVal (movedChoice op (contextWire c i) (contextWire c j)) ::
      (delTwo c.2.2.1 (contextWire c i) (contextWire c j) ka kb).map Prod.fst)).any (sameWords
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
    obtain ⟨xs,hx,rfl⟩ := hfl t ys hf (choiceVal (movedChoice op a b) :: (delTwo c.2.2.1 a b ka kb).map Prod.fst)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ xs ∈ c.2.2.2.2.2 tag query, ys=xs.map BitVec.toNat)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat)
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
    (hfl : ∀ tag ys, fl tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat)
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
  let ls := fun tag query => ((g.index k tag).bind (linkedSet g (k-1))).toList ++ closeSix (targetOf g) (k-1) (inlineMenu g.mask k i) query
  (k,ws.length,ws,preCov g.mode ws,rules,ls)


theorem flOf_ok (g : Forest) (k i tag : Nat) (ys) (h : flOf g k tag=some ys) (query : List Sig) :
    ∃ xs ∈ (contextOf g k i).2.2.2.2.2 tag query, ys=xs.map BitVec.toNat := by
  suffices old : ∃ xs ∈ ((g.index k tag).bind (linkedSet g (k-1))).toList, ys=xs.map BitVec.toNat by
    obtain ⟨xs,mem,eq⟩ := old
    exact ⟨xs,List.mem_append_left _ mem,eq⟩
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
  have hfl : ∀ tag ys, flOf g k tag=some ys → ∀ query, ∃ zs ∈ xs[q].2.2.2.2.2 tag query, ys=zs.map BitVec.toNat := by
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

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.or,[0,1]⟩,⟨.or,[3,9]⟩,⟨.or,[2,6]⟩,⟨.or,[3,6]⟩,⟨.or,[4,6]⟩,⟨.or,[2,8]⟩,⟨.or,[4,8]⟩,⟨.or,[5,7]⟩,⟨.and,[16,10]⟩,⟨.and,[12,1]⟩,⟨.and,[14,13]⟩,⟨.and,[15,11]⟩,⟨.or,[17,18]⟩,⟨.or,[21,19]⟩,⟨.or,[22,20]⟩], 23⟩

theorem witnessMonotone : ∀ g ∈ smallCircuit.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [smallCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨Or.inl rfl,by decide⟩ | exact ⟨Or.inr rfl,by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 8 → Bool, smallCircuit.eval (List.ofFn x) = target x := by
  decide +kernel

theorem witnessSize : smallCircuit.gates.length = 16 := rfl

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
    (lower : Impossible true graph 14 sevenInputs.toFinset) (gates : List Gate) (o : Nat)
    (fit : ∀ g ∈ gates, (g.op=GateOp.and ∨ g.op=GateOp.or ∨ g.op=GateOp.not) ∧ g.inputs.length≤2)
    (correct : ∀ x : Fin 8 → Bool, (Circuit.mk gates o).eval (List.ofFn x)=target x) :
    ∃ (gs : List Gate) (out : Nat), (∀ g ∈ gs, (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) ∧
       gs.length≤gates.length ∧ ∀ x : Fin 8 → Bool, (Circuit.mk gs out).eval (List.ofFn x)=target x := by
  classical
  by_cases big : 16 ≤ gates.length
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low5 : Lower true (varsX 5) (graphGoal 5) 1 := by
  have q := @lower_count true (vars 5) (graphGoal 5) (proper_of _ (by decide +kernel)) (graphPairs 5 2) (by decide +kernel)
  exact q
def K5 := extendKnown [] 1 [(10,[16,50]),(34,[16,82,50,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V5 : Known true K5 := extend_ok (m:=5) baseKnown low5 (by decide +kernel)
def g21Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f])),(BitVec.ofNat 152 (word80 [0x492049204920492049,0x20492049204920492049]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7])),(BitVec.ofNat 152 (word80 [0x924092409240924092,0x40924092409240924092]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8])),(BitVec.ofNat 152 (word80 [0x248124812481248124,0x81248124812481248124]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g21C : List ColumnInfo := []
def g21A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g21D3 (j : Nat) := if j=0 then 0x7 else 0
def g21L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g21D3)
  | _ => emptyPacking
def g21I (_ _ : Nat) : Option (Nat × Nat) := none
def g21 : Forest := ⟨21,3,fun i => g21Y[i]?.getD (0,0),g21C,g21A,g21L,g21I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21P3_0 : block g21 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g21B3 : block g21 3 0 1=true := g21P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21T : checkedTables g21 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g21 0 0 0 = true)
  · exact (rfl : block g21 1 0 0 = true)
  · exact (rfl : block g21 2 0 0 = true)
  · exact g21B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g21G : graphValid g21 (boundsBefore K5) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low21 : Lower true (varsX 21) (graphGoal 21) 4 := lower_forest (g:=g21) (i:=0) (hints:=2) (before_sound K5 V5) g21G g21T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K21 := extendKnown K5 4 [(21,[]),(42,[16,50,84]),(69,[100,84]),(81,[66,50,99,83]),(84,[32,16,65,49,99,83]),(133,[116,84,101]),(138,[16,50,116,84,101]),(145,[66,50,115,83,101]),(148,[32,16,65,49,115,83,101]),(193,[98,50,116,83,84]),(194,[16,98,50,116,83,84]),(196,[32,16,97,49,116,83,84]),(208,[64,16,98,49,115,82,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) V5 low21 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6de3fff03fff1ffe6,0xde3fff03fff1ffe6de3f])),(BitVec.ofNat 152 (word80 [0x648490a2850240206,0x48490a28502402064849]))),((BitVec.ofNat 152 (word80 [0x19e9c0fffc07fe3f19,0xe9c0fffc07fe3f19e9c0])),(BitVec.ofNat 152 (word80 [0x50e8db2c3161408450,0xe8db2c3161408450e8db]))),((BitVec.ofNat 152 (word80 [0xece607fffff8003fec,0xe607fffff8003fece607])),(BitVec.ofNat 152 (word80 [0x8a7b6b04185892808,0xa7b6b04185892808a7b6]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8])),(BitVec.ofNat 152 (word80 [0x891524c08206003089,0x1524c082060030891524]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g39C : List ColumnInfo := []
def g39A : List (List Nat) := [[],[80,33]]
def g39D3 (j : Nat) := if j=0 then 0xf else 0
def g39L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g39D3)
  | _ => emptyPacking
def g39I (_ _ : Nat) : Option (Nat × Nat) := none
def g39 : Forest := ⟨39,3,fun i => g39Y[i]?.getD (0,0),g39C,g39A,g39L,g39I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39P3_0 : block g39 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g39B3 : block g39 3 0 1=true := g39P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39T : checkedTables g39 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g39 0 0 0 = true)
  · exact (rfl : block g39 1 0 0 = true)
  · exact (rfl : block g39 2 0 0 = true)
  · exact g39B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g39G : graphValid g39 (boundsBefore K21) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 4 := lower_forest (g:=g39) (i:=0) (hints:=82) (before_sound K21 V21) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K21 4 [(39,[]),(45,[80,33,49]),(57,[49,66]),(75,[16,50,101]),(78,[16,32,48,101]),(90,[96,49,66,16,81]),(102,[16,32,80,48,67,100]),(114,[16,64,82,48,50,99]),(166,[16,32,80,48,67,116,100]),(172,[48,33,81,65,116,100]),(178,[16,64,82,48,50,115,99]),(184,[48,65,82,114,98]),(232,[112,81,98,48,65,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V21 low39 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6e00e3f80fc7e3fcd,0xc01c7f01f8fc7f9b8038])),(BitVec.ofNat 152 (word80 [0x56e1b6d52a292480ad,0xc36daa545249015b86db]))),((BitVec.ofNat 152 (word80 [0xfdb871ffff007fc7fb,0x70e3fffe00ff8ff6e1c7])),(BitVec.ofNat 152 (word80 [0x858892460c3208110b,0x11248c18641022162249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfbb781ffffff8007f7,0x6f03ffffff000feede07])),(BitVec.ofNat 152 (word80 [0x23524983040312204,0x6a49306080624408d492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8])),(BitVec.ofNat 152 (word80 [0x249204080400400,0x4924081008008000924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := [(1,0,42,0,4)]
def g43A : List (List Nat) := [[],[49]]
def g43D4 (j : Nat) := if j=0 then 0x1f else 0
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
theorem g43G : graphValid g43 (boundsBefore K39) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=4149) (before_sound K39 V39) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K39 5 [(43,[]),(53,[80,33,67]),(71,[16,50,101]),(83,[16,67,101]),(86,[16,32,67,101]),(101,[80,33,99,67]),(106,[96,49,32,81,66]),(113,[80,65,33,99]),(135,[16,50,117,101]),(139,[117,101]),(141,[48,16,33,117,101]),(142,[32,117,101]),(147,[16,67,117,101]),(153,[48,16,33,66,117,101]),(154,[64,32,117,101]),(156,[48,33,16,65,117,101]),(165,[80,33,115,67,100]),(177,[80,65,33,115,99]),(201,[48,16,33,98,66,117]),(204,[48,33,16,97,65,117]),(225,[80,97,33,115,66,67]),(226,[80,97,32,115,66,65,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V39 low43 (by decide +kernel)
def g85Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff])),(BitVec.ofNat 152 (word80 [0x820404444444210408,0x8888888420810111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f])),(BitVec.ofNat 152 (word80 [0x40808888888420810,0x11111110841020222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0])),(BitVec.ofNat 152 (word80 [0x81011111110841020,0x22222221082040444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc03ffc003fffff80,0x7ff8007fffff00fff000])),(BitVec.ofNat 152 (word80 [0x102022222221082040,0x44444442104080888888]))),(0x0,0x0),(0x0,0x0)]
def g85C : List ColumnInfo := [(1,0,84,0,4),(4,0,81,0,4),(16,0,69,0,4),(64,0,21,0,4)]
def g85A : List (List Nat) := [[],[100],[66],[66,98],[98,66],[98],[32],[32,100],[32,64],[32,64,96],[32,96,64],[32,96],[64,32],[64,32,98],[64],[64,96],[64,98],[64,98,32],[96,32,66],[96,32],[96,64],[96],[96,66,32],[96,66]]
def g85D3 := limbs80 #[#[0x23ea6a1221e12148110,0x8028]]
def g85D4 := limbs80 #[#[0x2fd0910bd42443e48110,0x609085870]]
def g85H4 (j : Nat) := if j=0 then 0xe8 else 0
def g85D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g85H5 := limbs80 #[#[0x2e0000046b0c004,0x69584007236]]
def g85D6 (j : Nat) := if j=0 then 0x3904f else 0
def g85H6 := limbs80 #[#[0x681d00082002442a,0x3c000]]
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
theorem g85P3_0 : block g85 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B3 : block g85 3 0 2=true := g85P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P4_0 : block g85 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B4 : block g85 4 0 3=true := g85P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P5_0 : block g85 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B5 : block g85 5 0 1=true := g85P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85P6_0 : block g85 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g85B6 : block g85 6 0 1=true := g85P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85T : checkedTables g85 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g85 0 0 0 = true)
  · exact (rfl : block g85 1 0 0 = true)
  · exact (rfl : block g85 2 0 0 = true)
  · exact g85B3
  · exact g85B4
  · exact g85B5
  · exact g85B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g85G : graphValid g85 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 7 := lower_forest (g:=g85) (i:=0) (hints:=2) (before_sound K43 V43) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K43 7 [(85,[]),(149,[118]),(197,[100,84,117]),(209,[66,50,99,83,117]),(212,[32,16,65,49,99,83,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V43 low85 (by decide +kernel)
def g170Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf3e58e3ffc1ffcff3e,0x58e3ffc1ffcff3e58e3f])),(BitVec.ofNat 152 (word80 [0x200012490842080200,0x1249084208020001249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfcfa71c7ffe0ff3fcf,0xa71c7ffe0ff3fcfa71c7])),(BitVec.ofNat 152 (word80 [0x400024921084100400,0x2492108410040002492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff0e81f8ffff003ff0,0xe81f8ffff003ff0e81f8])),(BitVec.ofNat 152 (word80 [0x804ec924a108a2a804,0xec924a108a2a804ec924]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x19fe00ffffffc001,0x9fe00ffffffc0019fe00])),(BitVec.ofNat 152 (word80 [0xa99c924c210c030a9,0x9c924c210c030a99c924]))),(0x0,0x0)]
def g170C : List ColumnInfo := [(32,0,138,0,4)]
def g170A : List (List Nat) := [[],[117],[49],[49,117]]
def g170D4 (j : Nat) := if j=0 then 0x1f else 0
def g170L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g170D4)
  | _ => emptyPacking
def g170I (_ _ : Nat) : Option (Nat × Nat) := none
def g170 : Forest := ⟨170,4,fun i => g170Y[i]?.getD (0,0),g170C,g170A,g170L,g170I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g170P4_0 : block g170 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g170B4 : block g170 4 0 1=true := g170P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g170T : checkedTables g170 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g170 0 0 0 = true)
  · exact (rfl : block g170 1 0 0 = true)
  · exact (rfl : block g170 2 0 0 = true)
  · exact (rfl : block g170 3 0 0 = true)
  · exact g170B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g170G : graphValid g170 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low170 : Lower true (varsX 170) (graphGoal 170) 5 := lower_forest (g:=g170) (i:=0) (hints:=269488176) (before_sound K85 V85) g170G g170T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K170 := extendKnown K85 5 [(170,[]),(195,[32,97,48,112,80,81]),(202,[115,83,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V170 : Known true K170 := extend_ok (m:=170) V85 low170 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc00fff0ffffffc00ff,0xfff0fffeea3a5303f03f])),(BitVec.ofNat 152 (word80 [0x84a08a210802284a02,0x80220882200a53145145]))),((BitVec.ofNat 152 (word80 [0xfff0000ffc3fffff00,0x3fffffc009adfd000fc0])),(BitVec.ofNat 152 (word80 [0xc42c405090b10c4b,0x11404108092d994d34d3]))),((BitVec.ofNat 152 (word80 [0xfffffff0003fffffff,0xc000fffd77e88afc003f])),(BitVec.ofNat 152 (word80 [0x90130026104c0100c,0x584120152a08828a28a]))),((BitVec.ofNat 152 (word80 [0x3fffffff,0xffff00012697f4000fc0])),(BitVec.ofNat 152 (word80 [0x2e09c08b8227026090,0x26009c11269264b2cb2c]))),((BitVec.ofNat 152 (word80 [0xffffffffffc0000000,0x39d530dfff000])),(BitVec.ofNat 152 (word80 [0x300e000c00380380e0,0x3808e0208d5104c30c30]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g31C : List ColumnInfo := [(0,2,21,8,5)]
def g31A : List (List Nat) := [[],[66],[49],[49,66],[32],[32,64],[32,49],[32,49,64],[64,32],[64],[64,49,32],[64,49]]
def g31D5 (j : Nat) := if j=0 then 0x3f else 0
def g31L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g31D5)
  | _ => emptyPacking
def g31I (_ _ : Nat) : Option (Nat × Nat) := none
def g31 : Forest := ⟨31,5,fun i => g31Y[i]?.getD (0,0),g31C,g31A,g31L,g31I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g31P5_0 : block g31 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g31B5 : block g31 5 0 1=true := g31P5_0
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
theorem g31G : graphValid g31 (boundsBefore K170) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 6 := lower_forest (g:=g31) (i:=0) (hints:=4146) (before_sound K170 V170) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K170 6 [(31,[]),(62,[16,32,48,64,80]),(124,[32,49,64,81,96,16])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V170 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc01ffffe1fffc01f,0xfff87fffe4d2a4007c1f])),(BitVec.ofNat 152 (word80 [0x228944508440228940,0xa01108826012a45294a5]))),((BitVec.ofNat 152 (word80 [0xffffe007ffe1ffffe0,0xfffffc03359f20f83e0])),(BitVec.ofNat 152 (word80 [0xb01816028040b0182,0xc0a00108205932318c63]))),((BitVec.ofNat 152 (word80 [0xfffffff80001ffffff,0xf0007ffccfd11c00001f])),(BitVec.ofNat 152 (word80 [0x4c12098530894c2213,0xac252008fc119ad6b5a]))),((BitVec.ofNat 152 (word80 [0x1ffffff,0xffff80004d2fe9f003e0])),(BitVec.ofNat 152 (word80 [0x701c0e01c110700c04,0x3001c104506c8c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffe000000,0x33aa61bfffc00])),(BitVec.ofNat 152 (word80 [0x802010060001803018,0xc0460211aa001084210]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(0,4,42,1,5),(4,0,43,0,5),(1,4,42,0,4),(2,0,45,0,4),(8,0,39,0,4)]
def g47A : List (List Nat) := [[],[49]]
def g47D4 (j : Nat) := if j=0 then 0x57d4d41 else 0
def g47D5 := limbs80 #[#[0x260d140ff41fd41fd31,0x2012]]
def g47H5 (j : Nat) := if j=0 then 0x0 else 0
def g47D6 (j : Nat) := if j=0 then 0x18d09f else 0
def g47H6 := limbs80 #[#[0x8c000000000500,0x1880000000000000000,0x1000000003d000000000]]
def g47L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g47D4)
  | 5 => (3,1,3,0,0,5,0,g47D5)
  | 6 => (1,0,3,0,0,0,0,g47D6)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g47H5
  | 6 => lookupWord 1 43 0 7 2 1 g47H6
  | _ => fun _ => none
def g47 : Forest := ⟨47,6,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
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
theorem g47P5_0 : block g47 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 3=true := g47P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 1=true := g47P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47T : checkedTables g47 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g47 0 0 0 = true)
  · exact (rfl : block g47 1 0 0 = true)
  · exact (rfl : block g47 2 0 0 = true)
  · exact (rfl : block g47 3 0 0 = true)
  · exact g47B4
  · exact g47B5
  · exact g47B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47G : graphValid g47 (boundsBefore K31) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low47 : Lower true (varsX 47) (graphGoal 47) 7 := lower_forest (g:=g47) (i:=0) (hints:=4146) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 7 [(47,[]),(55,[80,33,67]),(59,[66]),(61,[80,33,49,65]),(79,[16,50,101]),(91,[16,50,66,101]),(94,[16,32,48,64,101]),(109,[80,33,49,97,65]),(110,[96,49,81,64]),(118,[16,32,80,67,48,99]),(121,[80,65,50,98]),(122,[96,49,66,81,32]),(182,[16,32,80,67,48,115,99]),(188,[48,33,81,64,113,97]),(236,[48,33,81,96,64,113,65]),(248,[48,65,82,96,16,114])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g87Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,0x7fc7ffffd3b94000f0ff])),(BitVec.ofNat 152 (word80 [0x1440a0a05101100285,0x2902008418941111111]))),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,0x8007f1fc231ee00f0000])),(BitVec.ofNat 152 (word80 [0x588ac4c5622a012b06,0x2b214491231ee7777777]))),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xfff801ff9c1f30f00f0f])),(BitVec.ofNat 152 (word80 [0x61030101800c220c08,0xc0188201c1602222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06060430443010,0x300200c20260b4444444]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,0x40040100000008888888]))),(0x0,0x0),(0x0,0x0)]
def g87C : List ColumnInfo := [(2,0,85,0,7)]
def g87A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g87D7 (j : Nat) := if j=0 then 0x3f else 0
def g87L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g87D7)
  | _ => emptyPacking
def g87I (_ _ : Nat) : Option (Nat × Nat) := none
def g87 : Forest := ⟨87,7,fun i => g87Y[i]?.getD (0,0),g87C,g87A,g87L,g87I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87P7_0 : block g87 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g87B7 : block g87 7 0 1=true := g87P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87T : checkedTables g87 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g87 0 0 0 = true)
  · exact (rfl : block g87 1 0 0 = true)
  · exact (rfl : block g87 2 0 0 = true)
  · exact (rfl : block g87 3 0 0 = true)
  · exact (rfl : block g87 4 0 0 = true)
  · exact (rfl : block g87 5 0 0 = true)
  · exact (rfl : block g87 6 0 0 = true)
  · exact g87B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g87G : graphValid g87 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low87 : Lower true (varsX 87) (graphGoal 87) 8 := lower_forest (g:=g87) (i:=0) (hints:=98) (before_sound K47 V47) g87G g87T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K87 := extendKnown K47 8 [(87,[]),(117,[32,81,64,49,96]),(151,[118]),(157,[49,118]),(205,[49,100,84,117]),(217,[49,66,98,82,117]),(220,[32,49,64,16,97,81,117]),(229,[32,81,96,49,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V87 : Known true K87 := extend_ok (m:=87) V47 low87 (by decide +kernel)
def g103Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff007fe1ff0fffc03f,0xfff0fffff95e0200f0ff])),(BitVec.ofNat 152 (word80 [0xa0501440220028281,0x40220020980602111111]))),((BitVec.ofNat 152 (word80 [0xffff8001fff0ffffc0,0x1fff0ff01c35b90f0f00])),(BitVec.ofNat 152 (word80 [0x2c06058814020b0305,0x81402042183511333333]))),((BitVec.ofNat 152 (word80 [0xfffffffe0000ffffff,0xe0000fff23b566f0000f])),(BitVec.ofNat 152 (word80 [0xb028160058442c0406,0x5844280213164666666]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff,0xfffff000134bf8000ff0])),(BitVec.ofNat 152 (word80 [0xc0b058116088b02828,0x16000b040348e8cccccc]))),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc060018000c03030,0x18088c08468880888888]))),(0x0,0x0),(0x0,0x0)]
def g103C : List ColumnInfo := [(2,0,101,0,5)]
def g103A : List (List Nat) := [[],[96,81]]
def g103D5 (j : Nat) := if j=0 then 0x3f else 0
def g103L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g103D5)
  | _ => emptyPacking
def g103I (_ _ : Nat) : Option (Nat × Nat) := none
def g103 : Forest := ⟨103,5,fun i => g103Y[i]?.getD (0,0),g103C,g103A,g103L,g103I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103P5_0 : block g103 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g103B5 : block g103 5 0 1=true := g103P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103T : checkedTables g103 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g103 0 0 0 = true)
  · exact (rfl : block g103 1 0 0 = true)
  · exact (rfl : block g103 2 0 0 = true)
  · exact (rfl : block g103 3 0 0 = true)
  · exact (rfl : block g103 4 0 0 = true)
  · exact g103B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g103G : graphValid g103 (boundsBefore K87) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low103 : Lower true (varsX 103) (graphGoal 103) 6 := lower_forest (g:=g103) (i:=0) (hints:=82) (before_sound K87 V87) g103G g103T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K103 := extendKnown K87 6 [(103,[]),(107,[16,50,101]),(167,[118]),(173,[49,118]),(185,[49,66,118]),(233,[49,98,66,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V87 low103 (by decide +kernel)
def g143Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc01ff87fc3fff00,0xffff1ffed2e680007c1f])),(BitVec.ofNat 152 (word80 [0x222894451108808a4a,0xa02444252268a5294a5]))),((BitVec.ofNat 152 (word80 [0xffffe0007ffc3ffff,0xffffe11773400f83e0])),(BitVec.ofNat 152 (word80 [0x40b018162050082c0c,0x2c140089146346318c63]))),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,0xff001ffce8f541f0001f])),(BitVec.ofNat 152 (word80 [0x84c120980261113010,0x30588900a8d154a5294a]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,0xffffe0005f98fe0003e0])),(BitVec.ofNat 152 (word80 [0x701c0e0438221c060,0x40600e104b9898c6318c]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80201000400020080,0x80801000000021084210]))),(0x0,0x0)]
def g143C : List ColumnInfo := [(1,0,142,0,5),(2,0,141,0,5),(4,0,139,0,5),(8,0,135,0,5),(5,0,138,0,4),(10,0,133,0,4)]
def g143A : List (List Nat) := [[],[49],[16,50],[16,32,48],[32],[32,49],[48,16,33],[48,33]]
def g143D4 := limbs80 #[#[0x9bd89544426d6215110,0x31825f635474]]
def g143D5 := limbs80 #[#[0x7c54443f280885bd4940,0xfea8885f95110beaa221,0xbd4940bfa8a81fb40502,0xcc8d018160c02faa3a07,0x882188201141080d176b,0xc110204810001]]
def g143H5 := limbs80 #[#[0x780000614900,0xa200000000000000]]
def g143D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x3140cc503]]
def g143H6 := limbs80 #[#[0x370ed7a1804d2542820a,0x21441350a110147f479,0x822990000]]
def g143D7 (j : Nat) := if j=0 then 0x1605f else 0
def g143H7 := limbs80 #[#[0x62000012a000003,0xc9132c006e4b400e165,0xe000000000000,0x12261]]
def g143L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g143D4)
  | 5 => (10,2,3,0,0,7,0,g143D5)
  | 6 => (3,1,3,0,0,6,0,g143D6)
  | 7 => (1,0,3,0,0,0,0,g143D7)
  | _ => emptyPacking
def g143I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 19 0 8 2 2 g143H5
  | 6 => lookupWord 4 19 4 10 4 2 g143H6
  | 7 => lookupWord 3 31 2 9 2 3 g143H7
  | _ => fun _ => none
def g143 : Forest := ⟨143,7,fun i => g143Y[i]?.getD (0,0),g143C,g143A,g143L,g143I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143P4_0 : block g143 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g143B4 : block g143 4 0 3=true := g143P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143P5_0 : block g143 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143P5_1 : block g143 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g143B5 : block g143 5 0 10=true := (@block_merge g143 5 0 1 9 g143P5_0 g143P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143P6_0 : block g143 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g143B6 : block g143 6 0 3=true := g143P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143P7_0 : block g143 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g143B7 : block g143 7 0 1=true := g143P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143T : checkedTables g143 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g143 0 0 0 = true)
  · exact (rfl : block g143 1 0 0 = true)
  · exact (rfl : block g143 2 0 0 = true)
  · exact (rfl : block g143 3 0 0 = true)
  · exact g143B4
  · exact g143B5
  · exact g143B6
  · exact g143B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g143G : graphValid g143 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low143 : Lower true (varsX 143) (graphGoal 143) 8 := lower_forest (g:=g143) (i:=0) (hints:=4146) (before_sound K103 V103) g143G g143T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K143 := extendKnown K103 8 [(143,[]),(155,[66]),(158,[16,32,48,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V143 : Known true K143 := extend_ok (m:=143) V103 low143 (by decide +kernel)
def g171Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffc01fe1fe1fff007,0xf87f87ff0d85e0a07038])),(BitVec.ofNat 152 (word80 [0x50a85414424402a150,0x510910022981e08db6db]))),((BitVec.ofNat 152 (word80 [0x7fffe001ffe1ffff8,0x7ff87ff3c94d4381c7])),(BitVec.ofNat 152 (word80 [0x60301818808040c060,0x6202010401804d049249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7ffffffe0001fffff,0xff80007ff233d69c0e07])),(BitVec.ofNat 152 (word80 [0x80c060200308830180,0x800c2208021380892492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf800000000001fffff,0xffffff80013c2ae00ff8])),(BitVec.ofNat 152 (word80 [0x50281411411140a05,0x500050402c02724924]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffe00000,0xce2917ff000])),(BitVec.ofNat 152 (word80 [0x60301801800180c06,0x4604460846010724924]))),(0x0,0x0)]
def g171C : List ColumnInfo := [(1,0,170,0,5)]
def g171A : List (List Nat) := [[],[117],[49],[49,117]]
def g171D5 (j : Nat) := if j=0 then 0x3f else 0
def g171L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g171D5)
  | _ => emptyPacking
def g171I (_ _ : Nat) : Option (Nat × Nat) := none
def g171 : Forest := ⟨171,5,fun i => g171Y[i]?.getD (0,0),g171C,g171A,g171L,g171I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171P5_0 : block g171 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g171B5 : block g171 5 0 1=true := g171P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171T : checkedTables g171 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g171 0 0 0 = true)
  · exact (rfl : block g171 1 0 0 = true)
  · exact (rfl : block g171 2 0 0 = true)
  · exact (rfl : block g171 3 0 0 = true)
  · exact (rfl : block g171 4 0 0 = true)
  · exact g171B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g171G : graphValid g171 (boundsBefore K143) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low171 : Lower true (varsX 171) (graphGoal 171) 6 := lower_forest (g:=g171) (i:=0) (hints:=4149) (before_sound K143 V143) g171G g171T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K171 := extendKnown K143 6 [(171,[]),(227,[80,97,115,67,65])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V171 : Known true K171 := extend_ok (m:=171) V143 low171 (by decide +kernel)
def g174Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff007fe1ff0fffc03f,0xf0ffffffe85e1a00f0ff])),(BitVec.ofNat 152 (word80 [0xa0501440220028280,0xa2020020880612111111]))),((BitVec.ofNat 152 (word80 [0xffff8001fff0ffffc0,0xff0ff00c35f90f0000])),(BitVec.ofNat 152 (word80 [0xac26158854022b030a,0xc41422420835b9777777]))),((BitVec.ofNat 152 (word80 [0xfffffffe0000ffffff,0xff000fff33b526f00f0f])),(BitVec.ofNat 152 (word80 [0x3008060018440c0403,0x184080303104222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff,0xfffff000134bf8000ff0])),(BitVec.ofNat 152 (word80 [0xc0b058116088b0282c,0xa00b040348e8cccccc]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc060018000c03030,0x8c08c08468840888888]))),(0x0,0x0)]
def g174C : List ColumnInfo := [(0,4,42,128,5),(4,0,170,0,5),(32,0,142,0,5),(2,0,172,0,4),(8,0,166,0,4),(128,4,42,0,4)]
def g174A : List (List Nat) := [[],[49]]
def g174D4 (j : Nat) := if j=0 then 0x57d4d20 else 0
def g174D5 (j : Nat) := if j=0 then 0xc8404fd20 else 0
def g174H5 (j : Nat) := if j=0 then 0xe else 0
def g174D6 (j : Nat) := if j=0 then 0x232a8bf else 0
def g174H6 (j : Nat) := if j=0 then 0x1 else 0
def g174L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g174D4)
  | 5 => (1,1,3,0,0,0,0,g174D5)
  | 6 => (1,0,3,0,0,0,0,g174D6)
  | _ => emptyPacking
def g174I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g174H5
  | 6 => lookupWord 1 2 0 4 0 0 g174H6
  | _ => fun _ => none
def g174 : Forest := ⟨174,6,fun i => g174Y[i]?.getD (0,0),g174C,g174A,g174L,g174I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174P4_0 : block g174 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g174B4 : block g174 4 0 1=true := g174P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174P5_0 : block g174 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g174B5 : block g174 5 0 1=true := g174P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174P6_0 : block g174 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g174B6 : block g174 6 0 1=true := g174P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174T : checkedTables g174 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g174 0 0 0 = true)
  · exact (rfl : block g174 1 0 0 = true)
  · exact (rfl : block g174 2 0 0 = true)
  · exact (rfl : block g174 3 0 0 = true)
  · exact g174B4
  · exact g174B5
  · exact g174B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g174G : graphValid g174 (boundsBefore K171) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low174 : Lower true (varsX 174) (graphGoal 174) 7 := lower_forest (g:=g174) (i:=0) (hints:=269489968) (before_sound K171 V171) g174G g174T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K174 := extendKnown K171 7 [(174,[]),(186,[66]),(230,[97,82,115,67,65]),(242,[97,82,115,66,49])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V174 : Known true K174 := extend_ok (m:=174) V171 low174 (by decide +kernel)
def g199Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff0ff01fe3f8ffe0,0x3fc7f1ffd675000f00ff])),(BitVec.ofNat 152 (word80 [0xa0a20a14148120142,0x82902402163411111111]))),((BitVec.ofNat 152 (word80 [0xff000fffe003ff1fff,0xc007fe3f317a00f00f00])),(BitVec.ofNat 152 (word80 [0x2c2c42c18590a04583,0xb214084b17a33333333]))),((BitVec.ofNat 152 (word80 [0xffffffc001fff,0xfff8003fede10f00f00f])),(BitVec.ofNat 152 (word80 [0x303083020600c48604,0xc01890829c122222222]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffff0000000001fff,0xffffffc01388f000fff0])),(BitVec.ofNat 152 (word80 [0x404004040801000808,0x10020010000044444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffe000,0x2816ffff0000])),(BitVec.ofNat 152 (word80 [0x808008081002001010,0x20040020000088888888]))),(0x0,0x0)]
def g199C : List ColumnInfo := [(2,0,197,0,7)]
def g199A : List (List Nat) := [[],[118],[32],[32,118]]
def g199D7 (j : Nat) := if j=0 then 0x3f else 0
def g199L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g199D7)
  | _ => emptyPacking
def g199I (_ _ : Nat) : Option (Nat × Nat) := none
def g199 : Forest := ⟨199,7,fun i => g199Y[i]?.getD (0,0),g199C,g199A,g199L,g199I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g199P7_0 : block g199 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g199B7 : block g199 7 0 1=true := g199P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g199T : checkedTables g199 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g199 0 0 0 = true)
  · exact (rfl : block g199 1 0 0 = true)
  · exact (rfl : block g199 2 0 0 = true)
  · exact (rfl : block g199 3 0 0 = true)
  · exact (rfl : block g199 4 0 0 = true)
  · exact (rfl : block g199 5 0 0 = true)
  · exact (rfl : block g199 6 0 0 = true)
  · exact g199B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g199G : graphValid g199 (boundsBefore K174) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low199 : Lower true (varsX 199) (graphGoal 199) 8 := lower_forest (g:=g199) (i:=0) (hints:=98) (before_sound K174 V174) g199G g199T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K199 := extendKnown K174 8 [(199,[]),(211,[66,50]),(214,[32,64,48])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V199 : Known true K199 := extend_ok (m:=199) V174 low199 (by decide +kernel)
def g203Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff007f87f87ffc0,0x3fff8ffc48be5000f0f0])),(BitVec.ofNat 152 (word80 [0x5442a1505109100a8a,0x85092009489a53333333]))),((BitVec.ofNat 152 (word80 [0x1ffff8007ff87fff,0xc07ff1ffbb19600f0f0f])),(BitVec.ofNat 152 (word80 [0x1880c0606202010303,0x6020410290941111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xff8001ff941fb0f0000f])),(BitVec.ofNat 152 (word80 [0x610b0582802c222c0c,0x82c48a01416b6666666]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06030430443010,0x103000c20264a4444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008040040004020,0x20400100000008888888]))),(0x0,0x0)]
def g203C : List ColumnInfo := [(1,0,202,0,5),(2,0,201,0,5),(8,0,195,0,5),(64,0,139,0,5)]
def g203A : List (List Nat) := [[],[48,97]]
def g203D6 (j : Nat) := if j=0 then 0x4689f else 0
def g203L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g203D6)
  | _ => emptyPacking
def g203I (_ _ : Nat) : Option (Nat × Nat) := none
def g203 : Forest := ⟨203,6,fun i => g203Y[i]?.getD (0,0),g203C,g203A,g203L,g203I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g203P6_0 : block g203 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g203B6 : block g203 6 0 1=true := g203P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g203T : checkedTables g203 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g203 0 0 0 = true)
  · exact (rfl : block g203 1 0 0 = true)
  · exact (rfl : block g203 2 0 0 = true)
  · exact (rfl : block g203 3 0 0 = true)
  · exact (rfl : block g203 4 0 0 = true)
  · exact (rfl : block g203 5 0 0 = true)
  · exact g203B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g203G : graphValid g203 (boundsBefore K199) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low203 : Lower true (varsX 203) (graphGoal 203) 7 := lower_forest (g:=g203) (i:=0) (hints:=4150) (before_sound K199 V199) g203G g203T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K203 := extendKnown K199 7 [(203,[]),(206,[32]),(218,[48,97,32,66]),(234,[80,113,32,99,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V203 : Known true K203 := extend_ok (m:=203) V199 low203 (by decide +kernel)
def g213Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc0fc0fc0fdf81fbf7f,0x3f7efec0007c00f83ff])),(BitVec.ofNat 152 (word80 [0x820820820810410202,0x8204040210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff000fff01ffe03fbf,0xfc07f7f400f801f07c1f])),(BitVec.ofNat 152 (word80 [0x41041041020820404,0x10408080421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffff00001ffffc03f,0xfff807f81f003e007fe0])),(BitVec.ofNat 152 (word80 [0x82082082041040808,0x20810100842108421084]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffe0000003f,0xfffff803e0003fff8000])),(BitVec.ofNat 152 (word80 [0x104104104082081010,0x41020201084210842108]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffffc0,0x3ffffc0000000])),(BitVec.ofNat 152 (word80 [0x208208208104102020,0x82040402108421084210]))),(0x0,0x0)]
def g213C : List ColumnInfo := [(1,0,212,0,7),(4,0,209,0,7),(16,0,197,0,7),(64,0,149,0,7),(128,0,85,0,7),(5,0,208,0,4),(17,0,196,0,4),(20,0,193,0,4),(65,0,148,0,4),(68,0,145,0,4),(80,0,133,0,4)]
def g213A : List (List Nat) := [[],[118],[100],[100,116],[116,100],[116],[66],[66,118],[66,98],[66,98,114],[66,114,98],[66,114],[98,66],[98,66,116],[98],[98,114],[98,116],[98,116,66],[114,66,100],[114,66],[114,98],[114],[114,100,66],[114,100],[32],[32,118],[32,100],[32,100,116],[32,116,100],[32,116],[32,64],[32,64,118],[32,64,96],[32,64,96,112],[32,64,112,96],[32,64,112],[32,96,64],[32,96,64,116],[32,96],[32,96,112],[32,96,116],[32,96,116,64],[32,112,64,100],[32,112,64],[32,112,96],[32,112],[32,112,100,64],[32,112,100],[64,32],[64,32,118],[64,32,98],[64,32,98,114],[64,32,114,98],[64,32,114],[64],[64,118],[64,96],[64,96,112],[64,112,96],[64,112],[64,98],[64,98,114],[64,98,32],[64,98,32,112],[64,98,112,32],[64,98,112],[64,114,98],[64,114],[64,114,32,96],[64,114,32],[64,114,96],[64,114,96,32],[96,32,66],[96,32,66,116],[96,32],[96,32,114],[96,32,116],[96,32,116,66],[96,64],[96,64,116],[96],[96,112],[96,116],[96,116,64],[96,66,32],[96,66,32,114],[96,66],[96,66,112],[96,66,114],[96,66,114,32],[96,114,64,66],[96,114,64],[96,114,66],[96,114,66,64],[96,114],[96,114,32],[112,32,66,100],[112,32,66],[112,32,98],[112,32],[112,32,100,66],[112,32,100],[112,64,100],[112,64],[112,96],[112],[112,100,64],[112,100],[112,66,32,98],[112,66,32],[112,66,96],[112,66],[112,66,98,32],[112,66,98],[112,98,64],[112,98,64,66],[112,98,66,64],[112,98,66],[112,98,32],[112,98]]
def g213D5 := limbs80 #[#[0xa4290221d854d2148110,0x4887c1324c520443b1a9,0x850d214811087ee8b2a6,0xc520443f0a9a4290221f,0x10fc2e498a40887e1424,0x7a2a0b801bc585604c9,0x80573921600e26e2d90,0xa090605101c19cc14409,0x81440706057381801800,0x21200c241d0030024204,0xd2]]
def g213D6 := limbs80 #[#[0xfc4c520443e12148110,0x10ded4d2044379534811,0x9109fd8d524427d654c9,0x8110fe50d204427d63d4,0x54910fe58132443f9534,0x806e00bfd8d524437d53,0xae6ae34f93411b6b2481,0xd20a2870d03a7324147d,0x14412202b3c348612199,0x662d3a58700414333a4,0x82c115984a4144e94b0e,0x141b08a244120a233841,0x7c019989809d20c452]]
def g213H6 := limbs80 #[#[0x41,0xa7871a70000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1c04000000000000,0x0,0x9e7,0x0,0x0,0x0,0x0,0x1c00000000000000,0x0,0xb7d40000000000,0x18070000df100000000,0x0,0xe7180000000000000,0x8c994710000,0xd182c10000000000000,0x29f,0x0,0x140500000000,0x0,0x0,0x20e00001c110000,0x2698000000000001940],#[0x18080000000000000,0x36470000000,0x24150,0x0,0x1403000,0x0,0x1470000000000000,0x806900400,0xde56c9c000,0xd18400000000000,0x0,0x0,0x751f2000000000000000,0x20,0x9e0830000,0x2402,0x0,0x34600]]
def g213D7 := limbs80 #[#[0x7f52442faa4887e48110,0x3015007f54910fe99221,0x94301030ba6694235a3f,0xa5011a6690a20e30ba66,0x38da6690a3c8a142a70,0x4]]
def g213H7 := limbs80 #[#[0x21c31549311689200d,0xe723c02d822438e00000,0xec8800050073087,0x1047d3c40003424000,0x8685a0580,0x850e4e06880049a20000,0x3080000000230443c306,0xc06c00011c2331200280,0x2e4820002831000010e3,0x4ad4900312050800804,0x20238018000e04600000,0x900d6012014580b0001,0x58110001301cde4800,0x2056cd18000a3c290a40,0x5350000040980000000,0x160633025128a439800,0xd61f0]]
def g213D8 (j : Nat) := if j=0 then 0x2d2720806fd10 else 0
def g213H8 := limbs80 #[#[0x50403,0xc0000000000210f00000,0x20008140000000003129,0xe2,0xd01000000321,0xb0000000000000000000,0x60,0x206e0e030000006d0000,0xc1b000f11a,0xf02000000b2400]]
def g213D9 (j : Nat) := if j=0 then 0x219080bf else 0
def g213H9 := limbs80 #[#[0x9000000318003895808,0xb8f40600000000000785,0x1da5790a]]
def g213L : Nat → Packing
  | 5 => (9,4,4,0,0,9,0,g213D5)
  | 6 => (12,3,4,0,0,9,0,g213D6)
  | 7 => (5,2,4,0,0,8,0,g213D7)
  | 8 => (1,1,4,0,0,0,0,g213D8)
  | 9 => (1,0,4,0,0,0,0,g213D9)
  | _ => emptyPacking
def g213I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 8 293 1 14 4 6 g213H6
  | 7 => lookupWord 14 83 4 15 4 7 g213H7
  | 8 => lookupWord 4 67 2 12 3 5 g213H8
  | 9 => lookupWord 2 17 2 11 0 7 g213H9
  | _ => fun _ => none
def g213 : Forest := ⟨213,9,fun i => g213Y[i]?.getD (0,0),g213C,g213A,g213L,g213I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P5_0 : block g213 5 0 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P5_4 : block g213 5 4 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B5 : block g213 5 0 9=true := (@block_merge g213 5 0 4 5 g213P5_0 g213P5_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P6_0 : block g213 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P6_1 : block g213 6 1 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P6_7 : block g213 6 7 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B6 : block g213 6 0 12=true := (@block_merge g213 6 0 1 11 g213P6_0 (@block_merge g213 6 1 6 5 g213P6_1 g213P6_7))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P7_0 : block g213 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P7_3 : block g213 7 3 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B7 : block g213 7 0 5=true := (@block_merge g213 7 0 3 2 g213P7_0 g213P7_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P8_0 : block g213 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B8 : block g213 8 0 1=true := g213P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P9_0 : block g213 9 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B9 : block g213 9 0 1=true := g213P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213T : checkedTables g213 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g213 0 0 0 = true)
  · exact (rfl : block g213 1 0 0 = true)
  · exact (rfl : block g213 2 0 0 = true)
  · exact (rfl : block g213 3 0 0 = true)
  · exact (rfl : block g213 4 0 0 = true)
  · exact g213B5
  · exact g213B6
  · exact g213B7
  · exact g213B8
  · exact g213B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213G : graphValid g213 (boundsBefore K203) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low213 : Lower true (varsX 213) (graphGoal 213) 10 := lower_forest (g:=g213) (i:=0) (hints:=2) (before_sound K203 V203) g213G g213T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K213 := extendKnown K203 10 [(213,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V213 : Known true K213 := extend_ok (m:=213) V203 low213 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7fffffe0ffffd92a29,0x2351cb0000ff00ff00ff])),(BitVec.ofNat 152 (word80 [0x2800420110182201,0x141c805050505050505]))),((BitVec.ofNat 152 (word80 [0x8003fffffff80a75a4,0xd6e15000ff000000ff00])),(BitVec.ofNat 152 (word80 [0x4b0228008208a7124,0xc6404013131313131313]))),((BitVec.ofNat 152 (word80 [0xfffc0000ffffefc3b2,0x2c8429000000ff0000ff])),(BitVec.ofNat 152 (word80 [0x20c10b0442402701b0,0x2484214a4a4a4a4a4a4a]))),((BitVec.ofNat 152 (word80 [0xffffffff0000209251,0x65fb34ff00000000ff00])),(BitVec.ofNat 152 (word80 [0x9004c001381208201,0x21bb302c2c2c2c2c2c2c]))),((BitVec.ofNat 152 (word80 [0x24dd4e,0xb16d0000000ffff0000])),(BitVec.ofNat 152 (word80 [0x4e0270089c0200dc4e,0xa1210b0b0b0b0b0b0b0]))),((BitVec.ofNat 152 (word80 [0x1324dd,0x980e26ffffff00000000])),(BitVec.ofNat 152 (word80 [0x70038010e0040104d8,0x180406c0c0c0c0c0c0c0]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(2,0,61,0,7),(4,0,59,0,7),(8,0,55,0,7),(16,0,47,0,7),(0,2,21,40,6),(0,4,42,17,6),(0,8,21,34,6),(0,16,42,5,6),(32,0,31,0,6),(1,4,42,16,5),(1,16,42,4,5),(2,8,21,32,5),(4,16,42,1,5),(10,0,53,0,5),(32,2,21,8,5),(32,8,21,2,5),(5,0,42,0,4),(5,16,42,0,4)]
def g63A : List (List Nat) := [[],[66],[49],[49,66],[80,33,67],[80,33,49,65],[80,65,33,50],[80,65,50]]
def g63D5 (j : Nat) := if j=0 then 0x327d937354520 else 0
def g63D6 := limbs80 #[#[0x2efb9aa2906bf644c520,0x9faeda8c41afd935148,0x2801c306801a9c38]]
def g63H6 (j : Nat) := if j=0 then 0xc0 else 0
def g63D7 := limbs80 #[#[0xd58450afd9120b758e10,0x59650bf59620ded4250b,0x4520ff54520ff4c520bf,0x931ffd4620ff4c620ffd,0x331547a2f8f43600ff50,0x220612383b7d52731777,0xe1218a08204898b0071,0x2870910304040208a185,0xb0d104161a01a1041e,0x10340342070d0100a21,0x8600d082054]]
def g63H7 := limbs80 #[#[0x6a000000600d100001b5,0x78000,0x0,0xcc40000000000000000,0x2]]
def g63D8 := limbs80 #[#[0xc50ff107f483fc21fd10,0x1fd31fe90ff943faa1f,0x1ed13e8a37950782a0c0,0x4b08a38914384a88b24e,0x81848a004a1c38a01511,0x28e24818304008a38920,0x460a03ca3891a38a180f,0x8e134e1433222ce2]]
def g63H8 := limbs80 #[#[0xa000388b1206781ca18,0x2c29a270f38843000f04,0xd8400025b2100000000,0xc8300c9e95000e163624,0x450]]
def g63D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g63H9 := limbs80 #[#[0x11e18000000004a01,0x24c00000000c04000000,0x80000000038400000000,0x4c600000000000001a1,0x1a1cc1c480,0xda600041603a4e000a08,0x1a21cb84216e001c3800,0x2a0001a140000000,0x1f48004800000,0x448480000]]
def g63L : Nat → Packing
  | 5 => (1,4,5,0,0,0,0,g63D5)
  | 6 => (4,3,5,0,0,6,0,g63D6)
  | 7 => (12,2,5,0,0,9,0,g63D7)
  | 8 => (9,1,5,0,0,9,0,g63D8)
  | 9 => (1,0,5,0,0,0,0,g63D9)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g63H6
  | 7 => lookupWord 1 37 0 9 2 3 g63H7
  | 8 => lookupWord 5 29 3 11 4 3 g63H8
  | 9 => lookupWord 6 67 3 11 4 3 g63H9
  | _ => fun _ => none
def g63 : Forest := ⟨63,9,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 1=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 4=true := g63P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_4 : block g63 7 4 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_6 : block g63 7 6 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 12=true := (@block_merge g63 7 0 4 8 g63P7_0 (@block_merge g63 7 4 2 6 g63P7_4 g63P7_6))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 9=true := g63P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P9_0 : block g63 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B9 : block g63 9 0 1=true := g63P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact g63B5
  · exact g63B6
  · exact g63B7
  · exact g63B8
  · exact g63B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K213) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 10 := lower_forest (g:=g63) (i:=0) (hints:=4146) (before_sound K213 V213) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K213 10 [(63,[]),(126,[16,32,48,64,80,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V213 low63 (by decide +kernel)
def g95Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1ffff60ac8,0x4caee8000007f01fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044060880,0x400ce80a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe021c2c,0x13d9d30003f800003f80])),(BitVec.ofNat 152 (word80 [0x304b04500208221c28,0x3c941264c993264c993]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffbf0cb,0x81210b01fc000fe0007f])),(BitVec.ofNat 152 (word80 [0x400c0160809009404a,0x12103142850a142850a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000824f7,0x691ab200000000003f80])),(BitVec.ofNat 152 (word80 [0x8290298014e04820d7,0x6812b2d9b366cd9b366c]))),((BitVec.ofNat 152 (word80 [0x93710,0xa28774fe00000fffc000])),(BitVec.ofNat 152 (word80 [0xe00e010700803700,0xa2821060c183060c1830]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4c917,0x7e4005fffffff0000000])),(BitVec.ofNat 152 (word80 [0x30030021801008015,0x1c000481020408102040]))),(0x0,0x0),(0x0,0x0)]
def g95C : List ColumnInfo := [(0,8,85,2,8),(8,0,87,0,8),(1,0,94,0,7),(2,8,85,0,7),(4,0,91,0,7),(16,0,79,0,7),(64,0,31,0,6),(5,0,90,0,4),(17,0,78,0,4),(20,0,75,0,4)]
def g95A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g95D5 := limbs80 #[#[0xd5150483ca5515250120,0x30b6982]]
def g95D6 := limbs80 #[#[0x3b4a92a0907a94250120,0xfd2a4a02412fdd16548,0x83bcaa2a0907e9525412,0x20bf2e1aa241ded51504,0x542fcb84ca905fb70595,0x900afae9a92a17edc152,0xec1b4a79a948e6c5f4b2,0x649ce108178f049085c,0x4000171e0184100f1e01,0x20810e0840]]
def g95H6 (j : Nat) := if j=0 then 0x6002e80c9a4053 else 0
def g95D7 := limbs80 #[#[0xf59120fe54120fe50120,0xd9520bf59520bfd9120b,0x8950dfd4950df54950bf,0x120ff55120bf58b50bfd,0x50ff99520ff59520ffd5,0xffd8950ff58950ff549,0x448102390ba2585a0c00,0xc8d2107c9d46a98c5a14,0x87ce41881c2c705641e4,0x52481f1195922cc90b11,0x1311e4885cc61b15731c,0xb3506146cd4884171cc7,0x41621b3171d625331478,0x1224501951c618588711,0x65221624501c4195887,0x60940c75540f1c]]
def g95H7 := limbs80 #[#[0x384000001edc4002,0x107e4a000000000,0x8000000000000000a52,0x140000000000,0x1e0c000000000000,0x1607414a3366000000,0x2da80000000000000,0x55164c0000000,0x32a000000000000,0x10b00000000000001c98,0x0,0x13a9da5faa00d6580000,0x3420005,0x214]]
def g95D8 := limbs80 #[#[0xc79aa407fd43faa1fd20,0x98d13568298d131ea414,0x1ad046]]
def g95H8 := limbs80 #[#[0xc0d72800000001da3232,0xc07e21c05709226000,0xbf6ac0b587e0c6404470,0x40f00061000080000026,0x2e303e27004a02208101,0x62440e000f0aa2fb415,0x729a3000600]]
def g95D9 (j : Nat) := if j=0 then 0x1542317f else 0
def g95H9 := limbs80 #[#[0x92000000000000040000,0x54000000352,0x82000000098880,0x6003c400000000000000,0x7]]
def g95L : Nat → Packing
  | 5 => (2,4,4,0,0,3,0,g95D5)
  | 6 => (12,3,4,0,0,8,0,g95D6)
  | 7 => (17,2,4,0,0,10,0,g95D7)
  | 8 => (3,1,4,0,0,7,0,g95D8)
  | 9 => (1,0,4,0,0,0,0,g95D9)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 11 0 7 1 2 g95H6
  | 7 => lookupWord 6 97 3 11 4 3 g95H7
  | 8 => lookupWord 8 41 4 12 5 3 g95H8
  | 9 => lookupWord 2 37 0 9 2 3 g95H9
  | _ => fun _ => none
def g95 : Forest := ⟨95,9,fun i => g95Y[i]?.getD (0,0),g95C,g95A,g95L,g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P5_0 : block g95 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B5 : block g95 5 0 2=true := g95P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_0 : block g95 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_3 : block g95 6 3 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B6 : block g95 6 0 12=true := (@block_merge g95 6 0 3 9 g95P6_0 g95P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_0 : block g95 7 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_10 : block g95 7 10 7=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B7 : block g95 7 0 17=true := (@block_merge g95 7 0 10 7 g95P7_0 g95P7_10)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P8_0 : block g95 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B8 : block g95 8 0 3=true := g95P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P9_0 : block g95 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B9 : block g95 9 0 1=true := g95P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95T : checkedTables g95 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g95 0 0 0 = true)
  · exact (rfl : block g95 1 0 0 = true)
  · exact (rfl : block g95 2 0 0 = true)
  · exact (rfl : block g95 3 0 0 = true)
  · exact (rfl : block g95 4 0 0 = true)
  · exact g95B5
  · exact g95B6
  · exact g95B7
  · exact g95B8
  · exact g95B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95G : graphValid g95 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low95 : Lower true (varsX 95) (graphGoal 95) 10 := lower_forest (g:=g95) (i:=0) (hints:=4146) (before_sound K63 V63) g95G g95T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K95 := extendKnown K63 10 [(95,[]),(125,[32,81,64,96]),(252,[32,49,64,81,96,16,113])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g111Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1ffff726c9,0xd02c890003f8001fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044032480,0x100c890a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe039128,0x1dd9c201fc000fe03f80])),(BitVec.ofNat 152 (word80 [0x300b00500008238028,0x150940060c183060c183]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffad8ce,0x83211efe00000000007f])),(BitVec.ofNat 152 (word80 [0x404c0560829008984c,0x8121163468d1a3468d1a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f6,0x691ab3000007f0003f80])),(BitVec.ofNat 152 (word80 [0x8110118008e04004c6,0x6810b358b162c58b162c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x91711,0xa28774000007ffffc000])),(BitVec.ofNat 152 (word80 [0x26026011300881311,0x828204a142850a142850]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0x38038021c01044113,0x6a4000c183060c183060]))),(0x0,0x0),(0x0,0x0)]
def g111C : List ColumnInfo := [(1,0,110,0,7),(2,0,109,0,7),(32,0,79,0,7),(64,0,47,0,7),(0,4,42,65,6),(4,0,107,0,6)]
def g111A : List (List Nat) := [[],[16,50,101],[80,97,50],[96,81]]
def g111D8 (j : Nat) := if j=0 then 0x2c6881bf else 0
def g111L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g111D8)
  | _ => emptyPacking
def g111I (_ _ : Nat) : Option (Nat × Nat) := none
def g111 : Forest := ⟨111,8,fun i => g111Y[i]?.getD (0,0),g111C,g111A,g111L,g111I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111P8_0 : block g111 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g111B8 : block g111 8 0 1=true := g111P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111T : checkedTables g111 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g111 0 0 0 = true)
  · exact (rfl : block g111 1 0 0 = true)
  · exact (rfl : block g111 2 0 0 = true)
  · exact (rfl : block g111 3 0 0 = true)
  · exact (rfl : block g111 4 0 0 = true)
  · exact (rfl : block g111 5 0 0 = true)
  · exact (rfl : block g111 6 0 0 = true)
  · exact (rfl : block g111 7 0 0 = true)
  · exact g111B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g111G : graphValid g111 (boundsBefore K95) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low111 : Lower true (varsX 111) (graphGoal 111) 9 := lower_forest (g:=g111) (i:=0) (hints:=4146) (before_sound K95 V95) g111G g111T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K111 := extendKnown K95 9 [(111,[]),(123,[16,50,66,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V111 : Known true K111 := extend_ok (m:=111) V95 low111 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ffe0ffffffff722a,0x900f2a40000fc0fc0fff])),(BitVec.ofNat 152 (word80 [0x28014200400040320a,0x30201041041041041]))),((BitVec.ofNat 152 (word80 [0xfc0000ffe0ffe03942,0x8762f48003f03f000000])),(BitVec.ofNat 152 (word80 [0x301584028204823802,0x8542f0871c71c71c71c7]))),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad94,0xb0d84280fc000003f03f])),(BitVec.ofNat 152 (word80 [0x404600130411000990,0xb058400a28a28a28a28a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6956a9bf00000003ffc0])),(BitVec.ofNat 152 (word80 [0x809800240026048044,0x904a994514514514514]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc4000003ffc0000])),(BitVec.ofNat 152 (word80 [0x2e008b808b8088171,0x18b00c78e38e38e38e38]))),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x30010c010c0104401,0x42800460820820820820]))),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(2,0,117,0,8)]
def g119A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g119D8 (j : Nat) := if j=0 then 0x7f else 0
def g119L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g119D8)
  | _ => emptyPacking
def g119I (_ _ : Nat) : Option (Nat × Nat) := none
def g119 : Forest := ⟨119,8,fun i => g119Y[i]?.getD (0,0),g119C,g119A,g119L,g119I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P8_0 : block g119 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B8 : block g119 8 0 1=true := g119P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119T : checkedTables g119 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g119 0 0 0 = true)
  · exact (rfl : block g119 1 0 0 = true)
  · exact (rfl : block g119 2 0 0 = true)
  · exact (rfl : block g119 3 0 0 = true)
  · exact (rfl : block g119 4 0 0 = true)
  · exact (rfl : block g119 5 0 0 = true)
  · exact (rfl : block g119 6 0 0 = true)
  · exact (rfl : block g119 7 0 0 = true)
  · exact g119B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore K111) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low119 : Lower true (varsX 119) (graphGoal 119) 9 := lower_forest (g:=g119) (i:=0) (hints:=82) (before_sound K111 V111) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K119 := extendKnown K111 9 [(119,[]),(183,[118]),(189,[49,118]),(237,[49,100,116]),(249,[49,66,98,114])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V111 low119 (by decide +kernel)
def g159Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fffff87fff6a323,0xb48680000007f01fc07f])),(BitVec.ofNat 152 (word80 [0x9402801102206a022,0xa082850a142850a14285]))),((BitVec.ofNat 152 (word80 [0xffe003ffffff0205ed,0x63cb000003f800003f80])),(BitVec.ofNat 152 (word80 [0x2184b08a010422056d,0x224b13264c993264c993]))),((BitVec.ofNat 152 (word80 [0xfffffc0007fffb1ad1,0x92518001fc000fe0007f])),(BitVec.ofNat 152 (word80 [0x200c02c20480912d1,0x12400a142850a142850a]))),((BitVec.ofNat 152 (word80 [0xfffffffff80008caba,0xcb8c00fe000000003f80])),(BitVec.ofNat 152 (word80 [0x4c090130027048ca92,0xc9842c58b162c58b162c]))),((BitVec.ofNat 152 (word80 [0x92d42,0x4c3f7f0000000fffc000])),(BitVec.ofNat 152 (word80 [0x700e01c04380800d00,0x4c3d3060c183060c1830]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4d414,0x28607ffffffff0000000])),(BitVec.ofNat 152 (word80 [0x801002000400000000,0x4081020408102040]))),(0x0,0x0)]
def g159C : List ColumnInfo := [(1,0,158,0,8),(2,0,157,0,8),(4,0,155,0,8),(8,0,151,0,8),(16,0,143,0,8),(10,0,149,0,7),(0,2,21,136,6),(0,8,21,130,6),(128,0,31,0,6),(3,0,156,0,5),(5,0,154,0,5),(6,0,153,0,5),(8,2,21,128,5),(20,0,139,0,5),(128,2,21,8,5),(128,8,21,2,5),(11,0,148,0,4),(21,0,138,0,4),(130,0,21,0,4),(130,8,21,0,4),(136,2,21,0,4)]
def g159A : List (List Nat) := [[],[66],[49],[49,66],[32],[32,64],[32,49],[32,49,64],[64,32],[64],[64,49,32],[64,49]]
def g159D5 := limbs80 #[#[0xa8221a2b6460b5454120,0xc2cd325b22a4]]
def g159D6 := limbs80 #[#[0x54940483aa5954250120,0x4835a5d55250120f2954,0xd915254120e696454950,0x54120d6b74549504839a,0xe3b64d5150482da60b54,0x5d9544822fe1176d4520,0x4832ed9170d51208fb80,0x1d37059520a3d85d9354,0x54110f6952509504432e,0xaf984d89504439ed9152,0x19542443cb5515250910,0x442bb60a6550910add83,0x5095150120aed82d9152,0x54120fa942d4540483ea,0xf6952d4550483da54951,0x58550482fa60b5154120,0x483da54b7154120f6952,0xe0176d4520de9725c351,0xd45509f980ddb514827e,0x9fb805cb515433b5cb62,0x780f002bee016258351,0x30cbd2b89f1f86f1382d,0x5112c4510e3fcf0384d2,0x8c6107bdd76b58358953,0x8441a9a97a22799aa49,0x8c110d8e0e0886110422,0x422083c1c110c220b1d,0xd1817202110784081a5,0x8101d16002116182001c,0xb0a0022258d04800c100,0x1d1900104a8d63400882,0xa3040b0502430020ac2],#[0x10002000485a120068,0x40208]]
def g159H6 (j : Nat) := if j=0 then 0x781311006000000000 else 0
set_option maxRecDepth 16000 in
def g159D7 := limbs80 #[#[0x26eb98ca884ed7219510,0xf5284a024137dcd6544,0x826eb9ec290769525412,0x2097ae832a413d5c4654,0x4426fb9ac3a84bf74595,0x510df6c4a8221de54950,0x14437bb12a2886f76448,0x8910bf6e0a12217ddc95,0x624427eba6c4884ff745,0x595109fae432a213f5d7,0x9404827eb94ca884ff72,0x254120df2caa0241fa54,0x5150483f5b92a0907e95,0x6454120ef6a8a8241de5,0xdd1504837db22a0906f9,0x970d4520bbee6a8a417e,0xf595544827ebb6a2905f,0xfd7655120cfccaaa2419,0x7e5c3544827fbb2a8904,0x67d65d5120d7ec9aa241,0x13f5d7644827ebb6a890,0x5bf7459520bf6e0b2a4,0x41af1d1654837db82ca9,0x904ff7459520d7ee8b2a,0xa413f5da65482fcb84ca,0xa877952d41509fae932,0xaa177dcd51542fcb96a,0xa4a84fd72d8550bbee6b,0xa92a1dedc152542fdb82,0x6a4a867f64d4950cfec8,0x9b12a16fdd162542beba,0xa2c5a867d64d4b509fae],#[0xe1a8aa33f5cb605467fb,0xa12a0884ff7258351bea,0x6e4a8221fe5c950443fc,0x6a9284887f54254510ff,0xfccaa1221bf19542443f,0x7fb22a48877d5454910d,0xff6a2a0241fe54540483,0x3fda8aa0907f95154120,0xff6e2a8241fe5855048,0x83fab0aa2907f7515452,0x20ff2e1a8a41f7dcd514,0x482febb6a2905fd74d45,0x520dfacab0a417fddb51,0x5482feb8ea8905fc7558,0x4550bfae332a417fdc56,0x515437fb12a2a877d525,0xd4550dfec5a8aa1df54b,0xb61543bea96c2a85fd72,0x258351dfac4b06a37f5c,0xc960d477eb92c1a8dff7,0x8c1200d408803c001bfd,0x2f42a825c2101e41b81,0x45841c3f03c438835c33,0x1c5c05a458853c4f04a4,0x7647386fc6c06846486,0x9488ec8a087485880c7c,0xcca80a54a089bc9a0984,0xc74c08bbcb70b24af8a,0xe48dfcdb0d64d18cdcca,0xecfc0f64f18edcec0e94,0x11c516910d0b1075038f,0x39935d3312e529926d20],#[0x6d5315054c946d4213d5,0x16f56d969d6616155c95,0x8f98bd8718357f979d74,0xbda81a45a099cd971925,0x9c58026272600987ae9a,0x401ca2227271600989c,0x4142612107874072888c,0x61607288881c22105098,0x18031608a09c9c580242,0x9861c201088a04c41228,0x2201888a058a22100030,0xc9802620702510808102,0x4098026260f2600a08c5,0x7f2c007088a2208882c,0x1e1c2218787088700141,0x108848e1c221a3870886,0x452e10988198425802e,0x2622108838580234a220,0xe0c0a2228383028888,0xa2220882220878708878,0x8022103830288880e0c0,0x28885842216172e04508,0x3837288898581ca2227,0x38302888c1e1c80222,0x42618531098622261616,0xc580262626160090900c,0xe4c234423102600a09c9,0x88834422107872051084,0x22288f2d160081e1c221,0xc0a2220988840e0cc80a,0xb86c0261825009860e0,0x5025a121c284317262d0],#[0x821c12185323123608ac,0x8481c109d1b14004830d,0x40d45001a25104a2888,0x24231c106221c1219107,0x2a331c1090908c30422,0x1c104858506130484c21,0x613804a1428360128784,0x42000d84211e00903081,0x260020c49801a2600507,0x85846008088ac9800d42,0x1e0033087084780240c2,0x60c1d1a0070989800cca,0xa128542442200405461,0x8742801c1848450a105,0x60803107824540187315,0x33104c8c41]]
def g159H7 := limbs80 #[#[0x603e60a9a00419241000,0x284e23ee27,0x1408800000000018a00,0x782e00000,0xc0e0001a008000e82800,0xd708c00000000060000,0x100006,0x39280005828000000000,0x8860000c0dca14000,0x18070,0x5e83192c000382c00000,0x323,0x2000000000000007132,0xef012000000000000014,0xf8100000000000603c88,0x8840000001ecd1934d04,0x1aa29312b68c000188e0,0x2031808120230868,0x281e829800,0x1f06d89a44b8000,0x1983a000000000000000,0x1e0,0x17c096841c200000000,0x1a218000c9000000003,0x98d20000200a00000,0xea100006050001c83800,0x6030000,0x680e0004033f4680000,0x12040000000000000000,0x800000]]
def g159D8 := limbs80 #[#[0xd48510fe54110b7d8d51,0xd8910bf58910fd54510f,0x9510bf59510bf19510bf,0x120fe50120bfd9510bf9,0x20bf59120bfd8520fe54,0xbf59520bf19520bfd91,0xfed4150bfd9520bf9952,0xfd4950df54950bfd8550,0xd4b50bf58750bfd8950d,0x4551bfd8151bf58b50df,0x910bf58351f7d8d51fdd,0x20ff54520ff54910ff50,0xff55120ff58520ffd45,0xff99520ff59520ffd512,0xf58550ffd4550ff54550,0xd4950ff54950ffd8550f,0x8b50ffd8950ff58950ff,0x4052029000ff58351ff5,0x17114f1260e80c609d07,0x742442222001e51b5193,0xe3553333112ef2cd2ab2,0x47b4524304073e53b537,0xc459456452d4fd4d44ab,0x46dd6a667664d6245f45,0x8187f67c678f76d73d71,0x64c504a0b9316018485,0xb911e280505030089410,0x81d91110111418044a0,0x8a014172020014262104,0x4c43880993140262648b,0x78ecb0888c101652226,0x911038eca44406508860],#[0x4470808005264460e3b2,0x90a011262040e1a140ca,0xa0993100262070d9488,0x284c88a8b2c022264c50,0x98d9038645032911e022,0x62a28044989901e20d00,0x1317262404c44500a112,0x283c98b006243640b8b0,0xc8848e8a44511931208a,0x8e850128e248c14500a0,0x446884444280946884c8,0x900a134a4461d005894a,0x40ca4450900a25264460,0x7131878e819488a221,0xe84889890a0131d1c485,0x218050526272628094a0,0x4498997214268a00d931,0x1920f1d032a2223c044,0xc544460131078ec99514,0x107262404]]
def g159H8 := limbs80 #[#[0x404012042c08a0408180,0x5c0011c00008180c0030,0xc98d10280800034b8a0e,0xb201ac90b1a29c80002,0x3540038316640a30e1c,0x1d43c00021600000041,0x82600018095c09000000,0x4638000000000000052,0xc80b25856a26b094000,0xc4b0000a0312a6505f42,0x521986700560001a1ed,0x6c22a12a4c022311c000,0xa2b74800002d4b00d7a0,0x244b42d600ba3116c6a6,0x45420300229500000000,0x16500000003809800015,0x68e100000001db29,0xb6851c00068b5f18d088,0xc64000000000000000f2,0x90508ea11cc0000ea5f,0x8e00014a7115361a1012,0x8c4a13e0002c0e0000f0,0x242f6,0x740000000005b0001816,0x6491a602f381d0000b4,0xe070140ed054000091dd,0xc9639402bb0930001810,0xe3352fa87300dc85ad4,0x584171a2e0cec0cf,0xbc00038118000d5b0000,0x60c16151d060000a2,0x5448000000024710],#[0x1000000000000828c000,0x2830980280,0x501f408a00000000,0x390d88315076c14,0x865600a0000003a01d00,0x111cc03201ace18814d4,0x1e000282258630000000,0x2020a079407c85308,0x102e0000e13585748120,0xc6427b80a50e970a2025,0x4968980859018000052,0x3d2b801861430939846b,0xc6119001c815708483a,0xcda05f0942c2a8962a0,0x381ba0bb000020f41077,0x5a510ec00000012a2e0e,0x839609dc8c48511a2d60,0x10144a51b552d12400d7,0x1e568c1f0000949e000,0xc3625a8c13160e384d00,0x4000109700ac0002d6e9,0xb2c8740000000b023603,0x895e0d4c0fd804800060,0x945a0016709e00000007,0x34a30800008c00001e0b,0xa04f0280014a0e724,0x2810894f4214422d0008,0xd200000003852d54a000,0x95f000021a054f8000e0,0x146c00000007,0x1085cc1e18350001639,0x80eb1182228833000000],#[0xc1a000004ca612c0004,0x70000391a75457546000,0x1610180b800051,0x4a52701600000000,0x1c32400000000000000,0xaa662a40002010609b00,0x105840002]]
def g159D9 := limbs80 #[#[0xd51ffa87f543fa41fd10,0x51b0259b138a803fea3f,0x410202544526488e00,0xe1463a59220131a48a5,0x248a02051539228]]
def g159H9 := limbs80 #[#[0x1800301100031814601,0x7c0534c88e8624594120,0x38b400006a4fa500,0x404008741d408ad2d000,0x280f8204000086c,0x38a8b21282855900,0x50480000000000b47800,0x40fc0c702c000c2ae45a,0xb040df0af41e0000000d,0x5e03908d4309a82907d1,0x420000000000091b328,0x48892514160002,0xe0080,0x785bc183000000703b52,0x1b709442d0002815,0x154a9e08350aa00406e0,0x8000000082424a486d21,0x851c87f059e188000f2a,0x29f68390b0000e0721c3,0x10001805ea7ee08d07e6,0xa4c74501589808f05dc1,0x1bf087f071228f01c000,0xc82f815fc27b067031b,0x940ad4a1c13045aa31b0,0x108904301aa288455c0b,0xd113161012e461c051,0x5615bc2920aa49810980,0x101a409328d460a87a96,0x1e20923142c]]
def g159D10 (j : Nat) := if j=0 then 0x2080513f else 0
def g159H10 := limbs80 #[#[0x3ca34038700ac291591,0x980001a1080005230000,0x80000000202000001709,0x3c45c2448000000aa500,0x1c000038]]
def g159L : Nat → Packing
  | 5 => (2,5,5,0,0,3,0,g159D5)
  | 6 => (33,4,5,0,0,10,0,g159D6)
  | 7 => (107,3,5,0,0,12,0,g159D7)
  | 8 => (50,2,5,0,0,12,0,g159D8)
  | 9 => (6,1,5,0,0,8,0,g159D9)
  | 10 => (1,0,5,0,0,0,0,g159D10)
  | _ => emptyPacking
def g159I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 17 0 8 1 3 g159H6
  | 7 => lookupWord 17 173 3 14 6 4 g159H7
  | 8 => lookupWord 59 349 7 15 7 4 g159H8
  | 9 => lookupWord 28 149 7 14 6 4 g159H9
  | 10 => lookupWord 4 31 2 11 3 4 g159H10
  | _ => fun _ => none
def g159 : Forest := ⟨159,10,fun i => g159Y[i]?.getD (0,0),g159C,g159A,g159L,g159I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P5_0 : block g159 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P5_1 : block g159 5 1 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B5 : block g159 5 0 2=true := (@block_merge g159 5 0 1 1 g159P5_0 g159P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P6_0 : block g159 6 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P6_13 : block g159 6 13 20=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B6 : block g159 6 0 33=true := (@block_merge g159 6 0 13 20 g159P6_0 g159P6_13)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P7_0 : block g159 7 0 10=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P7_10 : block g159 7 10 59=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P7_69 : block g159 7 69 38=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B7 : block g159 7 0 107=true := (@block_merge g159 7 0 10 97 g159P7_0 (@block_merge g159 7 10 59 38 g159P7_10 g159P7_69))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P8_0 : block g159 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P8_1 : block g159 8 1 30=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P8_31 : block g159 8 31 19=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B8 : block g159 8 0 50=true := (@block_merge g159 8 0 1 49 g159P8_0 (@block_merge g159 8 1 30 19 g159P8_1 g159P8_31))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P9_0 : block g159 9 0 6=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B9 : block g159 9 0 6=true := g159P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P10_0 : block g159 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B10 : block g159 10 0 1=true := g159P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159T : checkedTables g159 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g159 0 0 0 = true)
  · exact (rfl : block g159 1 0 0 = true)
  · exact (rfl : block g159 2 0 0 = true)
  · exact (rfl : block g159 3 0 0 = true)
  · exact (rfl : block g159 4 0 0 = true)
  · exact g159B5
  · exact g159B6
  · exact g159B7
  · exact g159B8
  · exact g159B9
  · exact g159B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159G : graphValid g159 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low159 : Lower true (varsX 159) (graphGoal 159) 11 := lower_forest (g:=g159) (i:=0) (hints:=4146) (before_sound K119 V119) g159G g159T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K159 := extendKnown K119 11 [(159,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V159 : Known true K159 := extend_ok (m:=159) V119 low159 (by decide +kernel)
def g175Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc007ffffe0ffff7266,0xb10b2600000fc003f03f])),(BitVec.ofNat 152 (word80 [0x82500a004204403242,0x21032205145145145145]))),((BitVec.ofNat 152 (word80 [0xfff800ffffffe0391a,0x8666708003f000fc0fc0])),(BitVec.ofNat 152 (word80 [0x602c02800082380a,0x844250030c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad84,0xb8d842c0fc000000003f])),(BitVec.ofNat 152 (word80 [0x881302b0429008984,0x90d840da69a69a69a69a]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6156a9ff00003f000fc0])),(BitVec.ofNat 152 (word80 [0x300400c000e040044,0x211429cc30c30c30c30c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc0000003ffff000])),(BitVec.ofNat 152 (word80 [0x2c0580b008b0088131,0x18a08430c30c30c30c30]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300600c010c0104411,0x4a000420820820820820]))),(0x0,0x0)]
def g175C : List ColumnInfo := [(32,0,143,0,8)]
def g175A : List (List Nat) := [[],[49]]
def g175D8 (j : Nat) := if j=0 then 0x7f else 0
def g175L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g175D8)
  | _ => emptyPacking
def g175I (_ _ : Nat) : Option (Nat × Nat) := none
def g175 : Forest := ⟨175,8,fun i => g175Y[i]?.getD (0,0),g175C,g175A,g175L,g175I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_0 : block g175 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B8 : block g175 8 0 1=true := g175P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175T : checkedTables g175 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g175 0 0 0 = true)
  · exact (rfl : block g175 1 0 0 = true)
  · exact (rfl : block g175 2 0 0 = true)
  · exact (rfl : block g175 3 0 0 = true)
  · exact (rfl : block g175 4 0 0 = true)
  · exact (rfl : block g175 5 0 0 = true)
  · exact (rfl : block g175 6 0 0 = true)
  · exact (rfl : block g175 7 0 0 = true)
  · exact g175B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175G : graphValid g175 (boundsBefore K159) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low175 : Lower true (varsX 175) (graphGoal 175) 9 := lower_forest (g:=g175) (i:=0) (hints:=4146) (before_sound K159 V159) g175G g175T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K175 := extendKnown K159 9 [(175,[]),(187,[66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V175 : Known true K175 := extend_ok (m:=175) V159 low175 (by decide +kernel)
def g190Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffc1ffff60acd,0x4aee8000007f01fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044060884,0xce80a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe021d28,0x11d9d70003f800003f80])),(BitVec.ofNat 152 (word80 [0x304b04500208221d28,0x1c941264c993264c993]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffbf0ca,0x83210b01fc000fe0007f])),(BitVec.ofNat 152 (word80 [0x400c0160809009404a,0x12103142850a142850a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000824f6,0x691ab2fe000000003f80])),(BitVec.ofNat 152 (word80 [0x8090098004e04820c6,0x6012b258b162c58b162c]))),((BitVec.ofNat 152 (word80 [0x93711,0xa287740000000fffc000])),(BitVec.ofNat 152 (word80 [0x2e02e011700803711,0xa28214e1c3870e1c3870]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4c917,0x7e4005fffffff0000000])),(BitVec.ofNat 152 (word80 [0x30030021801008011,0x1e000481020408102040]))),(0x0,0x0)]
def g190C : List ColumnInfo := [(32,0,158,0,8),(2,0,188,0,7),(4,0,186,0,7),(8,0,182,0,7),(16,0,174,0,7),(0,4,42,144,6),(0,16,42,132,6),(0,32,148,10,6),(128,0,62,0,6),(2,32,148,8,5),(4,16,42,128,5),(8,32,148,2,5),(20,0,170,0,5),(128,4,42,16,5),(128,16,42,4,5),(10,0,148,0,4),(10,32,148,0,4),(132,0,42,0,4),(132,16,42,0,4)]
def g190A : List (List Nat) := [[],[66],[49],[49,66]]
def g190D6 := limbs80 #[#[0x25ebaec8907695254120,0xe00f1a236017e5c35148,0x3041c1c6c50881]]
def g190D7 := limbs80 #[#[0xf55350cf55150afd9120,0x59351b7d8d51af59350c,0x9520fe54120bfd8910af,0x950dfd4950df54950bf5,0x51bf58b50ef55150bfd8,0xff54520ff4c520bf583,0xa881198520a400ffd452,0x1dec6f1855712c40cda2,0x31430f045aae82966228,0x8b0c6900b20ec43480b9,0x84091b1e10d8068b046,0x820286c98208d16564c7,0x450c14202c04068d1700,0x384c1c08c68e386e0470,0xe1a403c018284044061e,0x41e495821081c70d2018,0x830088515141803028a8,0x48545060201e3a4]]
def g190H7 := limbs80 #[#[0xc00000910000000000,0xd20000000000ea]]
def g190D8 := limbs80 #[#[0xf50fea87f483fa21bd54,0x685400ffa8ff547fa63f,0x2238d4069c439c8c0481,0x489020308a90180d1e40,0x92388e04d80720614182,0xa30a180c3460ce060345,0x12a48022071238458121,0x8e]]
def g190H8 := limbs80 #[#[0xa00434,0x30000000030f80bd1fc7,0x3c838,0x211404000000000,0x80000000000000000000,0x2b148400000041001d2,0x39d404000000000000,0x96122ec6d84000f30000,0x43287b1000104900,0x20508c00]]
def g190D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g190H9 := limbs80 #[#[0x23000000000,0x2000000003cc00,0x0,0x1e00000840000000,0x0,0x440,0xd34940000000000,0x1f40000,0x0,0x9c8000000000000000,0x69000000000000,0x144000000000,0x127000,0x490,0x38000]]
def g190L : Nat → Packing
  | 6 => (3,3,5,0,0,7,0,g190D6)
  | 7 => (18,2,5,0,0,10,0,g190D7)
  | 8 => (8,1,5,0,0,9,0,g190D8)
  | 9 => (1,0,5,0,0,0,0,g190D9)
  | _ => emptyPacking
def g190I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 17 0 8 2 2 g190H7
  | 8 => lookupWord 6 67 4 11 5 2 g190H8
  | 9 => lookupWord 3 127 0 9 3 2 g190H9
  | _ => fun _ => none
def g190 : Forest := ⟨190,9,fun i => g190Y[i]?.getD (0,0),g190C,g190A,g190L,g190I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P6_0 : block g190 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P6_2 : block g190 6 2 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B6 : block g190 6 0 3=true := (@block_merge g190 6 0 2 1 g190P6_0 g190P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P7_0 : block g190 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P7_6 : block g190 7 6 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P7_15 : block g190 7 15 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B7 : block g190 7 0 18=true := (@block_merge g190 7 0 6 12 g190P7_0 (@block_merge g190 7 6 9 3 g190P7_6 g190P7_15))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P8_0 : block g190 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P8_1 : block g190 8 1 7=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B8 : block g190 8 0 8=true := (@block_merge g190 8 0 1 7 g190P8_0 g190P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P9_0 : block g190 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B9 : block g190 9 0 1=true := g190P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190T : checkedTables g190 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g190 0 0 0 = true)
  · exact (rfl : block g190 1 0 0 = true)
  · exact (rfl : block g190 2 0 0 = true)
  · exact (rfl : block g190 3 0 0 = true)
  · exact (rfl : block g190 4 0 0 = true)
  · exact (rfl : block g190 5 0 0 = true)
  · exact g190B6
  · exact g190B7
  · exact g190B8
  · exact g190B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190G : graphValid g190 (boundsBefore K175) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low190 : Lower true (varsX 190) (graphGoal 190) 10 := lower_forest (g:=g190) (i:=0) (hints:=269620272) (before_sound K175 V175) g190G g190T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K190 := extendKnown K175 10 [(190,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V190 : Known true K190 := extend_ok (m:=190) V175 low190 (by decide +kernel)
def g207Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff801ffffe1fff9ae2,0x181cf000000fc003f03f])),(BitVec.ofNat 152 (word80 [0x450940500441101ac2,0x800f145145145145145]))),((BitVec.ofNat 152 (word80 [0xffffe007fffff8390b,0xb483500003f000fc0fc0])),(BitVec.ofNat 152 (word80 [0x160181602800213803,0xb40140c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xfffffff8001fffd03d,0x39712000fc003f00003f])),(BitVec.ofNat 152 (word80 [0x98020180b082400039,0x3171028a28a28a28a28a]))),((BitVec.ofNat 152 (word80 [0xffffffffffe000462a,0x8bc7903f000000000fc0])),(BitVec.ofNat 152 (word80 [0xe02c0a02c00b824628,0xbc6971c71c71c71c71c]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4984,0x67ac8fc000003ffff000])),(BitVec.ofNat 152 (word80 [0x300c03010c044104,0x428c0410410410410410]))),((BitVec.ofNat 152 (word80 [0x2651,0x42404fffffffc0000000])),(BitVec.ofNat 152 (word80 [0x4010040010000000,0x820820820820820]))),(0x0,0x0)]
def g207C : List ColumnInfo := [(2,0,205,0,8),(8,0,199,0,8),(64,0,143,0,8),(1,0,206,0,7),(4,0,203,0,7),(128,0,79,0,7),(5,0,202,0,5),(129,0,78,0,4),(132,0,75,0,4)]
def g207A : List (List Nat) := [[],[32]]
def g207D6 := limbs80 #[#[0xe3c1243e437695254120,0x5]]
def g207D7 := limbs80 #[#[0xf54950bf59520fe54120,0x42a00ff58950bfd8950d,0xc32187c70572186ae8a5,0x481c5c705328c82071b1,0x81c60d4c70c871]]
def g207H7 (j : Nat) := if j=0 then 0x10 else 0
def g207D8 := limbs80 #[#[0xa38c2461a403faa1fd20,0x1e851c6121c]]
def g207H8 := limbs80 #[#[0x74b30000e000,0x72000000080000000000,0x71]]
def g207D9 (j : Nat) := if j=0 then 0x5431021bf else 0
def g207H9 (j : Nat) := if j=0 then 0x1bf1d else 0
def g207L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g207D6)
  | 7 => (5,2,4,0,0,8,0,g207D7)
  | 8 => (2,1,4,0,0,6,0,g207D8)
  | 9 => (1,0,4,0,0,0,0,g207D9)
  | _ => emptyPacking
def g207I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g207H7
  | 8 => lookupWord 1 23 0 8 3 1 g207H8
  | 9 => lookupWord 1 3 0 6 1 1 g207H9
  | _ => fun _ => none
def g207 : Forest := ⟨207,9,fun i => g207Y[i]?.getD (0,0),g207C,g207A,g207L,g207I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207P6_0 : block g207 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g207B6 : block g207 6 0 1=true := g207P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207P7_0 : block g207 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207P7_4 : block g207 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g207B7 : block g207 7 0 5=true := (@block_merge g207 7 0 4 1 g207P7_0 g207P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207P8_0 : block g207 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g207B8 : block g207 8 0 2=true := g207P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207P9_0 : block g207 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g207B9 : block g207 9 0 1=true := g207P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207T : checkedTables g207 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g207 0 0 0 = true)
  · exact (rfl : block g207 1 0 0 = true)
  · exact (rfl : block g207 2 0 0 = true)
  · exact (rfl : block g207 3 0 0 = true)
  · exact (rfl : block g207 4 0 0 = true)
  · exact (rfl : block g207 5 0 0 = true)
  · exact g207B6
  · exact g207B7
  · exact g207B8
  · exact g207B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g207G : graphValid g207 (boundsBefore K190) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low207 : Lower true (varsX 207) (graphGoal 207) 10 := lower_forest (g:=g207) (i:=0) (hints:=4146) (before_sound K190 V190) g207G g207T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K207 := extendKnown K190 10 [(207,[]),(219,[66]),(222,[32,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V207 : Known true K207 := extend_ok (m:=207) V190 low207 (by decide +kernel)
def g215Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf87ffe01ff8fffffe4,0x13c7300000f8000f83ff])),(BitVec.ofNat 152 (word80 [0x110014140520200420,0x11c13084210842108421]))),((BitVec.ofNat 152 (word80 [0xff87fffe000ff1fe09,0x4badd0001f0001f00000])),(BitVec.ofNat 152 (word80 [0xa01158185641444889,0x4badd39ce739ce739ce7]))),((BitVec.ofNat 152 (word80 [0x7fffffff001ffc7,0xaa986003e0003e007c1f])),(BitVec.ofNat 152 (word80 [0xc22060201801881007,0x82184108421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fffffffffe0012,0x6c4f807c0007c0007fe0])),(BitVec.ofNat 152 (word80 [0x44180406002006110,0x6c068210842108421084]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff800000000000029,0x84009f800007ffff8000])),(BitVec.ofNat 152 (word80 [0x200808004008000,0x421084210842108]))),((BitVec.ofNat 152 (word80 [0x10,0x51304ffffff800000000])),(BitVec.ofNat 152 (word80 [0x401010008010000,0x842108421084210]))),(0x0,0x0)]
def g215C : List ColumnInfo := [(2,0,213,0,10)]
def g215A : List (List Nat) := [[],[118],[66],[66,118],[32],[32,118],[32,64],[32,64,118],[64,32],[64,32,118],[64],[64,118]]
def g215D10 (j : Nat) := if j=0 then 0x7f else 0
def g215L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,g215D10)
  | _ => emptyPacking
def g215I (_ _ : Nat) : Option (Nat × Nat) := none
def g215 : Forest := ⟨215,10,fun i => g215Y[i]?.getD (0,0),g215C,g215A,g215L,g215I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P10_0 : block g215 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B10 : block g215 10 0 1=true := g215P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215T : checkedTables g215 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g215 0 0 0 = true)
  · exact (rfl : block g215 1 0 0 = true)
  · exact (rfl : block g215 2 0 0 = true)
  · exact (rfl : block g215 3 0 0 = true)
  · exact (rfl : block g215 4 0 0 = true)
  · exact (rfl : block g215 5 0 0 = true)
  · exact (rfl : block g215 6 0 0 = true)
  · exact (rfl : block g215 7 0 0 = true)
  · exact (rfl : block g215 8 0 0 = true)
  · exact (rfl : block g215 9 0 0 = true)
  · exact g215B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215G : graphValid g215 (boundsBefore K207) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low215 : Lower true (varsX 215) (graphGoal 215) 11 := lower_forest (g:=g215) (i:=0) (hints:=98) (before_sound K207 V207) g215G g215T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K215 := extendKnown K207 11 [(215,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V215 : Known true K215 := extend_ok (m:=215) V207 low215 (by decide +kernel)
def g221Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffc01ffffe1ffffba,0xc261b0000007c00f83ff])),(BitVec.ofNat 152 (word80 [0x482402024400209a,0x42011004210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffffe00fffe1fff25,0x3c4b188000f801f07c1f])),(BitVec.ofNat 152 (word80 [0x409008140480404021,0x1c420808421084210842]))),((BitVec.ofNat 152 (word80 [0x1fffffff00001ff058,0xf5694e001f0000000000])),(BitVec.ofNat 152 (word80 [0x8ae1309857088a8258,0xf5694e3def7bdef7bdef]))),((BitVec.ofNat 152 (word80 [0x1fffffffffffe00010,0xaa846f83e0003e007fe0])),(BitVec.ofNat 152 (word80 [0x30040201800030400,0xa0046390842108421084]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe0000000000000000e,0x11ba877c00003fff8000])),(BitVec.ofNat 152 (word80 [0xc0180c060110c0804,0x1b88421084210842108]))),((BitVec.ofNat 152 (word80 [0xc1,0x4514407fffffc0000000])),(BitVec.ofNat 152 (word80 [0x100201008000100000,0x42108421084210]))),(0x0,0x0)]
def g221C : List ColumnInfo := [(8,0,213,0,10)]
def g221A : List (List Nat) := [[],[100],[66],[66,98],[98,66],[98],[32],[32,100],[32,64],[32,64,96],[32,96,64],[32,96],[64,32],[64,32,98],[64],[64,96],[64,98],[64,98,32],[96,32,66],[96,32],[96,64],[96],[96,66,32],[96,66]]
def g221D10 (j : Nat) := if j=0 then 0x7f else 0
def g221L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,g221D10)
  | _ => emptyPacking
def g221I (_ _ : Nat) : Option (Nat × Nat) := none
def g221 : Forest := ⟨221,10,fun i => g221Y[i]?.getD (0,0),g221C,g221A,g221L,g221I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221P10_0 : block g221 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g221B10 : block g221 10 0 1=true := g221P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221T : checkedTables g221 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g221 0 0 0 = true)
  · exact (rfl : block g221 1 0 0 = true)
  · exact (rfl : block g221 2 0 0 = true)
  · exact (rfl : block g221 3 0 0 = true)
  · exact (rfl : block g221 4 0 0 = true)
  · exact (rfl : block g221 5 0 0 = true)
  · exact (rfl : block g221 6 0 0 = true)
  · exact (rfl : block g221 7 0 0 = true)
  · exact (rfl : block g221 8 0 0 = true)
  · exact (rfl : block g221 9 0 0 = true)
  · exact g221B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221G : graphValid g221 (boundsBefore K215) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low221 : Lower true (varsX 221) (graphGoal 221) 11 := lower_forest (g:=g221) (i:=0) (hints:=28674) (before_sound K215 V215) g221G g221T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K221 := extendKnown K215 11 [(221,[]),(245,[32,64,83,96,112])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V221 : Known true K221 := extend_ok (m:=221) V215 low221 (by decide +kernel)
def g231Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf801fffff83ffffee8,0x4d40ac140007c00f83ff])),(BitVec.ofNat 152 (word80 [0x5014028010800102c0,0x48400014210842108421]))),((BitVec.ofNat 152 (word80 [0xfffe003fffc1ff81d5,0x634150a800f801f07c00])),(BitVec.ofNat 152 (word80 [0x60180b00a0040209d4,0x614140006318c6318c63]))),((BitVec.ofNat 152 (word80 [0xffffffc00001fffc97,0x85b446441f003e00001f])),(BitVec.ofNat 152 (word80 [0x80200c02c108140015,0x5244640c6318c6318c6]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffe000021,0x2edc7b20000000007fe0])),(BitVec.ofNat 152 (word80 [0x541502b0001581021,0x69c3b239ce739ce739c]))),((BitVec.ofNat 152 (word80 [0x44,0x903f89b3e0003fff8000])),(BitVec.ofNat 152 (word80 [0x180600c0210602000,0x901089a1084210842108]))),((BitVec.ofNat 152 (word80 [0x33a,0x528a034bffffc0000000])),(BitVec.ofNat 152 (word80 [0x6018030042180402a,0x28a000a108421084210]))),(0x0,0x0)]
def g231C : List ColumnInfo := [(2,0,229,0,8)]
def g231A : List (List Nat) := [[],[118]]
def g231D8 (j : Nat) := if j=0 then 0x7f else 0
def g231L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g231D8)
  | _ => emptyPacking
def g231I (_ _ : Nat) : Option (Nat × Nat) := none
def g231 : Forest := ⟨231,8,fun i => g231Y[i]?.getD (0,0),g231C,g231A,g231L,g231I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P8_0 : block g231 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B8 : block g231 8 0 1=true := g231P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231T : checkedTables g231 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g231 0 0 0 = true)
  · exact (rfl : block g231 1 0 0 = true)
  · exact (rfl : block g231 2 0 0 = true)
  · exact (rfl : block g231 3 0 0 = true)
  · exact (rfl : block g231 4 0 0 = true)
  · exact (rfl : block g231 5 0 0 = true)
  · exact (rfl : block g231 6 0 0 = true)
  · exact (rfl : block g231 7 0 0 = true)
  · exact g231B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231G : graphValid g231 (boundsBefore K221) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low231 : Lower true (varsX 231) (graphGoal 231) 9 := lower_forest (g:=g231) (i:=0) (hints:=82) (before_sound K221 V221) g231G g231T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K231 := extendKnown K221 9 [(231,[]),(243,[66,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V231 : Known true K231 := extend_ok (m:=231) V221 low231 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff83ff83fff82f9,0xc960a8100007c1f003e0])),(BitVec.ofNat 152 (word80 [0xa8050809080010ad1,0x496000106318c6318c63]))),((BitVec.ofNat 152 (word80 [0xffc0003fffc1fffdc4,0x634114ac00f83e007c1f])),(BitVec.ofNat 152 (word80 [0x300610020040201c0,0x60410004210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffc00001fffc97,0x853646441f00000f801f])),(BitVec.ofNat 152 (word80 [0x4c048004c108240015,0x85260440c6318c6318c6]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffe000021,0x2e5c7b200000000fffe0])),(BitVec.ofNat 152 (word80 [0x902900290001481020,0x2187b2318c6318c6318]))),((BitVec.ofNat 152 (word80 [0x44,0x90bf89b3e0003ff00000])),(BitVec.ofNat 152 (word80 [0xe00e020e0210702004,0x809689a18c6318c6318c]))),((BitVec.ofNat 152 (word80 [0x33a,0x528a034bffffc0000000])),(BitVec.ofNat 152 (word80 [0x300430042180402a,0x1208020a108421084210]))),(0x0,0x0)]
def g235C : List ColumnInfo := [(1,0,234,0,7),(32,0,203,0,7),(8,0,227,0,6),(64,0,171,0,6),(10,0,225,0,5),(34,0,201,0,5),(65,0,170,0,5),(129,0,106,0,5),(192,0,43,0,5),(3,0,232,0,4)]
def g235A : List (List Nat) := [[],[80,113,99]]
def g235D5 := limbs80 #[#[0x3e8b8aa6887515354510,0x2b2080d1816edd16544]]
def g235D6 := limbs80 #[#[0x654d10fc54510fc50510,0xf0f00fe59510fe59110f,0x213888c084e2230266b4,0xe9843028c0c48]]
def g235H6 (j : Nat) := if j=0 then 0x1c8c000137880 else 0
def g235D7 := limbs80 #[#[0xf80fea17f547fa83f910,0x918110201388905a6e4,0x118208246082]]
def g235H7 := limbs80 #[#[0xf200001000,0x23000000000000008461,0x99000000000000000000]]
def g235D8 (j : Nat) := if j=0 then 0x841013f else 0
def g235H8 := limbs80 #[#[0x1b7400000803b,0x44f2000000]]
def g235L : Nat → Packing
  | 5 => (3,3,4,0,0,5,0,g235D5)
  | 6 => (5,2,4,0,0,7,0,g235D6)
  | 7 => (4,1,4,0,0,7,0,g235D7)
  | 8 => (1,0,4,0,0,0,0,g235D8)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 11 0 7 2 1 g235H6
  | 7 => lookupWord 1 31 0 8 3 1 g235H7
  | 8 => lookupWord 1 17 0 7 2 1 g235H8
  | _ => fun _ => none
def g235 : Forest := ⟨235,8,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_0 : block g235 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_1 : block g235 5 1 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B5 : block g235 5 0 3=true := (@block_merge g235 5 0 1 2 g235P5_0 g235P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_0 : block g235 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_3 : block g235 6 3 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B6 : block g235 6 0 5=true := (@block_merge g235 6 0 3 2 g235P6_0 g235P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_1 : block g235 7 1 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 4=true := (@block_merge g235 7 0 1 3 g235P7_0 g235P7_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_0 : block g235 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B8 : block g235 8 0 1=true := g235P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235T : checkedTables g235 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g235 0 0 0 = true)
  · exact (rfl : block g235 1 0 0 = true)
  · exact (rfl : block g235 2 0 0 = true)
  · exact (rfl : block g235 3 0 0 = true)
  · exact (rfl : block g235 4 0 0 = true)
  · exact g235B5
  · exact g235B6
  · exact g235B7
  · exact g235B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235G : graphValid g235 (boundsBefore K231) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low235 : Lower true (varsX 235) (graphGoal 235) 9 := lower_forest (g:=g235) (i:=0) (hints:=4149) (before_sound K231 V231) g235G g235T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K235 := extendKnown K231 9 [(235,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V231 low235 (by decide +kernel)
def g238Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3ffe0ffffffff722a,0x900f2b00000fc0fc0fff])),(BitVec.ofNat 152 (word80 [0x28014200400040320a,0x30201041041041041]))),((BitVec.ofNat 152 (word80 [0xfc0000ffe0ffe03942,0xc762f08003f03f000000])),(BitVec.ofNat 152 (word80 [0x301584028204823802,0xc442f0871c71c71c71c7]))),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad84,0xb0d842c0fc000003f03f])),(BitVec.ofNat 152 (word80 [0x404600130411000980,0xb0d8400a28a28a28a28a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6956a9c000000003ffc0])),(BitVec.ofNat 152 (word80 [0x829800a400a6048045,0x4904a9f4d34d34d34d34]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc3f00003ffc0000])),(BitVec.ofNat 152 (word80 [0xe008380838088160,0x18b00c18618618618618]))),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x30010c010c0104411,0x3000160820820820820]))),(0x0,0x0)]
def g238C : List ColumnInfo := [(2,0,236,0,7),(4,0,234,0,7),(8,0,230,0,7),(32,0,206,0,7),(64,0,174,0,7),(128,0,110,0,7),(0,4,42,192,6),(2,32,196,8,5),(8,32,196,2,5),(34,0,204,0,5),(36,0,202,0,5),(64,4,42,128,5),(96,0,142,0,5),(128,4,42,64,5),(132,0,106,0,5),(10,0,196,0,4),(10,32,196,0,4),(42,0,196,0,4),(44,0,194,0,4),(66,0,172,0,4),(72,0,166,0,4),(100,0,138,0,4),(136,0,102,0,4),(192,0,42,0,4),(192,4,42,0,4),(196,0,42,0,4)]
def g238A : List (List Nat) := [[],[113,82,99]]
def g238D5 (j : Nat) := if j=0 then 0x3ca5514254120 else 0
def g238D6 := limbs80 #[#[0x3d8a1280887515354110,0xed2a4a8241dc5495044,0x83f4a12a0904dd75d8d2,0x40f5aa8a1241de551504,0x803d6a9284a077952541,0xa9a822a11b98128d05,0x44021018084c40603181,0x2030d842005040207043,0x6040]]
def g238H6 (j : Nat) := if j=0 then 0xe0 else 0
def g238D7 := limbs80 #[#[0x554d10fc54110fc50110,0xd8d20f594f10f594d10f,0x4910fd50910bfd8910b7,0xb10fd50b10fdd8910fd5,0x20fb50920fe54120fd54,0xbf59520bf59120fb549,0xbfd8940ef50940fe5414,0xfd8142bfd8950bfd9540,0x55120ff54520ff50520b,0x950ff54940ff54530ff,0x9b1e4651443d08800ff5,0x654b9133fceb35cc32bc,0x9f9f65b8ca0279dbe61d,0x818134fcb719bdedcb22,0x9301182016320603278c,0x440c05972611e20e2210,0x440c8440c046080440c0,0xa1e1484078c948066480,0x143480e5a32520214231,0xc06588862a405284d211,0x4c5284c8c116406261c,0x8b2020310609884408d2,0xc315088811a5080b140,0x20e0c11742307890c706,0x3040a0660b1026]]
def g238H7 := limbs80 #[#[0x12a1e08ca002380389d8,0x6b28a028566000079b13,0x1]]
def g238D8 := limbs80 #[#[0xd30fe907f443ee21f510,0x83fd31fe90ff543fa81f,0xb44b1989024007f50bfa,0x18c061016952c8d421bc,0x4070c141810148065014,0x101a52554044460e5921,0x80850238584064c40156,0x4984078a055811540249,0x8d4102]]
def g238H8 := limbs80 #[#[0x2bc68e104e0c804a080,0x288c00a4e729b2cac2c0,0xb002d0b370e2db688039,0x1e68c6a0c00624000001,0x1258ea0ac1cc8799ab64,0x792055002d7c1182263d,0x50022ecd494bc3e7ae20,0xa3ff14304]]
def g238D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g238H9 := limbs80 #[#[0x7440000e3000000030,0xb1003d2000010c0033,0x0,0x15700000000000000,0x29000c1190000000000,0xa01560b2e1c00000,0xa0000000000000650e00,0x1b200000006]]
def g238L : Nat → Packing
  | 5 => (1,4,5,0,0,0,0,g238D5)
  | 6 => (10,3,5,0,0,8,0,g238D6)
  | 7 => (29,2,5,0,0,10,0,g238D7)
  | 8 => (11,1,5,0,0,9,0,g238D8)
  | 9 => (1,0,5,0,0,0,0,g238D9)
  | _ => emptyPacking
def g238I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g238H6
  | 7 => lookupWord 3 17 3 9 4 1 g238H7
  | 8 => lookupWord 11 53 6 10 5 1 g238H8
  | 9 => lookupWord 4 71 2 9 4 1 g238H9
  | _ => fun _ => none
def g238 : Forest := ⟨238,9,fun i => g238Y[i]?.getD (0,0),g238C,g238A,g238L,g238I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P5_0 : block g238 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B5 : block g238 5 0 1=true := g238P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_0 : block g238 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_1 : block g238 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P6_5 : block g238 6 5 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B6 : block g238 6 0 10=true := (@block_merge g238 6 0 1 9 g238P6_0 (@block_merge g238 6 1 4 5 g238P6_1 g238P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_0 : block g238 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_6 : block g238 7 6 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P7_23 : block g238 7 23 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B7 : block g238 7 0 29=true := (@block_merge g238 7 0 6 23 g238P7_0 (@block_merge g238 7 6 17 6 g238P7_6 g238P7_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P8_0 : block g238 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P8_2 : block g238 8 2 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B8 : block g238 8 0 11=true := (@block_merge g238 8 0 2 9 g238P8_0 g238P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P9_0 : block g238 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B9 : block g238 9 0 1=true := g238P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238T : checkedTables g238 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g238 0 0 0 = true)
  · exact (rfl : block g238 1 0 0 = true)
  · exact (rfl : block g238 2 0 0 = true)
  · exact (rfl : block g238 3 0 0 = true)
  · exact (rfl : block g238 4 0 0 = true)
  · exact g238B5
  · exact g238B6
  · exact g238B7
  · exact g238B8
  · exact g238B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238G : graphValid g238 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low238 : Lower true (varsX 238) (graphGoal 238) 10 := lower_forest (g:=g238) (i:=0) (hints:=286266928) (before_sound K235 V235) g238G g238T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K238 := extendKnown K235 10 [(238,[]),(250,[66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V238 : Known true K238 := extend_ok (m:=238) V235 low238 (by decide +kernel)
def g246Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc007ffffffffe07b2e,0xa0072900000fc003ffc0])),(BitVec.ofNat 152 (word80 [0x81500a024000423b0a,0xa00300030c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xfff800ffe0ffff3042,0xc76ab28003f000fc003f])),(BitVec.ofNat 152 (word80 [0x604c008204803002,0x4442b205145145145145]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad84,0xb05846c0fc003f00003f])),(BitVec.ofNat 152 (word80 [0x180100b0409000984,0xb01800ca28a28a28a28a]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6956adc0000000000fc0])),(BitVec.ofNat 152 (word80 [0x2a0560ac00ae048045,0x4954adfcf3cf3cf3cf3c]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1d83f00003ffff000])),(BitVec.ofNat 152 (word80 [0xc0180300830088070,0x8204810410410410410]))),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300600c010c0104401,0x3800520820820820820]))),(0x0,0x0)]
def g246C : List ColumnInfo := [(0,32,212,2,8),(32,0,214,0,8),(2,32,212,0,7),(4,0,242,0,7),(16,0,230,0,7),(64,0,182,0,7),(128,0,118,0,7),(20,0,226,0,5),(68,0,178,0,4),(80,0,166,0,4),(132,0,114,0,4),(144,0,102,0,4)]
def g246A : List (List Nat) := [[],[118],[66],[66,118]]
def g246D5 := limbs80 #[#[0x50951507c95515250521,0x201e0f2552]]
def g246D6 := limbs80 #[#[0x79aaa2a2a0fa54250521,0x1fcaa4a0a433bdc96550,0x7daa12a2a0fb5545052,0xbeee2b2a83cf551525,0x5e41c48578726c5f4b22,0xf1e01710d0d2f21788,0x4022010001]]
def g246H6 (j : Nat) := if j=0 then 0x21b else 0
def g246D7 := limbs80 #[#[0xd54541bf59121fd50521,0x55141bfd8941ef50941f,0x8554bfd9541bf59541ef,0x541ff54941ff55121bfd,0xffd8554ff58554ff59,0xe94a963f1a4ae3f15048,0x1c8c7254717fdced867a,0x880f25a51892151b11f2,0x1db2205248c45c948c72,0x5a51321c8c458f258653,0x314e6c86116c8810a223,0x610b2021a34505471a5d,0x4c5288954c704c728851,0x1a5c70]]
def g246H7 := limbs80 #[#[0x603a00000009a90c01c2,0x4907003300000006378d,0x2700000f0d15]]
def g246D8 := limbs80 #[#[0xc69a9007f553fa83fd21,0x90d145a832c871da3591,0x11a4cc5]]
def g246H8 := limbs80 #[#[0xb2000000000020e50,0x2cb0037500,0x1c5000000000000,0x260c45e571c000000000,0x80400000002540000,0xec310025444300000,0x3c600,0x12da0be8102660028aeb,0x374300]]
def g246D9 (j : Nat) := if j=0 then 0x1654321bf else 0
def g246H9 := limbs80 #[#[0xcdf52199d2000000,0x80]]
def g246L : Nat → Packing
  | 5 => (2,4,4,0,0,4,0,g246D5)
  | 6 => (8,3,4,0,0,8,0,g246D6)
  | 7 => (14,2,4,0,0,9,0,g246D7)
  | 8 => (3,1,4,0,0,7,0,g246D8)
  | 9 => (1,0,4,0,0,0,0,g246D9)
  | _ => emptyPacking
def g246I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 3 0 5 1 0 g246H6
  | 7 => lookupWord 3 23 0 9 3 2 g246H7
  | 8 => lookupWord 6 67 3 10 4 2 g246H8
  | 9 => lookupWord 1 11 0 8 2 2 g246H9
  | _ => fun _ => none
def g246 : Forest := ⟨246,9,fun i => g246Y[i]?.getD (0,0),g246C,g246A,g246L,g246I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P5_0 : block g246 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B5 : block g246 5 0 2=true := g246P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P6_0 : block g246 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P6_3 : block g246 6 3 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B6 : block g246 6 0 8=true := (@block_merge g246 6 0 3 5 g246P6_0 g246P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P7_0 : block g246 7 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P7_9 : block g246 7 9 5=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B7 : block g246 7 0 14=true := (@block_merge g246 7 0 9 5 g246P7_0 g246P7_9)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P8_0 : block g246 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B8 : block g246 8 0 3=true := g246P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P9_0 : block g246 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B9 : block g246 9 0 1=true := g246P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246T : checkedTables g246 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g246 0 0 0 = true)
  · exact (rfl : block g246 1 0 0 = true)
  · exact (rfl : block g246 2 0 0 = true)
  · exact (rfl : block g246 3 0 0 = true)
  · exact (rfl : block g246 4 0 0 = true)
  · exact g246B5
  · exact g246B6
  · exact g246B7
  · exact g246B8
  · exact g246B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246G : graphValid g246 (boundsBefore K238) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low246 : Lower true (varsX 246) (graphGoal 246) 10 := lower_forest (g:=g246) (i:=0) (hints:=286393424) (before_sound K238 V238) g246G g246T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K246 := extendKnown K238 10 [(246,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V246 : Known true K246 := extend_ok (m:=246) V238 low246 (by decide +kernel)
def g127Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x8c636947e400000000,0xffc00003ff003ff003ff])),(BitVec.ofNat 152 (word80 [0x84434841a400501405,0x1405014050140501405]))),((BitVec.ofNat 152 (word80 [0x81e981d880000003ff,0xffc0000000ffc00])),(BitVec.ofNat 152 (word80 [0x80e101888001304c13,0x4c1304c1304c1304c13]))),((BitVec.ofNat 152 (word80 [0x1037109618800ffc00,0xffc00003ff])),(BitVec.ofNat 152 (word80 [0x102010960084a1284a,0x1284a1284a1284a1284a]))),((BitVec.ofNat 152 (word80 [0x64108cf04580000000,0x3ff0000000000ffc00])),(BitVec.ofNat 152 (word80 [0x24108c704492c4b12c,0x4b12c4b12c4b12c4b12c]))),((BitVec.ofNat 152 (word80 [0x2714d7088afff00000,0xfffff00000])),(BitVec.ofNat 152 (word80 [0x23148308080b02c0b0,0x2c0b02c0b02c0b02c0b0]))),((BitVec.ofNat 152 (word80 [0xf9881a2a3b00000000,0x3fffffff0000000000])),(BitVec.ofNat 152 (word80 [0x590812021b2c0b02c0,0xb02c0b02c0b02c0b02c0]))),((BitVec.ofNat 152 (word80 [0x12402621577fffffff,0xffc00000000000000000])),(BitVec.ofNat 152 (word80 [0x242053700c0300,0xc0300c0300c0300c0300]))),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(1,0,126,0,10),(2,0,125,0,10),(32,0,95,0,10),(64,0,63,0,10),(0,8,85,34,9),(4,0,123,0,9),(8,0,119,0,9),(16,0,111,0,9),(0,4,42,81,7),(36,0,91,0,7)]
def g127A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g127D9 := limbs80 #[#[0x1f003af21aa5d750d52,0x8975b1cf01c9897531cf,0x9]]
def g127D10 := limbs80 #[#[0xff50bde43f750f7d52,0x701ad4121319c08ed497,0xc67020e68ca7018e48ca,0xb50f22]]
def g127H10 (j : Nat) := if j=0 then 0x270 else 0
def g127D11 (j : Nat) := if j=0 then 0xeac8246047f else 0
def g127H11 (j : Nat) := if j=0 then 0xab3004001000000 else 0
def g127L : Nat → Packing
  | 9 => (2,2,4,0,0,6,0,g127D9)
  | 10 => (4,1,4,0,0,7,0,g127D10)
  | 11 => (1,0,4,0,0,0,0,g127D11)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupWord 1 2 0 5 1 0 g127H10
  | 11 => lookupWord 1 11 0 6 2 0 g127H11
  | _ => fun _ => none
def g127 : Forest := ⟨127,11,fun i => g127Y[i]?.getD (0,0),g127C,g127A,g127L,g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_0 : block g127 9 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B9 : block g127 9 0 2=true := g127P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_0 : block g127 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_3 : block g127 10 3 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B10 : block g127 10 0 4=true := (@block_merge g127 10 0 3 1 g127P10_0 g127P10_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P11_0 : block g127 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B11 : block g127 11 0 1=true := g127P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127T : checkedTables g127 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g127 0 0 0 = true)
  · exact (rfl : block g127 1 0 0 = true)
  · exact (rfl : block g127 2 0 0 = true)
  · exact (rfl : block g127 3 0 0 = true)
  · exact (rfl : block g127 4 0 0 = true)
  · exact (rfl : block g127 5 0 0 = true)
  · exact (rfl : block g127 6 0 0 = true)
  · exact (rfl : block g127 7 0 0 = true)
  · exact (rfl : block g127 8 0 0 = true)
  · exact g127B9
  · exact g127B10
  · exact g127B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K246) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 12 := lower_forest (g:=g127) (i:=0) (hints:=4146) (before_sound K246 V246) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K246 12 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V246 low127 (by decide +kernel)
def g191Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x88674e51ac00000000,0xff80001ff007fc01ff])),(BitVec.ofNat 152 (word80 [0x260e110c0028140a,0x5028140a05028140a05]))),((BitVec.ofNat 152 (word80 [0x110484f48310000001,0xff00003fe0000003fe00])),(BitVec.ofNat 152 (word80 [0x100404608210984c26,0x130984c26130984c2613]))),((BitVec.ofNat 152 (word80 [0x84807d2cf0800003fe,0xff80001ff])),(BitVec.ofNat 152 (word80 [0x8480402ca082512894,0x4a25128944a25128944a]))),((BitVec.ofNat 152 (word80 [0x9ab820be0c6007fc00,0x7fc000000003fe00])),(BitVec.ofNat 152 (word80 [0x88a8209e0c2160b058,0x2c160b0582c160b0582c]))),((BitVec.ofNat 152 (word80 [0x692c32c842aff80000,0xffffc0000])),(BitVec.ofNat 152 (word80 [0x90830c0422582c160,0xb0582c160b0582c160b0]))),((BitVec.ofNat 152 (word80 [0x2748810167d0000000,0x7ffffff000000000])),(BitVec.ofNat 152 (word80 [0x2740810061ce070381,0xc0e070381c0e070381c0]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64938102186fffffff,0xffff8000000000000000])),(BitVec.ofNat 152 (word80 [0x601181001048040201,0x804020100804020100]))),(0x0,0x0)]
def g191C : List ColumnInfo := [(32,0,159,0,11)]
def g191A : List (List Nat) := [[],[66],[49],[49,66]]
def g191D11 (j : Nat) := if j=0 then 0xff else 0
def g191L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g191D11)
  | _ => emptyPacking
def g191I (_ _ : Nat) : Option (Nat × Nat) := none
def g191 : Forest := ⟨191,11,fun i => g191Y[i]?.getD (0,0),g191C,g191A,g191L,g191I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P11_0 : block g191 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B11 : block g191 11 0 1=true := g191P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191T : checkedTables g191 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g191 0 0 0 = true)
  · exact (rfl : block g191 1 0 0 = true)
  · exact (rfl : block g191 2 0 0 = true)
  · exact (rfl : block g191 3 0 0 = true)
  · exact (rfl : block g191 4 0 0 = true)
  · exact (rfl : block g191 5 0 0 = true)
  · exact (rfl : block g191 6 0 0 = true)
  · exact (rfl : block g191 7 0 0 = true)
  · exact (rfl : block g191 8 0 0 = true)
  · exact (rfl : block g191 9 0 0 = true)
  · exact (rfl : block g191 10 0 0 = true)
  · exact g191B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191G : graphValid g191 (boundsBefore K127) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low191 : Lower true (varsX 191) (graphGoal 191) 12 := lower_forest (g:=g191) (i:=0) (hints:=4146) (before_sound K127 V127) g191G g191T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K191 := extendKnown K127 12 [(191,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V191 : Known true K191 := extend_ok (m:=191) V127 low191 (by decide +kernel)
def g223Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x58d09da10900000000,0xff000000ff00ff00ff])),(BitVec.ofNat 152 (word80 [0x50009c810105050505,0x5050505050505050505]))),((BitVec.ofNat 152 (word80 [0xc15b781b8400000000,0xff000000ff000000ff00])),(BitVec.ofNat 152 (word80 [0xc15258180413131313,0x13131313131313131313]))),((BitVec.ofNat 152 (word80 [0x2e3a418000000000ff,0xff0000ff0000ff])),(BitVec.ofNat 152 (word80 [0x2c1a4100000a0a0a0a,0xa0a0a0a0a0a0a0a0a0a]))),((BitVec.ofNat 152 (word80 [0x7b8f8007aa0000ff00,0xff00])),(BitVec.ofNat 152 (word80 [0x3a8d8007aa6c6c6c6c,0x6c6c6c6c6c6c6c6c6c6c]))),((BitVec.ofNat 152 (word80 [0x80e48a4a1300ff0000,0xff000000ffff0000])),(BitVec.ofNat 152 (word80 [0x80e0020a1230303030,0x30303030303030303030]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x920562644eff000000,0xffffffff00000000])),(BitVec.ofNat 152 (word80 [0x20520644840404040,0x40404040404040404040]))),((BitVec.ofNat 152 (word80 [0x2400141c70ffffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x80808080,0x80808080808080808080]))),(0x0,0x0)]
def g223C : List ColumnInfo := [(2,0,221,0,11),(64,0,159,0,11),(1,0,222,0,10),(4,0,219,0,10),(10,0,213,0,10),(16,0,207,0,10),(128,0,95,0,10),(24,0,199,0,8),(5,0,218,0,7),(17,0,206,0,7),(20,0,203,0,7),(129,0,94,0,7),(130,8,85,0,7),(132,0,91,0,7),(144,0,79,0,7),(21,0,202,0,5),(29,0,194,0,4),(85,0,138,0,4),(131,8,84,0,4),(133,0,90,0,4),(145,0,78,0,4),(148,0,75,0,4),(129,4,10,80,3),(192,4,10,17,3),(11,4,0,208,2),(69,16,10,128,2),(74,4,0,145,2),(133,16,10,64,2),(138,4,0,81,2),(193,4,10,16,2)]
def g223A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g223D7 := limbs80 #[#[0x60482ea9a6e614258120,0xd16258120eaae1174589,0xa65174589604836a9945,0x483aa994e116258120f2,0x7650920fa26896450d60,0x81985d9424827aba0661,0x27a9a0e5d8650920b6ae,0x50d20de2649905914348,0x9061d64482c9da6a5d64,0xa9865c98050960c7ae4b,0x960eaa61b9260142583a,0x601425836a986e498050,0xa26198050960baae8986,0xbaae818758942583aab,0x942582ea9a0e1d625096,0xe418750960daae4b9061,0x2ee8184dd1625835ab92,0x50ae9ba06496450d60b,0xb825c142aab69a985897,0x68382e017650ababa061,0xc4258681383406800aea,0xbc6617e56940448f8378,0xa09f2629222e851f0759,0x401d0be40742bbad4aea,0xe4074442c5a090b16820,0x5c299582f8019100e00f,0x1910030742f80170be00,0x84140fe0064230be00b8,0x2a940f0e8312c3a0be0f,0x5b420e830a83a082a0e8,0xe407420401d0be407420,0x64203be40743f80170b],#[0x1d0be005c2f901d0b0c,0xf8]]
set_option maxRecDepth 16000 in
def g223D8 := limbs80 #[#[0xa12809076a5d94250120,0x41ea96458940483b56ec,0x594258120d74c32c4a02,0x483d9286b12c0907aa6,0x5ba2c4b0241ce9745896,0xac0906bae116258120e7,0xba942e1160483d32c8a1,0x8050920dd4c3700a1241,0x82f5720c3284905ea65b,0x1300a12c1c9d76591434,0x4b05eae498050960f54b,0xf92619425835730cc028,0x50960ad7c930ea12c16a,0x95a85ba2c4b056b64a87,0xc4b8285c9d6450f72583,0x16abe19625c142e57bb2,0xdd96250a75b2dc12e0a,0x1209d6c8704bb2856ad9,0x328b1280907ea5d94250,0xa0241ee98658940483f5,0x6ee517650120bddca2ec,0x960483f5330a12c0907,0xf74ba2c4b0241fab985,0x4b22c0907ba611625812,0x241eb97459160483dd32,0xe498458120dddc22e8b0,0x42483f52edc0284905fa,0xd64c2eca12417ad985d9,0x32849076b6617650920e,0x17af9761942483f5720c,0x96450d20fccc82c8a1a4,0x483b3b2eb2286907a75d],#[0xc1300b2241d9e9759143,0xc8906eb6097459120df4,0xbf945d96448397aecba2,0x759120adfca30eb2241c,0x33f720c3ac8904fee418,0x50eb22415bd94a1d6448,0x9047f6628759120a7ecb,0x945d9744827f321c3ac8,0x960afdc8308bb2415bf,0x5724c0284b07ea5c9805,0x4a12c1eb98660142583f,0x7abe1d6250960f56c3ac,0x5c942583d5b0cb9284b0,0x60f5dc830ca12c1daf87,0x20c3a84b07abe4986509,0x12c17af9261d42582f77,0xbe498750960eddc830ea,0xd42582b7b3143a84b076,0xb5ecb70ea12c17b990e1,0xba2c4b05bbe497458960,0xc1e9d6450d7258397b09,0x61625c142f4ec92c8a1a,0x50bb5aedc12e0a16eba,0x6cb704b8285bad86e097,0x2e0a16eb5db825c142bd,0x7af925d97050af7720bb,0x765c142eddc82ecb8285,0xaf5f24c32e0a176be49,0x930db8285daf925db705,0x4a17abdd98058942dd7c,0xf826017650af5b2ec02c,0x5d942bd7c9300bb285ba],#[0x75f25c02eca16ebe0b80,0xb22877ad90e097650b,0x5e7e498059143dcec13,0xf414707c82ac0cc04500,0x680a504c22250f906fc2,0x8823fc1e00dc866c3031,0x2b51524a2c4e325811f4,0xcf063c3049758b6a582,0xd3cc1d94e8871136f1ad,0xf51b88b243fa1790447d,0xe74da26052d293f48f23,0xbd5572a86532a8814109,0xbdf5d62e2d6d4b4058fa,0x336d974c99637b0cd824,0xcdbc6c4b5a1a8ed1d67e,0xf3a75cf8e5b71d3841bc,0x86f997c0bd39e48efa75,0x52420e0b30418073f91f,0x30b16489d44661f10ce8,0x92ec8ce4251f18e3c69a,0x8864d45b9a4be108f907,0x42e26f8423e41dcde40,0xc10bb4b43f0847c8450f,0xacb824583fc3e42d100b,0x23e41f04e5f084458283,0x4787c8282216e593784,0x60ce505f8423e4141ce5,0x17e40e8bc31722fc2191,0x25c23c9e105068604786,0x3784302f801ee6f08605,0x9a4b92f8458191885e0b,0x56948de407f84963a20],#[0x20e87e30241fe4f08706,0xc9e10c0c46d1d081fe1f,0x77938de10c0bc21503b,0x5f903a280fc84bf08605,0x860ad1f8432121415e18,0x27c21c17c811084de408,0xbc21814c5e4088603f20,0x60682dcde4088a03f203,0xf20446077930410f0934,0x417e409844407136860b,0x1fe40e8a0bf203fc2131,0xde4088a8bf207430722c,0x4b97c343f202c70b0224,0x160f06e0bc3e4170e2e4,0x1d0c5d0b04c9bc8111a,0x1d12160ff27842828242,0xb0d060e2586835292fc8,0x617903a203c961a0c0a4,0x4b0fc02e0c8a160d040a,0xcb0321f089a4b1606450,0x81fe4f08b8796064207,0xfc81114140f0e868d85d,0xd05a97c9e1098c8de122,0xaf90221a97c9e109880,0x1817c8110c1fe40af844,0x85429a6f204455379022,0x92cc110d17a661790222,0x3a204d1688f27842a37,0x543a0fc0100e860825f9,0x84bf2074307f903a1e94,0x43f00403a183497e40e8,0x40702b85e40e8a0ef207],#[0x7027c81d101c4bf2074,0x183c2c1a0c1e4bf20744,0x40e86090807435292c34,0x101d0b46f93c214181de,0x51be10906c40700fc81d,0x88160d040e1530a18191,0x7441305834182bc0100e,0xa1328bc81d1745e0080,0x3a1e8bc0100e880f0e84,0x1d1015a2f2074407f90,0xe40e860af20743d17802,0xf158683a28afc81d1015,0xa258bc81d0c1e160d060,0x1d0c45e40e860ab17903,0xc0c86633163032238bc8,0x138]]
def g223H8 := limbs80 #[#[0x2935016319581953a045,0x82403c0040983221d4a,0x400347111b0c0000000,0x38b800001e04000005,0x11a2542b58a730,0x18000010134800000000,0x7179154461630a0028]]
set_option maxRecDepth 16000 in
def g223D9 := limbs80 #[#[0xfa94258120fa94250120,0xfab8050920ee96258120,0xdaf7650920dad7650920,0xe9d6450d60ead6250960,0xbaf8058942baf825c142,0xbaf825d942eaf7658942,0xdf97650120fe96250120,0xfd94358120dfb7650120,0xdf97458120ef96458120,0xbfb8458120dfb7458120,0xfad8650920fad7650920,0xf9d6450d20faf8650920,0xddf7650d20ddd7650d20,0x9fd8759120cfd7659120,0x9fd86dd1209ff865d120,0x9fd84dd9209ff845d920,0xfad7250960fb98050960,0xdbd8750960ebd8650960,0xedd4358960dbe8750960,0xddd43dc960cff7458960,0xfad625c1429fd84dc960,0xdbd765c142faf825c142,0xbbf865c142dbf765c142,0xdbd76dc142fad62dc142,0xfad8058942bbd86dc142,0xfaf825d942bbf805d942,0xf9d8059143bbd80dd942,0xff97458120ff97650120,0xfdd7650d20ff98458120,0xfbd7459120ff98059120,0xdfd8759120efd7659120,0xdfe8759120bfd8759120],#[0xdfd765d120bff8759120,0xbff845d920dfd865d120,0xdff845d920dfd845d920,0xfbf8750960fbd8750960,0xfdd435c960efd7458960,0xbff845c960dfd745c960,0xfbd865c142fbd765c142,0xfbf805d942fbd805d942,0x28c0f8065021007c000,0x813d093043c1f00dd05d,0x7079c3901ad0cd05dc2a,0x882a514909bc48822910,0xa30ccc65030d1750b7c5,0x7f83d91d90e5c6e03611,0x25311fc8d045121b104c,0xca8852528313cc9c04bd,0xd2ff177cb985b12c7158,0x7cd7869d33d197cc7861,0x6d3af1cfce5871d3811b,0x9d0007e93e91eccf187,0x8d145d227d10886941f2,0x1e42017990e0b9384407,0xb8790865828b0a08a6e,0x8e10ae4142c210f9436,0x52c2294159b0b87909e6,0xb879080a66e1e408143,0xec2e10c191a952c2837,0x40d17982b87902454be3,0x178837842b9050962e1e,0xa978790408e20ae10ee4,0x60be1a511e4213420359,0x112c18159b90444c34d6],#[0x70f842c479078bc365e1,0x908c365e1a611e424b99,0xb182e999787902068b0,0xb87902068ac365e111e4,0x6e4c21a212e970834959,0x1c299b90444a50e0ae16,0x444b06250ec3c2e1192c,0x94479082c1109352e978,0xc3e111e418342f0f0b86,0x6a5e1e4081390442a5c2,0x5e4110f0f0b85944790,0x82a952e8c3f931b84709,0xb846090da508e1e44b1,0xe1e41a211a952e8cab93,0x68f87912c5a54ba3c20f,0x68d8ba365c2e10c1b229,0xe11112142a8d9787902c,0x61a25968f87902c5a365,0x904450fc5090ae1e4a26,0xc3e4e166a21a202b9a8b,0x6e41110899b904440f0a,0x1cae159a8b8790287096,0x4286072b66a2e4e10a18,0x2e1e40d1a28399a8b938,0x929b846082ba6c508456,0xae10e1de4183b170d8b,0x2e1198c1c269b90444e2,0x342c219b9044709630e6,0xc809828b08a6e4111c4c,0x11b18503cb997870f902,0x2793870cb884d4bc22c1,0xac209a6e4111c51202c],#[0x4cbb0836942f904482e,0x4461514c30fc2e1e42e2,0x442ee4110c4f08ba9b90,0xd4bc266e4111f08bb904,0xb13e4111d9b90443134,0xf0b0c3f85979090d65c2,0xd0b08e1e465131e362c4,0x4be41d168c3d2f907450,0x439259787928c2c925a3,0x9790a8d8812e11b14523,0x1318504d3a343c2e8f85,0x42b80407460d08e165e4,0x6850f2ba266e41d189b1,0xa0e62e41d143cad8858]]
def g223H9 := limbs80 #[#[0x110209003026000420,0x5c040110100020,0x806c0000000c1300,0x4d000,0x5494000554c,0x7086817d0e400000010,0x60340000003c1e000000,0x1434217080c000111f,0x29be000000000000000,0x3c42d190000000083c00,0x15200000000000,0x9a5f15f4030000,0x1440000144c00000,0x68e7c1d0000000000000,0x14c00000008500000000,0x7b0310606c07509485d5,0x8000c010000000000042,0x7160c3e108,0x14205800000000003120,0xd0a8000000000000014,0x20f4000000286264e400,0x0,0x32fb40171175030,0x4020402e0b1c5a00,0x0,0x317c0000001c05b044,0x4026c3b00000,0x119c00010cc000b0c800,0x308300000007180000,0xc3000000000,0x0,0x4f80bc0000003c23000],#[0x10000059cc0980000003,0x5118c00010b800000008,0x619b436f148000000141,0xd4f60d00002046,0x80000000000a06944e0,0x102d0000000000000054,0xc4300000000000000000,0x3449042580f0000,0x119e000000000000,0x151d0000000000000,0x7c838000259d0000000,0x142800000003,0x2c0e000348100,0x4410000c9c91a2126000,0x3f2157ca870190200000,0x1d60000000010860000c,0xe19523f8061012316ec5,0x2f92400000000000000,0x100000000c351201908a,0x2c1c00000000000000d1,0xb0ac000000,0x29000000011780000000,0x30000000000000000020,0x44bd84a000318,0x15800000000000000000,0xdf1b31153c270000000a,0xc00000000000002d38b0,0xc4b00000000000000411,0x3ac4fc0000000000f066,0x1802800000000000000c,0x90000000186,0x2059]]
def g223D10 := limbs80 #[#[0xd6450fd6b1285eb50920,0x1a41fe58120ff2809079,0x20bfee8905fd74483eea,0x7bd42582ffbb2417f5d9,0xfb92c1bf58960f7e84b0,0xc142f7ae0a17dd43582f,0x907bf7650bdebb285efd,0x3febb241ff5d120ffac8,0x7189e0dc0dc007fd7258,0xa79476848e69a42b0468,0xe7bce9dbbb39612b8154,0x97342c39079bb2622d40,0xc186838b89361c838806,0x434b930902428ec78b08,0x588ca9b0c3c838911981,0x390a4e92125c30d61120,0xc8205142446686961612,0xb11953428787212192e1,0x91e1c84054d872081468,0x1a1234b8720c9658a8d0,0x1c82c51a2f2c2c28f20f,0x72112f1c24b8460c151e,0x8b0e414345159a1a2c24,0xa1a28ac50d361c83a60a,0xe184988e4282a24d8720,0x4664b0b211217081c961,0xe10d1795361c82091424,0x131a232a3c3905904]]
def g223H10 := limbs80 #[#[0xb300040105140047,0xe0c10c4000148ad03440,0x8df045d26624c0000000,0xe0001013801103651078,0x13a0000000000148,0x201276f400000030c8,0xf1419e040000c0e00000,0x210d60ad442a43d8a640,0x590f0b141e313c408000,0x20000000041c0000000,0x490bfc187103c3e80958,0xf0a400000015ba40dc42,0x12dc01c0a903af2db90e,0x1421f054000f0a34142,0x204ef070000c12400000,0x83474300000000000000,0x280064d6432d4d8,0xf901f422609c48c28440,0xf0f40000001039a10f80,0x0,0x0,0xdc037058000000301f00,0xc20e08c42e0000000211,0x48826a40c0003c354038,0xa634000000044400031,0x43370ec000000000,0x3644dd099c90866a911,0x14489076c4c3448000e,0x18300002510b11800000,0xb0c70450000000000,0x4ae06acb80000000a630,0x3d37d01583f502b0],#[0x1bc09000041730b400,0x906dc0b]]
def g223D11 := limbs80 #[#[0x60ff483dd43efd0bbd42,0x8838641ad21150a803fd,0x584c1e6883161906166,0x41c89a50838641c78e21,0xb96318286]]
def g223H11 := limbs80 #[#[0x42c220608,0x600000000000f2400205,0x587000001c2b9,0x4400000000000000000,0x782000003c980039d,0xb18dae60014848800000,0x149207d959184031,0x1a27808000008b4000,0x1ca383000000002c2000,0x2c000140000000010e00,0x21800000000000000006,0x381800688001]]
def g223D12 (j : Nat) := if j=0 then 0x18a3104837f else 0
def g223H12 := limbs80 #[#[0xb040000383b0084b51,0x5bb2c00a9000a08]]
def g223L : Nat → Packing
  | 7 => (26,5,5,0,0,10,0,g223D7)
  | 8 => (105,4,5,0,0,13,0,g223D8)
  | 9 => (80,3,5,0,0,13,0,g223D9)
  | 10 => (23,2,5,0,0,11,0,g223D10)
  | 11 => (5,1,5,0,0,8,0,g223D11)
  | 12 => (1,0,5,0,0,0,0,g223D12)
  | _ => emptyPacking
def g223I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 7 47 5 11 5 2 g223H8
  | 9 => lookupWord 35 353 4 14 7 3 g223H9
  | 10 => lookupWord 27 179 6 14 7 3 g223H10
  | 11 => lookupWord 8 83 3 11 5 2 g223H11
  | 12 => lookupWord 2 17 1 10 3 3 g223H12
  | _ => fun _ => none
def g223 : Forest := ⟨223,12,fun i => g223Y[i]?.getD (0,0),g223C,g223A,g223L,g223I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P7_0 : block g223 7 0 26=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B7 : block g223 7 0 26=true := g223P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P8_0 : block g223 8 0 28=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P8_28 : block g223 8 28 77=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B8 : block g223 8 0 105=true := (@block_merge g223 8 0 28 77 g223P8_0 g223P8_28)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P9_0 : block g223 9 0 12=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P9_12 : block g223 9 12 42=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P9_54 : block g223 9 54 26=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B9 : block g223 9 0 80=true := (@block_merge g223 9 0 12 68 g223P9_0 (@block_merge g223 9 12 42 26 g223P9_12 g223P9_54))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P10_0 : block g223 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P10_3 : block g223 10 3 16=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P10_19 : block g223 10 19 4=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B10 : block g223 10 0 23=true := (@block_merge g223 10 0 3 20 g223P10_0 (@block_merge g223 10 3 16 4 g223P10_3 g223P10_19))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P11_0 : block g223 11 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P11_3 : block g223 11 3 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B11 : block g223 11 0 5=true := (@block_merge g223 11 0 3 2 g223P11_0 g223P11_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P12_0 : block g223 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B12 : block g223 12 0 1=true := g223P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223T : checkedTables g223 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g223 0 0 0 = true)
  · exact (rfl : block g223 1 0 0 = true)
  · exact (rfl : block g223 2 0 0 = true)
  · exact (rfl : block g223 3 0 0 = true)
  · exact (rfl : block g223 4 0 0 = true)
  · exact (rfl : block g223 5 0 0 = true)
  · exact (rfl : block g223 6 0 0 = true)
  · exact g223B7
  · exact g223B8
  · exact g223B9
  · exact g223B10
  · exact g223B11
  · exact g223B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223G : graphValid g223 (boundsBefore K191) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low223 : Lower true (varsX 223) (graphGoal 223) 13 := lower_forest (g:=g223) (i:=0) (hints:=4146) (before_sound K191 V191) g223G g223T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K223 := extendKnown K191 13 [(223,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V223 : Known true K223 := extend_ok (m:=223) V191 low223 (by decide +kernel)
def g239Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x4e16095f4409000000,0xff0000ff0000ff00ff])),(BitVec.ofNat 152 (word80 [0x4010011e0409050505,0x5050505050505050505]))),((BitVec.ofNat 152 (word80 [0x60c906aae849000000,0xff0000ff0000ff00ff00])),(BitVec.ofNat 152 (word80 [0x40c1020ac801030303,0x3030303030303030303]))),((BitVec.ofNat 152 (word80 [0x3006858eba20000ff,0xff000000000000ff])),(BitVec.ofNat 152 (word80 [0x3004840eaa21a1a1a,0x1a1a1a1a1a1a1a1a1a1a]))),((BitVec.ofNat 152 (word80 [0x4b789000b4be00ff00,0xff0000ff00])),(BitVec.ofNat 152 (word80 [0xb188000349e2c2c2c,0x2c2c2c2c2c2c2c2c2c2c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xa422fe2403b0000000,0xffffff0000])),(BitVec.ofNat 152 (word80 [0xa4227c200320d0d0d0,0xd0d0d0d0d0d0d0d0d0d0]))),((BitVec.ofNat 152 (word80 [0xbc0950031552ff0000,0xffffff0000000000])),(BitVec.ofNat 152 (word80 [0x2c0810011150606060,0x60606060606060606060]))),((BitVec.ofNat 152 (word80 [0x919621a01a05ffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x900620a00000808080,0x80808080808080808080]))),(0x0,0x0)]
def g239C : List ColumnInfo := [(1,0,238,0,10),(32,0,207,0,10),(2,0,237,0,9),(4,0,235,0,9),(8,0,231,0,9),(64,0,175,0,9),(128,0,111,0,9),(10,0,229,0,8),(40,0,199,0,8),(96,0,143,0,8),(0,4,42,193,7),(0,8,69,162,7),(36,0,203,0,7),(42,0,197,0,7),(130,0,109,0,7),(160,0,79,0,7),(192,0,47,0,7),(2,8,69,160,6),(2,32,196,9,6),(6,0,233,0,6),(8,32,196,3,6),(66,0,173,0,6),(68,0,171,0,6),(72,0,167,0,6),(128,4,42,65,6),(128,8,69,34,6),(132,0,107,0,6),(136,0,103,0,6),(10,32,196,1,5),(13,0,226,0,5),(34,8,69,128,5),(65,4,42,128,5),(69,0,170,0,5),(74,0,165,0,5),(100,0,139,0,5),(129,4,42,64,5),(138,0,101,0,5),(160,8,69,2,5),(168,0,71,0,5),(192,4,42,1,5),(196,0,43,0,5),(11,32,196,0,4),(45,0,194,0,4),(101,0,138,0,4),(106,0,133,0,4),(162,8,69,0,4),(170,0,69,0,4),(193,4,42,0,4),(194,0,45,0,4),(197,0,42,0,4),(97,128,0,14,2),(98,128,0,13,2),(100,128,0,11,2),(200,4,34,1,2)]
def g239A : List (List Nat) := [[]]
def g239D7 := limbs80 #[#[0xa92c2a8f9558d5258551,0x1a3f8659152547c6ac8,0xa401050318431868168d,0x1c3]]
def g239D8 := limbs80 #[#[0xed56358521e8d6458d32,0xed56358551eb56458521,0xe756558551eb56458551,0xe9d6458d32ed78158d61,0xe6d6558952cdf7658d32,0x9bd84dcd52e5d6598d52,0x9bd84dcd62cbf7659152,0xcdf7658d53e9d6458d53,0xfd78158d21b9f835c564,0xf755258551fb58159121,0xf5d6354951f6d6254951,0xd7d7654951f3d6454951,0xb7d8654951d7f7654951,0xe7d6558951b7f8654951,0xebd6454961edd6354961,0xebd6458d52e7d6554961,0xfbd8159152e7d6554d62,0xc61080c000fbd8359152,0x648b895928245c720a80,0x93824645c810f61c2354,0x5372690c9d832ee588a6,0x7a8a10bdfe3db774e89c,0x60d1789c016853164dc,0x189120c87c18b45e186f,0x1f00382f168c11e189f8,0xb44e183b802f868b85e,0xc3c2f085a2f083634e0,0x20a05215345e10a39a2f,0xf16881a14844f0c71d40,0xe1e185220bc5a1413802,0x6c9c52211380111a89c5,0x9286210382b0d1788830],#[0x188858468c4343960621,0x11286210846210578258,0x2118d03146345e18885e,0xc68bc347a38508d178b8,0xb8b45e193c504d17888e,0x12116660e0c4d4b46040]]
def g239H8 (j : Nat) := if j=0 then 0x2d994 else 0
def g239D9 := limbs80 #[#[0xd634cb5eb22c3b758d61,0x2465f358e32f5ac8997c,0x21dbacb31ebd6458fd6b,0xfed52487fab0a43fd545,0xeb2243f758d21fdac490,0xd921bfeea90dfd75487d,0xa8ff561546ffbb2437f5,0x7eeb1aa37fdc951efaa4,0xf5d951efacaa8fbd6454,0xa4996fd65586ffbb2a37,0x4cbeea9a65fb58932fda,0x57f5d532f7ac8997dd63,0xfeec995fd764caffbaa6,0x658cbf7baa65fb59532b,0xaa5fb58952bfee2a97ed,0x2bfee6a97de6354beeb1,0xfd7654bbeb2aa5ef5915,0xb9ac57fdc562bfeeca95,0x953bfeeab16fd6558aff,0x9fbd6454feeb1aa77fdc,0xffbb2a77f5d953efacaa,0x5c563bfeeab1dff7258e,0x4b1fdd7258fefb8ac7f7,0x93efbaac7f75d563fbee,0xef5cd64f7ae4b27bd715,0xae4a8ffd62547debaac9,0x354bfea92c3ff5d951ff,0x7c03e000ffaa6b17fd6,0x5613811a0d40be0a8092,0x20a1f41ce1a81921741,0x3142ce2b828a24c23622,0x5e4404223f43c6388352],#[0x84fa4e44c64b049a47c4,0x5cc5a658056a54c53651,0xae69867a65c62e6005e2,0x878a75c72e7186f26cc6,0x8cc8968688328147ee7b,0xe69b899a96c9369008e2,0x7adaabca96a60a3aa149,0xc00d1c9047170c3b0034,0x2d0b00b42c5c3120f0e,0x9700348c02d0b00b42c,0xbc3c0108d0c3c6c530c4,0x81634bc3830d2f0e0c34,0xd2f106c4434bc48d2f0,0x34bc28d2f0a34bc20f12,0x43b0c9f00344078d2f0a,0x2234bc24315c0318d145,0xc3471b11c3c0100d2f33,0x102f8d193c4b0f0040b,0x56170f0038be34715c3c,0x38be34503c0462f2c14,0xc2e34bc30b8d2f0d170,0x22d2f080cbcb43031e2f,0xf0c78bc245272a0c7cb4,0x431d2d0a10bcb43832d2,0x14a334bc44d310a10c4b,0xd310d34bc234284d2f10,0xcd2f14193ca134bc50b4,0x7182b0ca334bc303c128,0x334bc40b4d310d34c42c,0x1634bc2c11acd2f100ca,0x20f00bcb458385c02f2d,0xbcb468410c02f2d161],#[0x4bc304c0192c1216100f,0xb458403c0452f2e190e3,0xc3071bc02d181cd09300,0xbcb46432f2e0c78bc2c5,0x4345c02f2e1916110f00,0xc27290f14370cb4a4584,0x2710291423170c98a450,0x32c2f1014a234bc40943,0x2f103b0f00c0bcb06161,0x71f2d0ca134bc38e288d,0x1]]
def g239H9 := limbs80 #[#[0x550000000000210800,0x2c9246ca50800000000,0x214003c60,0x1cd0000000000000000,0x7ac300000000000011c0,0x2c556c00000004,0x5e9000000904000018c0,0x37c00a,0x3e000022000000,0x638000,0x8400b4c0000000000000,0x3160000000000000002,0x1d08000000028f000000,0x61d2001dad,0x0,0x184f7400000000,0x21900000d2c000]]
def g239D10 := limbs80 #[#[0x64f798fdd63fb8cbed32,0xfd32ff587fd51ff487bd,0x97fd63ff54ffd62ff54b,0x436cab208520a400ff5,0x459de40825cb6515d4d1,0x1a345800c68a0e299803,0x5870030d14343824200d,0xe02f1a28f8b0c3401a34,0x1c3452a1619080346200,0x78d1480380bc68f161c0,0x34d5e4160c0e0474624,0x14cc3210068e682c1070,0xd2031b161a190803472e,0x27870604]]
def g239H10 := limbs80 #[#[0x2c3520280e8b304441a,0xc512f080428108280031,0xb8b4326d9f18ee3c0030,0x203f2000000686002913,0x5b2f5ff07c320031b7ac,0x2b5a2c7906ee68e50515,0xf7a0555bc2d000b,0x8c514871312eb241e88c,0xdf6764fc103a45fec704,0x2a324a4043ae020fe0,0xc2d880c13282d514d3c0,0x9d000014d44461000e4f,0x623ba2d220005c6a0d26,0x32e000d5e0a35c0c04]]
def g239D11 (j : Nat) := if j=0 then 0x8c19201a37f else 0
def g239H11 := limbs80 #[#[0x790acc801efd003200,0xc9db8c181e003200209b,0x5]]
def g239L : Nat → Packing
  | 7 => (3,4,6,0,0,6,0,g239D7)
  | 8 => (35,3,6,0,0,11,0,g239D8)
  | 9 => (76,2,6,0,0,12,0,g239D9)
  | 10 => (14,1,6,0,0,10,0,g239D10)
  | 11 => (1,0,6,0,0,0,0,g239D11)
  | _ => emptyPacking
def g239I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 1 3 0 6 2 0 g239H8
  | 9 => lookupWord 8 131 3 10 6 0 g239H9
  | 10 => lookupWord 19 89 7 11 7 0 g239H10
  | 11 => lookupWord 3 19 5 8 4 0 g239H11
  | _ => fun _ => none
def g239 : Forest := ⟨239,11,fun i => g239Y[i]?.getD (0,0),g239C,g239A,g239L,g239I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P7_0 : block g239 7 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B7 : block g239 7 0 3=true := g239P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_0 : block g239 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_1 : block g239 8 1 16=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_17 : block g239 8 17 16=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P8_33 : block g239 8 33 2=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B8 : block g239 8 0 35=true := (@block_merge g239 8 0 17 18 (@block_merge g239 8 0 1 16 g239P8_0 g239P8_1) (@block_merge g239 8 17 16 2 g239P8_17 g239P8_33))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_0 : block g239 9 0 8=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_8 : block g239 9 8 62=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P9_70 : block g239 9 70 6=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B9 : block g239 9 0 76=true := (@block_merge g239 9 0 8 68 g239P9_0 (@block_merge g239 9 8 62 6 g239P9_8 g239P9_70))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_0 : block g239 10 0 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_5 : block g239 10 5 9=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B10 : block g239 10 0 14=true := (@block_merge g239 10 0 5 9 g239P10_0 g239P10_5)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P11_0 : block g239 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B11 : block g239 11 0 1=true := g239P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239T : checkedTables g239 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g239 0 0 0 = true)
  · exact (rfl : block g239 1 0 0 = true)
  · exact (rfl : block g239 2 0 0 = true)
  · exact (rfl : block g239 3 0 0 = true)
  · exact (rfl : block g239 4 0 0 = true)
  · exact (rfl : block g239 5 0 0 = true)
  · exact (rfl : block g239 6 0 0 = true)
  · exact g239B7
  · exact g239B8
  · exact g239B9
  · exact g239B10
  · exact g239B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239G : graphValid g239 (boundsBefore K223) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low239 : Lower true (varsX 239) (graphGoal 239) 12 := lower_forest (g:=g239) (i:=0) (hints:=4146) (before_sound K223 V223) g239G g239T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K239 := extendKnown K223 12 [(239,[]),(251,[66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V239 : Known true K239 := extend_ok (m:=239) V223 low239 (by decide +kernel)
def g247Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x821030346b86140000,0x3f800003f80fe03fff])),(BitVec.ofNat 152 (word80 [0x801030000b80000810,0x20408102040810204081]))),((BitVec.ofNat 152 (word80 [0x2c700f4301bd100000,0x1fc00001fc07f0000000])),(BitVec.ofNat 152 (word80 [0x500f41019d103870,0xe1c3870e1c3870e1c387]))),((BitVec.ofNat 152 (word80 [0x31c981c4285010000f,0xe00000fe0000001fc07f])),(BitVec.ofNat 152 (word80 [0x31c100c420501050a1,0x42850a142850a142850a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4892df508446c807f0,0x7f000000001fff80])),(BitVec.ofNat 152 (word80 [0x48008f10840640a142,0x850a142850a142850a14]))),((BitVec.ofNat 152 (word80 [0x2f49083f96408c0000,0x7ffe00000])),(BitVec.ofNat 152 (word80 [0x2f09003e94408fc78f,0x1e3c78f1e3c78f1e3c78]))),((BitVec.ofNat 152 (word80 [0x940f022890a16bf800,0x7ffffff800000000])),(BitVec.ofNat 152 (word80 [0x40e00201020090204,0x8102040810204081020]))),((BitVec.ofNat 152 (word80 [0x412464885518a7ffff,0xffff8000000000000000])),(BitVec.ofNat 152 (word80 [0x2040084000a60408,0x10204081020408102040]))),(0x0,0x0)]
def g247C : List ColumnInfo := [(2,0,245,0,11)]
def g247A : List (List Nat) := [[],[118],[66],[66,118]]
def g247D11 (j : Nat) := if j=0 then 0xff else 0
def g247L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g247D11)
  | _ => emptyPacking
def g247I (_ _ : Nat) : Option (Nat × Nat) := none
def g247 : Forest := ⟨247,11,fun i => g247Y[i]?.getD (0,0),g247C,g247A,g247L,g247I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P11_0 : block g247 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B11 : block g247 11 0 1=true := g247P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247T : checkedTables g247 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g247 0 0 0 = true)
  · exact (rfl : block g247 1 0 0 = true)
  · exact (rfl : block g247 2 0 0 = true)
  · exact (rfl : block g247 3 0 0 = true)
  · exact (rfl : block g247 4 0 0 = true)
  · exact (rfl : block g247 5 0 0 = true)
  · exact (rfl : block g247 6 0 0 = true)
  · exact (rfl : block g247 7 0 0 = true)
  · exact (rfl : block g247 8 0 0 = true)
  · exact (rfl : block g247 9 0 0 = true)
  · exact (rfl : block g247 10 0 0 = true)
  · exact g247B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247G : graphValid g247 (boundsBefore K239) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low247 : Lower true (varsX 247) (graphGoal 247) 12 := lower_forest (g:=g247) (i:=0) (hints:=82) (before_sound K239 V239) g247G g247T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K247 := extendKnown K239 12 [(247,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V247 : Known true K247 := extend_ok (m:=247) V239 low247 (by decide +kernel)
def g253Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3448b5f4000000000,0xff0000ff00ff00ffff])),(BitVec.ofNat 152 (word80 [0x40091e0000010101,0x1010101010101010101]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64a302f8e848000000,0xff0000ff000000ff00ff])),(BitVec.ofNat 152 (word80 [0x44a30240c8000a0a0a,0xa0a0a0a0a0a0a0a0a0a]))),((BitVec.ofNat 152 (word80 [0x2184c0afba30000ff,0xff00000000])),(BitVec.ofNat 152 (word80 [0x2184c0af883272727,0x27272727272727272727]))),((BitVec.ofNat 152 (word80 [0x4a78b000a4be00ff00,0xff00000000ffff00])),(BitVec.ofNat 152 (word80 [0x218a00024bc141414,0x14141414141414141414]))),((BitVec.ofNat 152 (word80 [0xa522fe2403b0000000,0xffff000000])),(BitVec.ofNat 152 (word80 [0xa522b2200330d8d8d8,0xd8d8d8d8d8d8d8d8d8d8]))),((BitVec.ofNat 152 (word80 [0xbc0950031552ff0000,0xffffff0000000000])),(BitVec.ofNat 152 (word80 [0x280050011142606060,0x60606060606060606060]))),((BitVec.ofNat 152 (word80 [0x919621a01a05ffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x910400a00200808080,0x80808080808080808080]))),(0x0,0x0)]
def g253C : List ColumnInfo := [(8,0,245,0,11)]
def g253A : List (List Nat) := [[],[100],[66],[66,98],[98,66],[98],[112,83],[112,83,100],[112,66,83],[112,66,83,98],[112,98,83,66],[112,98,83]]
def g253D11 (j : Nat) := if j=0 then 0xff else 0
def g253L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g253D11)
  | _ => emptyPacking
def g253I (_ _ : Nat) : Option (Nat × Nat) := none
def g253 : Forest := ⟨253,11,fun i => g253Y[i]?.getD (0,0),g253C,g253A,g253L,g253I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P11_0 : block g253 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B11 : block g253 11 0 1=true := g253P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253T : checkedTables g253 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g253 0 0 0 = true)
  · exact (rfl : block g253 1 0 0 = true)
  · exact (rfl : block g253 2 0 0 = true)
  · exact (rfl : block g253 3 0 0 = true)
  · exact (rfl : block g253 4 0 0 = true)
  · exact (rfl : block g253 5 0 0 = true)
  · exact (rfl : block g253 6 0 0 = true)
  · exact (rfl : block g253 7 0 0 = true)
  · exact (rfl : block g253 8 0 0 = true)
  · exact (rfl : block g253 9 0 0 = true)
  · exact (rfl : block g253 10 0 0 = true)
  · exact g253B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253G : graphValid g253 (boundsBefore K247) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low253 : Lower true (varsX 253) (graphGoal 253) 12 := lower_forest (g:=g253) (i:=0) (hints:=20482) (before_sound K247 V247) g253G g253T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K253 := extendKnown K247 12 [(253,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V253 : Known true K253 := extend_ok (m:=253) V247 low253 (by decide +kernel)
def g254Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ff00003fe00,0xff803fe00a181278b9fe])),(BitVec.ofNat 152 (word80 [0x28140a05028140a05,0x28140a00218023018ea]))),((BitVec.ofNat 152 (word80 [0x3fe00007fc0000,0x7fc000309061a37678])),(BitVec.ofNat 152 (word80 [0x984c26130984c2613,0x984c260109020a17238]))),((BitVec.ofNat 152 (word80 [0x7fc00000000001ff,0x3fe444e18dc4479f])),(BitVec.ofNat 152 (word80 [0x25128944a25128944a,0x2512894404a08dc00715]))),((BitVec.ofNat 152 (word80 [0xff8000000ff8000000,0x7fc00187060e0787e1])),(BitVec.ofNat 152 (word80 [0x160b0582c160b0582c,0x160b05808602060685c1]))),((BitVec.ofNat 152 (word80 [0x1ff,0xff800019f807f007f801])),(BitVec.ofNat 152 (word80 [0xd86c361b0d86c361b0,0xd86c3619f8077007e000]))),((BitVec.ofNat 152 (word80 [0xffffffe00,0x1e0007fff80000])),(BitVec.ofNat 152 (word80 [0x6030180c06030180c0,0x6030180c0005d9400000]))),((BitVec.ofNat 152 (word80 [0xfffffffff000000000,0x1ffff800000000])),(BitVec.ofNat 152 (word80 [0x804020100804020100,0x80402013694000000000]))),(0x0,0x0)]
def g254C : List ColumnInfo := [(2,0,252,0,10),(4,0,250,0,10),(8,0,246,0,10),(16,0,238,0,10),(32,0,222,0,10),(64,0,190,0,10),(128,0,126,0,10),(0,32,212,10,9),(2,32,212,8,8),(8,32,212,2,8),(34,0,220,0,8),(40,0,214,0,8),(96,0,158,0,8),(0,4,42,208,7),(0,8,84,162,7),(0,16,42,196,7),(6,0,248,0,7),(10,0,212,0,7),(10,32,212,0,7),(12,0,242,0,7),(18,0,236,0,7),(20,0,234,0,7),(24,0,230,0,7),(36,0,218,0,7),(42,0,212,0,7),(48,0,206,0,7),(66,0,188,0,7),(68,0,186,0,7),(72,0,182,0,7),(80,0,174,0,7),(132,0,122,0,7),(136,0,118,0,7),(144,0,110,0,7),(160,0,94,0,7),(2,8,84,160,6),(4,16,42,192,6),(16,4,42,192,6),(32,8,84,130,6),(64,4,42,144,6),(64,16,42,132,6),(64,32,148,10,6),(128,4,42,80,6),(128,8,84,34,6),(128,16,42,68,6),(128,32,84,10,6),(130,0,124,0,6),(192,0,62,0,6),(28,0,226,0,5),(34,8,84,128,5),(52,0,202,0,5),(68,16,42,128,5),(72,32,148,2,5),(80,4,42,128,5),(84,0,170,0,5),(98,0,156,0,5),(100,0,154,0,5),(130,8,84,32,5),(132,16,42,64,5),(144,4,42,64,5),(148,0,106,0,5),(160,8,84,2,5),(168,0,86,0,5),(192,4,42,16,5),(192,16,42,4,5),(14,32,208,0,4),(22,0,232,0,4),(26,32,196,0,4),(46,0,208,0,4),(60,0,194,0,4),(70,0,184,0,4),(74,0,148,0,4),(74,32,148,0,4),(106,0,148,0,4),(116,0,138,0,4),(138,0,84,0,4),(138,32,84,0,4),(140,0,114,0,4),(162,8,84,0,4),(196,0,42,0,4),(196,16,42,0,4),(208,4,42,0,4),(212,0,42,0,4)]
def g254A : List (List Nat) := [[],[66]]
def g254D6 := limbs80 #[#[0x83f9054d625453158120,0x4c0]]
def g254D7 := limbs80 #[#[0x61443479955977258110,0x4d514c520d1d65565dc9,0x5dd16358531483d17745,0x483c3565dd16154520f2,0x8158150a67e8d86dd151,0x556460560543a3b85591,0x2e5ba36456558150d8ee,0x4c560f85591535453158,0x8759151582a3fa561d64,0xe9626438154960aa7e8d,0x531c9e59590e05525832,0x549614c7e156454d6254,0x755916254931f15dd563,0xc7520d90e0576547c2f,0x560483ee162545315812,0x5493158120fd454d514c,0x9a54d6254560483e6965,0x483e69a25955158120f,0x55258120dbae4d626056,0xe856554960483e69a159,0x82eeba16156258120f9a,0x14c520fd154d62545314,0xd5258531483e556558d5,0xe556354d6154520fb158,0xc540f996896558551483,0x358551503e556558d514,0x9a15977258150f9558d5,0x50f1ee8565dc960543c7,0x4531583e5563549614c5,0x558d4254531f9554d625,0xf9558d5350961547e556,0x61547675926416558551],#[0xc12015000b9de8990595,0x90b715024c3f0750b40f,0x5327c4bc8d1051e03846,0x35466cc61832e8594ae1,0x8835021e93c0744e41b9,0xcd352554808c51121f43,0xe0250ff010380e854f89,0x44885708a83c81100d00,0x5c81b111221aa0dc4720,0x50504f0380ee18148668,0xc4e0804e0b6068481403,0x204fd1208146205c4813,0x1c388f0380470c13f448,0x2a0159204f0c0780e81,0xe8101f7158920c13c11,0xd8112608607848298304,0xa80143c2d81600096041,0x230d05e04498278304e0,0x11206c004f0405206c48,0x8003205c002f0407037c,0xf8260de05434278304e0,0xd8b060a5206c00348102,0xc3812130762c1]]
def g254H7 (j : Nat) := if j=0 then 0x3 else 0
set_option maxRecDepth 16000 in
def g254D8 := limbs80 #[#[0xa8a60887f04c9214c110,0x21ed16358530443ea2a6,0x956154110fb0a9242a82,0x4438f2ecb2aa08879c5,0x8b22a2b0221ee1624856,0xac08879c5955158110f5,0xce97258960443d62c9c0,0x7358110e5cb22e6b0221,0x43972eab22c08872e593,0xaacab0221cbb75591604,0x2887555cd5354510e3cb,0x57358d614438eaecb2aa,0x58d10e3abaacab0a21cd,0x3bf26c3aca8845fe5587,0xa4b0241e696554960482,0x73a5d56258120b74cb2,0x559560482dd72ab12c09,0x150e5cb26e2b02a1c797,0x2cbc0ac0a871e5977158,0xb02a1e6962549605434f,0x1e5977258150b3ccb2a4,0x9560543c770ab22c0a87,0x1b5dc82eab22c167b925,0xaa92c290fb158d325852,0xa43cd57358d61487ccac,0x5917358921e3abaacab0,0x6248795ac9b9ac490f2b,0x57baac8b1243cad75591,0x8ee098c77e4d8759521e,0x3cd563587704c7aaaa6a,0x15354531f8ab22a6a8a6,0x4c7aaaeca9aa298fc599],#[0xc32a6a8a63d577654d51,0xa298ed5e195354531daa,0xd58658d514c7caacab1a,0x258531e3abb2caa8a63a,0x79aaeab1ac298f3558f7,0xac6b0a63cd77558d614c,0x98f1d5d56558531d6bc2,0x9161d654c697f2cbaac8,0x8551e3ab2ac3b82a31f7,0xeacbb92c2a8e9d597805,0x6b0aa3e556354d615478,0xf1d5977358551b3acb2a,0x595615474eacbc1ac2a8,0x52cea41f02bb2a367793,0x24baac8b172b59162dc5,0x92cb1df9360770596d5f,0xc5496154110a5ecb509b,0x950442fe724b0aa0887d,0xfb4b12a4a8221f69524c,0xa92a08875e5cd5254110,0x21d797654950443af6e6,0x195254110ebdbb2a4a82,0x4436f70ca92a0886de6,0xdcb2a4a8221779965495,0x2a0885dee558654110bb,0xef162545604436f72ac3,0x5258110f74b1264b0221,0x43cf2caa92c0887ba589,0x12c4b02216f996549604,0x8873e5cd6258110f75c,0x975589604439f6e6b12c,0x58110e7dbaac4b0221cf],#[0x9f2cbb92c0885bee5562,0x6b02215f995dc960443,0x87ae5938358110f5cb23,0x559160443d730ab22c08,0x510f3dc2acab0221ebb8,0xacaa92c2887b558d3258,0xb0a21cf563dc961443ce,0x7d6577258510e7ab2ee4,0xcd524427eb2bc12c2885,0xe3ebb2caa922157f955,0xab2ee48857de4553dc91,0x2218fd86597724432fb0,0xe5985dc9108fecc2cbb9,0x764423fb2bc12e68847f,0x74b1262b02411fd95e09,0x8ac0907ba5895158120f,0x1ee96260560483cf2caa,0x78258120f74c2ac4b024,0x482fd32bc12c0907ba59,0xa9aa298a41ee99259560,0x629076ddd1514c520faa,0xb77458531483daac6b0a,0x44c520db7c2aa498a41d,0x337f0bba2629066f6177,0x6e898a419bd86dd13148,0x9056f65b744c520cdfc3,0x6558551483b6ee8b0aa2,0x4520e9fba2a6a8a41e75,0x7acbba2a29066fdd3835,0x8a8a419bd86dd151483a,0x56f65b7454520cdfc36e,0x549614827bf26c32a290],#[0x20e5fba2c6b0a41e6d65,0xcbba2c29066fdd383585,0xa419bf85dd16148397a,0xfe4565dd120e3ebaacab,0x531502bdb2bc12ec9056,0xf6ab1ac298a81f555354,0xc32a2a079d5956154540,0xa1ee962485605427bf26,0x913158150f3cb2a42b02,0x543cf2ca98ac0a87ae5,0xcb2ae2b02a1eb9645c56,0xac0a85bee597158150f3,0xeb964605605439f2c5b8,0x8158150f3cb2b02b02a1,0x42ef72ac0ac0a86dee15,0x2f02b02a1eb964e05605,0xa87ba5c96258150f3cb,0x9655c960543dd704b12c,0x58150f3cb2b04b02a1e7,0xcf322b2ac0a879e59782,0xcab02a1e7b9159560543,0x879ee496558150f3cc92,0x354921543ceacab0a42a,0x5508ffcbb0c90aa1b6f8,0xac6b0a62a84fee418748,0x98aa1e756558531543da,0x7f65f824c5509fcc8704,0x1d315434fb0cb2a62a84,0x9becaf0e98aa137f956,0xbb92c2a879d595715855,0xaa13f990e09615438fac,0x59783585508fecbf04b0],#[0x61543cef22b2ac2a869f,0xbfcab0eb0aa13df9361d,0x2ae2a84df65787585509,0x18ff865d9715434ff0cb,0x17654950bb7c8ac4a92a,0x543af720bb2a4a85dee4,0xcbf02b12a137d95e0562,0xc4a84fee4187589508fe,0x7982e01655427f321c3a,0x259550bafc9b02b2aa1b,0x36f70bc02eca85dee418,0xb02bb2a1d7b85e017654,0xa855fe55815d950aefc9,0x8358921582bf720c12ec,0x8560d77c2ac490ac1aef,0xaaa6a8a62b05bbe55624,0x298ac1eb56454531583e,0x6af615644c560f3ab2aa,0x5913158357f0ab2262b0,0x60d5fc3ac898ac1abd87,0xbbaa62b069f615654c5,0x8ac137f9561d315832ff,0xf65b874c56097fcb30e9,0x551583d6ac8b8aa2b04b,0xf1eb22a6a8ac1e75655c,0xc1aa2b06af5938354560,0xc1abd87591515834facb,0x456554560d5fc3ac8a8a,0x15827bf26c3aa2b079de,0xecb70ea8ac12ff9661d5,0xae2b072f591735c56097,0xabd64e0d7158397ac9b9],#[0x645c560e5ebaac8b8ac1,0x8357f0ab22e2b072fdd5,0x2acab8ac1c7f75595715,0x2b06af59183dc560d3fc,0xd855937158397aeab26e,0x549609fcc8702a92c1ab,0x4facbc0aa4b06bb58b81,0x2a92c12fd96e0552583,0x79ee4165549608fecbf,0x5dc962582ddb23b92c4b,0x160b7dc82eab12c16ed9,0xf22baac8b07aee417559,0xb2ac16bd91dd564582d7,0xbe64b8059560d7cc1700,0x565583cf6ebc02cab05,0xb7dc8304b2ac16df936,0x6b0ee090d9f647755956,0x243cf565587704879eac,0xe4553dc121af7caac5b8,0x614863ff2ac36e090d7d,0xfbbaf00b0a43af565e01,0x36ea90cfd6438154d21c,0x3f5553509514c63ff20c,0x16254531faaa9ac4a8a6,0x4c7eaac8a9aa298fad59,0xb1aa4b0a63ed56350961,0xc298f9d5955258531f6a,0xd55458d614c7aeeeaa92,0x254931f56b22c4a9263e,0x7a7eeab22a498f5bdd56,0x6eaa9263c7d76595524c,0x98d5f65b7554931abec8],#[0x75591624c6aff2abb2a4,0x5131e5fbaac8b1263cbd,0xfb21c3aca98d5fe55765,0xab0aa3e7565509615463,0xf9d6496558551f3ac82c,0x5d942547ceb28b2ac2a8,0x51f1eb22a6b12a35df93,0x21c0acaa8f2f59373589,0xb2a33f590e0576546eeb,0xf59552dc161afac8702b,0x1525863ff2ac16e0b0f1,0xe3eb2ee6a92c3a7d65e0,0xc02cab0f9de456554961,0xc36f590e0565586cff2a,0x43815d561b7ac9702b2a,0x154b3dac4c06e2a94fd6,0x6c8702b12a597d656037,0xaeca95d7e4d81595529f,0x3ed95e097058a3fb21c0,0x645c562d5eb2706b8ac5,0x8ad7f22baac8b16afe15,0x9ae2b82cb1ff90607755,0x2b2e77e0d725c565aefc,0x983549504433bae9c1ae,0x54110fbcc32a4a8221f7,0xfe304a8ac0885fee4986,0xc4b0221ff38254560443,0x87be6156258110f7cc1a,0x560960443bf2e6c12c08,0x110efcb9f04b0221ef96,0x32bc12c0887be5978258,0xb0241ff1514c560482ff],#[0xfae093158120ff4a9262,0x4560483df2ca98ac0907,0xfbca9aa2b0241feb825,0x2b2ac0905fee4d815812,0x241efb9159560483df32,0x589514c520bfdc8b0ab0,0x31483faac6a8a62907f9,0xf2a92c298a41f7565545,0x9262907bd595614c520f,0x17ef9654931483edacaa,0xd6154520fbaa9ac2a8a4,0x483edaa6b12a2907bd58,0xc92caa8a41e7d6558d51,0xc2905fde458654520fb6,0xed9259561483ddac6a92,0x554920bfbc8b0ab0a41e,0x3edf22b2aa4907db6456,0xaa298a81fd5635453150,0xa07bd595614c540fbab2,0x6358551503eeaa6b0aa2,0x4540f3eb2ac6a8a81ef5,0xef22c2ac2a05fde45865,0x2b02a1f79524c560542f,0x7dd549614c550f7cb126,0x54931543edac4a9262a8,0x50f3eb1aa4b0aa177f96,0x22bb2a4a879f64965585,0x92a1d7d9159772542eff,0xd589514c560ebfc8acbb,0x951583cfacaa9262b07b,0xf3eb2ae4a8ac1e7d5358,0xb2aa2b079f5977254560],#[0xc1aff8358971583cfb24,0x456554960f3ec8acaa92,0x14c6dff22baac4b079fe,0xab2a84a8a63fd5635095,0x2c498fbd5954258531fb,0xf755350961546fdf24c0,0x6350951f7ab1a84b0aa3,0x46fef22bb284a8f9f595,0x1300b2aa37ef92601625,0x4b0ddfe498059551dbec,0xd9059552586fef22baa8,0x59561d7ec1300b2ac3e7,0xefb21c0acaa95bfe4980,0x802c80458059004e0002,0xb2032c059009e812101c,0x13a8259046408000e701,0x80e401af032105c80a9c,0xc708fe10dc1fd03c8075,0x2e6059a0ad014d828784,0x41b1835506780c8c1824,0x790eba1d0438d06fe0dc,0x41e07ff0f9a1ec43ca87,0x8258848d08e8115621e4,0xaf14e4295850c89d1132,0x5da0b8216b62c785708a,0x328c6330c3418302f98,0xc41b5036046a78d1d19c,0x73e0e551c5c37f06f00d,0x63dd87a78f281dd63ab8,0x6b207240487fb0fcf1f6,0x88110e6219442b884910,0xe476c8df919822e244fc],#[0xd0253c49dc922921323e,0x9b9134b265e4c2097612,0xa50249f113c627544e38,0xd2296c523ca34144c284,0xb1795e72b3e5504a7714,0x65dacb8696c52d3c59dc,0x1031bc6200c2c98112f6,0xd471a3b33e66680cb719,0xa6f28dcc1b4536106b58,0x643a4e73d4e569c70383,0xf2f1e2c3c0a7720ecb1d,0x27cdcf881ef43db07a6c,0xa540e680d8fec1f9b3ed,0xf621af42e4852d076a0,0xa8ca1175a2a344cc88a5,0x8b48de90f51efa39746c,0x2a7253249ea936525924,0x97c12e4a5a24b0c95a9,0xfb4d929ab5348a6754c7,0x3df27a24ef69d51396a6,0xa20542d283e50189f95,0x76529ea475475a8cf515,0x5382a3e5402a73d4cea9,0x2ada959c2b06557caa5d,0x5f5886b0455f52bb8572,0x6c2ad3259eab2e1648ac,0x6b9a57212e105bbcb6dd,0x955edcbcc577a2ecd5d3,0x831b047602abfe57de2f,0xac49988530ee618ec281,0xef6390c6b18c2b169629,0x959328b64c8c8f5910b1],#[0xece019a1b31165eacb39,0x496844d0199f533ce674,0xa7b34c4693ad205a32b4,0xd819adf35976acad4f9,0x66dd4db0db3db6546c7,0xbf537c36f0cdd7dba1b7,0x8e391c59386a705ae045,0xef7390e685cbd395e725,0xd3dba54745ae845d0039,0xaed25d913afb75beeab5,0x337818ef3ddd43b8c76c,0xe75bcc47950f205e32bc,0x8f795ed9bd817acaf475,0xe57d66fa05f27be337c1,0xfdf3fa27eb4fcf9f8bbe,0xf01ae027c03e802effed,0x29821b03c606ac0ae810,0xf641c5831105b209d41,0x50a3a133c240844907f6,0xa486e50cd618742dc855,0x1f1c3d287990eee1dac3,0x1116621ec41687f50fa6,0x598a65140226744b2890,0x313c5f58b9d169e2c045,0xf1c0236746b28d011966,0xb38f031dc23afc7438e4,0x414c8028fcd1f563e247,0x5235a457c87d90c32142,0x2409e210104813c391e,0xa1901c24090278840709,0xf0886b09050100d03409,0x2805e1380c1ac241405],#[0x4c24140405a84828060e,0x10258500825850081c78,0x8342413c400dc050904f,0x140200401a090500c105,0xf1209e2838f098482808,0x2f00e241405803c0002,0x1015401e01c48278a0e0,0xc2e2413c2055c0389050,0xd1609783f021344e2413,0xb8509a3783f0304ac284,0xc0b85096302b053e0fc0,0x1bc1f8109a303f07de0f,0x50100f03a08e182b0520,0xd04dc241404071e13090,0x341345f07e060d04d100,0xef07e04268be0ec17818,0x344f07e050d04b101583,0x4f082684f080905009e1,0xc1c04f082784d081c0,0x40200413c26840181c05,0x81c04140200414026841,0x20a22901d01a4828880c,0x40172413c50544074069,0xe2c01092e602788145c2,0x9213c40a3e13c178009,0x3f09e0bc004f1bc1780,0x13c5f05e002484f10288,0x5e00278c147c2782f00,0x4f05e00278a14401f84f,0xbc004f141c0510828f8,0xa057c004409e2051f09e,0x4f141df84f05e00278],#[0x14e9226a1851f09e0bc,0xd2413c4f09e0bc004f1,0x342071602c904f101568,0x4f17c2782f0013c409e1,0x278009e2d83f09e0bc00,0x3c2782f0013c5f09e0a1,0x9c2784f05e00278909,0x34203c0e82387e13c178,0x407c11c2d24138209e1,0x68180500cc721a42414,0x41a0a013444340d02686,0xe2c1ae020720904f1409,0x681343038e0e0d41209,0x426850141f04009a1c1a,0xa018470a0101ab05c0,0x682804b0c238500a0d03,0x120a01838035c0428080,0x82804d082804d081c2,0xf8084b142804d082685,0x7c040fc1209e203910de,0x101f8241403706100280,0x5009a104b0a010400a0,0x284828081160905009a2,0x90501280850096182de0,0x9614020a012c205bc060,0x184d0a0140da2413c30,0xa04d0826850088784d0a,0x8500f0904f0a8904f081,0xa0e02807848280407026,0x18450a013430a00e0208,0x4d081904d082803c08a,0xc2d830700aec0a121c1a],#[0xd0f838b03615091007e,0xa0f81c581c243532a1b6,0xb0b60ec0838096313230,0x270ae0dc08380963200,0x86a0904b0e003850961d,0x1007fc1f81b0a848268c,0x881a1254184f13b20789,0x49b92b20584585d06371,0x8201550613c50481e244,0x7a4ac81623a0ec30d037,0x83d03444823811289072,0x422f114ea9b52aa19c2e,0x741e8170d444850ce168,0xe1a8422f115029e52aa1,0x4ba1741b86d02444750a,0xe93720742b11b0c302c0,0x399021401509be243c9,0x4ec9b90ac22c1e811b82,0xa22e185b07e1988c9b12,0x8170ca0e888ea6d42e81,0x1b86a22a6c453ca6f42e,0x12e83d0ae1b409111d4,0x3f82681d0b61b890e0b,0x8c21782512d021345048,0x4f092824f48662360f40,0x19c2d11d022d83f0ac46,0x4d11c2a83a22a78453ca,0x1b81b0d844510a0e7408,0x2412448310482587617c,0x6507207857121440f0ae,0x48210ca1640f0ae24288,0x1a09a14030a01342e15c],#[0x144278960428a1209e20,0x370404305008e2d81410,0x237e104301ac241408a,0x10c11e1028045141c01,0x2848280c07c1c03a08e2,0x9b84828100b44f505b0,0x500961810b03e104f105,0x2a1a0200e304050150d0,0xa012c583421ac0850096,0x3f020e0238a068435810,0x3f07c21b8284b1408f8,0x62d84f07e060903808e3,0x23812c58116118283809,0x83c100f8278814027c12,0x408670206826e1209e33,0x4ff83f021410904f09a,0x20a01022708848278807,0xd01804c0c0d03209a1e1,0x40a3c48278a0d026840,0xd081a84d082884f0840f,0x682084f0c2884f081a84,0x18234140611c02028864,0x284fd02134507006f847,0x8413c268413c26850350,0xe2086e0013427880d027,0x11c020280746bc271209,0x80dc1a0a0188e01013c3,0x26860681a04d0f408500,0x81c01a42413c409e11c,0x826878601a04b0f09050,0x709e108f04c12c311e09,0x1c268986b8470009c204],#[0x4f0c0d04f096182707c1,0x261af09c482788068258,0x35608268a4890d5810a0,0x305707c2804010939264,0x180f85009a1c1f0a0100,0x4f1040f000a3e138904f,0x8f84e0013c40a320d890,0x2b44827861468904f0c2,0x890510d4283ba2413c45,0x9e1784071c0027880a6,0x42787c03c271209e2295,0x23843f84e001445f0810,0x501e4281e05ac48280a,0x27882178001e071c4bc2,0x1015b120a01c81074c48,0x4fa241404f09c001d04f,0xc0027880a68904f0d418,0x87c03c271209e2085f09,0x43f84e0013c5f080e822,0xc16c81b06c48278a238,0x5b06c4827872542784b,0x14025840b542e81a2414,0x84b0a0101ed034482808,0xe12c303de101c7000a02,0x804b094d850096182009,0x40e81c0470c1d047082,0xe823860e8238413428,0x201e0a012c309e1342c3,0x8613c2684e141583e096,0x61b81c24140305a84827,0x784d0c2684f080f05009,0x9c00270812c278407c2],#[0x314e07c1f68509a2f08f,0x81c050088181e096140,0xf090500a0984d0826850,0x27840e027841401804c0,0x6240d02606c4827840e0,0x2c904f1a85849b101104,0x80cc904f0c28d8240361,0x5880881c0170ce482489,0xc12010a3e12c904f1903,0x8813c2f096082884f12,0x42889209e34067241243,0xf084e04409e189fc0bc0,0x26f0807341051164904,0x4f149d84409e1a9209e1,0x8c9209e193bf09a0b490,0x8aa3349052481f0440c2,0xc3d981b80825013a141c,0xf9c904f12c5a0660b806,0x5805c203e72413c67080,0x5e920906e0172413c470,0x56a4828074054904f0f4,0x413c109e0b8043413c30,0x134309e0c02606134278,0x89e134103409e2701138,0xe184b0a01106f09a0827,0x78407c2684f0dc004d09,0x8e140203c0e823862942,0xc270209c283006812c30,0x82423186241403c39c27,0x268613c268423c46825,0x206813030a0134240414,0x20270d86b4268909c231],#[0x8139c90547e8e582b096,0xc11303424000600d0200,0x948483e02e0811060981,0x14913070202242413840,0x82420296036081c09000,0x38b0904825896138081f,0x21ac102d0b80a0682418,0x183081681a02043780c1,0x4121c21c616c0a121709,0x121204c2d8124c1d8142,0x38309c190ec241181c24,0x44370904e042382a0c4f,0x13820226f8204c4a418,0x54581a124281bc1241b0,0x24021306a1b8268104ca,0x44820470342487c101d0,0x6816001c248461243503,0x8a0415500138209b080e,0x210e0e1301fd02c004e0,0x4df04706e04270a27b8,0x408026c110bc10133811,0x4f10a084d82060a040c1,0x1876041f0484ac083e0c,0x889681c2a0f8405e09a4,0x45034001a032134083e0,0x1c08260c0fe814200f8,0xd7030683236e0c27078,0x4734083e0c14b009061a,0x4aa24203a072a068008,0x20f84137608148647ec2,0x184f128002b080e300d0,0x52141c7020b8307d071c],#[0x962c1b160a1bb1616000,0x62c1b16089f125c04868,0x7c4910d0c8de8b0b4583,0xb45840a8107cc0489862,0xe220182a83884c1f0847,0x382382e138082a0a8083,0xb024]]
def g254H8 := limbs80 #[#[0x74400000000000006,0x1c680000000000,0x0,0x6b2000000000,0x1c5c9d00000000000000,0x70019980000000000,0x8600000000000c4e0000,0x0,0x175800000,0x40f0000000000000,0x0,0x48900000000000000000,0x313,0x20a0000000000000,0xd4800000000000000,0x40000000000000,0x0,0x0,0x0,0x1c0c0000000000000000,0x4c60000000000,0x99000000000000000,0x1e7c00000000000,0x363,0x1e8400000000000007e,0x0,0xc0a00000000000,0x1a47200000000000000,0x2114000001da0000000,0x3,0x7a0000001ca800,0x0],#[0x0,0xd18000,0x0,0x10000000000000000000,0x60e000000000008,0xb2400000000000,0x709e8c0000000000,0x940,0x0,0x49300000000000,0x8500000000000,0x0,0x106000000bb0000,0x54800,0x4d8000000000000,0x24b0000,0x40000000000000000000,0xdc0000000000000064,0x4f0000000000,0x9020028d000000002cb8,0x0,0x0,0x0,0x0,0x13800000,0x0,0x0,0x0,0x10000000000000000000,0x27]]
set_option maxRecDepth 16000 in
def g254D9 := limbs80 #[#[0xee96258120eb96458110,0xeb964581509bd86dd120,0xead6458921e796558150,0xed56358531f555354531,0x9df835d951e756558551,0xff1214c110ead6458952,0xff1614c110ff1514c110,0xfba644c110fb9644c110,0xdfb754c110df9754c110,0xdfb764c110df9764c110,0xff16154110ff12154110,0xdf97354110f795254110,0xbfb8354110dfb7354110,0xfba6454110fb96454110,0xdf97654110f796554110,0xbf98654110dfb7654110,0xff12158110bfb8654110,0xff38158110ff15158110,0xdf97258110ef96258110,0xdf97358110dfb7258110,0xbfb8358110dfb7358110,0xdf97558110ef96558110,0xbfb8558110dfb7558110,0xfe55248510fe53248510,0xbf58548510fe56248510,0xdf57648510bf78548510,0xbf58648510df77648510,0xbf78254510bf78648510,0xdf57354510f755354510,0xfb56454510df77354510,0xf756554510fb66454510,0xdf77654510df57654510],#[0xbf78654510bf58654510,0xdf77258510df57258510,0xef56358510bf78258510,0xdf77358510df57358510,0xdf57558510ef56558510,0xbf78558510df77558510,0x9fd874c910bf7814c910,0x9fd8754910ded7254910,0x9fd8758910ded7258910,0x9ff855c9109ff835c910,0x9fd83dc9109ff865c910,0x9fd86dc9109fd85dc910,0x9fd8754d10bf78154d10,0x9fd8758d10bf78158d10,0xdbd645cd109ff825cd10,0x9ff855cd10dbe645cd10,0x9fd82dcd109ff865cd10,0xdbe64dcd10dbd64dcd10,0x9fd86dcd109fd85dcd10,0xdbf7559110dbd7559110,0xdbf7599110dbd7599110,0xcfd7659510d7d7559510,0x9ff87595109fd8759510,0x9ff835d5109ff825d510,0x9fd82dd5109ff865d510,0x9fd86dd5109fd83dd510,0xdf7815d910bf7815d910,0x9ff835d9109ff825d910,0x9fd82dd9109ff855d910,0x9fd85dd9109fd83dd910,0xfeb8258120fe95258120,0xdf97558120ef96558120],#[0xdbf7454520dbf744c520,0xf6d6554920dbf7458520,0xbed8654920ded7654920,0xded7558920bef8654920,0xdbd65dd120bef8558920,0x9fd8759520d7d7559520,0x9ff815d5209ff8759520,0x9ff815d9209ff865d520,0x9ff855d920def825d920,0xbfb8158150dfb7158150,0xef96258150f795258150,0xf7b8558150dfb7258150,0xe7d6558550f6d5248550,0x9fd83dc5509fd82dc550,0xdbe64dc550dbd64dc550,0x9fd86dc550d7d65dc550,0xd7d7654950f6d6254950,0xb7d8654950d7f7654950,0x9fd81dc950b7f8654950,0x9fd86dc950d7d65dc950,0xb7f8259550f7b8059550,0xb7f855d950bfb805d950,0x9ff815d950dfb805d950,0xd7f855d9509ff825d950,0x9fd82dd9509fd81dd950,0x9fe8748560eed6248560,0x9fe874c560ebd644c560,0xe7d6554560ebd6454560,0xebd645c5609fe8754560,0x9fd82dc560ebd64dc560,0xcfd65dc5609fd83dc560,0xeed62549609fd85dc560],#[0xafd8654960e7d6554960,0xeef72589609fe8754960,0x9fd81dc960aff8558960,0xebd75591609fd85dc960,0xefb8059560ebf7559160,0xe7f7559560aff8259560,0x9fd81dd560bfb805d560,0xdf561dc1219fd82dd560,0xded62dc121ded52dc121,0x9fd85dc1219fd83dc121,0xbf780585219fd86dc121,0xfe55258521fe53258521,0xdf57358521ef56358521,0xef56558521df77358521,0xdf77558521df57558521,0xfae644c921fad644c921,0xdef754c921ded754c921,0xdef764c921ded764c921,0xdef7354921ded7354921,0xfad6454921bef8354921,0xf6d6554921fae6454921,0xdef7654921ded7654921,0xbef8654921bed8654921,0xdef7358921ded7358921,0xded7558921bef8358921,0xbef8558921def7558921,0x9fd8754d21bf78154d21,0x9ff805cd219fd8758d21,0xdbe645cd21dbd645cd21,0x9ff865cd219ff855cd21,0xdbd64dcd219fd80dcd21,0x9fd85dcd21dbe64dcd21],#[0xdbd75591219fd86dcd21,0xdbd7599121dbf7559121,0xd7d7559521dbf7599121,0x9ff87595219fd8759521,0x9ff835d5219ff805d521,0x9fd80dd5219ff865d521,0x9fd86dd5219fd83dd521,0x9ff835d9219ff805d921,0x9fd80dd9219ff855d921,0x9fd85dd9219fd83dd921,0xdf561dc131df551dc131,0xdbd64dc1319fd82dc131,0x9fd85dc131dbe64dc131,0xfd563545319fd86dc131,0xfb66454531fb56454531,0xdf57654531f756554531,0xbf58654531df77654531,0xdf77258531bf78654531,0xdf57558531ef56558531,0xbf78558531df77558531,0xebd6458931d7f7554931,0xdbd64dc9319fd80dc931,0x9fd85dc931dbe64dc931,0xdbd75591319fd86dc931,0xdbd7599131dbf7559131,0xd7d7559531dbf7599131,0x9fd8759531cfd7659531,0x9ff805d5319ff8759531,0x9ff865d5319ff825d531,0x9fd82dd5319fd80dd531,0x9ff805d9319fd86dd531,0x9ff855d9319ff825d931],#[0x9fd82dd9319fd80dd931,0x9fd85dcd419fd85dd931,0x9fd83dd5419fd86dcd41,0x9fd83dd9419fd86dd541,0xdf561dc1519fd85dd941,0x9fd83dc1519fd82dc151,0xdbe64dc151dbd64dc151,0x9fd86dc151d7d65dc151,0xdf77258551bf78058551,0xef56358551f755358551,0xbf78358551df77358551,0x9fd80dc951ebd6458951,0xdbd64dc9519fd83dc951,0xd7d65dc951dbe64dc951,0xf3d6454d519fd86dc951,0xd7d7654d51f3e6454d51,0xe7d6558d51d7f7654d51,0x9fd80dcd51cfd7658d51,0xdbd64dcd519fd82dcd51,0xd7d65dcd51dbe64dcd51,0xf7781595519fd86dcd51,0xbf7815d951b7f8359551,0x9ff805d951bdf835d951,0x9ff825d951df7815d951,0xddf835d951ddc835d951,0x9fd80dd9519ff835d951,0x9fd83dd9519fd82dd951,0x9fd82dc161bf7815c161,0xcfd65dc1619fd83dc161,0xe7d65549619fd85dc161,0x9fd83dc9619fd80dc961,0xcff7558d619fd85dc961],#[0x9fd82dcd619fd80dcd61,0x9fd85dcd61cfd65dcd61,0xaff8359561ef78159561,0xbdf835d561bf7815d561,0x9fd82dd5619fd80dd561,0x9fd81dc1529fd83dd561,0xd7d65dc152ded62dc152,0x9fd80dc5529fd86dc152,0x9fd83dc552ded62dc552,0xdbe64dc552dbd64dc552,0x9fd86dc552d7d65dc552,0xbef8158952bef8058952,0xf6f8259552b7f8059552,0x9ff805d952bef825d952,0xdef825d9529ff815d952,0x9fd81dd9529fd80dd952,0x9fd81dc162bef825c162,0xebd645c5629fd85dc162,0x9fd83dc5629fd80dc562,0xebd75591629fd85dc562,0x9fd80dd562bef825d562,0x9fd83dc5649fd81dd562,0x9fd81dd5649fd85dc564,0xbbd85dc564bbd83dc564,0xb7f855c165bbd81dd564,0x9fd82dc1659fd81dc165,0x9fd80dc565bdf835c565,0x9fd83dc5659fd82dc565,0x9fd80dc965bbd84dc965,0xdbd84dc9659fd81dc965,0xff9524c110dbe84dc965,0xff93254110ff9624c110],#[0xff98254110ff96254110,0xff98654110ff98354110,0xff95258110ff93258110,0xffb8258110ff98258110,0xffb8358110ff98358110,0xffb8558110ff98558110,0xff56254510ff53254510,0xff55258510ff53258510,0xfed624c910fed524c910,0xdfd754c910fdd634c910,0xbfd854c910dff754c910,0xdfd764c910bff854c910,0xbfd864c910dff764c910,0xfed6254910bff864c910,0xdff7354910dfd7354910,0xf7d6554910bff8354910,0xdff7654910dfd7654910,0xbff8654910bfd8654910,0xdff7358910dfd7358910,0xdfd7558910bff8358910,0xbff8558910dff7558910,0xdfd63dc910dfd53dc910,0xbff825cd10dfd65dc910,0xbff825d510dff825cd10,0xbff825d910dff825d510,0xff93158120dff825d910,0xff98158120ff95158120,0xff5514c520ff98558120,0xfed524c520ff5614c520,0xdfd754c520fed624c520,0xbff854c520bfd854c520,0xbfd864c520dfd764c520],#[0xff56154520bff864c520,0xf7d5354520fed6254520,0xf7d6554520bff8354520,0xbfd8654520dfd7654520,0xfed5258520bff8654520,0xbff8358520efd6358520,0xdfd7558520efd6558520,0xbff8159520bff8558520,0xdfd8759520fed8259520,0xff5614c540ff5514c540,0xbff854c540bfd854c540,0xbff864c540bfd864c540,0xf7d5354540ff56154540,0xf7d6554540bff8354540,0xbff8654540bfd8654540,0xbff8358540efd6358540,0xbff8558540efd6558540,0xff92158150bff8159540,0xff97158150ff93158150,0xffb8158150ff98158150,0xff98258150ff97258150,0xff56148550ffb8258150,0xfed6248550fed3248550,0xbfd8348550dff7348550,0xf7d6548550bff8348550,0xdff7648550dfd7648550,0xbff8648550bfd8648550,0xbff8748550bfd8748550,0xf7d524c550ff5614c550,0xbff824c550dff724c550,0xfbe644c550fbd644c550,0xdfd764c550f7d654c550],#[0xbfd864c550dff764c550,0xbfd874c550bff864c550,0xff57158550bff874c550,0xdff7258550f7d5258550,0xefd6358550bff8258550,0xbfd8758550bff8358550,0xf7d525c550bff8758550,0xbff825c550dfd725c550,0xbff835c550dfd735c550,0xfbe645c550fbd645c550,0xdfd765c550f7d655c550,0xdfd62dc550bff865c550,0xbff8158950f7d7654950,0xbfd8758950fed7258950,0xf7d655c950bff8758950,0xf7d8159550dfd765c950,0xf7d8259550f7f8159550,0xffb805d950f7f8259550,0xbff825d950bff815d950,0xdfd815d950f7f855d950,0xdfd825d950dff815d950,0xbff8348560dff825d950,0xbff8548560efd6548560,0xefd624c560ff5514c560,0xefd654c560dff724c560,0xbfd854c560dff754c560,0xbfd874c560bff854c560,0xff57154560bff874c560,0xdff7254560efd6254560,0xbff8354560f7d5354560,0xbff8754560bfd8754560,0xdfd725c560efd625c560],#[0xdfd735c560dff725c560,0xbff835c560dff735c560,0xdfd755c560efd655c560,0xbff855c560dff755c560,0xefd65dc560bfd83dc560,0xbfd85dc560dfd75dc560,0xefd7558960bff8154960,0xdfd755c960efd655c960,0xefd65dc960bfd81dc960,0xbfd85dc960dfd75dc960,0xdfd85dc960dfd81dc960,0xeff8159560efd8159560,0xeff8259560efd8259560,0xbff815d560ffb805d560,0xdfd81dd560bfd81dd560,0xdfd63dc121dfd53dc121,0xbff825c131dfd65dc121,0xdfd62dc131dfd52dc131,0xff56254531ff54254531,0xff54258531ff56454531,0xff55458531ff55258531,0xdfd7650931dfd7550931,0xfed6254931bff8054931,0xfbe6454931fbd6454931,0xdfd7654931f7d6554931,0xbfd8654931dff7654931,0xbff8058931bff8654931,0xdff7558931dfd7558931,0xdfd7655131bff8558931,0xdff7559131dfd7559131,0xfbf8559131bff8559131,0xdfd62dc151bff825c151],#[0xf7d5350951ff54258551,0xf7d6550951dff7350951,0xdff7650951dfd7650951,0xf7d5358951bff8058951,0xbff805c951dff7358951,0xdfd64dcd51f7d6454d51,0xf7d8259551f7d8059551,0xbff825c161f7d8459551,0xefd6350961dfd52dc161,0xefd6550961dff7350961,0xbff8054961dff7550961,0xdff7354961efd6354961,0xefd5458d61bff805c961,0xefd8059561dfd54dcd61,0xefd8459561efd8259561,0xbff835c552bff8159542,0xf7f8059552f7d8059552,0xf7f8159552f7d8159552,0xdff815d952bff815d952,0xbff855c562bff835c562,0xdfd715c165bff815d562,0xdfd725c165dff715c165,0xbff825c165dff725c165,0xdfd72dc165f7f855c165,0xdfd82dc165bfd82dc165,0xdfd745c565dfd725c565,0xdfd72dc565bfd80dc565,0xdfd74dc565bfd82dc565,0xdfd82dc565dfd80dc565,0xbff805c965dfd84dc565,0xffd654c520bfd80dc965,0xffd864c520ffd854c520],#[0xffd8354520ffd6354520,0xffd8358520ffd8654520,0xffd8159520ffd8558520,0xffd654c540fff8159520,0xffd6354540ffd864c540,0xffd8358540ffd8654540,0xffd8159540ffd8558540,0xffd624c550fff8159540,0xffd724c560ffd524c560,0xffd7254560fff724c560,0xffd6550931fff7254560,0xffd8058931ffd8054931,0xffd7650951ffd6350951,0xffd7550961ffd8058951,0xfff8159542ffd8159542,0x10800c6007a00380000,0x27a022e01d801820154,0x39203640336031202c6,0x45a042c040803da03b6,0x572053004d004a2047e,0x658062005fc05d805aa,0x75c0738070a06d2069a,0x84c081e07f007a4078a,0x95a092208f408c6088e,0xa0e09ea09d009ac0988,0xa900a760a5c0a420a28,0xb6c0b480b100ae20aaa,0xc520c240bec0bb40b90,0xd2e0d000cd20cae0c8a,0xe140ddc0db80d940d5c,0xebe0e9a0e760e5c0e38,0xf720f580f3e0f1a0eec],#[0x1062102a10060fba0fa0,0x1152112e110a10d210a4,0x121a11f611d211a41176,0x12ba12a012861262123e,0x1396135e132612ee12d4,0x14681444141613f213c4,0x153a151614e814c41496,0x160c15de15b0158c155e,0x176a172816d21686164e,0x18be1886183017ee17ac,0x1a1219c6198e194c18f6,0x1b021ae81aa61a8c1a68,0x1c241bec1bbe1b901b4e,0x1d781d221cf41cc61c7a,0x1e221df41dda1dc01d9c,0x1f3a1ef81eca1e921e50,0x203420061fc41f821f68,0x211a20ec20be20902062,0x221e21fa21b8218a215c,0x233622ea229e22842238,0x241c23f823d4239c2350,0x250c24d4249c246e2440,0x262425ce25b42586254e,0x273c270426cc269e2666,0x282227fe27da278e2760,0x28fe28d028a228742850,0x299e297a295629322918,0x2a522a2e2a0a29e629c2,0x2afc2ad82abe2a9a2a76,0x2bb02b962b722b4e2b2a,0x2c502c2c2c122bee2bd4,0x2d222cf42cc62ca22c7e],#[0x2db82d9e2d842d6a2d50,0x2e3a2e202e062dec2dd2,0x2ed02eb62e9c2e782e54,0x2f7a2f4c2f282f042eea,0x301a30002fe62fcc2fa8,0x30ec30c8309a30763048,0x31a03186314e31203106,0x32863244321631e831c4,0x33943366332432ec32be,0x34a234603428340e33d6,0x35c435a0354a351234d0,0x366e3636361c35f835de,0x375e371c36da36c0369c,0x3858382a381037e23796,0x391638fc38ce38a03886,0x39de39c43996397c394e,0x3a743a503a2c3a1239f8,0x3b323b183afe3ad03aa2,0x3c0e3bd63bbc3b8e3b60,0x3d4e3d203cca3c883c46,0x3dda3dc03da63d8c3d72,0x3efc3ec43e8c3e4a3e12,0x3fe23fb43f863f6c3f3e,0x410e40d6409440664024,0x420841d041b641744146,0x42f842ca42b04282424a,0x43ca439c4378434a431c,0x44c4448c446844444420,0x45c84590454e450c44f2,0x46cc46b24684464c460a,0x47c647844756471e4704,0x4884486a4850482c47fe],#[0x4960493c490e48cc48a8,0x4a464a1849f449b24984,0x4b544b124af84aa24a88,0x4c4e4c164bf24bce4b96,0x4d164cfc4ce24cb44c72,0x4dac4d7e4d644d4a4d30,0x4eba4e8c4e364e084dda,0x4f8c4f684f444f164efc,0x507c5044500c4fde4fb0,0x51bc51985160512850c8,0x531052ce52a052545208,0x53d853be539053625334,0x54a0547c544e542a53fc,0x55725544552054f254ce,0x563a561655f255ba5596,0x56e456c0569c56785654,0x57ac579257645740571c,0x5856583c582257fe57d0,0x58e258c858ae5894587a,0x5a5e5a0859d05984592e,0x5c5c5be85b745b1e5ab4,0x5e145db45d7c5d085c94,0x5ffe5f805f2a5ed45e74,0x618e614c60f660b46068,0x632862dc6286623a61e4,0x6472643a640c63c06392,0x65a8657a654c650064c8,0x66f266ba666e664065ea,0x681e67dc67ae676c6734,0x6990694e690c68d46874,0x6a946a706a386a0a69dc,0x6b666b386b0a6ae66ac2],#[0x6c566c1e6be66bae6b8a,0x6d966d686d3a6d166cc0,0x6eb86e946e666e246de2,0x70206fde6f926f466f04,0x714c70f670aa707c7044,0x72dc72a4724e721671a2,0x742673da738e7338730a,0x754874f274b0748c7454,0x76ba766e762275e07594,0x780477b8777677487710,0x7976792a78ca78887832,0x7a707a2479e279be79a4,0x7bce7b967b5e7b127ac6,0x7d5e7d087cb27c5c7c1a,0x7eb27e667e247dd87da0,0x802e7ff67fc87f727f12,0x81788154810880e4808e,0x824a821281ee81ca819c,0x83948348831082d8828c,0x84fc84a6845a842283ea,0x8632860485c2858a855c,0x86f086cc86a886848656,0x880887da8798876a8732,0x892a88e888ba888c8840,0x8a9c8a3c8a0e89d68980,0x8be68b9a8b588b028ade,0x8cd68ca88c848c428c1e,0x8da88d7a8d608d328d04,0x8f068ea68e5a8e2c8dfe,0x90148ffa8fc28f808f34,0x9140910890bc90709042,0x924491f891c0917e915a],#[0x9348932e92f692b49286,0x9442941493c89390936c,0x9582952294fe94a89484,0x96689644962095fc95d8,0x9794975c971a96ce968c,0x988e98749846982297e0,0x99d899aa995e991298e4,0x9ad29a729a4e9a2099fc,0x9bfe9bc69b849b429af6,0x9d5c9d069cc49c829c40,0x9e929e649e369dea9d9e,0x9fd29f909f589f169ed4,0xa108a0d0a08ea056a014,0xa234a206a1cea18ca140,0x4500485a2f0a2aea26c,0xe0f8107c38048601b83c,0xc09785e0f81618111f85,0x8786886e0f81c1412182,0x48406a00e0f812190c84,0xe020113c49220e07c500,0xe81513c88340540f82,0xc8904f1c06e13828078,0x6860904e1f8221b80805,0x7e0ec14121f84e0b80c1,0x1014048500f83e061c0,0x8384839140420e120c85,0x12830604f0e830484f0c,0x40d04013c300e120c850,0xc3a1004f0c0384839140,0xe121a84850101a048500,0x8e0c1008b0111c500489,0x5e130186a1213c60681],#[0xd04f138460e1a8484f14,0x81403c04121403006120,0x6e130106a121405c041,0x48501405e130186a1214,0xe1301848501784c061a8,0x12140306b0111c50101a,0x2c500838e121214040b4,0xe0f0127e100e05004871,0x121404d1012018501344,0x42ac0406e121213c60ac,0xe84f103860f848484f1,0x501784c0612140400612,0x38484850102a01b84848,0x4301403c044b140304,0x850081f048500c341342,0x21402848500a12140284,0xd04d16121402848500a1,0x4300c485010320401b0,0x1213c320f000171213c5,0x15181403815121403043,0x214050e010c031214058,0x380431214040e3000171,0x48500c2220f00c485014,0x90d04d1006448500c1bc,0x5010100e43413448043,0xab000531813c500700c6,0x5c031814030931813c30,0x31814030a806c0318140,0xf0e12140207b12140304,0x4d100c0d04d0c048484,0xc1201850134401c040d,0x1214028484f080484850],#[0x1e1213c201c040f84312,0xd0e186144503c1014212,0x22c1300c485014231404,0x40403807c0004c484f18,0xc000cc484f1422c03121,0x14484f0d820c84d0c0e,0x25c484f13014604f0f,0x4448500f000971213c4c,0xe834604f0e834484f0c0,0x824c484f0c24c484f0,0x40286050085010028485,0x142a01b00c485016181,0x19c48501405c0700c485,0x344c0025c484f100ec00,0x1024c484f0c0f608341,0xc4011121403c0025c485,0x9700c485013000971213,0xe0403814040404b14030,0x24c484f0c230d04d0c1,0x11121403c0025c48501,0xc485013000971213c4,0x41ce0f81049851346097,0x616121c12e1783e044b1,0x16144d203f0f838e0f81,0x8144460ac2904806e0f8,0xe85a05111a95e1b85a0e,0x1783a06864446a6f86e0,0x2170484b83e044d1a9ee,0x70981241383e06851348,0xc4d1783e0612a144d142,0xf816144d23830038111,0xe058512c60ac2904806e],#[0x3e058561a11143f0fb83,0x2b0a48501b83e044d1f8,0xc0d01c04e0f81a144d20,0x8183a11c20111213c303,0x3412c201c04e0f810a84,0x81f0638504b83e044b1c,0x140403c0de0f816144b1,0x50684d848501038e1212,0xf050488e0c12e041a134,0x144d1c86e0f8108a1a12,0x684b102b0a412e0f81c,0x4f203446a811344e0f81,0x4321b0846b00a0434c60,0x11c20931213c311c3413,0x2ac0312140446050083a,0x61a134609700c485010,0xe0f81a084d141281783e,0x1a1346e0f8111c4d101a,0xf8111c4d1205e0e12e06,0xfb83e044d1a121402e0,0xf03783e070513460ad05,0x4f1344e101a4484f100,0x12c40690811c4f101214,0x406b844484f1383e041a,0xf81c144d1825c0312140,0x138306b8112c403c0de0,0x3e04471346c0025c4850,0x8500a811404d0c070138,0xb695a1683a044f448784,0xfa1681141121c3212c20,0x8cc03120e84f1c2da0c4,0x45044870d04b0a810e0],#[0x1428112c507a85a0c2da,0x4d13c30383412c3a1420,0x4d1404c004d1403090,0x11345e0f81a144d1009c,0x8184a85134507383a0b8,0x40f03783e068512c6e0f,0x6144b1006e1783e044b1,0x85c1a1222121402e0f81,0x58584860380f03783e05,0xf816144b16060b783e0,0xf134501b844484f1006e,0x85e0f8112c50f887a144,0x244d14044204d13c3018,0x1383e040ea144b1f000,0x130d04d0c130d04d0c07,0x2f1343048131404d10,0x21404d100f04c3413440,0x450080d4484f134403e1,0xf0f02c60500c34134213,0x500c241344f0c061344,0x134500c06134500f02c6,0x11104d0e0113c4d0c13,0xc341104f0c030c84d0e,0x3213431344f08030d04d,0x1c500e090d03013c4014,0x11404d0e011404d0c231,0x3420143413431404d0a0,0x31404d08011404d0c501,0xe090e83013c40184f134,0x10061404d0c2312c500,0xec044b1404824130c05,0x8321342c1302c485010],#[0x4213c4d082f13420c84d,0x83811021104f084413,0x3c30fc43083f10024485,0x13420904d13c3093121,0x40430850134214040085,0x400c3413430183814031,0xc130d04d10070103013c,0x84d14020903013c303,0x40913450104413c24485,0xc04f0c0f448341344c0,0x121403c04090c0501024,0x14441404d084413c2011,0xa40e80a60511503a0292,0x443c049214430bc4d082,0x11280096921444c04981,0x84e0b8013c6a0025a485,0x51612036484f145106f,0xe0b8013c5126036604f1,0x101784e0b8013c614784,0xb8013c6e0b801244f105,0xb801244f1451e1003e0,0x2e038413c5134510803e,0x614782e038413c61478,0xb8013c6e00151104f10,0xe003e27044143b00f84e,0xec149fc0f0113c922002,0x8511342014151343c560,0xd1442024301443260510,0x84f1006a1051a484f144,0x11021269813c3a1115a4,0x601851e1382e004f183e,0x44f145101784e0b8013c],#[0xb80c0c3e1f84e0b8014,0x6002564851100e01f84e,0xc4e0b800a44910301442,0x13c40c04f09800959213,0x2600256485113800ec44,0x384e083be004f1430144,0xf103013c2600256484f1,0x84f08371082e0b801244,0x213c3848500a1213c284,0x29813c40103712c30121,0x13c400c3206c4d102aa0,0x9813c22484f08000d692,0x969213c40aa80a484f10,0xd13c20e1806484f12800,0x4f1424e1382e004f144,0x24e104f1b82e0024e1,0x9384e0b8013c6a1b82e,0xec0f0113f05140922305,0x4f0c030c81b134407e0,0xf089813c213c4d08350c,0x2836484f144d13c20e04,0x183a612836604f143a61,0x913c509384a0f82e004f,0x82e003a13c50eb82e004,0x24e1283e0b8013c6e13,0xf1030140260025648501,0x840e99813c46103a6484,0x3c661b84e083ae004f19,0x8304f1186e1382e00241,0xac0784e0b8013c6e0b80,0x44e141be1382e004f143,0x256484f1384e0b8003],#[0xf081e06f84e0b8013c66,0x86e1382e000d13850c04,0x904f1403e1382e000d13,0x60025648501384e0b800,0x3e0b801244f10301402,0x11820904f13440784b14,0x4a029213c30003ba484f,0x341344f22800969213c,0x904f1343a2784c068207,0x50243013c30ec3013c30,0x5921404e1034e0b8013c,0xe0b8013c60c050098009,0x4e0b800904f19850d384,0xc601b82e038413c56178,0x104f1b010d382e038413,0xe000d13850a81ee0b80e,0x500980095921404e1382,0x342e1382e003b13c50c0,0xd1012e0f810704d14341,0x83e07051346e0f810704,0xf01d180e847140f037,0x931213c3079090c0501,0x84d140346050083a11c2,0xe070513460244d140301,0x306e090c0501012e0c1f,0x3446104f1343c084f134,0xe0f81c144d181c2104f1,0x4f134402430140303c0d,0xc04e0f8111c4d181f070,0xe1783e044b2034134201,0x4d183413420ac2907c12,0xc50134603c0de0f81614],#[0x10080d04b141ea168307,0x5c48500c24c484f0c0f0,0xc4d0f83e041f6144d142,0x3c0de0f81a144b181f13,0x20fc4009810971214040,0x83f10020e8470850100,0x513c4b103a11c214040,0x3c4d10030369213c40f9,0xf2384e0b801384c14501,0x403b05e1306e0e816484,0xb800904f1b0513c34134,0x13c4d109213c260f84e0,0x9213c30343013c3a0850,0x483413c401c4f1343010,0x413c5c04120e84f13010,0x1ac04121405069010483,0x813f830630111c7088,0x2184407848483413c984,0xe13018481a1405068140,0x501343049010e84d13c5,0x184e0c12c043812c7048,0xe7838413404b0112c784,0x5038407848483a13c70,0x121345018234045012c4,0x3c40005012c306b84c06,0x81422448501096448241,0x30d04d08960904d13c4,0xc390483014040c83014,0x3058248484f102313450,0xc100d03013c40584013c,0xe416134501032108500,0x100e83013c40e84013c3],#[0x14120c0500c39108500c,0x3100500f010381c8484f,0x40313450081011c500d8,0x14030405013430704d1,0xa1213c50404d14030403,0x140360c401403c041f03,0x50081f03a1214040404b,0x421214040404b1403100,0x213450080f134500c0f8,0x48500b014484f0d12140,0x12140244850091214024,0x10d6143860d81a1a121d,0xc90d60c3860585a1a122,0x6058560e120403812c74,0x83c48860d8106a121345,0xb122318c102926c95616,0x48a057042789509a8361,0x560dc111ca0c2aa05854,0x47c0ea0e81619122118a,0xa0a585a0e81448b83685,0x49c48b4711a119180c42,0x9bc609521a81a0c29614,0x48bc182a617121105274,0x280ea168303d86126814,0xa0e810c986c48b47d181,0x211052809e257040ec85,0x24a1586c4892143e61b1,0x58644892789bc108113c,0x4898ca0da0d1f03a81a1,0x610fc12292749b60e81c,0x3c0ec138660c9bc488c,0x42143a13e8161b122318],#[0x810358612685448c26f0,0xb12291f4604a08c0ea0e,0x89bc104f09083a068561,0xcb0420c3a6189bc48727,0x22304a0e814498513460,0x6c1024278a013d83a071,0x712200ec138560c9ec48,0x3480c886c109e1428161,0x1d07412830e424a05851,0x22032c10830d18527b12,0x7c103f03a85e0d81a1b1,0x4a07c1ce0f81a1512134,0xc270990444b83e068513,0xc607c2883c4849104b11,0x21244278952070761a83,0x866170ac20441486c2b1,0x9e61a83a0449c2b1220,0xc6070298612708110528,0x212442789b2070761a85,0x86c2b86c48491081c2b1,0x2b12209b21681c2986c4,0x12442798620e85a0449c,0x6a070760f181c0a61b12,0x83e170a27b1214a02788,0x48527886a07076171819,0x6070ac48661483c289ec,0x604a1a1404d1286a1783,0x850221a607048205113c,0x4090e01046f8421a1206,0x681060784279058484d1,0x811c6219818685012c58,0x470e04b1984e0f810483],#[0xf0504a1a12c7c1584048,0x103804e1214042185013,0x22045013450d0810c04f,0x832134404c47140304c1,0x134500c348484f0c2f06,0x4714044681313450111a,0x500c1a0c0500c3804c,0x1487210400d04d14381,0x51c484f1427088481404,0xc470e027a05122b0420c,0x51246884711a46215a0,0x448510d18056860a683a,0x1813c4a04514484f101a,0xc86a07001444f1e81125,0x6a81411091444f191a61,0xf1104a05091451a13c64,0xc7c484913c3c1051c484,0x4460891a21c841271213,0x468501c2209b8446b121,0x16084d1c3806c10e1312,0x81c144d184f0981aa0e8,0x3c50691213c3a0c39092,0xc4827140420704c48341,0x220c4fe111ac48501f04,0x87e10262111ac484f202,0x1b042830e28111c8088,0xe918a0c2aa04472c4546,0x1144d14450ca1b841080,0x4207120d04f2027e0d82,0x84c483413c54228420d8,0x2050121b8405011c486b,0x21b84c481a140886e101],#[0xda81c48501c3806c10,0x10c4886114501c3821b0,0x1c507c0e0e847101be10,0x683412c3a0b83e04381,0x4d201ce0f810443811c6,0xc709c262104be0f8111c,0x1c709c2608b83e051a12,0x134607284e0f81848381,0xf84f1e08a118360447,0x1ac484f1c1b86b0860f0,0x11213c4d208613581c02,0x111213c527f83e044714,0x1b840691213c408a1a6,0x1a134708b84607128685,0x41a12c409c26e0d82e06,0xc4fe1181c48502383e0,0x86b84c498114060e21a6,0x412c47e0f814484d2438,0x1ae0f816084d1c3f0f98,0x4028483a13c4d103f0fa,0x4c484f18401404d0c4d1,0x380ae814487c00831478,0xb06a0e814488a151fa0c,0x7001444f1c0ea141509,0x411091444f1d8721784a,0xe1051c484f1485a0700,0x84f1f00e1095c484f170,0x48511822217000ef84c4,0xe1312140808b000a784c,0x1a15122010217000e01e,0x81448813e830a51f0e28,0x84f180ea0e850cb060d2],#[0x482b140520700e103ac4,0xc004fe13121407c0384c,0x2c0029e131213c608883,0x4b07a85a0e816084d1c2,0x184a0512a16830e04b24,0x685a0c341004b261e84,0xe13120e84f203987912a,0x90545012c420f000e081,0x8502700e13120e84f143,0x1e04085a0784c004dc4,0x6885e1300a0712134502,0x13712140706c5012c34,0xc30804f12c307810e130,0xd1a26c5012c4a045012,0x4d14380e8470e811404b,0x8386144b198360585a08,0x49836043812c707e8484,0x7a120405012c546a848,0x4712c71421213d8512c5,0xd8512c81404f84983604,0x44b1783e051a8483a13,0x61783e044b1612e17836,0xec238460c3ec004f1e12,0x8e11812304bc004f201,0xf81142854484f13490e3,0x15844484d13c407c1ce0,0x1c4850181ae104d4484f,0x1e0405012c408b00e118,0x3e801105010011404b0c,0x304c50134303c4d14030,0x41c038921446c049213c,0x130107c0e248511615c0],#[0x480d9213c642c4962044,0x5612036484f10516098,0x119213c78790ba198811,0xf9921244146036082ae,0x88110641849a2044110c,0xf012489c212047986416,0x245113c8260150a438c0,0x2484f149f27205c05842,0x9c04442604f1205c0451,0x8741b84c0515a085113c,0xc05a0b841469213c6271,0x210881444f22801104f0,0x81449c13c627c9ca0b01,0x26c0f012489f1c84c048,0xe82a1051a484f1415c14,0x2205127c4f1a801104f0,0x9212440329213c321301,0x3c4012880f84410040a6,0xc04512484f1301124921,0x807c0e2484f10921402,0x21e86d8b80587c168666,0x46e881104a2c49a20441,0xba2d05a1d86c06981f86,0x3a2f05c0449a1e98251,0x7c761a8ba4849111e619,0x13c6c0c3209301c14922,0x20ac50143aa0a8460e92,0x59213c4248500a82a129,0x14076103a6484f118480,0x213c7c05800698413d92,0x9213c56081c613010f99,0x3c4d0c92140203029c05],#[0x4811e41a8ba204418331,0x1a607a2f8547a881105,0xd1ea60647a8b41a87617,0xf012704d118540e8ba1,0x168240784a483413c6c,0x3248500a82e129209c5,0x1405631921403c059214,0x264b0114076118064b01,0x21c0592140413c1f6118,0x343a1a85e0d81c2f1218,0x6850c084f134800c321,0x4f24051344f0e06e0f81,0x1c06f09e1183607020f8,0x309e11810f047c084f22,0x450134300434134387,0x4321450134300c4f1343,0xe84a243e13c60045013,0x86a802428aa484f1e1a6,0x586b051404f2484d1838,0x5821347869840e09213c,0x404f12c609c26e0f81c1,0xf10111344f0f83e041a1,0x84f209213c207c1c1344,0x3c447d1ca0d82611880f,0x135806484f1e83035921,0x36098b6484f1f84a051a,0xc307c1c1344f111f4709,0x13c4e119213c305d9213,0x4d24046484f0d82e1192,0x270981f07383e0492c14,0x4490f82f1e821344f0c,0xd49b03444191121885a],#[0xa043b2780d110627681,0x4491b042809b0e83214a,0x789b03462749b2558303,0xec952780d1b0460c4e2,0x460c4e26c9e034628304,0x9e26f0460d810fb12230,0xc2ec12856042ac4860a8,0x1d0a21885a05070f8491,0x910a027895a0586c2b07,0x4e2780d12442c8a00e84,0x2862809e25583c1f0a18,0xc2b07189e26d8361707c,0x56070ac1c52789b60d81,0x1a44a8147c510f862188,0x48621681471121443e19,0xb512151f61281128384,0x4a044a0e1121895a0429,0x5a042d26c29448547d8,0x480e2707c04870f42891,0x1280e24860989ac04442,0x721d201268b149f61301,0x80e248547849a1e8b120,0x6d8361687a2c627d8412,0x2789b60d81c1f0b191e4,0x21885c1d81c2c5]]
set_option maxRecDepth 16000 in
def g254H9 := limbs80 #[#[0x20040f008070000a,0x12c0206c0f0002013425,0x4751041700c000ac01,0x74110b802024200b00e,0x2c00004070241f0a803,0x9400038000080e0000f,0x589d0087802c080d802,0x18090a01507c082e403,0x4350d0140002400402,0x9c080680212c0005447,0x11003060010083f0100a,0x840003800260072f016,0xd0d10301f0149d00431,0x1ac0301c080503a14852,0x6a0cc3e010b001861,0x198ff010030590d00406,0x1c42078b0010011902d,0x30e58e01a33,0x86ce468000caadd05e2f,0x7a93cf5a5e3a00001578,0xf894af67e55800063114,0xdde07660002a67f47bcd,0x308b9cc0a4000a0b970e,0x40000358af57c1a313fe,0x286400007147626154e5,0x7e41e3422bc000000,0x722448407c48ccc9328c,0x57973952e2488f800013,0x22ab58ca1f94dc89f152,0x3f408465a145cb029aae,0xdad66a407408a4200004,0xa0e35d34014c3df52ac8],#[0x840349af7eb19919690f,0x35410f4bb5c3537c7234,0xb18ab17f96138ab6e560,0x55af4ac635384cbd692f,0x93fcd77319d4f24eb758,0xfdc7c0e2fc4232e4f044,0x7afc69a885a9dafc98b0,0xaaf911d459b5d18cca1a,0x992a66452c9a484f9568,0x34e4f71cb1c307f712b9,0x29aeafe134de59131cda,0x560c820349ab5f250d24,0xaf551a078ba00279a43b,0xdcf901ac16d13d6725a0,0x237d616120219735e833,0x111150cb8239c0002536,0x3458dcb700d1969de120,0x809df5db65f509014c88,0x43c8a5576b96e2ce8dd,0x75a73b2c15a4b5245951,0xa40d0001881250b8c3e9,0x4cae921d76e8d7ccec38,0x142dfea849c061597637,0xfcda657800a81931a9b1,0xed94e543111513d05940,0x57f08721be8621e7853c,0xaf6a7145a44ef3f10c04,0x80ff6b8b0a8e45fd0f04,0x4fb23acf09332326445e,0x320da36c57e33cd9c105,0x1223e7a22245486f00b1,0x22c916f44a706da93a42],#[0x3c2b05b3f929c1a6cae3,0x90496a62f87d564039fb,0x456094a388eb099d4c7c,0xc2cf241b9a043674173c,0x3ae3bf56a85c6943c40d,0x96039a1142b81d95578,0xe91c73b4c67527336cd,0xd373c176f91236147b,0x3d07780c400000f48bd4,0x389cd3b34a4246659d2e,0xcbaf12e205b067983e1d,0x4d0000cc105ded27504d,0x6751160a929400000014,0x9653b61d50ead23268,0x17e13db62282830004f4,0xdcb20c4b419bd4628e61,0x4e5eb5ec000266b78aa4,0x97dbab243b11bb455714,0x8b659c48900032f260b4,0x4541450000000ade80,0x6220e5fa061c5025c01a,0x2d64be41a80780000817,0xc4c39086c1070438c9a2,0x109df679f6ac5b8000b2,0xd30e010000151f21c000,0x335e5c5611aa40000000,0x53b800edf638000c5014,0x55d4256ee8d48544da96,0x96361d0002d3e216c8e4,0x600008dbd3626e525823,0x70ee961dc72208bf79f6,0x83ca8ec000e590000238],#[0xe06df581ff3c80006256,0xc3488b76d570186ca888,0x41388062678569017a3,0x32f4e574e3cf6c280000,0x34458b00445e795f4711,0x7c0ef95794e78cc19408,0x445daf8294852056c95e,0x93fd73406d4e48da198b,0xf0003389018cc2300020,0xc35a849036d534000320,0x2510b841b99f806e52f,0x182aa31d8f536be68bf8,0xe0fa751aca205f8f9861,0x8305dedb3ef4744ad515,0x91396e59210688b41a4a,0xbb67101c62ba438d0be5,0xe47eb9b037818f747315,0x55c94a0000973d507015,0x6fc0c6e218d5e4cc5537,0xab54b123296d0dc00034,0x86724b006130d976c90c,0x12d08392e01e658a89f9,0xfa440e6c42864a9f02d0,0x24a64408000f400c9,0xdc1d0ce3475a2d5c92cf,0x14e91f5f21210183a68c,0x149b28fa2b63a8d13513,0x497529e0e9d444000609,0xe60400022dbe7d452d]]
set_option maxRecDepth 16000 in
def g254D10 := limbs80 #[#[0xd6458b5eb22c16fdd120,0x221fe54110ff260886b,0x10feaa2887f521443fcb,0x5ff72442feb9221fd585,0xeb22217fdcd10bfae688,0xd510bfaea887be64443d,0x905ff76442febb2217fd,0x3f6b1241fb54920ff2c0,0xe58150bfaec905fd7548,0xe4a877d52542ffb8aa1f,0x543df322a1ef59150bfe,0x17fdd950bfaeca877d65,0xfee4b06fd62582ffb8ac,0x70486ffbaac1bf59560b,0x243fb4c921feac290dff,0x1bfae690fed62487f6a9,0xbe64487deb22437fdcd2,0xbb2437fdd521bfaea90f,0x531bfee098dff76486fe,0x8dff724c7fab0a63fd54,0xfebaa63ef99131f7ac89,0xdd931bfaec98dff754c6,0xca0dff75506ffb9a837f,0x47fab0aa37fdc151bfee,0x7fdcd51efaa6a8dff725,0xacaa8fbe64547deb22a3,0x586ffbb2a37f5d951ef,0xc3bf58d61bfee4b0dff7,0xbfeeab0efd65586ffb9a,0xd6254affb8aa57fdc152,0x2aa5ef99152f7ac8a97e,0x62bfeeca95fd7654bbeb],#[0x5ff7558affb8ac57fdc1,0xfb8ac97fdd564bfee2b2,0xc565bfee0b2fbf75593d,0x887fd32442ffb92cb7fd,0x3feb9221ff58910ffaa4,0xf5cd10ffac6887fd5344,0xec887fd75443feb2a21f,0x483fea8a41ff4c520ffa,0x1ff4c540ffaca907fd61,0xfacaa07fd61503fea8a8,0x61543fe98aa1ff48550f,0x2a1ff58950ffae2a87fd,0xffa42b07fd76543feb9,0xfd71583fea8ac1ff4c56,0xb92c1ff54960ffee2b07,0x560ffaeab07ff72583fe,0xffd53487feb8243ffdd,0xfeb2a43ff5cd21ffac69,0x5c131ffaec90ffd75487,0x498ffd524c7fea1263ff,0xc7feaa263ff5c931ffac,0xff59531ffae898ffd644,0xaa6a0ffd764c7febaa63,0x547feb2a83ff58d41ff,0xa3ff58951ffa84a8ffd7,0xffae6a8ffd63547feb92,0xd76547feba2a3ff59151,0x92c3ff50961ffae0b0ff,0x61ffae6b0ffd72587fea,0x7fd75587feba2c3ff551,0xeb8aa5ff5c152ffacaa1,0xc562ffae0b17fd7654bf],#[0xb2ffd70597febaac5ff5,0x7ffb8acbff5c565ffee0,0xf5d165ffee4b2ffd7259,0x201980330003ffba2cbf,0x8581c8060c13e03c00a,0xf6039c0d5c2ee0ac8264,0xfc543141c4b011d04140,0x870e1b2467218485cd15,0x89a21548191f747a11d2,0x4127f09c025ec92423a0,0xa2ed4b672c88ad42a60a,0x3624d203390ca8318cbf,0xde0f213b04e7338b8dc5,0x7511943510624050fbd3,0x12c049ed24848791eb46,0x4af518540a4f153654c8,0xb0594160b56f556f53f5,0x960497d65e6974c5bd56,0x67999a165058f362b986,0xc85aee6aeda916955a19,0x65cb97189c026e89b546,0x9e847921dfa76b1d7974,0x6a8029fa17d05f0e7b4,0x2c870e187850a0fd82e2,0xa907a3d08dc23108a7a2,0x98125d195a24ff925a45,0xe667669caa6d39a5e649,0x728e0a29285fa08e7de9,0x6ac6aa06a0fa676961a4,0xca3b132bf5ae56b50abe,0xbb642d42b41ace5b312,0x2bd6ef31bb8ee8cb91ee],#[0xc5070e1c297033bf96fb,0xb37291c90f1fec6c317d,0x8b42fcf3f393cd3b300c,0x75fad6b3570d3fb4b9d1,0x781090b86c2e0f02111,0x307f0b83c0848603617,0x2810c214202830913c8,0x7c1840358442c0424502,0x90f83086110d0109140,0x624502030130820c0250,0x68914084186c21848021,0x74a01221061e08612008,0x830904060984202060c0,0x40600838913cb0c61b0b,0x43f080e150a0400c05c2,0xa18a012180c05c220e2,0xb8380a18a0181a0b838,0x82160220c240224502a,0x44085c2448a01018361a,0xe080760286c240224502,0x90c1dc221a2450080c1,0x5485091038c2e0f0286,0xe0fa182438620983c087,0xf028515048ac2e0f020,0x814304890e0688e060c6,0x490c387c304b0761707,0x9121d06860d60f030586,0x2e0f02471c0489102070,0xd83c086824307034180,0x346b078182a18243063,0x621a243c6b078182a183,0x3054344880d60f03000],#[0xc0c490c1a1835848060f,0x3b068c400a04b270983,0x5c1e043e38090e81038e,0x1c1d85c1e060c12180d8,0x496481b0781c24010b12,0x2187007834023183c0a1,0x8a04d203186c2e0c261,0x127934709c103d09434,0xa1602502690160982507,0x286809409a384c390404,0x1404191227934b0987c1,0x243f098e160a84c0c838,0x80a18a012180c05c220e,0xe0b0380a18a0181a0b03,0x303216041980c48a04d2,0x810b8489140263070361,0x34340a020c891409a58,0x21a24502684c70f87826,0xb01c2200a2920a900306,0xe0b01034293c9250180,0x1840aa189e486c2a0d0,0xc2a489a151c3c0dc140f,0x60701432489e49450421,0x14c2189e4421082182c5,0x7058027924c82c0d090,0x151c3a1b0a81e062142c,0x909e70101386c01110a,0x381607011de13058043,0x70b80222182a40803c15,0x4030147e17090a490202,0x61402e121440500b848,0x80d844060c9e920d8e03],#[0xbc10070184828910c4f2,0x86421c1a489a1b1c3c1,0x2402e0b00838093c9252,0xe130580c320c36387436,0x3031d41602864913c903,0x4c0e020c4c2189242104,0x58006404748627904f1,0xc260b0105430909e606f,0x92860d901e0d81c0701,0x327a483c401c6419c160,0xc9e920f0e07c2200198,0x8441c04744f280b84416,0x615061e1c401e0360b01,0x83442c049e481f0982c0,0x16010a1e203c06c16030,0x7810e0486038e70983c,0x1020709121d07060c61b,0x3e1cc1e041286829349,0x715473078182a18243a1,0x2690258e60f030543060,0x49a50303983816061286,0x87c38048160f02868941,0x4850260f031243134383,0x84890d03e361707810f8,0x613078142c483e307503,0x50a21090a1d1a084242,0x4242a150650108485c1e,0x686201244f2307814288,0x490c8313ca284142b0,0x64913ca4081e0b83c16,0x848903a08a1050205461,0x450602c83808412c5027],#[0x31834e0410a38809402,0x30827d0c388094024507,0x20261042048a0287e0b8,0x80ec070883084022450,0x184101c220c21008914,0x22450202a840a448205,0x12081406030160384084,0x2103d120814050d86919,0xa0d822570d8541a06245,0x226f0d8340a16245c602,0x68143448a1906e300d8,0x4344881c8781b044f617,0xc93121c7f041f60f0285,0x106126243a170c818520,0xe0e8143460741e1a148,0x83c0c290c0c890c9ec2e,0x21906810d41526500917,0x10540926244f3030138d,0x9140c0ac690c844186a0,0xa41c00350540c310c4f8,0x190610c2448a01a283d1,0x83c0a1a0a12288a810da,0x60f0247203f1a0d27c45,0x2868906860e06811860c,0x2a0c2612281346c260f0,0x7100c24192a818913cb4,0x832149f1228161542a0c,0x89a502c36831c2060184,0x8410a8340e120d000f44,0x490a4d1d0a2040940962,0x12c08e09640183983c08,0xe0c2581258c1f4261706],#[0x781804190b12269206c2,0x300307814292c60d6130,0xc48a0384c20840914050,0x1028914070ec0b090109,0xa84d062f268c1380e104,0xb0109e120512280e160,0x84d18381b09a14684d18,0x855244f1c3e1e09a186,0x1786c2a2088304108148,0x410f10b01222489e6404,0x48892279815c2272061c,0x8553e0e8187e18824340,0x2450b0542701411109e3,0x868093d244c1a020c491,0xa524491c421582c0d08,0xb84c16009e50642f0142,0x1249e4a1c0c05809442,0x764f243a1b0ae0a0285c,0x2806200f0560286c0110,0xbc48a0185e24500c2f12,0xa6080d041081b4914060,0x450351703c34150f0124,0xa060e8087f08868293d2,0xc09a103692280c9f0da0,0x270820c106f003a278e1,0x1d0d8570483c0034924f,0x34438380a18184f4910,0xb000d27921706248a02,0x1e4c14050f06d0686c26,0xe170687834053040410e,0x2858313d245026991e45,0xf260a030790503c20720],#[0x5801d8349e507c26870,0x24a312430803c15c220f,0x421742248a02c046906,0x70da0c3d82c02301a4f2,0x26910bc1e060e8543460,0x9a30703484c1e042447,0x3c08709a286c26834087,0x130b83c08481c4b203f8,0x1e42a0c261f2813470fa,0x227941cc1e043e85268c,0xa1ac1e050184829420c9,0x801f13c9034310092278,0x4309e3878368340e1305,0xa9227934c4381b0481c0,0x83e1c4260d0581831420,0x9e92200d8442209244f1,0x4913c31f087038383030,0x84]]
set_option maxRecDepth 16000 in
def g254H10 := limbs80 #[#[0x19184085040100001087,0x40c72431c10c00850070,0x2000070430010840050c,0x400115f0010540c2001,0x61ad08b02a0030800830,0x205090c0338054704100,0x8204f0c5000202005282,0x62441430042800830001,0x5480870c30071410410c,0x401060c510474314748d,0x8024b1070010cd0422,0x8102932b34400b25104,0x802832020c41c191b089,0x14412802477560090411,0xb030160cd34100c0414d,0xd340804c2820c8103006,0x7b000440141c1280d013,0x5003ca34200f04688eb8,0xcf0412420509404501c4,0x70c904904c2023820521,0x3a330000378c000323,0x2afc000319ff60200000,0xe912a000000004b8eaad,0xee8000136ea79846348f,0x602980088c00014,0xedeae5ed0b321a28d28,0x11707ca3ce0003ec9000,0x68c7c92d5c7e1ec19553,0x10a5865c000000039b1,0xe4b9cdb343d2c0000000,0x330d000161b28,0x830e80000485d633e45c],#[0x283501359c98dbc6e76a,0xa86b48ab2bda259e26fa,0x5e34000000000002de6,0xb900000001210c000000,0xe1580000000519febc60,0xec63ab040003a18139e,0x40988d00000118000000,0x843d152e98b849000012,0x2000043cd889511f1027,0x39b2f4d43fc1ec901f98,0x747800005ca35b40002d,0xe000070658a7a08e12b2,0x406e74a400014e8d80,0x4acbf71dc1bdaa400000,0xbbeae39c00000000000,0x25e900000000000000,0x30cb0000656fc0b80,0x80000000211aaadf65ba,0x218759e6b7d3954107,0x6631b66b931f5e44a980,0x8312b270d2348b87206,0x1e00000001c50c0fa800,0xe80948c0000543800025,0xb0a80000000082c93a6,0x4e6853a9ce6a76540800,0x26b0f7568a8b02e6afb7,0xcc37a54a118544fb166,0x2f22bbd298e7b58e6000,0x154c0000000390508520,0xc007c26920961cb0000,0x4b8000000090928b8800,0xfc000500600014c42c],#[0x5d3576107d67b28d434a,0x6ea9b5398ba19800048a,0x28ec0006314cc6976868,0x900000000000000023fd,0x1d82e206158308d13b49,0xa3bed2560db655fcb9a8,0x4542000386980000000,0x3d8cbb94000000,0x595f2bc028240,0x10001632c0004a7a0000,0x6ac146500007ad,0x817c0002025824584200,0x30001c4a40003de70000,0x5122900018464d44c22,0x4250d850001a7051,0x464daa579ca3b91c73c0,0x1a,0x301029bcbd988ba40,0xd0000000000000000000,0x58f2eb5335788eee1e5a,0x91440001f180000eb240,0x84d8000000039700000,0x47000000000002d7b000,0xeed493000391c009,0x30000000132911040000,0x7b80006433c2c800020e,0x3520000000000037,0x30328c5c00049550000,0xfb800065fe0000e71800,0xe6d1a0b0000bcd80a096,0x1cdeb9ec0001,0x78e257354042c0000000],#[0x4131671204284b0774cc,0x9029401952e600003069,0x490cb20001277acc1d82,0x2434b28b0000c9e35,0xf5c1801c000412e0000,0x68988000000001814000,0xf0000004037918ea76e4,0x108ac0007d944140,0x4800000001c160000000,0x948252b0000000000011,0x61a526800eaa1f30000,0x72c20000000000,0xd7240000000000000000,0x6000000018760000f2f3,0x51bfd4e000213ad1b,0x60f9dc40200e9800,0x90000000000002e584fa,0x64a5f800016b200007cd,0x4450000350542204ab68,0xdb8c00000000000e05e,0xb1893f00000003979800,0xc026a332ece834db02cc,0x70000a0e400045e292ed,0x13000049ad33b0ee7364,0x3889d6d3f3140a237,0xd9cf805040006c4e5538,0x23c9750000000004c7a5,0x37564ec4200fc1849d98,0x4ccddcb6610f4acb12b6,0x4d91c2bd37d3340003a5,0xba189131286cc1bf6711,0x9f12178b98d7aa40f54f],#[0x5a8000129646bb850f8d,0x25b000000000000e3a49,0x20001a0b400021f80001,0xac5dd08874393170f,0x21da94a613a000114740,0x83ba4438000015c00001,0xd6ca3e70220003c381c9,0x9c25904789c9bbfa9e54,0x25080001049a0d652d3,0x32e7a49dcadaa74800,0x20bfac9e000138080,0xf0001e5914bd5308916c,0x1323e709665,0x40c682a000000000,0x34a760040000,0x3a9a24a26998000000,0x8a8e02af063000000000,0x686a0001,0x82f4000000,0x36c1c9c08f5ee29e7900,0x162930f1d03dc574,0x3249f14c0000000000,0x3ba14450000000083ac0,0xfcb2000000052ee0000,0x7e8000eb7e00020c2000,0xa2a400035a30001c594c,0x394ca855c00061fb0001,0x668150000e3e811b7b1,0x10413139ab1000000026,0xd117f01ce93538f941cb,0xeb4ab4122d837cd4602e,0xa5e38a2a12bed52c8eb2],#[0x148d1c8f40ce910d,0x99091d1c388b417f495,0xe5be028010c444b54923,0x300016c75325c97dd310,0xe451390000871c000799,0x13ab11400000001a1236,0x7a338d9910dd80000001,0x2a39a7ddb80c19344ae6,0x8a5fd3260ccc58fec0d3,0x717d02ac00038ba0000,0x621700002468000000,0x22bc13400003c41f8b40,0xa0001472b04179b10001,0x8680007cd0a31443eac1,0x1cf77c2980de00018,0x2000024bf954f15842a6,0x4540bb8427103540d949,0x2965485b000181805,0x2a248a5f08f81afb09c2,0xe2800000009162c25b27,0x3133c8bc9e10001e265a,0xdf15cc13fb3f0000e2e7,0x17c0f06448000184fd21,0xe7bd91900008daa00019,0x8f4a1c7a4000000024c6,0x8ac67800011a32d4cbb1,0x69fa036e45a03d0d8e35,0x7051e891718052de1202,0x20ba0000000627,0x34045e741d22c5e83c0,0x7382340ad938da2ca27d,0x2880007c9dc5474d4c12],#[0xebe271962e84b261c70c,0x5e04863b883f80007045,0x4b106441af07e897eaf0,0x941ad5c28ada088c3370,0xc1aaa1fa74b15ba303b,0xd81af0b11000001573e6,0x466c000524200005b6e8,0x9000192b6a3602fc509a,0xba060002006add,0xc1840000000e8d600000,0x60000f74591c01600001,0x583aa8d5423ec00d03,0xa0200005c8d0001ac480,0x2cabe000042b80000001,0x30e,0x6641609a2a4a29346180,0x8f2ba0003129f5070001,0x5500001b3e4b5e86538d,0xe4b5cc7800000000001c,0xd0000846c00000000001,0x12ed7b0000c568cf5499,0x2b0007800021eea70c7,0x200000003d4f0000131b,0x2e1b0b5d0061ad187610,0x27de824fec40001e751c,0x7000167f400002c30001,0x8fc8b702dce227f3ca60,0x32e7f52aa05f5de05196,0x3f13ca08e9407d62a93a,0x4120855800028a111b,0x72d800079b96a4d83a00,0xe0001c8f4103000065b1],#[0x24c2801400b798,0x13d0c339daa0000c2e40,0xfd26ea2316498000f9d0,0x7a59a0420000000425,0x28cc800023edc9100,0x2c6cc8480000000,0x2a0d32dbba98000000,0x6a890d5284013e57a144,0x400019b746e5914d35a7,0xf5d0c45871c59f0ab794,0x37794f2c20c4557ca7c8,0x70421391b8ee1068d499,0x1a22d5ea0b85e02b30,0x53984ec8590050a096c0,0xfd375e0f0184a2f9f3b5,0x5e80000dc900c64ffba6,0xc49ac5a8000660800016,0x12243e91c534d5c27856,0x41f012984ac5fa786ba1,0x3ca504dc00031,0xf00003c4c00000002b82,0x368ad400003080000581,0x1f0480000000e71be,0x30001850000049060000,0x75f1d23c4868de78fa9,0x3895384e0000228d9,0x442ee00000005d9724e8,0x611d00001c1800001c,0xcb8c00000004d2f46540,0xc00000000000025a0001,0x110275fc0002c1,0x83980000000897400000],#[0x20001a84be9080001267,0x8d190a7302e93653e713,0x54726b54e53d07c841c9,0x8f10ac3ab49b09057364,0x5101d2c125eacc000799,0xe4440000000000141eb8,0x451f6a4f4000000072d4,0xf30000b1f9870000000d,0x5bc8000000023e80002a,0x7380cefb08bb9e0,0x66800005784ba981c000,0xac58000000000e5286cd,0x2d151872aedfa150001,0x281400000000000000,0x1e228000002000000,0x8947200000004cb380c4,0x6f41f10001a03092ad94,0xe14e0002b,0x2039c00000000000c638,0x7c7270a4bc0003121b5b,0x45d0000008305600a1c4,0x30642c1554a80000001,0x12d0552df83c000000,0x42d3d4c000080e200000,0x50001a6440005ae4a619,0x421ee221c80000000518,0x8880000308704086ae6c,0xcd42c0000000793473f3,0x76722a000161d400032d,0x6b0890080000001f1a25,0x35a5ab02b4e8000058d,0xa2d00000000000],#[0xf2d743200,0x2390d742105800061bc,0x2e00001a4600cc000000,0x356b0000932404381,0x447e0002cdf80007014,0xe909d040000188800,0x1f74f2910001b4500,0x13371362c00042ccf5f4,0x585a15aa00014d4522,0x6b1006d224b000000000,0x70872000000000000001,0x7f80004e1d257140f75d,0xe6facaa142d54ce00004,0xb96e00010618207d33c,0x2cc045c5ee0001f02800,0x558400070c1e55400008,0xd12465b0e33ff81a0000,0x58000026a8276494264,0x307a00000000e1e40,0xd33f850a8b030e574004,0x3a92f8e,0xcc66d208000d4fe00000,0xb0000ac3c0000000038a,0x138000c4d7a1de0135ad,0x64ec0005b02149f90bbc,0xb000000000000000f129,0xeb0000c06bc0c00003a7,0x9e14edca2ac75f0]]
def g254D11 := limbs80 #[#[0x40ff483fd10ef993bd64,0xfd31ff487fd60ff543fd,0x4bfd42ff587fd51ff507,0xf597fd64ff553fd62ff5,0x5b0930f01641b01b000f,0x1a33105849d11f1f0354,0x838106121a1b4007a4e3,0x220120e0430186060485,0x4487100084868583011,0x83810a121860121a160e,0x814021a0e04304888685,0x488858381008406121c6,0x115244c0a121a160c04,0xc0448607868584828003,0x382800c011b261812160,0xe0a0210180490705868,0x868583810b12181c7a16,0x22070140a1a0e0430488,0x304851f8402858381061,0x8583810406121a1a0e04,0x1e120e0a060014188]]
def g254H11 := limbs80 #[#[0x40058002503172204a83,0x40014082165c0980,0xc1810c00309000028104,0x8d383c002261c191060,0x4065000200404810612,0x8001c920006550410040,0x7d400000001345cd,0x3a1e0004190e5c00,0x1a3d00000000014a100,0x2aa305e0000005c640,0xcf201053e80039660000,0x34f0d1b8d6e3600078cd,0xa1a00060090be000,0x1159a3884a40eb0e800,0x8344e00092de8b400109,0x23d27e82f16acb103891,0x5ddafce41b94a2303334,0x13e18e870f293d909,0x858c44345c00000016f6,0xc4850006a04000e455d6,0x38000000c3c000309129,0x1c1400028abce6d6eab,0x607c0003a400032c80,0xe63eac8aa4c6a0000,0xcf38312fb15d0007a90,0x10dc00083418dd36b976,0x5b26892a8ecf2d000000,0x3ee2667a283a9821b93,0x5a70001ca2ab000,0x15308e000000000089c0,0x5600061c0000000c560,0xb410001820a3f01e8133],#[0x9a586a8da5ab61840d01,0x93a3c96c83b70435152c,0xca34849abfe54aad00,0x5a1920412e0d00000700,0xf620000ae7087a89d,0x850000000025c,0xc1b00060c0560000,0x112ed3e000000000,0x2122000000000000000,0x9a400030cba0443c00,0x565087b4ace1a806cc0,0x1415993d4ba860001,0xe94001186000222ee8e,0xa1ed26495dce8a3f622,0x5898073d5bb36ba5400,0x45d0001a5326297f34,0x493e2400157284d326c0,0xe4a17e888000000169f,0x91600000014340000002,0xd4a73057170000000000,0xc50538000000000001a0,0x60c6346fb97b10900ce6,0x5a0002aac91a00051f4e,0x83fe22b41f6,0x69d44a261332f0,0x1402e69157000380e,0x1062b4c,0xc16810b2000000091800,0x3a000d29118716e00590,0xc8dd0510eb820b00019,0x47156d753c888000411c,0x4ee000843d157],#[0x28f6e66a8741a865c029]]
def g254D12 (j : Nat) := if j=0 then 0x305080c101003ff else 0
def g254H12 := limbs80 #[#[0x28000000105000000012,0x2587a75440000064000e,0x60000060e00000000004,0x1a6b1200000a0a55e,0x5d293e5600000000000,0x88000078407fa0430000,0x11600000a,0x7800]]
def g254L : Nat → Packing
  | 6 => (1,6,7,0,0,0,0,g254D6)
  | 7 => (42,5,7,0,0,11,0,g254D7)
  | 8 => (422,4,7,0,0,15,0,g254D8)
  | 9 => (798,3,7,0,0,16,0,g254D9)
  | 10 => (186,2,7,0,0,14,0,g254D10)
  | 11 => (18,1,7,0,0,11,0,g254D11)
  | 12 => (1,0,7,0,0,0,0,g254D12)
  | _ => emptyPacking
def g254I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 2 0 4 0 0 g254H7
  | 8 => lookupWord 13 443 1 11 6 1 g254H8
  | 9 => lookupWord 141 613 10 14 9 1 g254H9
  | 10 => lookupWord 266 1579 6 15 10 1 g254H10
  | 11 => lookupWord 61 367 7 13 8 1 g254H11
  | 12 => lookupWord 5 59 1 10 5 1 g254H12
  | _ => fun _ => none
def g254 : Forest := ⟨254,12,fun i => g254Y[i]?.getD (0,0),g254C,g254A,g254L,g254I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P6_0 : block g254 6 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B6 : block g254 6 0 1=true := g254P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P7_0 : block g254 7 0 18=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P7_18 : block g254 7 18 24=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B7 : block g254 7 0 42=true := (@block_merge g254 7 0 18 24 g254P7_0 g254P7_18)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_0 : block g254 8 0 76=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_76 : block g254 8 76 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_172 : block g254 8 172 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_268 : block g254 8 268 70=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_338 : block g254 8 338 84=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B8 : block g254 8 0 422=true := (@block_merge g254 8 0 172 250 (@block_merge g254 8 0 76 96 g254P8_0 g254P8_76) (@block_merge g254 8 172 96 154 g254P8_172 (@block_merge g254 8 268 70 84 g254P8_268 g254P8_338)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_0 : block g254 9 0 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_11 : block g254 9 11 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_107 : block g254 9 107 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_203 : block g254 9 203 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_299 : block g254 9 299 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_395 : block g254 9 395 50=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_445 : block g254 9 445 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_541 : block g254 9 541 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_637 : block g254 9 637 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_733 : block g254 9 733 32=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_765 : block g254 9 765 33=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B9 : block g254 9 0 798=true := (@block_merge g254 9 0 395 403 (@block_merge g254 9 0 107 288 (@block_merge g254 9 0 11 96 g254P9_0 g254P9_11) (@block_merge g254 9 107 96 192 g254P9_107 (@block_merge g254 9 203 96 96 g254P9_203 g254P9_299))) (@block_merge g254 9 395 242 161 (@block_merge g254 9 395 50 192 g254P9_395 (@block_merge g254 9 445 96 96 g254P9_445 g254P9_541)) (@block_merge g254 9 637 96 65 g254P9_637 (@block_merge g254 9 733 32 33 g254P9_733 g254P9_765))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P10_0 : block g254 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P10_3 : block g254 10 3 95=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P10_98 : block g254 10 98 88=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B10 : block g254 10 0 186=true := (@block_merge g254 10 0 3 183 g254P10_0 (@block_merge g254 10 3 95 88 g254P10_3 g254P10_98))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P11_0 : block g254 11 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P11_2 : block g254 11 2 16=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B11 : block g254 11 0 18=true := (@block_merge g254 11 0 2 16 g254P11_0 g254P11_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P12_0 : block g254 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B12 : block g254 12 0 1=true := g254P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254T : checkedTables g254 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g254 0 0 0 = true)
  · exact (rfl : block g254 1 0 0 = true)
  · exact (rfl : block g254 2 0 0 = true)
  · exact (rfl : block g254 3 0 0 = true)
  · exact (rfl : block g254 4 0 0 = true)
  · exact (rfl : block g254 5 0 0 = true)
  · exact g254B6
  · exact g254B7
  · exact g254B8
  · exact g254B9
  · exact g254B10
  · exact g254B11
  · exact g254B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254G : graphValid g254 (boundsBefore K253) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low254 : Lower true (varsX 254) (graphGoal 254) 13 := lower_forest (g:=g254) (i:=0) (hints:=286397488) (before_sound K253 V253) g254G g254T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K254 := extendKnown K253 13 [(254,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V254 : Known true K254 := extend_ok (m:=254) V253 low254 (by decide +kernel)
def g255Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffe000007ff001ffc0,0x7ff00008002001235b9])),(BitVec.ofNat 152 (word80 [0xa0140280500a0140,0x28050000000200023590]))),((BitVec.ofNat 152 (word80 [0x3ff800000003f,0xf800082701216361bb8a])),(BitVec.ofNat 152 (word80 [0x2604c0981302604c0,0x9813082200214121ab08]))),((BitVec.ofNat 152 (word80 [0xffe0000,0x7ff0138060d8cedcd81])),(BitVec.ofNat 152 (word80 [0x941282504a0941282,0x504a0128020504e48801]))),((BitVec.ofNat 152 (word80 [0x1ffc00000000003f,0xf80091c018ce108e0e26])),(BitVec.ofNat 152 (word80 [0x2584b09612c2584b09,0x612c914008ce108e0422]))),((BitVec.ofNat 152 (word80 [0xfffffc0,0x1e0060f01f0ff00c])),(BitVec.ofNat 152 (word80 [0x1602c0580b01602c05,0x80b01a0020601b09000c]))),((BitVec.ofNat 152 (word80 [0x1ffffffff0000000,0x7f001ff00054])),(BitVec.ofNat 152 (word80 [0xd81b03606c0d81b036,0x6c0020877000e500044]))),((BitVec.ofNat 152 (word80 [0xffe000000000000000,0xe0007fffe0000060])),(BitVec.ofNat 152 (word80 [0x600c0180300600c018,0x30080005d8800000060]))),(0xffff800000000040,(BitVec.ofNat 152 (word80 [0x801002004008010020,0x4004494800000000000]))),(0x0,0x0)]
def g255C : List ColumnInfo := [(1,0,254,0,13),(32,0,223,0,13),(2,0,253,0,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(64,0,191,0,12),(128,0,127,0,12),(10,0,245,0,11),(40,0,215,0,11),(96,0,159,0,11),(0,8,85,162,10),(0,32,212,11,10),(36,0,219,0,10),(42,0,213,0,10),(48,0,207,0,10),(130,0,125,0,10),(160,0,95,0,10),(192,0,63,0,10),(2,32,212,9,9),(6,0,249,0,9),(8,32,212,3,9),(12,0,243,0,9),(18,0,237,0,9),(20,0,235,0,9),(24,0,231,0,9),(66,0,189,0,9),(68,0,187,0,9),(72,0,183,0,9),(80,0,175,0,9),(128,8,85,34,9),(132,0,123,0,9),(136,0,119,0,9),(144,0,111,0,9),(0,2,21,232,8),(0,4,42,209,8),(10,32,212,1,8),(34,8,85,128,8),(38,0,217,0,8),(44,0,211,0,8),(50,0,205,0,8),(98,0,157,0,8),(100,0,155,0,8),(104,0,151,0,8),(112,0,143,0,8),(160,8,85,2,8),(168,0,87,0,8),(1,4,42,208,7),(1,16,42,196,7),(4,16,42,193,7),(11,32,212,0,7),(16,4,42,193,7),(46,0,209,0,7),(52,0,203,0,7),(58,0,197,0,7),(64,2,21,168,7),(64,4,42,145,7),(64,16,42,133,7),(106,0,149,0,7),(128,2,21,104,7),(128,4,42,81,7),(128,16,42,69,7),(134,0,121,0,7),(146,0,109,0,7),(162,0,85,0,7),(162,8,85,0,7),(164,0,91,0,7),(170,0,85,0,7),(176,0,79,0,7),(194,0,61,0,7),(196,0,59,0,7),(200,0,55,0,7),(208,0,47,0,7),(5,16,42,192,6),(17,4,42,192,6),(22,0,233,0,6),(40,2,21,192,6),(65,4,42,144,6),(65,16,42,132,6),(66,8,21,160,6),(68,16,42,129,6),(70,0,185,0,6),(72,2,21,160,6),(80,4,42,129,6),(82,0,173,0,6),(84,0,171,0,6),(96,2,21,136,6),(129,4,42,80,6),(129,16,42,68,6),(132,16,42,65,6),(136,2,21,96,6),(136,32,84,3,6),(144,4,42,65,6),(148,0,107,0,6),(160,2,21,72,6),(192,2,21,40,6),(192,4,42,17,6),(192,16,42,5,6),(7,32,208,8,5),(30,0,225,0,5),(50,8,69,128,5),(54,0,201,0,5),(60,0,195,0,5),(69,16,42,128,5),(78,0,177,0,5),(81,4,42,128,5),(85,0,170,0,5),(102,0,153,0,5),(104,2,21,128,5),(108,0,147,0,5),(114,0,141,0,5),(116,0,139,0,5),(120,0,135,0,5),(133,16,42,64,5),(134,8,81,32,5),(142,0,113,0,5),(145,4,42,64,5),(146,8,69,32,5),(149,0,106,0,5),(164,8,81,2,5),(168,2,21,64,5),(172,0,83,0,5),(176,8,69,2,5),(184,0,71,0,5),(193,4,42,16,5),(193,16,42,4,5),(196,16,42,1,5),(200,2,21,32,5),(208,4,42,1,5),(212,0,43,0,5),(224,2,21,8,5),(198,0,57,0,4)]
def g255A : List (List Nat) := [[],[66]]
def g255D8 := limbs80 #[#[0xbe095d584591625c521,0x542be0fc36c575591625,0xc7c02a57f1d86e8d915d,0x9908e80887a42bc0a427,0x62640f00be01e2243]]
set_option maxRecDepth 16000 in
def g255D9 := limbs80 #[#[0x8290fe25755916250521,0x458941487d52c3ac8b12,0xb4eb22c4a0a43ea9e1d6,0xeea7a75916250521dd4,0x941487e52bb2e8b12829,0xbb2c4a0a43b6969d7458,0xe5975d96250521f1cb0e,0x487cd2c32e8b928290f4,0xe4a0a43e69e19745c941,0x65d97250521db4f4cba2,0xa72cb2ecb928290f8e58,0xa43c3d65d865d941487,0x17258521f34b08ba2e4b,0xbb708b92c290f8e57661,0x3d395db945c961487c72,0x58521d1eb50bb2e8b0a4,0xedca2c290e8f5a75db84,0xded1875d96148787ac3a,0x21f54b08b22c4b8a4363,0x12e290fc6575591625c5,0x98458971487cb2bab08b,0x2caebc22c4b8a43e395d,0x290f8e576e11625c521f,0x591714874bad42eab22e,0x4cbab08b8a43a3d6a176,0xe975a65d7845c521d2ef,0x7148747ad32edc22e290,0x32eab8a4365ded1865d5,0x7b4619765c521b2eb69c,0x87a56cbae8b22c490d8f,0x8b12436ab6e174591624,0x6116458921f45aeac22c],#[0x57cbb08b22c490f2ad97,0x2436abedd84591624879,0x7458921b55b69c3ac8b1,0xbb08ba2c490f8ad76611,0xa3b6a1765d1624878d6c,0x8921d1db4ebb708b1243,0x8b22e490d8efb461d765,0x6a176591724874d6d42e,0x1e35f2cc22e8b9243a3b,0x2e490d9afb6611745c92,0x76e1172486cd6da70cba,0xdf68c32ecb9243a3b699,0xb0d17fb76617559121b1,0x9715874babab49c12e2,0xcd1708b92c3a3d5d9a4e,0x4f576687945c961d1dae,0x25c7e16baac8b1284b8e,0x2eaa12e345fee1965d54,0x756879458971aaeb63cb,0xb27abb343ca2c4b8e575,0xb926566b6d3865d1724c,0xd7845cd32d1db4cbb708,0xeda70cbaae699695da65,0x85e8b5d56458b8150aca,0x2e0542e55b2eb22c5c0a,0xac8b1702a16aada75916,0x2b5d97458b8150b557d3,0x542d35b4eba2c5c0a85e,0xb9702a170ed975d962e0,0x99745cb8150b8d6cb2e8,0xe1db2cbb2e5c0a85a6be,0xc4a1517fb765975e0542],#[0x75916250be16baac8b9a,0xb63c3ac8b12856abec58,0x158efb161d7658942b55,0x17250acd7d8b0cba2e4a,0xc32ecb928566b6c7865d,0x7db1e9d865d542b1df62,0x58b8d6ca2e8b9702b149,0xe9c0ac5c3b5d9945cb81,0x75d594e0562e17aecca2,0x356d22c9c8ae4b1617fa,0x92c593b5d9a4e457258b,0x7945c962d1daecd0f08b,0xbb345c8ae8b164ed7668,0x793b5d9a2e51635cb276,0x5c561e2baeaca2e7c12c,0x48c12e2b0ed7575e9182,0xb5dba46097258767abb7,0x42fc5b62baac8b1285b3,0xaac4a17e2db35d564589,0xba36457550afa7d9b42b,0x6bf0dd1b22baa85ad761,0xaa1597fb7619915d542d,0x5d56458acbfdbb0cc9ae,0x66d0aebc22c5797ecda1,0xb4043816805a000b6bf,0x6a031016809d84381c2,0x829c13789084441f50e4,0x50e746fa35018b0ba457,0xca4b824591ac8623f71e,0x69780b665862a6147c9,0xe506fb3609a50cce63a3,0x40e1fbcf847953ba9d20],#[0xd23a8e3461a2590d283c,0xb50f27c53889a44bba55,0x696dab40589abcd4f0a4,0xa863730d180ebda5dd2e,0x6d9af8d4f69133d59aac,0xf12772baadc60e106eb3,0xc081fe6fd37d33de5e7e,0x312187a431e13507a826,0x7c88a3eb1c88cdc5ba28,0xbf3b29c2ccfa5d52a392,0x6c0e02e01c43a3050327,0x190680740c03a06c03a0,0x701d0302cf0380e81cc,0x690fe0207f0338621be,0xc218901b1094190ff81c,0xa019c203c019c2036019,0x4a03c0621fe0701a4341,0x8980740c0f0071086248,0x1f42f80a1340fe1806c,0xa0388603e81a01f4303c,0x36c1509807c1122443,0x703a0348403e41a01a43,0x50ae07f0e08bc0e0338,0x3e88c1004030380e827c,0x181b00fa134040790520,0x1081a01f43d8300d00e8,0xe21804682007142908c,0x23b0503e21484003a130,0xd00e8181840680740ea,0x22906080c0701c43a082,0x21c11781c0710f222071,0x6f07115c3818f8380d],#[0x88ae1c01810445703f88,0x7115c3f07115c2009783,0xe03e0643422b84012f0,0x941804bc1c44d0c025e,0x1128341a2128200301fd,0xa0c00fe0e42686012f07,0xfe2783889a1001fc1c84,0xc23003f88012f8091340,0x388941a0d10941004884,0x1d01c4303881e0200978,0x4a0c03e03a038860400,0x8900941300d218048475,0xda82e40fe0008142bb83,0xf01e8388d41384606e43,0x6e1103a41483e8281f00,0x886844d0802504c03a0,0x81bc1a0820740d06884a,0xf0004081fc4782c1040f,0xc3f80fc0010207f11e03,0xf8608203505f0004081f,0xfc0010207f0fe0008103,0x4081fc4f8002040fe1,0x207f100fe0760be03f0,0xc389c8711a82f80fc001,0x23db02f00fe0008142ba,0x1f8002040fe22c4680c,0x10207f0c024f0e22b87f,0x7f01f8002040fe27c00,0xc001020780c02444d03c,0x8743889c181c40f017,0x1d0e82486010e8701c43,0x6b61c1580ea1c86a0802],#[0x87412830096c380ce180,0xb0e8250607f82504012b,0x80e21804827504a0c025,0x18607d02f41a0341680e,0x30480d20780c0fb04c04,0xc10451c033a0c448e643,0x18257a05e019cb8e642b,0x7837c18e01f814665912,0x906e1d70db8632231321,0xec112839320dc30d1289,0x2f018cc86f01a4bb2641,0x19961183e0ef06fa0b81,0x1d05]]
def g255H9 (j : Nat) := if j=0 then 0x36d00009 else 0
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x7250521fa95916250521,0x1f395d97258521f695d1,0x5625c521e3d61d765852,0x21f395d9625c521f595d,0xd7845c521e5d5d5845c5,0x521e5d619755c521e5d5,0x619765c521e5de19755c,0x8921eab6116458921e3d,0xb611745c921e3b61d765,0x5c561e3b619765c921e6,0x3d5db825c561e5d5d782,0x55cd32e575d7845cd32e,0xeab59162e0542e57e197,0x6458942e6b5d172e0542,0x2eab61d6458942f8b5d5,0xd6458942eabe1d645894,0x42dabe5d6458942dab65,0x5d7458942f2b5d974589,0x942e3b61d7658942d6b6,0xe19745c942e6b619745c,0xc942d6be59745c942e6b,0xfe9d865d542e3b619765,0x5c962e3b5d972e0562a5,0x2b5d1645c962d3b5db91,0x45c962b3b69d645c962f,0xd3b5db945c962e3b5db8,0x6250521e575d573e0963,0x1fd95d56250521fe95d1,0xd6250521fb95d9625052,0x21ef9e1d6250521ef961,0x5d6250521df965d62505,0x521bf969d6250521df9e],#[0x5d97250521bf9e9d6250,0x521ef96197250521f79,0x96597250521ef9e19725,0x50521df9e597250521df,0xdd6197550521bf9e9972,0x650521edde197550521e,0xe7d61d7650521ebd6197,0x8650521afd6a17650521,0x1eede918650521bede91,0xd8650521cfd65d865052,0x21afde9d8650521cfde5,0x5f8650521cfd65f86505,0x521afd69f8650521cfde,0x69b8750521afde998750,0x8521f795d17258521afd,0x9e117258521ef9611725,0x58521df9e517258521ef,0xfd6a17458521f3d5d974,0x458521bbde998458521a,0xebd5d98458521edd5d58,0x8458521ebde998458521,0x1cfde5d8458521cfd65d,0x78458521afde9d845852,0x21ebd5db8458521edd5d,0x5f8458521cfd65f84585,0x521afd69f8458521cfde,0x5d79458521bf9e899458,0x8521dbd5db9458521ddd,0xde1f9458521cfd61f945,0x585219fd69f9458521cf,0xfde918758521f3d61d76,0x758521afd6938758521a],#[0x9fd69397585219fde919,0x625c521fb9591625c521,0x1ef9e11625c521ef9611,0x9645c521f5d5d5645c52,0x21afd6a1645c521f3d5d,0x9d845c521f5d5d5845c5,0x521e7d5d9845c521b7de,0xe9d845c521afde99845c,0xc521e7d5db845c521e7d,0xd619755c521afd69b845,0x5c521f3d619765c521f5,0xfde91865c521b7de9d86,0x65c521e7de9d865c521a,0xfb96856458921afd6938,0x6458921fab5d16458921,0x1f9b5d56458921fab611,0xd6458921ebb61d645892,0x21dbb65d6458921ebbe1,0x9d6458921dbbe5d64589,0x921bbbe9d6458921bbb6,0x5d97458921eeb6117458,0x8921d7b65d7458921f3b,0xbe998458921afb6a1745,0x58921edb5d58458921bb,0xbbe998458921ebb5d984,0x458921cfb65d8458921e,0xafbe9d8458921cfbe5d8,0x8458921edb5d78458921,0x1cfb65f8458921ebb5db,0xf8458921cfbe5f845892,0x21bf9e859458921afb69,0x918758921f3b61d76589],#[0x921afb6938758921afbe,0x5d9645c921f6b5d1645c,0xc921b7b69d645c921f3b,0x9685745c921afb6a1645,0x5c921f6b611745c921f7,0x7be19745c921e7b61974,0x45c921d7be59745c921e,0xb7be9d845c921b7be997,0x845c921e7b5d9845c921,0x1afbe99845c921cfbe59,0xb845c921e7be9d845c92,0x21afb69b845c921e7b5d,0x19765c921bf9e85945c9,0x921b7be9d865c921f3b6,0xe9d865c921afbe91865c,0x9121afb693865c921e7b,0xf6617559121f2f5d9745,0x59121e3f61d7659121cd,0xff6a58759121cbf66176,0x759121aef69387591218,0x9fd68797591218ff6a78,0x98591218ff6a39759121,0x1abfe999859121aefe91,0x998591219fde85985912,0x21cfde8598591219fbe8,0x999859121cfbe8998591,0x1218ffe9d9859121cbfe,0x69a9859121aef6929859,0x91218ff6a69859121abf,0xb68b98591219fd687985,0x5d121e3f619765d1219f,0xffea5865d121c7f66176],#[0x65d121aef693865d1218,0x9fd687965d1218ff6a78,0x985d1218ff6a3965d121,0x19fde85985d121a7fe9d,0x9985d121cfde85985d12,0x21c7fe9d985d1218ffe9,0x9e985d121aef692985d1,0x1218ff6a6985d121a7f6,0x68b985d1219fd687985d,0x1121aefe9186611219fb,0xfe5d8761121cbfe59866,0x61121cdfe597561121c7,0xfde8596611218ffaa576,0x7611218ff69f9661121a,0x8ff69b9761121afde859,0x76e1121cdf65975e1121,0x1c7f65d76e1121cbf659,0xd96e11218ff6a576e112,0x21adfe91865d5218ffe9,0x1d865d921adf693865d5,0x921abfe91865d921e3f6,0xe91875d921e3fe9d865d,0xd9218ffe91985d921a7f,0xfe5d8761921c7fe9d985,0x61921afde859461921c7,0xff69f9461921afbe8994,0x4e19218ff69397619218,0xafde859461d218ffe9d9,0x9661d218ff69b9461d21,0x18ffe9994e1d218ff693,0x5425c5618ffe9196e1d2,0x61f3d5d9425c561f5d5d],#[0xd9825c561f5d5d5825c5,0x561b7de9d825c561f3d5,0x5d17250961afd693825c,0x961f3b5d97250961f6b,0xf6a78750961d3f65d765,0x509618ffea197509618f,0xff6a397509619fd68797,0x850961afbe8998509618,0x9bfe9998509619fde859,0x9850961afb68a9850961,0x19bf69b98509619fd687,0x9825c961f3d5d9915c96,0x61afb68b845c961f3b5d,0xa7845c961e3f5db845c9,0x9619fd687945c9618ff6,0x6a3945c961d3f5db945c,0xc961a7fe9d985c9618ff,0xf69e985c961afb68a985,0x5c9618ff6a6985c961a7,0xbf69b985c9619fd68798,0x760961d3fe5d76609619,0xcdf5d594e0961c7fe5d8,0x94e0961cbf5d994e0961,0x18ff6939261d618ffe9d,0x591509718ffe9192e1d6,0x71fab5916250971f5d5d,0xd96250971f5b5d562509,0x971d5f6597550971f3b5,0x6597650971d5fe597550,0x9718ffea19650971d3f,0xf6a396509719fd687965,0x58971f5d5d591589718f],#[0x1f5d56458971f3d5d991,0x4589719fd6879458971f,0xd3f5db9458971d5f5d79,0x645c9328ff6a39458971,0x2f3b5d9645c932f6b5d1,0x9745c932b7b69d645c93,0x32b7be99745c932e7be1,0x9b845c932e7b5db845c9,0xd32afb693865c932afb6,0xe5b845cd32f575d5645c,0xcd32af769b845cd32cf7,0x769b945cd32cf7e1b945,0x5cd32af7693865cd329f,0x2f5d974591329f769396,0x8591328ffea58759132f,0xabfe999859132aefe919,0x9859132aef6929859132,0x2aef693865d132abf69a,0xe985d1328ff6a7865d13,0x32cdf65975e1132a7f69,0xa576e1132cbf65976e11,0x1328ffe9d96e11328ff6,0x693865d5328ffe9997e1,0x19328ffe9d94e1932adf,0xf69b9461d328ffe9197e,0x605428ff6939661d328f,0xbbe596260542fab59162,0x260542f6b5d17260542d,0xcbfe598660542d7be5d7,0x62e0542c7fe5d8760542,0x2edb5d562e0542eeb5d1,0xd62e0542ebb5d962e054],#[0x42afb69d62e0542cfb65,0xd972e0542afbe9d62e05,0x542cfb65972e0542e7b5,0x65975e0542afbe9972e0,0x542cbf65976e0542cdf,0xf6a576e0542c7f65d76e,0xe05428ffe9d96e05428f,0xab59191589428ffe9997,0x358942bebe919158942f,0xf5b5d57358942fab5917,0x8358942fab5918358942,0x2fab5919358942bbbe99,0xd6458942bebe91935894,0x42fab65d6458942fab61,0x5d7458942fab69974589,0x942f3b61d7658942f6b6,0xe858758942bbbe998758,0x8942ebbe998758942afb,0xb5d1915c942afb687875,0x5c942f6b5d1635c942f6,0x6b5d1835c942f3b5d963,0x35c942b7be9d835c942f,0xbebe91935c942f6b5d19,0x745c942f6b619745c942,0x2f3b619765c942f6b659,0x5865c942b7be9d865c94,0x42e7be9d865c942afbe8,0xd57358d42afb687865c9,0xd42e3f61d7658d42f575,0x68b9858d429fbe899858,0xcd42f575d5835cd429fb,0xfe19755cd42e5f619755],#[0x5cd428ff6a3965cd42e5,0xfb68b985cd429fbe8998,0x760d42cbfe598660d429,0xbd7e8d915d542c7fe5d8,0x865d542b5fe9d865d542,0x2e5fe9d865d542adfe85,0x1965d542adf687865d54,0x42e3f61d865d942adfea,0x9d865d942abfe85865d9,0x942a7fe85875d942e3fe,0xe85985d942e3fe99875d,0xd942cbfe99985d9428ff,0xfe998761942c7fe9d985,0x61942c7fe5d8761942ab,0xff69f9161942afbe8991,0x761942afbe8993619428,0x8ffe9d91e19428ff6879,0x9161d428ffe8597e1942,0x2afbe899361d428ff69b,0x991e1d428ff6879661d4,0x628ffe8596e1d428ffe9,0x5d7260562f3b5d972605,0x562dafe516460562d7be,0xe5d8760562d3fe5d7660,0x562e7b5d172e0562c7f,0xf65174e0562cfb65172e,0xe0562e3f5d974e0562ce,0xff6a574e0562c7f65d74,0x4e0562cdf5d594e05628,0x8ffe9d94e0562cbf5d99,0x915c962f3b5d9915c962,0x29fb693915c962dbb593],#[0xd835c962f3b5d9835c96,0x62f3b5d9935c962b7be9,0x51645c962bbbe99935c9,0x962f3b69d645c962fab6,0x699745c962f6b611745c,0xc962f3b5d9845c962f3b,0xb687845c962b7be9d845,0x5c962f3b5d9945c962af,0xfb687945c962bbbe9994,0x45cd62f575d5835cd629,0xe5f5d7845cd62f1f5d56,0x985cd628ff6a3945cd62,0x29fb68b985cd629bfe99,0x16460d629bf69b985cd6,0x62d3fe5d7660d62dafe5,0x8b915d162c7fe5d8760d,0x162d3f5db915d1629fb6,0x6a3915d1629bf69b915d,0xd162f3b5d9925d1628ff,0xb68b935d162dbb659925,0x5d1629bf69b935d1629f,0x2f5d9845d1628ff6a393,0x85d162e6f61d845d162f,0x9bfe99985d162a7fe9d9,0x985d162aef692985d162,0x28ff6a6985d162a7f69e,0xb985d1629fb68b985d16,0x62d5fe5d75611629bf69,0x5d8761162d3fe5d76611,0x162cdf5d591e1162c7fe,0xe9d91e1162cbf5d991e1,0xd562bd7e8d915d5628ff],#[0xf6939161d62bdbe89985,0x61d62abfe999361d628f,0xff6879461d62abfe9994,0x4e1d628ffe9191e1d628,0xc7f5d994e05728ffe859,0x8458d728ffe9994e0572,0x29fb68b9458d72e3f5db,0x39458d72d3f5db9458d7,0x7297f69f9858d728ff6a,0x597660d72d6fe517460d,0x1728ffe9994e0d72d3fe,0x5d991e1172d3fe597661,0x9638ffe8594e1972c7f,0xf5d594e0963cf765173e,0xe0963cbf5d994e0963cd,0xf7693925cd638ffe9d94,0x4e09738ff6939261d639,0x8ffe9192e19738ffe999,0x96609759df69b9460975,0x19df69392619759df693,0x1825c561efd65f845852,0x61f3f65d7650961bfde9,0x91825c961f7b5d1825c9,0x961f3f5d9845c961bfbe,0x661765c961f3f5d9945c,0xc9619ffe91985c961f3f,0xf5d794609619ff693985,0x60961dbf5db9460961dd,0xff69f9460961cff61f94,0x550971affe919261d619,0xf3f6597650971f5f6597,0x9458971f5f5d59458971],#[0x2fdb6857558942f3f5d9,0xd7658d42fdb68d755894,0x42f5f619755cd42f3f61,0x19915d542edf619915d5,0x542edf619935d542edfe,0x5d5845cd62edfe19935d,0x9162f9f6857559162f5f,0xf68575e1162f9f68d755,0x58d72edf68d75e1162ed,0xdf619915d542f3f5d984,0x561162fdf619935d542f,0xfdf68d7561162fdf6857,0x70168021c02d00330000,0xf901c5030c054c08a00e,0xb7c159027f04b008940,0x107140d8c1a4032d0624,0x5e048f08ac10a41f503b,0x177c2d305610a5013bc2,0x10d5c1a6434206510c18,0xc307710eac1cec38a06e,0x1f8c3ea07bf0f601e6c3,0x1109820dc411080d0ff0,0x6b08bb1140222c43b086,0x2514498091b120023ac4,0x91368267c4c5097512c0,0x1c0a23141c27cc4ef09c,0x2ae454c0a8914dc29345,0x916502c4c57f0ae3159c,0xdc0ba917282dfc5af0b4,0x309c6090bfd17d02f4c5,0x71938321c6390c5d1890,0xa50d2f1a2833846660cb],#[0x36fc6d50d8f1af435ac6,0x91c68387c7020de91ba8,0x680eaf1d3439e47320e4,0x3d2c79b0f211e183bc47,0xf1f743e947c80f7b1ecc,0x2b103b204040147f20fc,0x432c85b10a1210c41ac8,0x52274447c88210f521c0,0xe511af233445fc8b5115,0x492c918121b240c47ac8,0xb258c4aac948127b24c0,0xa8133526404c1497812d,0x4f5c9de13a7270c4dac9,0x1289850dca11140727d8,0x6514b52940522ca3b146,0x54cca8f150929e8537ca,0xd2b505634ab9155d2a90,0x19161d2c1057b4aec15b,0x5a9cb4916712cb8591cb,0xf2e205becb7316d12d78,0xca177f2ec85d3cb9a171,0x600cbf717d92f7c5ea4b,0xd30f06174c24182d3030,0x7b18e731a462f4c54188,0x657cca519353240642cc,0xd339066ccccf198932e8,0x6b1ac1354c69ccd261a0,0x6e94dcb1b8136906c54d,0x938286ffcdf51bcf3774,0x551c9538e87164e1f1c2,0x7494e881ce939a872fce,0x33b1075cceb21d4f3a74],#[0xf1e093be87764edf1da,0x7bccf571e753c9078ccf,0xf3fb47f2cfcc1f6b3e40,0x50208b409880c50021fe,0x84cd08f210941e883350,0x9435c86650bf2163429c,0x1c2223441c87e50f521c,0x8a9d149227d44c489351,0x946148bed17322d14578,0xc1236d46b08d0d197231,0x8f951eb23c147588e5d1,0xd48f0918d22724274818,0x8124ed49a492f5251248,0x95c52a825414a4c94452,0x34be497752e425ad4b24,0x6e26c14d409985317261,0x9e353b327454e309bf53,0xd5064a02d3fb27db4f68,0x7f28e95184a255431284,0xa6bd4c429675274a47d4,0xb5490a86d50329e55394,0xa82b235598aaad54b2a7,0xaefd5d52b8f56f4ad955,0xd58b0b10d6142c0757cc,0x892ceb59a0b2bd6472c6,0xb6ad6c82d755a9cb4cd6,0x95c34b8156f82ddb5b80,0x492e835cdcb9657222e2,0xbc3577f2ee95d9cbae57,0xb5eecbd857a62f375e44,0x2feb5fa0beed7d32f8,0xc26583f30576078c0558],#[0x762b8c4bd88730e76180,0xb31f563c0c6fd8c9317,0xcaed953329164f8c93d9,0x96648cc3d98032eb65a0,0xe033ab6708cd8d9a7333,0xd14da1c341767d4cf559,0x769d8d345a55348f68dc,0xc435736abcd50da94350,0xd7ddaf435d36b7cd675a,0x56cc0d92db1e36276c24,0x7836db6d98dac5b4e367,0xddadbab37356e40dc2db,0x36f9cdee5bd2378f6ef4,0x20382b702ce01dbf937e,0xe395c5f389770f8e155c,0x772e4e575c9e391b71e8,0x439f373b0e6f5cd1398,0xebd5d613aa174d0e905d,0x77794eea5dc13b497644,0x693cb17908f145e0c3bf,0xf6b5ebd3d477a28f3cde,0xc86e053c001a41c70388,0x3303e067c0e1807405,0xfbc004481a7038703ff0,0x112069c0e1c0ed0680,0x1041d2148842204503ef,0xc0e1e05302104fc00c29,0x8a01b014f00112410074,0x2380c0a3c011041c614,0xf0007d0342205104ec17,0x1e0a413410b0551103f,0x4f02380fc02104c281d],#[0x841112f000341d069052,0x20401d30388813810f05,0x7e0e2006c05006844bc0,0x1801701407ef0090645,0x7c0fbc0044912b8386,0x701407ef0090744de0e2,0x53c0044912b838701801,0x3ef0007403a2006c0680,0x1140e84413410b035110,0xf0007d02d03412c0fc00,0x6ad0e19c1bc000b40d04,0x1db438601a081018f000,0x11245724040207c00060,0x1180523dc0370ef00081,0x20414fc03c3844819ca7,0xf0e06a1c08407c063c04,0x8960901823d43cf00112,0x6d08e814448207c03c3,0x707f08f0025802a1c07c,0x3c0044bc3819c8818048,0xf0e84e2408406e06017,0x1f046423d0aa05081f0,0x3814448207c03c381f09,0x8f0070a0712c08407c06,0x1b01808160b05c907f0,0x8063c23c001d9c28901d,0xff0e24e1d82c8e50e004,0x381f0b81804870af0001,0x182fc07814448207c03c,0xcf00d0e26a2007406c06,0x38118351120be0590a03,0x19c8f00b0e0460fc034],#[0x7406c12011bc3bc0020,0x48c03f0007ef0e84a20,0x6c17c03c381186012b05,0x4b05f00f0e0461282fc0,0x6707f0fc001d00b40e8,0x7f0740c2081d01fc3f01,0x107f0740c1b01d02f010,0xb064360740c1d01b02f0,0x106707f0fc041fc1d03,0x60780740fc041a41fc3f,0x780710fc041a41fc370,0x7f0710fc041a41fc3706,0xf11015c181d01e04f010,0x481e01d03082f0007e07,0x81301d0431206906c0cc,0x1d03f010520740c016c1,0x1bb0604c07412c18130,0x60780740ec190d81d03,0x6507f0fc0419c1fc3b,0x6907f0fc041a41fc3f0,0xe06911c181e01d03f01,0xd0e80c1e01f4303b080c,0x160510e81c4303e03407,0x1f0403b41af00c0e080,0x1fc50690780801ac1413,0x7807c0e01ac141781f0,0x4c07c12c141301f03b05,0xc0ec150e81f03012b050,0x4dc440d01f45b0507807,0x1f4541a83407d0e0690,0xa83407d0c1150690420d,0x69078080680d01f4341],#[0x3a0710dc442000e81c44,0xa0710dc1e0e81a430800,0x7f140500e81c4341483,0xf0381f43010106426069,0x2001c4370507807c0c14,0x381d0401403a0710f038,0x43a0306c07d0f0402030,0xef00441080230400d01f,0x382004814b0541341040,0x7b0507c07811043c030,0xc0a05c17a0501d214850,0x7f12c141b01f0307406,0xec141301f03b05f0107c,0x1840d01d0341083407d0,0xd01d0441a41407407810,0x4381404c07c0c06a0410,0x101404c07c101730381f,0x5307117c041c41fc305,0x42038381d0301a60812c,0x1d050310181064344571,0xe0e07412051c44201838,0x740c2010d01d0301d053,0x4102038381d03053e0e0,0x778381d03014080e0e07,0xb8381d03039e0e07c0c4,0x1fc19c305ce0e0690c44,0x381f058188340740f428,0x5e0e07c11c4601ac158,0xc1005142818c1f04012b,0x6f8381f43012b05e0e07,0x1f44c03012e0e07d110,0x341b83407d0dc441700d],#[0x41be0e07d0f41b8381d0,0x8406c0740806c0d01f43,0xbe0e07d1007c4490d112,0xc019c140d01f04c0301,0x44b8381a43080e0e069,0x8381c43014080e0e0691,0x34501003f60e0671244b,0xe074100c406041d0d11,0x90c2010d01a43021706e,0x51c1b8381d04080e0e06,0x78381f048188340690c0,0x1f4441fe0e07d0c04ac1,0xf0104d0631300c04b838,0x340740d07e0d01f4303e,0x444a118202081d835120,0x1206e0d01a4301b11243,0x41a01d04c0301fe0e07d,0x500770503407c1005144,0x780c12044bc03838200,0xc07444b8381a44912071,0xe783815c4912e0e0710,0xc4300650523407c1002c,0x4311d04c0710f41b8381,0x3505e0e0710f41b8381c,0xd062340740f4178381c4,0x60490780f4148d01f03,0x5e0e0570c0e783815c3d,0xe0e0710f41b8381c43d0,0xe0570f4178381c43505,0xe07c0fc0416819c3d05e,0x1008444b8381d04d05e0,0x1d01ac3006d05e0e07c],#[0x1b0300750523407c1382,0x3f0105a0671341c124,0x5e0e0670f41f83819c3,0x505706c0d8201581d83d,0xe0e04d174178381f03d0,0xd4178381f0303f03ed05,0x41f838134300523407d0,0x178381f03d072340670f,0xf8381d02b068340570f4,0x2081f01fc403ee0e0690,0x5815c4e0807c0650f414,0x370706706c0d8234141,0x4706e0e0710f41415c1b,0x4340740ec441840d01d0,0xe0740cc490d01a43312,0xe07112c1a0d01d03b06e,0x102081c41fc3d11080c0,0xb8381c4310623323407c,0x19c301b045e0e0741244,0xa43d07e0e0670e44b838,0x81d03e0e069081178381,0x1a43d06e0e0740f41983,0xc43d06e0e0710dc1f838,0x3d0760e0690fc041fc1,0x3f0104907f0dc1b8381d,0x7058340710ec160d01f0,0x1829093c02c141f1104b,0xcc0e2b022c0e06a08ac6,0x1ab03412410f00b0507,0x6c0fc001141e06822b18,0xb03f0002907f22052c1,0x1441e0401b014b0541],#[0x7838a05cc0e07d0c053c,0x4150e640c84bc0020613,0x46f0007ee0e200600ec,0x1f3838903b918212053,0x47c068484204917417c0,0xc1b01d82d0504d0780c,0x381b8381c4311804c07c,0x1a81e03e0800305706e1,0xe815c3f0004b0780c000,0x1fc40000670780d40c8,0x3ea0e06913c07c0046,0xc06fc001a41141e0501,0xd0488e81c4300723a071,0x8281681a43d07e0e0690,0x45b05f0007de0e03e1b,0x3e0e0690f81b8381d03,0x323a0740c00c8e81d03d,0x5323a07c0c8e81d0200,0x6b07f1340fc008a41fc4,0x117c001441e04046f000,0xe81c4300c71103a07110,0x819c3d03e0e07d0c0480,0x1f07e0805806b0f41f83,0x2605e05340c83a460904,0x1d50590307ef00e0ee10,0xc02c181d1838b83c0181,0x6e46184584240c207417,0x12046610f0007ee0e1e4,0x840207c001c6838c03c2,0x7546146dc1b40e84e846,0x11a10212f00a0e5181d4,0x417c028401f3838810ca],#[0xe0307806a0815446c477,0x7d05e0e07c0c4601f01,0x6a05084740e8204a81d,0xc5838a045a0812a07412,0x584246ec1740fc002001,0x4a87c120740780d84647,0x18431845842c17c03820,0x43b0523ff0007de0812a,0x30804410690f81f8381a,0x80e0e069104491041a4,0xe074100790d01a43016,0x7907e0d01f44016706e,0x140d01f045120340740c,0x16b05f004410801401dc,0x37068250740c1cc1f428,0xf010670750fc0419c1cc,0x58250710dc160941f03,0xe0710c417c0090420047,0x670d4178381c43d06e0,0x710c01413c1c43005241,0x7094161041f03d05e0e0,0x8410740c10419c284106,0xe0740cc1a1041d03706,0xe0710ec1a0d01d03b06e,0x710dc161041f03706e0,0x740f41a1041c43b05441,0xe8571a10419c2706e0e0,0x8c1d04017814106018d0,0x7018d0e84d18050c281,0x50c0f818c1f030178141,0xfc0413418c3d0805706,0x7c002041fc4f00d0e081],#[0x2041fc4f00d0e0810dc0,0xa82f00d0e0810fc07c00,0x41fc4f00d0e0810c2081,0x1fc507f0760bc07c0020,0x41807f1401c20bc01060,0xbc010601fc4007f01f00,0x1a83f01f0041807f12c2,0x5c5706d0e0760dc1f438,0x6807412050069816c3a1,0x20444a15ec38801460f0,0x7430e290148f700fc00,0x18311c03081e05f00d06,0x5806541ac3a15c5c1bc,0x3a15c501600606307412,0x16b0e07412058071816c,0x63c2242820515c70058,0xf0802a0814571408407c,0x7c04123c382049606046,0x101f205f0842a0741807,0x407c41bc390601f0608,0x82043046023f0e076102,0x850a023f0e0761bc01c3,0xc01b815c381f0401f01,0xbc02134504803eb0e84d,0xd1411c0841f906300ec1,0x346112b04e05046f0007,0x690c06605841c0605061,0x5981450613450161410,0x34701600507907c10082,0x407406c06044bc382051,0x1f0601f046f0e08144d1,0x691006c41c207c39060],#[0x3c002042084046f0806f,0x301804603cf0e06a15c2,0xe0507c1411c01c1a41e0,0x1f0504881ce03d06f00,0x71017487c070123817c0,0x581601903d06218d0e05,0x8e819816e0514107c140,0xc1b80e4b4207c001c643,0x8187586244586d02c16d,0x5b02d112f0090e6181c0,0xd07b0f81450c13439110,0x57108601341e8300304,0xb814504134300be05d0e,0x5e18f06e05e03d071321,0x7f1780d4440f3c209a8,0x3c209a8400705ef00081,0x1c43e0507c0780d4440f,0x112f0e08107c14454208,0x401fc07c002041fc5e03,0x204401d046060f0e06a1,0x5df0e07c1801bc01c38,0x38141341e0502101f50a,0x6f01f0ef0008111c0bc0,0x1012011bc07c3bc00204,0x815c2044f01f0ef00081,0x1fc4b0805706e0c003c3,0xb0570700fc07c00204,0x106307c0f815c381f03,0x1f0008107f101b01d82f,0x70e07c0c02c1341ec3f0,0x7806a0ac201f01943e05,0x6c06805084b43a12860],#[0x3c1a01c4403e0680740c,0x81a42045d0e0740c068c,0x4381f4321fd0e0670f43,0x3819c3a12d0e0710c11b,0x819c3b05d0e0670c11b4,0x300708150e07112c1f43,0x707d0e06a0d84b4381c4,0xe0710c07c0fac3a1284,0x184a1811ac381f4341bb,0xa01d0401c016b0441214,0x441214184a1805801c1,0x580181e41d04020016b,0x18f01046f0e08145718,0x804900c14fc208b019c6,0x5018107081f0842a0741,0x84a1c048123c3817019c,0x401d018107f0802a081,0x808207410063c220a81d,0x7fc21828206128700770,0xa07ef0e074140840600,0x1074140181b01d030186,0x1c5438981c816e0614,0xd446876c1686f80fc002,0xb80b511b05f00d0822a1,0xd0e0740f81b4381d0305,0xe0740d80f4381d03e03,0x40c0700141a01c44e03d,0x740c5041a4204714107,0x740c122c381d03b02e0a,0x71781ac381d0300306c0,0x4560608101ff0e04806,0x250740f41480d82bc382],#[0xe0740f80c4941d03e061,0x48abc3818019c7e06b0,0x12f0822a0741407441c2,0x410017c201bc19c40814,0x238281c45003050f0e07,0x503df0e069100ec07bc,0x8802f417c2382815c60,0x3819c4037c12f0e06710,0x1103cf0846a1408d04bc,0x910123c381801a84e033,0x181e01d03046f0806f06,0x41a01d03612b0e0740f8,0x3e1bf05e03c1213217c0,0xe06b0e0710d80c4901d0,0x7ef0e074105041d02,0x807406b0f819c381d030,0x612d0e0670c1e01a82b0,0x907d07219c1b4381d83,0x1c4e81c43b05046f00d,0x41a4201e41213a07110,0x410419c400313a0740e1,0x1d830470410690c08041,0x30af0e08106915c1b438,0x6c0760984ac381a43021,0xd07d0720e02c0e81c430,0x44107d0c0480e81c4342,0x410670ac0e0941f43d03,0x384306709c1b8381d038,0x70582407c0dc1a0901d0,0x7d04c0831a0541841883,0x1f413020c404541a4100,0xd0311fe0e08107c1a068],#[0xa0504841401a41e06121,0x1f88a41fc60690780a86,0xe0e08107c14874153c00,0x40501188e81a4512111f,0x1f68e8305304c07d0c11,0xc480507d07808310204,0x7d04c083101441f41e02,0xd0c0141f41e020c40210,0x1a8382041f0908004c07,0x7c1947546d46284740dc,0x1d0911dd0311be0e0810,0x6e46184740ec15838204,0x1d11be0e08107c164764,0xc10098d07816448cc881,0xe0532e9123321f06f061,0x38145041f06c1bc18027,0x690e08107c2488487c47,0xc8661d61b618911e0370,0x321587586d86243a5064,0x4ba4c8704090e5126189,0x9321587642586d86380e,0x82041d0990970692e618,0x87686e86144780ec1543,0x704029d05e0334133222,0xf41780ccb8cc87c1dc1b,0xed058463321707706c0a,0x27414cba118cc8504030,0x48221d0808107707c14c,0x86d86380e43944888d20,0x909e0370690c92e21875,0xb414c30d04861d61b618,0xc32e2307706f06380cc3],#[0xc1dc1bc18309e03d0530]]
def g255H10 := limbs80 #[#[0xa3c9806c280800618100,0x880109ce9d24046890,0x8c5438e000c60b160e,0x362c0585f7004,0x287c0008040020985a80,0xce0d76d61c0a6c880000,0x1d2398bb0f2c5f02ef2a,0x7039d28d8b0e4cc20180,0x2469ca800044057848,0x3651d57e55c000226c28,0xed000021a48dc573e1e2,0xeb18be212d5532014cc3,0x1f3c001810001d324af,0xeda08cacb259800360c0,0x8b920003db951555b1b,0x232c00133a8eb46d666,0xd1319c9b78f80,0x3543f5013e4fe2a1a6,0x4db043000156c850000,0x2077697095a0400392e5,0x2330d88a388e8d72ec00,0x810232b40022cc93484d,0xc2bbd90c45217b261181,0x37400000000001493950,0xb6508c2598ff88001060,0x400184ae0aa21e401648,0x88189000396b9850c712,0x9ccec9461ad948e68618,0xdc0c733597f5ec70aa70,0x5515187a864ba58d18c,0x2f85a29e57,0xa4000cf40034340000]]
set_option maxRecDepth 16000 in
def g255D11 := limbs80 #[#[0xaeaeab8ac3d75755c521,0xaebaae69973d5d971587,0x5ae8b9285ead6458942e,0xebaae6b1f3b5d97258bb,0xac4a0a4375f9360575ea,0xbaa8290ff95c941487fc,0xca0a43bf58650521fba,0x3a8290efd61d414877ef,0x8b0a43fe57258521dfbc,0x2c290efde11614877eb0,0xb0a43f757558521bfbca,0xc290efd61d61487deaec,0xa437f59758521dfbc3a,0x290ff958971486fef2eb,0xa43bf7845c521dfac22e,0x90efd61971487beaecb8,0x43eed6458921dfbc32e2,0xefbe11624877db08b12,0x3eed7658921fb6baac49,0xefbe1d624877db0eb124,0x7ef9758921bf6cbac490,0xfb61172487bdae8b9243,0xed765c921df7c22e490e,0xbe19724877db0cb9243d,0xd9859121bf7cb2e490ef,0x5d5844867fb30ba2433f,0x97611219ffcb30890edf,0x5b844876faebc22433ff,0x65d5219fecbf0890cff6,0x9764876ff0cbaa43b7d8,0x5d921cfec3aec90ebf61,0x864867ff28c32433fd98],#[0x19219feca70c90cffe5d,0x74867ff28c3a433fd97e,0xd219feca70e90cffe598,0x5877ef04b8ac33fd96e1,0x619feca704b0f3f5d972,0x875faedc12c3b7d75e09,0x19ffc930eb0cff65f825,0x7afaeaa12e33fd92e1d6,0xe7ebb2c4b8f5f5d5625c,0x7df08b9265ded745c932,0xf7c32e49977b5d9724cb,0xbf08b1a65bdf8650d32d,0xfc22e6995f7e51634cb7,0xf0cb9a657df945cd32de,0xcb308995f7e59734cb7b,0x2dc2265b7d75e11329ff,0x32ea994ff65f844ca7fb,0x9c32653ff9461932dbfc,0x30e994ff65f864ca7fb2,0xc0a853ff9661d329ffca,0x2a16fb5cb8150b7dac5,0xa853fd96e0542dbebaf,0x4a17eb5d16250a7fb2fc,0x285eed7658942fb6baac,0xa16fbe1d6250b7db0eb1,0x857ef9758942bf6cbac4,0x16fb6197250bbdaecb92,0x57ef965c942df7c32e4a,0x4ff65b8350bafaeab9a8,0xb7f865d542dbec32eaa1,0x7f61d7650b5fb0cbb285,0xff91619429fecc2eca16],#[0xf6478650a7ff2ec32853,0xf9161d429fecbf0ca14f,0x6478750a7ff2cc3a853f,0x72e05629fecb70ea14ff,0xd78158a7fb29c0ac5bed,0x7e0562d7ebb702b16df5,0x17258afdf22b92c53fd9,0x5c962ef6ba2e4b17bb59,0x7358afdf28b92c5bef84,0x91629feca706b175f5d5,0x458b5fb0eb22c5e7d755,0x162e7ebb2e8b16bfe1d6,0x58a7fb23c22c59fd875d,0x62d7ebb708b16df5d784,0x8a7ff22c3ac53fd97e11,0x29fec8f0eb14ffe51875,0xa7fb29c0ae53fd94e1d6,0x9fecb702b967f5db815c,0x7fb29c1ae5cfd7658d72,0xffc32e8b94ff65b835ca,0xfaedc22e53fd91e1172c,0xec8f0cb94ff65b845cb3,0xae7c12c73fd94e19729f,0xbaf04b1cff6538258f7b,0x2fc12c7afd76e0963dbe,0x930eb1df7e497358e7fb,0xdc12e73fd94e09739ffc,0x304bacff64b865ce7fb2,0xc32eb77f9660975bbfca,0x8290ffd5d941486eff24,0xa43ff58750521ffac32,0x290ffd61161487feae8b],#[0xa43ff58758521ffaca2c,0x90ffd59171487feb2eb0,0x43ff5865c521ffac22e2,0xffb61162487fdae8b12,0x3fed8758921ff6ca2c49,0xffb59172487fdb2eb124,0xfed945c921ff6c22e490,0xfb65972487fdb0cb9243,0xbd7459121ffac8ac890f,0xf5d564487f7b08b2243f,0xd8759121f7ebb2c890fd,0x65d644877ff0eb2243bf,0x9859121bffcbac890dff,0x6164486ffb30b2243bfd,0x15d121bffcc2c890effa,0x974487f7b08ba243ff59,0x5d121dfec32e890f7f5d,0x74486fff2cba243bff86,0xd121bfecc2e890eff661,0x4486fff30ba243bfe985,0x121dfec330890fdf5d58,0x4877fb0ec22437ff9661,0x21dfebb30890dffe5d84,0x877ff2cc2243bfd96611,0x1dffcbb0890eff65d844,0x7efb0cbaa43bfd76e112,0xefec3aec90fbf6197648,0xfff28c32437fd985d921,0xffcbb0c90eff61d86486,0xff28c3243bfd9461921b,0xfcbb0c90eff65d864877,0xb2cc3a43bfd9461d21df],#[0xc12e2b0ffd509715877f,0xe4a12c3ff59150961ffa,0xb284b0fdf5d542587fda,0xea12c3bfd8750961f7eb,0xa84b0dff65d425877ff0,0xa12c3bfd9850961bffcb,0x84b0effa6142586ffb30,0x92c3ff5915c961bffcc2,0x4b0f7f5d172587fdb04b,0x2c37ff945c961dffc22e,0xb0dff661725877fb30b9,0xc37ff985c961dff4c2e4,0xdffe51825877fb08c12,0x3efd7660961fbebab04b,0xdffe5d825877fb0ec12c,0xff59150971dfec930eb0,0x7f5d9425c7fdac4a12e3,0xff9650971bfecb284b8f,0xd645625c77fb30a12e37,0xf9458971f7eb22c4b8ff,0x591724cb7fb30b12e37f,0x965c932ff6ca2e4997fb,0x4d644cbfbac8b9a65fed,0x559132fdeba2c8997f76,0xd644cbdfaecb2265f7d7,0x59132dffc3ac8996ff61,0x644cafff2eb22657fd97,0xd132dff4c2c8996ff661,0x44cb7ff0cba265dfd765,0x132dff4c2e8995ffe597,0x50bfdac4c0a85bfd76e1,0x42fbebab02a17fb5c981],#[0xafff2cc0a85bfd86605,0x2bffcbb02a16ff61d815,0xbfdb22b1285bfd76e054,0xff6c1ac4a17fb5cd6250,0xfdb0eb1285fed9358942,0xf6c8ae4a17fb65d6250b,0xdb06b9285fed635c942f,0x6c32e4a17fb64d7250bf,0xae6b1a85fed965c942ff,0xbaac6a17f760d6350bfb,0xeb1a85efd7658d42fbe,0xbac6a16ffe1d6350b7fb,0xb1a857ff9758d42bfec,0xae6a15ffe616350affb3,0xb9a85bfd865cd42feec1,0xe6a15ffe597350b7ff0c,0x1a857ff985cd42bfecc2,0x6a16ff6198350befaeac,0xa85bfd8760d42bffcb30,0xa17df6457550afff2ec1,0x85f7d865d542fbec9aea,0x17df6617550befb2cbaa,0x5dfd875d942f7ec32eca,0x5ffe458650affb30bb28,0xbfd8761942bffc9b0ca1,0xff6458650afff2ec3285,0xfd9361942dffc8b0ca16,0xf65d8650b7ff26c3285b,0xf9161d42dffcbb0ca16f,0xe598750afff26c3a857f,0x9161d42dfec8b0ea15ff,0x4d8750b7fb26c3a85bff],#[0x661d42dfecb30ea16ffe,0x18158bfdae4c0ac5bff9,0x60562dfec2302b17bf59,0x8158befaeac0ac57ff94,0x562dfec3b02b17bf5d9,0x258b7fae9c0ac57ff976,0x962ff6c1ae4b17fb6457,0x58bfdb08b92c5fed935c,0x62feec1ae6b17fb65172,0x8b7ff08b9ac5efd645cd,0x2bfecc2e6b15ffe51735,0xbdfac8c1ac57ff985cd6,0xbffca306b16ff6118358,0xdfaecc1ac5f7d7560d62,0xffcbb06b16ff61d8358b,0xff22ba2c5efd8759162b,0xfc9ae8b17fb6497458af,0xb2cba2c5fbd845d162bf,0xcc2e8b177f61d7458bdf,0x30ba2c57fd985d162dfe,0x8b08b15ffe617458b7fd,0xac22c57ff9361162bffc,0xb08b17bf5d98458befae,0xbaac57ff9761162dfec3,0xeab17df64d7558befb22,0x3ac5f7d985d562fbeca2,0xeb16ff64d8758b7fb22c,0xae5dfd7460572dfeca30,0xb977f5d9815cb7fb08c0,0xe5dfd7458d72dfec3302,0x95ffe51635cb7ff08b1a,0x5dfd7460d72bffcc2c6b],#[0x5ffe51835cb7fb08c1ae,0xbfd8660d72efebb306b9,0x7f619745cafff2cc1ae5,0xfd7661172bffc8b08b97,0xfe59845cb7fb0cc22e5d,0xd9750961ffec3a84b0df,0x61172587ffb30a12c3ff,0x985c961ffeca2e4b0fff,0x51625c7ffb2ca12e3ffd,0x65cd42ffec3ac6a17ff6,0x1635cbffb08b9ac5ffd8,0x928069003480007ff61,0x1678149011a00e000b10,0x268822e81ef01ba81860,0x34e031402e502c1028c8,0x439040483d5839b83720,0x50e04d984b00491845d0,0x5c78598857f855085270,0x69c8673064f061a85f68,0x75b872c86fd86df06b58,0x7f407db07c2079887748,0x8f508c608970852081d8,0x9bf099b0961094289240,0xa940a700a4c0a1d09ee0,0xb320b0e0aef8ad10ab28,0xbe60bb70b988b698b508,0xc8f0c5a8c3c0c1d8bff0,0xd640d400d1c0ced0cc38,0xdf70dde0dbf8da10d828,0xe8f8e710e4d0e2e8e158,0xf330f148ef08ed20eb38,0xfe18fc30f9f0f7b0f570],#[0xd210981063903a10108,0x1b7918e1159913590fb9,0x2c39284125a922b91ec1,0x3d513901345931c12d71,0x4c014911472943e140f1,0x58a15769547952394ef1,0x617960415eb15d215ae1,0x70d96ce16af968b96519,0x7f897b9178f975b17211,0x8c818a41880185698329,0x97699529929190518e11,0xa1499fb99d799a8998f9,0xabd9a9f1a7b1a5c9a3e1,0xb611b429b241b001ae71,0xbff1bdb1bbc9b9e1b851,0xc979c6e1c4f9c369c1d9,0xd569d2d1d091cda1cbb9,0xe051de11dbd1d991d751,0xe9d9e7f1e609e421e1e1,0xf3b9f1d1efe9ee01ebc1,0xfef9fd11fa21f7e1f5f9,0x82a069a04b202ca00e1,0x10aa0e6a0c2a0af209ba,0x19da17f2160a14221292,0x21aa201a1dda1ca21b6a,0x2b8a29fa27ba257a23ea,0x3672343232a2300a2e22,0x40aa3ec23cda3af238b2,0x4ae2484a460a442242ea,0x583255f253024f0a4cca,0x6b02686a641a607a5c2a,0x76f275ba7322713a6efa],#[0x81827ff27caa7a6a7882,0x8b0a892287ea855283c2,0x9752951292228f8a8d4a,0xa44aa1b29e6a9c2a9992,0xb1f2aeaaac6aaa2aa842,0xbbd2b9eab7aab5c2b3da,0xc55ac3cac1e2c052be12,0xcd82cbf2cabac92ac742,0xd4fad41ad28ad0a2cf12,0xdfe2ddfadb0ad8cad68a,0xeb22e8e2e6a2e462e27a,0xf7c2f582f2eaf0aaee6a,0x3030012fe2afbeaf952,0xffb0d630a730833059b,0x1c9b1ab318cb15db13f3,0x299326a32463206b1e2b,0x337331332f4b2d0b2b23,0x406b3d233a8b37f335b3,0x4e134bd348e345f3435b,0x579b566353cb518b4ffb,0x60cb5e335bf35a6358d3,0x6a53691b6733649b62b3,0x748b724b6fb36d736be3,0x80237de37af3785b76cb,0x89ab876b858383f381b3,0x96a3935b911b8e838beb,0xa0839e439cb39b23993b,0xaabba92ba6eba4aba26b,0xb5a3b413b0cbaf3bacfb,0xc243c003bdc3bb2bb83b,0xcc7bc98bc7fbc613c42b,0xd91bd683d3ebd153cf13],#[0xe2a3e063ded3dcebdb03,0xecdbe993e7abe5c3e433,0xf55bf3cbf18bf0abef1b,0xff3bfcfbfb13f983f743,0xbdc08ec065403bc0123,0x19dc1744145411bc0ecc,0x278424ec21fc1f641ccc,0x281061580f800320824c,0xd0570006410498110538,0xc02070f0220d010e0bc0,0x1045035c1781812021,0x8e11c008511c1b82e03e,0x700e1c500303a06f8381,0x503c0840ff018064480c,0xf05e0211b8070e024400,0x82f03c0dc00208a07801,0x81c4f06e0bc0f0383217,0x74160b814e00c183a067,0x82fc001f3070d3038903,0x50821c43f960ec0a505,0x82f0500701360f80f805,0x30fd417803060e9038a,0xbf000ce0d060360680a6,0x2828100d30389a0ac1a0,0x1c41a0c0530183707dc0,0xd244a07114160bb07e00,0xda14503b0290681f7000,0x2e0501db05c07c020407,0x660b06b8007d06830180,0xe0360b053800710743d0,0x40603e00104191122829,0x8940e201dc148100a4],#[0x342890760500d603101c,0x8a0d01407dc00084080d,0x20ee0d705e004481a0c0,0x2011440603e0044a071,0x1460fc003e03a141101a,0xd814e00c183a40e8203c,0x301f0060a1f207410240,0xc1780410068201802e05,0x2980c40010e0044a070e,0x4035c018307481d04080,0x38860dc0208034100d81,0x4001d828c140df000e98,0x5c0a305e014183a60e20,0x6c17805060e80d060300,0x62284f80074224838903,0xe844b070d06e0a403,0xf70009444b070e0500df,0xc2e7002240d0403e0501,0x1180f81be0044834e0e1,0xe0e202e608e00840150a,0x810007c10b05e000f834,0x17028c17805070d3838,0x5838660bc001f034100c,0x225838702807f8006922,0x12068201b0340538004a,0x3b06e018381f080fb801,0x403d05c0741b80074c1c,0x1a82e03e0141c34e0e2,0xfc028287c41c603f07c,0x620bc1480d80d09b116,0x7d80c3f306e0019f0711,0x30fdc0183871c1c45050],#[0xb11e001f41a1001a82e0,0x8007d0682c06a0a84d83,0x4b8003e0fa0d0500ec1b,0xb04e88f002241d207140,0xe004481a0c86d0a21a40,0xe844b071081609d11,0x4912c1c401b03405301f,0x7071007c0803ec07c003,0x304607c11402f002241a,0x1c3007c07c0283071c1c,0xd0682e0300bc003a112c,0x70007c0d0500ec178007,0x3305e018381f0a01683,0x68300560dc030703e14,0x120682d0700cc178007d,0x1f008200e840b9c17801,0xb82845a07c002360e218,0x1d82f000e20e8503404,0x684d83b11e001d01d10,0x1d0b40f802120742405a,0x307045140c045e001d0,0xb41f800740742805607c,0x42341508503e00838900,0x10a07c01071346383213,0x860e1e8df05426846832,0x42091c148dd03025c010,0x3080042c170201fe001a,0x82301f60bc000b069082,0x90822e0407007f801120,0x7000d2104522405b8006,0x370002c19c208a0140b,0x822003e000703384114],#[0x3e0019c208ac1780016,0x104560dc000b04110106,0x19c208c00c10080e00,0x5e000b41a0b41701b06e,0x7a0bc003e8341a0350,0x82806e000783e8341583,0xce104640ac1b8002d06,0xfa0d05a0d80f80305,0x9f05e004481a0c07982f,0x3603e0019c208c0782,0x81002e03e001a4208d81,0xa06983081e00062870d,0x874182040910e0006287,0x3870220320308260fc00,0xc385f60cc480c7000d54,0x242fb07625c000c076a1,0x206c2e018e01c3833912,0xc0ac3b80074224570104,0x742243c1b830c4601881,0xa50a2a0c605037c03870,0x1f03020702b07e11c003,0xe42ae1dc000c11218108,0xc40e05e01c3825112241,0xc2380074054384603e06,0x1c3834912260c60560f,0xa224581e8318178081fe,0x3082c40e05e03c038704,0x1e1dc000c112200e81b0,0x70061407c74160e20ff0,0x1f0021c583883181784,0x1118164808a91225b817,0xc1c48919c000c0410f0c],#[0x6c0620b1034442e700a1,0x343b801124303a1843a8,0xe01c3838912340620ba2,0x606040a0bc0b80f8085c,0xe1020380067a14601d03,0x40840f81810381701912,0x17c0419f00225c38339,0x81e001a9871020424046,0x70e2244e03a0c123028,0x85c0a02f8083dc061bf8,0x1da851001f8007c030c3,0x1c4038016c1c0c708e00,0x80c24605a0e207800766,0x7181683f08e001d98513,0x6e001f00c30e1b0180b0,0xf01e01c380c112228380,0xc3700a1c11830aa0f005,0x8c330500fc000d871a1,0xe08c2113623c178010e,0x1805e01438230801f805,0x483f0692b8030e08c,0xa2b8081f03a06d82f0ee,0x3c0878430508dc003a60,0xa60bc3b80046182801f0,0xe0a60bc3b80046150582,0x8af0525b80c0970021c5,0xd8410f0d911816480,0x141415012e002003895c,0xa0bc38389307588e03e1,0x2a1c0de0308c14c09700,0x39707583d05e11c00388,0x8c074140920ae002003],#[0x505c1419ca0420780df,0x8603e04b01f0808c1738,0x1187a0a01c2e7006100a,0x8c300c816c4682b0ee00,0xe08c340b055417877000,0x30e08c200be034178070,0x80b05e1dc00230c01780,0x6c02f000e9049870c02f,0x615683f08e00160150e0,0x60a01b8001f0cf438601,0x2870461003700a1c1184,0x87f01812e00104800bc0,0x7c0033841180e705a08,0x700bc00230411182806c,0x850843c2282f0061407c,0x118500d4178030e07c2,0xe01c38230cc2a82f0ee0,0x6e00c381f0a02f80d05,0xe81fe11c0038d0a1c02d,0x7437000e811c208802c2,0xd0742b0500f40f800710,0x7408e104580b40f8002,0x2f0003c1d01d0d40f80,0x822f0008e1a4208811c,0xce10c500ac0f80047,0x2d03e001a4218c01a81f,0x2d06e001a4218a11c0,0x60840c8420cc14210321,0xc1120a172090321482b0,0xa017c07c018507e0fe3,0x140d81a20a0503487818,0xe1004014021c001f06c],#[0xf8c0518283b03580f804,0x83c0e0600b9060d20983,0x1f0503a05d82e03e0006,0xa42d0c0402983e068,0xe01038400c04022e03e,0x9070e80983f8c05182c1,0xd05c8200d03e0c0600b,0xf830142258383a0806c,0xe0e8281802e41982834,0x983e0681f0503a0600de,0x40f8460378383a0a07c1,0x40f83014225c03070801,0xe0e0f8281802e41d8283,0xd1120681d0503008582,0x180d81f08d8383a0a06c,0x80140d017a0a82096071,0xba340f83048225c03070,0x78020e10040310304180,0x838400b05282c1d426c4,0x3a44b07069140e912e01,0x503b41780234100283e0,0x38348a05024700c1c200,0x941b07071100a01d60f8,0x70710c0ed054681f0402,0xb819c6a0a8d03e0741b0,0x74681f0602e04010a0e0,0x700c1c20050620608381,0x28212258383a0808489,0xc1c1d050434178023410,0x3ec078383e8a05010b06,0x19c307f4151a07c12828,0x7f1a82a340f81d07c1c],#[0x1a07c120c05e82e0983a,0x5f803060ca1fc620d414,0x7f1a8283e0681f040300,0x707c180c017e00c1c328,0x42687811832030254170,0x53043060ca1f0760d41,0x7ec1c1f0570d8281802e,0x802e05380b070c61f070,0xd03c0cc18094340fa201,0x48d03e0c86d0d21460c1,0x2248d03e0c06c0d05c22,0x452248d03a0a07c08053,0x2e08036c143a06b14230,0x4c1fc600c0cc1f60e0f8,0x50d81d03036068890748,0xd060378218286b0e82b0,0x1d0708c1141f112c1c1,0xd8281b03405380b070d,0x12c1c1a4607e0f982874,0x287c81d040b08c1141f1,0x1a63008981c1ac0dc018,0xa305820c0f800290b440,0xc0a5032308383e0c06c0,0x20682f000d284b071605,0x24838c23e4600c03b206,0x603021362341681f004,0x7c010960e281dd18835,0xe300d5180761810d505a,0x8a06030505a07c010960,0x7e008e87434840115180,0x67c1c586003141681b0,0x224247c4081a0a7c0109],#[0x1ae0084b07118188c02,0x381aa060e7070571411,0xc0c505a0686b800670f,0x6e004603c094151d057,0x1e060280408fa0e0d22e,0xcf838907006c1f70008a,0x4848f81260b40f800800,0x60e08c301fa068e83888,0x960e0e82022034c1780,0x141f503e000ed1d0e116,0x1f4742d07c1c1a4308c4,0x1f000ce1e0620a08b801,0xb04305e001ac6c0cc168,0x41681f008341e07e0e11,0xf40f800290fe441b829,0x3e000a42d0c06c0a5052,0x307e001443c0d41422d0,0x82b03e00114360e06c0a,0x528191841c1f0608c0f9,0x141780074615840902e0,0xe0084b070e0608d918c1,0xc1d840b0c141681a10,0x23a46c8c505a06c183f7,0x4660dc0307118c202855,0x1d0607f40c1f03dc1c13,0x1d840903405281a08254,0x1702c91d236c1780503c,0x741582e08e01840950a,0x80441100284507d41b07,0x1d05b05c1c1f0602c44b,0xc06d05912c1c1d050310,0x88c0800b112e01094400],#[0x440080728281923a8943,0x5b802411002906e0090,0x8691482f004822004a0b,0x80234100281da0b01120,0xc0b7004822004a0a07b,0x16a0d838388805920869,0x104400802e8360e0e220,0x4207b802341002912e00,0x20867080b3068821d040,0xa1c1f0602407a1a07d10,0x18a1c1f0602e05083018,0x8c1821c1f0802e050838,0x687057160bc1421980d8,0x421830650f83e0320c0e,0xe0e687057140b814c07,0x702980c880630f836032,0x30603004b8050e102301,0xc481a0288140db0e0e83,0x6201881c0bc003a11261,0x20588301861c1f068370,0x380590281b61c1d0603,0x2103e2040c708a141d07,0x208103fc202302a0e830,0xa1a4a08e0518703e0d2,0x82821f0683f06183700c,0x6052821a450320588381,0x83f08030c2838900800b,0x2b870460e8381d036204,0x18143e1411c0f81b102c,0x4304943e0c11f01d06e0,0xc0a1f0a09006701816,0x287c2823c1883980e837],#[0x339412c0e603225c030,0xa1f4318140e603a0dc0,0xe506e00860a08a1751,0x11f01d06e018143e1412,0x8b81701f0023c4e85030,0x9d057100e6030734382b,0xc0b21824a1f06017814,0x6173801120e3438b0338,0x430321843a86c4082001,0x2864020017c008950e,0x68802c0c60560d80c3f7,0xc1cd0e0ae2820c0a5042,0x5a826052821f0601780,0xc02f02b06a1c15c5833,0x2b8c0670181660c1983e,0x8c3e0c02f01907073438,0x6504990e0670181660e1,0x25c4c87c3043b83605c0,0x810f84e18213c1b02e03,0x43a86d0c603a2244a870,0xa43044702e032244c88,0x10352238149207c1c1e1,0xc40912e1c8603e101102,0xc22852180f8401d03780,0x1c0bc408c20410e0303f,0x3102c38350a12301846e,0x46c06c10a086a100360,0xe1f07c0641f8450a05e2,0xae181d03780f841120d,0x82b882058706a0c1cb0e,0x2c40b0e0d4200b072c3,0x8e12023307e1c0bc408c],#[0x503a06c0c70860e1bc38,0x383b0a01f0188161c1d8,0xc282e87c1f0180b102c,0x7ac38268a0870181fe1,0x42688205870760c1f83e,0x2c40b0e0ec260560850,0xe1202330ae1c0bc408c,0x604207c0c7086141743e,0xd060340500da12a1c1d0,0xc1d040350500db05a1c1,0xa10c14358741f03105a1,0x118364383a100680a603,0x950e0e8341a82843301b,0x90950e0e8201a02806d0,0x680a60a2201a03a0c11,0x3e0d2282108d4383388,0x83b080541d0603e05187,0x59826062821a46038058,0x204237080541d070400,0x3fc23050810f8381d03,0x1b02d048928741810818,0x9603e0020038d0e240e0,0x7805084543a1d436c140,0x80ca1867141000ba0ec1,0x811f0350e0e8201b017,0x82d0e0e8300bc0d4383a,0x1882d0e0e8281c82c06d,0x980c0b3050da1d060178,0x83905a826062821d0603,0x40380580da122821d06,0x848340741805a12a1c1d,0x100a83f074180e016a12],#[0x9036121870741009046e,0xd050420601cf08c141d0,0x8381bc0c4943a082040f,0x200e88103104b8422a0e,0xb80f80812091c3818874,0xa1414097084541d0703,0x5e0211b870810e2301f,0x2e031021238422a0e835,0x541d05a0bc078705c0ce,0xd102c38350b80c287084,0xd08c06c10a086a130181,0xee03830c442330e1021,0x740c107e10204150741e,0xe01440f0808d8283a0c0,0x3a1540c212e110a83a0,0x1b21dc14a0e038244c87,0xd909e0b80c974122643e,0xe8290fc061109907e170,0xe61c1d05c06108151240,0x4708cc383a081182283,0x2204808cc17870810e83,0x7d43834880401f50e0d,0x4503e0401f50e0d22805,0x19c20921181f212a1c1a,0x910a1f10180e8370060a,0x1100e00b60bc02850721,0xa460821a4203e0789d07,0x21a440410580fb050821,0x2cc1420869148290488,0x2002d411090410d23020,0x104348a418824410d220,0xfdc3823074181001660c],#[0x304220587076140f8120,0x81803fc21850810f83e0,0x1905e10c28408691c10,0xc0c708070c283b0e11b,0x418681f0047491480438,0x60e2070707c228c03f04,0x184741f0824247c8c503,0xf0781c2a8540a212e819,0x43e108750bb050a9c003,0x392123e46281b05c1c20,0x2884608a0f83c069106,0x46c8c50360c2070707c2,0x646040e082541d0723a,0xf23980d0c1410f8391da,0x60360c2068707c2110a1,0x40d084541d0743a86d0c,0x7d82c410f83a1dc06860,0x11091c4308]]
set_option maxRecDepth 16000 in
def g255H11 := limbs80 #[#[0xc33c410338d2c2442040,0x10c000408108124a0031,0x2481ca00504800938105,0xc0040583081041044142,0x56448434061004011,0xd70010c200208244094,0xc4000042080280101288,0x142641015506005a013,0x1830c304919e0c02814c,0x480070431a834304400a,0x56865828c300e24a2000,0x80000114724444114805,0x4058528538a0d600000a,0x630000790708a1c88190,0x3106a8580000000d1022,0x265824a1647e88038000,0x8b030800093e206610d,0x435a000000024a374288,0xab09f0000000000039aa,0x75c00038c16bb790ebc2,0x45aa,0x71a30000671f8a0e1d8,0x17020d9c7f1332018c00,0xf082000000008cba9170,0x938e4d383c0ee8335905,0x24495860000000002a,0x401e22cfc939429504c0,0x21033a1a8000000049a2,0x9305ef06b000062ab0b,0x718b6,0x981bcb901587c0959a0a,0x48f82f28dce210000102],#[0xb22ad619ebad1000000a,0xf057e00000001867d120,0x1340000000e8800002c8,0xa45200000000000f0f28,0x5b8447692560000,0x5b7e4358750000000000,0xc8b2000327b39cfd227c,0x30b4035800000000000,0x34e5b0f7f1da000000,0x42a0ce4000efbae0,0xbf08700000001e316117,0x2c38b90000000122b90f,0x30d5a3800004027c4222,0x4313eb3e991a00007963,0x169aa8be000146688d,0xa3920000000484e7a5c0,0x3cfb000000000000000,0xb40cc07400,0xe3d5c70e0055002f2e60,0x1147e81103a80000000,0x6e701600000000000000,0xa0e600034c7800000019,0x34a1d510581fc0003dcc,0x815213400018a,0x31d68200000308800000,0xa897d345da7894d38000,0x115e525a00036e,0x1669ad15895300000,0x59150aab7767e0211d09,0x16886501b561418594ca,0x644d683ca1db4472072c,0xa0a277031a894892997f],#[0x7d84a70d59627a637ae5,0xd212438e4639960206ae,0x3b87bd263486a8d5915d,0x328f421ca5092000050,0x29d6e2dc00074a1d37f4,0x9560890860dabbc8c6,0x76f8360000041642e000,0x322000342c9a0c00000,0xe6010b887046e10b8000,0x6504b88f2b26e0000c4,0x7041870b02f89c03b17e,0x28c823640002081e8a9,0x59128f01d991bf80f000,0x72b20003474000083ad5,0x58000000135704595052,0x377c510000830e448800,0xc8f80000001a,0xb287462f870c9cd8e162,0x6fb800020ac000261,0xb3a00000a18e22218c60,0xf24f70000f21c0000000,0x84387a48f8a860277b50,0xb06ef5cb06b800070c59,0x5c8d5ac1c00018977116,0xc96000002ce8461e2,0x5d05578cf795a00000,0x43138a055b5e4cc14099,0x6ff061e1117b00801bcc,0xc286c4304278cb3e21b9,0xc58a3112115cc100e49b,0x300c56b86d0001467c4a,0xd02b696a13900000],#[0xd00000001c2b346970c2,0x19561700000001e0db47,0xc0000313ff9118,0xa0000b248e54ac7f294a,0x7d8813845301a00008c,0x11,0x83dc0003855e133,0x785ad08000baa061b800,0x181c0000c,0x86d7a0001012dcb5d15f,0x2478a87a6290000242,0x1c16ee3c000000000,0xf00000000444ad0869f5,0x6d9c9080000001a5a1cb,0x51d20000414800080630,0xb49ff81a647a400059e5,0x5d9efb599224360002aa,0x593d61f583b0000a9318,0x90000000000000000000,0x53d4e9c957000188b0cf,0x719000000004a020,0x79fcc28496304a0418a,0xfab6a8c90001c4c000,0x183537004f3d08492dda,0x61ce119b06bca854196,0x4f3021988c9216443c00,0x1682108e000030fdd,0x805dc0f1f7e3909f0fb,0x28a60001525fd1,0xd3e7a687661651f22a80,0x181ee17e0001b0f0000,0xbc18a5d39a000000],#[0x540961dc2ea19bb00000,0x71581000000000000000,0x79a5b022000244,0x130b1c6d0000907e0,0xc1c2ad902c3d510180e7,0x19d8bdd55800006544c1,0xe01200000002114587ea,0x41195404277ad00b895b,0x7bc000553b2056483ae1,0xd4540000207e0d800014,0xc80001afb05aa6b3d870,0x2c5780000000223e08,0x7090004a101313252de0,0x172b9e698000,0x5dc000000043ba000000,0x40b043e504a99700001a,0x494d0000e74904d9425,0xb19400,0x920c0003079800091cc0,0x641c,0x6a400000000000000000,0x1017800000002,0x80000000814400079b3,0x5a848d511dd97523f0c8,0x405a62ef82399b400009,0xe2cc8b02720a0000609e,0x1280003c5a000000000a,0xa065b170887481f00008,0xa80000068f4e764ccd6e,0x6e8cf371b00000665ea1,0xf1dda800aab99ccd08d6,0xef071838ac5d00004a23],#[0x7ec00078bcf806208fcc,0xc6346d35025c3704,0x71b902e2c8bca1bfd85,0xe4279df0001a7e000,0xbb4c010000000081280,0xd800072d244e907ee189,0x38c0399c42f2000380,0x8309e1f1114144200000,0xc42a00010c8588d,0x36f0c5c9bd0253925800,0x3426289600006,0x413b000070e000071d5,0x34690900000000000000,0x1c050000000060a82,0xd36e80000003893,0x86800000001405800,0x63b904d800020d900000,0x6804d70000,0x68251100000000000,0x1c3874345c2b01160,0x8000b07400018931a09,0x117395c0cb,0x4bb1839400049d100000,0x85c17400010ea019b,0x83400000000000e4a800,0xd3e00002208318500012,0x212f000000000000000,0x224000089801ade89000,0x314806f80000000043eb,0x3044e94000000006c8a,0x0,0x85d5850800081de0],#[0xcd433f31da102ebf9934,0x123b8000e3c8000390,0x1c00e8f643fa0,0x1430000341f1949,0x64e22f25d30000000000,0x510d42d785399eb00008,0xb6205d85f61bd4e3043c,0x75800025d9fa62719c05,0xe1e10880000000012f5f,0xa59ed00000003e2d8000,0xe6062000090d215a7eb,0xe15fe105104d13a1,0x34981f833e02000d69e3,0x555e510000938800010c,0xc07ac1c80000000f2cd1,0x713c7831e42a6b88000,0x24410e5864b98fa51400,0x4a5fe333802f8e243f3c,0x58890000453309a9495,0x3067147b1162000000,0x31d8622a47fd16c73c00,0x7128f28991e90ff49ec]]
set_option maxRecDepth 16000 in
def g255D12 := limbs80 #[#[0x50521d7d755cf5f5d571,0x487fd5c521ff561487fd,0xbfd84487fb5c921fed62,0x61921f7d75486ffe1121,0x486ff61d21bff86486ff,0xbff82587fd5c561bff87,0x61d61efd76587df5d561,0x4cb7f5d971bff87586ff,0xfdd634cbf750d32fed72,0xe1132bfd844cbf75cd32,0x4caff61932f7d754caff,0xbff874caff61d32bff86,0x5c942fed6250affe0542,0x50bdf5d542bff8350bfb,0xbfd8750affe1942bfd86,0x5c962bff8158affe1d42,0x58bbf59162bff8358bfb,0xefd7658bdf5d562bff84,0xe0572bff8758aff61d62,0x5cb7f5d172bff835caff,0xbff865cb7f5d972bff84,0x5d563fdd7358effe0963,0x58eff61d63efd7658fdf,0xbff865ceffe0973bff87,0x60d75f7d825d7df60575,0x487ff59121f7d865d7df,0xffd76487ff61121ffd74,0x50961ffd87487ff61921,0x587ff60961ffd72587ff,0xffd625c7ff50971ffd87,0x5d932ffd744cbff59132,0x50bff58d42ffd8150bff],#[0xffd7650bff60d42ffd73,0x60562ffd8750bff61942,0x58bff60d62ffd7358bff,0xffd8758bff61162ffd74,0x60d72ffd635cbff60572,0x3ff61972ffd845cbff,0x1fa0d705882180b602b0,0xfa87643521790ae84b4,0x859e2ae141899c482225,0xc1c80de46c433718b0be,0xa088e42b2050fa479a3a,0x4228693d898c4a024211,0x924c285f82e91660aee5,0x73c3839b70d5868b3301,0xa030fcc7c03ca9de4eba,0x88c8453a2190ca849416,0x2a6112bc93d48e24011c,0x80a9553528fd41e9da4d,0xe8ae996f6b55592abd55,0xa28cda64db199880c0b5,0x7293875bdadb36bf3525,0x1ef8f51790bbd9d82e82,0x826088218001c47f5beb,0x182416e0007138360b81,0x804060710088400ae0b8,0x8301c402e0a60f8320b,0x1c080e0d02983e0b01e0,0x601070f8360a0a407800,0x20f07120d82983e0a83,0x7120f82801e0d8287d8,0xc02e0a60f8320b01e01,0x71383e0c82e001a0a],#[0x128382688e0b01a241f6,0x8340a20d82c068960107,0x71383e0a836001a0a0d,0xf8281f60d82c0608601,0x1c080f8360a83e001a0a,0xe001d0b82e060d40d800,0x9a2380024071183e0a81,0xd6000941c343582e060,0xb82e0780025071182e06,0xb81a0f8007428340808,0x9182e06086000941c36,0x200e01e0d82c080fe002,0xd01e00208882c0780082,0x82360d82c07800822a0,0x2e001a0a0340882c0780,0x260b01e00208d83e0c8,0xa02c088340780082360d,0xe00208d83e0a836001a0,0x2e000f0682e0d0260b01,0x43e0f836000c21c2e0d8,0xe48360c60f8440b8021,0x3c0f8318360302e01872,0x1a0f8014036000c08220,0x503c0643088e0d02a1d0,0xc01783c0b01e1180214,0x783e11802140c0c0e836,0x38540b01a0f8061c581,0xe018703038420f83005e,0x2e0084054281780e1483,0x82e022360187024560f8,0xb8003620880f8360f007,0xe164078720b80054400],#[0x81783a0b84600150d80e,0x643688e0b01a1d800244,0x8085501e0187024403c0,0xb018258460105140f60b,0xf80054303e0d8162360,0x60b8003e870a05e0b842,0x1918360b01e00208b83,0xe38420f82580a0b8061d,0x24381780e1482e018703,0x3e360a0fe0301e01870,0x1e001d0a05e0b8460085,0x82e0703600208b83e0a8,0x82360b0260703600208d,0x600208d82c0981e00090,0x1e000f0742e0b0260703,0x62e0d82a07800862e0b8,0x620864360b81a0d8008,0x60a81822190c0760d82e,0x4e0d82e0617064381b83,0x502382e0609064303c0,0x88322501e00828d30714,0xb8020e3a41c51000e82,0xf81a12400420a60d01a,0x91183e0c0c02e8920b80,0x420c4002982c078041c8,0xd83583e0a836003a068,0x60f82182a258007c1a10,0x3183a0b032078041c50a,0xa078002507120c4340d2,0x1e001d120d23e0fc3582,0x1d0e288360a60f828768,0xd08100902182e078008a],#[0x2042300c60c82a078041,0x168d83782a0704600854,0x20c05c068920b800d307,0x2c07800e820944003a0b,0x8908239001082d0260c8,0xc21c502d82c0901e00,0x983e0d0182e0a2243060,0x380c23d02a0d01e00871,0xc078021c58390c01683a,0x240858410c0178340a83,0x18320b224306000c21c5,0x2c078061c891583e0d0,0x8503050303003d0c215,0x7018aa0e837838798460,0x3f836021c20f8061c0c1,0x8b9802101513018ba108,0x248715018340a60f82,0x4a40858410d81782c078,0xe02d83e0a2e60084054,0x301a0b8061c338246406,0x1514108b80f2420de0,0x62a83a0c60e1e20b846,0x8fc0960a156018708c44,0xa0218360b8021c1f120f,0x82c068360020902983e0,0x982e000f8824c3e0e209,0x18703e60a61002d8320,0xba1083c0c60d80a0a29e,0x2582a158061c2315018,0x3e0f0363f]]
set_option maxRecDepth 16000 in
def g255H12 := limbs80 #[#[0x840ce200002044003050,0x934014f0631801c76c20,0x8000500100008500100,0x101031422c40c01c3185,0x11070005c02050040011,0x18c1c23c00c09005c454,0x426150d1000050088004,0x1c02a4866f440091584,0x432110c31c028530114,0xbe51244001205104104,0x21874eb0230500490020,0x2143aec266e50d2153d8,0x7a438691034920f00016,0x8240000000000526bd6,0x1c9ba7000024c0000000,0xf44f20001c049c2fa2a1,0xd8b91575a71a6b6914b0,0xd205680000431191f958,0xe20418e5a2204443c187,0x3144b6e64,0x242b000000063a800,0x80c66629b70d46cf8069,0x2d8d0000000c54d959d,0xf4efda2b399c3000,0xb59800050dc000000,0x9aba2ac4d0001f22e664,0x9b43ed10710a8cce4ca5,0x964c00088280008048d1,0x89b000346e06934ed,0x195c1000384131272db0,0x58fe25b723a11388d332,0xd7d85012ae81ec59f005],#[0x69925791314a7819faad,0x9e075923a06d44c3a4a9,0xc4b812b5aa554adaf824,0x5cc0000001802f67a06a,0x6184295b2ad37c0002,0x716000000bba08410b00,0xe0fc000d19,0x3c78fabc5c4d5bc,0x4e5ae26cb6ac00000000,0xb92f18e1474000c538db,0x1d1bc36a880e14507a,0xfb458656f49366249a10,0x9d2a705b420442b27262,0x8a300025be491a00d962,0xd60002808629d59b9e5b,0x40c5b3f1bf7d104,0x95d615744a101f301c00,0xf260000b650000,0x2758883a741e0001add0,0x9cf98000000d0f8e4840,0xa290002156a494000006,0xad00000000003e380001,0x8000186d305000000004,0x15fd991d1a15c021695b,0x31c875a6f588d0298000,0x2360da4f90c50003f9b7,0xb00332ca142000000061,0x3c9c3386401b4d,0xc1135dc5600019b7e118,0x7d2865312372ba5f3938,0x16aa08e825edbce4f2ce,0x33a634e6e6b0002cdb],#[0x4ae000062e80000,0x68fcce28150fa5000000,0xcdde5538cf007244a553,0x290000b26c68cd9656c6,0x1000000016ecd456142f,0xcccb9085c54000c18257,0x343b0001c880002ed0,0x8a2ce000124f0,0x92f68cd1112cf800,0x9469c5e8c9ecd6976c94,0xcc8dae400052d8,0x5000000050eb2b780900,0x40f0000fde8cfd000361,0x242f000000016b0000,0x306c9a2e067b8740000,0x14320000000021000000,0x4d072933ba0003586861,0x79f61d0e8303ad090001,0x56cfc000b86400062651,0x7ec800000004af544740,0x25b4830002590000105d,0xa48d99bec00001e7474b,0x25470000000000000076,0x9148000f3c5085000,0x25ec3800000000000000,0x8ad0547e22404ceb533c,0xf1530736cd800036bfb2,0x31caf6159b3f02e894,0x38000000257c4c940000,0x4000f41000060d297228,0xad2518c0008ad447df0e,0x7821f1c3613b0ca8b354],#[0xed144acb3d560080e2d,0x73d2c2352a8e16d65c00,0xe04d6d40850112,0xd1e4e340f105617d1ae0,0x3ed3a100522f32ceda8e,0xf1ac0000000000a83,0xd880c40000002d0dc164,0x165527e99d0003c,0x36480000040000e2fc00,0xebf40002462a58,0x2ce344e80000,0x316431dc577f493dc500,0xd512472ad8d958714667,0x43170800076549356403,0x900038c2205c96aa9501,0x85e000226a0000c2,0x4d39155cb95c60002c35,0xe52c92c0001da86,0x80004524970d22f1b600,0xc572d588cb1abd027,0xf379cfc4b16eb45bb2f0,0xd9249347c24400000004,0xa4fc00035d16cc000172,0x23d9820000d6e6e5d938,0x10ab85ea730da4eaa3c,0xc00052df07653784c000,0x998a2c2db5a2a6d80d3d,0xfafb2c000c62e63b0002,0x68e5400025b246f509e8,0x828969dabbc43091,0x60fede54f79410003a8e,0xa800065850b3c6c14666],#[0xc000c4088fb61c3e2020,0x7ac0000000701a871b53,0x1302b982c99bc000ca83,0x70002d1e44b400001713,0xa0ce08c000312,0x9b80003060000615fb19,0xecab20000968e5688898,0xc64d578000d1fc00095,0x5810003d5f0000411000,0xc3d71f8c695880000001,0xf22a555bc9f0,0x3694f99a2d412fc02800,0x2899c8c4cf4e582c58a0,0x4ef0f0800056980004,0x1117c0ba265341c00000,0xc7279300000000000,0xd1e84e98f000000093b8,0x3c5550b40,0x23fcc530001e45554800,0x30ca7631c9d0e3780f,0x80474188101a1140000,0x8dc388f344ff21d0e002,0xdb2bab011a22d014835f,0x2c6d49800083c2,0xd4dce1e72e00]]
def g255D13 := limbs80 #[#[0x2ffae3ff587fe90f7d75,0x63ffae5ff58bfea17fd3,0x91422801ff5dbfeb9ffd,0xdad44474f634eaca1667,0x38708c1a0b030383a003,0x70e1483c1a0a03800,0xc00200e18340682c0c25,0xd050f00e000e220d0581,0x3c280a038043880b01e0,0xf0501c22000a1c31018,0x83416020701c021c406e,0xc1e82c0c250007101f,0x581e0b03094001c407,0x1058182a010e090c2]]
def g255H13 := limbs80 #[#[0x40001338700011042221,0x2360000000022050041,0xd4500,0xe3d000000000000,0x92eabe0,0x83b00000000,0xe5e000daf00074d402,0xfa10000000000,0xa1600000,0x9b0000003d100082c000,0xb4700014e0000000006,0x81c00000000035aa0800,0xb00000000000000000,0x7510000000000,0x21000e24000c2600000,0x2cc,0x3454f320007cbecf0000,0xa17000358000000f2aa5,0x61000000000000000000,0xd000000f9800063a8b83,0x70fe83bae8d,0x52000000000704000000,0x89e0000000000000005,0x3300000053c00000000,0x713,0x3d09db0000f2b00015f0,0x728911000f0573f34,0x12900b422000000000,0x9946000b255b60002070,0x844000000000f3,0x85db56000000000,0x3a20000],#[0x56000a000dc700000000,0xb1a748000000000,0xc3e0000,0x55b00000010e8c400,0x1f000000000000e42000,0xb54a000d8fe9c840d415,0x6c100056400000000071,0x4b000000306000000a59,0xf438a5c25089752d0004,0xe0c000000963d35710a2,0x23512000000319000549,0x4434000000b620000005,0x3d238c00000000000098,0x5e1000000000000,0x51de30a55000920f0d0,0xf89937018ed014c00000,0xcc5131,0xb57b034010008140000,0xb4f227d1500000000,0x41e00000008a000,0x7db0]]
def g255D14 (j : Nat) := if j=0 then 0x41c140c2800387ff else 0
def g255H14 := limbs80 #[#[0x40000f2000000000000c,0x28800005bf1c00460049,0xc0800004800000003100,0x940058306000000000aa,0x3ec00f480000]]
def g255L : Nat → Packing
  | 8 => (3,6,8,0,0,7,0,g255D8)
  | 9 => (112,5,8,0,0,13,0,g255D9)
  | 10 => (560,4,8,0,0,15,0,g255D10)
  | 11 => (459,3,8,0,0,16,0,g255D11)
  | 12 => (101,2,8,0,0,13,0,g255D12)
  | 13 => (11,1,8,0,0,10,0,g255D13)
  | 14 => (1,0,8,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupWord 1 5 0 6 2 0 g255H9
  | 10 => lookupWord 38 191 7 12 7 1 g255H10
  | 11 => lookupWord 180 1069 6 15 10 1 g255H11
  | 12 => lookupWord 147 809 6 14 9 1 g255H12
  | 13 => lookupWord 33 337 4 12 7 1 g255H13
  | 14 => lookupWord 3 41 2 9 4 1 g255H14
  | _ => fun _ => none
def g255 : Forest := ⟨255,14,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_0 : block g255 8 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_1 : block g255 8 1 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B8 : block g255 8 0 3=true := (@block_merge g255 8 0 1 2 g255P8_0 g255P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_0 : block g255 9 0 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_96 : block g255 9 96 4=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_100 : block g255 9 100 12=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B9 : block g255 9 0 112=true := (@block_merge g255 9 0 96 16 g255P9_0 (@block_merge g255 9 96 4 12 g255P9_96 g255P9_100))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_0 : block g255 10 0 41=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_41 : block g255 10 41 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_137 : block g255 10 137 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_233 : block g255 10 233 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_329 : block g255 10 329 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_425 : block g255 10 425 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_521 : block g255 10 521 2=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_523 : block g255 10 523 33=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_556 : block g255 10 556 4=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B10 : block g255 10 0 560=true := (@block_merge g255 10 0 329 231 (@block_merge g255 10 0 137 192 (@block_merge g255 10 0 41 96 g255P10_0 g255P10_41) (@block_merge g255 10 137 96 96 g255P10_137 g255P10_233)) (@block_merge g255 10 329 192 39 (@block_merge g255 10 329 96 96 g255P10_329 g255P10_425) (@block_merge g255 10 521 2 37 g255P10_521 (@block_merge g255 10 523 33 4 g255P10_523 g255P10_556))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_0 : block g255 11 0 9=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_9 : block g255 11 9 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_105 : block g255 11 105 77=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_182 : block g255 11 182 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_278 : block g255 11 278 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_374 : block g255 11 374 73=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_447 : block g255 11 447 12=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B11 : block g255 11 0 459=true := (@block_merge g255 11 0 182 277 (@block_merge g255 11 0 9 173 g255P11_0 (@block_merge g255 11 9 96 77 g255P11_9 g255P11_105)) (@block_merge g255 11 182 192 85 (@block_merge g255 11 182 96 96 g255P11_182 g255P11_278) (@block_merge g255 11 374 73 12 g255P11_374 g255P11_447)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_2 : block g255 12 2 66=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_68 : block g255 12 68 33=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 101=true := (@block_merge g255 12 0 2 99 g255P12_0 (@block_merge g255 12 2 66 33 g255P12_2 g255P12_68))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_0 : block g255 13 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_1 : block g255 13 1 10=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B13 : block g255 13 0 11=true := (@block_merge g255 13 0 1 10 g255P13_0 g255P13_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P14_0 : block g255 14 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B14 : block g255 14 0 1=true := g255P14_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255T : checkedTables g255 14 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g255 0 0 0 = true)
  · exact (rfl : block g255 1 0 0 = true)
  · exact (rfl : block g255 2 0 0 = true)
  · exact (rfl : block g255 3 0 0 = true)
  · exact (rfl : block g255 4 0 0 = true)
  · exact (rfl : block g255 5 0 0 = true)
  · exact (rfl : block g255 6 0 0 = true)
  · exact (rfl : block g255 7 0 0 = true)
  · exact g255B8
  · exact g255B9
  · exact g255B10
  · exact g255B11
  · exact g255B12
  · exact g255B13
  · exact g255B14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255G : graphValid g255 (boundsBefore K254) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 14 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=14) (i:=0) (before_sound K254 V254) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_52622

open PEqualNP.Outside.L_meta_52622 in
theorem PEqualNP.Outside.L_meta_52622 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
