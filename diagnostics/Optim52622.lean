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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem six_cost_binary : ∀ (d : Fin 4) (a b : SixBits),
    sixCost (applySix d a b) ≤ sixCost a + sixCost b := by decide +kernel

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
def g85H4 (j : Nat) := if j=0 then 0x38 else 0
def g85D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g85H5 := limbs80 #[#[0xc960000b800046c2004,0x9610]]
def g85D6 (j : Nat) := if j=0 then 0x3904f else 0
def g85H6 (j : Nat) := if j=0 then 0x1c00000083400080112a else 0
def g85L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g85D3)
  | 4 => (3,2,2,0,0,5,0,g85D4)
  | 5 => (1,1,2,0,0,0,0,g85D5)
  | 6 => (1,0,2,0,0,0,0,g85D6)
  | _ => emptyPacking
def g85I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupShort 1 2 0 3 1 0 g85H4
  | 5 => lookupShort 2 13 3 7 2 3 g85H5
  | 6 => lookupShort 1 11 0 7 0 5 g85H6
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
def g47H6 := limbs80 #[#[0x3000000140,0x1d000000022000000]]
def g47L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g47D4)
  | 5 => (3,1,3,0,0,5,0,g47D5)
  | 6 => (1,0,3,0,0,0,0,g47D6)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g47H5
  | 6 => lookupShort 1 43 0 5 2 1 g47H6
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
def g143D5 := limbs80 #[#[0x3527f7bbf6f4050110,0x5f405d50654155045435,0x66ad0941001546b525d4,0xc08024050462b13e3bb,0x4040201642000001201]]
def g143H5 := limbs80 #[#[0xe00021240,0x8800000]]
def g143D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x3140cc503]]
def g143H6 := limbs80 #[#[0xd193c3d786044942820a,0x89900008541d4a14047]]
def g143D7 (j : Nat) := if j=0 then 0x1605f else 0
def g143H7 := limbs80 #[#[0x8450000880002a00003,0xc84ac00e6d0,0x8e10000060]]
def g143L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g143D4)
  | 5 => (10,2,3,262147,34,7,1030,g143D5)
  | 6 => (3,1,3,0,0,6,0,g143D6)
  | 7 => (1,0,3,0,0,0,0,g143D7)
  | _ => emptyPacking
def g143I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 19 0 6 2 2 g143H5
  | 6 => lookupShort 4 19 4 8 4 2 g143H6
  | 7 => lookupShort 3 31 2 7 2 3 g143H7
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
def g174H5 (j : Nat) := if j=0 then 0x2 else 0
def g174D6 (j : Nat) := if j=0 then 0x232a8bf else 0
def g174H6 (j : Nat) := if j=0 then 0x1 else 0
def g174L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g174D4)
  | 5 => (1,1,3,0,0,0,0,g174D5)
  | 6 => (1,0,3,0,0,0,0,g174D6)
  | _ => emptyPacking
def g174I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g174H5
  | 6 => lookupShort 1 2 0 2 0 0 g174H6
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
def g213D5 := limbs80 #[#[0x4c9104c5204412148110,0x8f8763790f5953244160,0x8a18374da64ad4c4a99f,0x707802b0d1726284c54c,0x383398482f3c36633458,0x91090200940c00549040,0x87103003a020810c02e,0xfc8ce623007b8]]
def g213D6 := limbs80 #[#[0xd4910549104c91048110,0x624484fefcf8dfdebf9f,0x163c6c705955a989532a,0x3b1cd53b2c0e54cca18,0xda5947d6957413525160,0xa1210270610ccc2d2d2b,0xea0e4c542834e073081f,0x5365094010a01980291,0x947a085f0895fe011ca,0x1e9820e210ef21]]
def g213H6 := limbs80 #[#[0x41,0x9e11a7000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xc0400,0x9e7000000,0x0,0x0,0x0,0x0,0xc0000,0xdf5000000000000000,0x807000df10000000000,0x0,0x710000009c6000000000,0x3264,0x9f0460c1000,0x0,0x4050000000000,0x0,0x11000000000000000000,0x650000000e0000c,0x9a600000,0x647000000000808,0x4150000,0x0,0x403],#[0x0,0x80640100000047000,0xde5b27000000000,0x4610000000000000,0x0,0x0,0x757c80000000,0x9e00c000000000000,0x402000000,0x0,0x34600]]
def g213D7 := limbs80 #[#[0x7f52442faa4887e48110,0x3015007f54910fe99221,0x94301030ba6694235a3f,0xa5011a6690a20e30ba66,0x38da6690a3c8a142a70,0x4]]
def g213H7 := limbs80 #[#[0x1c31549311689200d,0xc21e72300b8220e38000,0x10900000006c88001007,0x1a120580010474f1000,0x6a0009a2000000000000,0x23050f106843960,0x6c0011c2cc480280c20,0x4292080020c4000438c,0x8000012d4900c2052002,0x180b0002022006000811,0x301f792000403601005,0x460008f090a400181100,0xd4000102600000020573,0x4063c0912890e60004,0x561c]]
def g213D8 (j : Nat) := if j=0 then 0x2d2720806fd10 else 0
def g213H8 := limbs80 #[#[0x10403,0xc49c00000000210c0,0x888000500000,0x40400003210000000,0xc0000000000000000000,0x82,0xc00c4620b820300000b4,0x80000324000000000006,0xc0]]
def g213D9 (j : Nat) := if j=0 then 0x219080bf else 0
def g213H9 := limbs80 #[#[0xe10900000c600225808,0x1da5e0aa3c0600000000]]
def g213L : Nat → Packing
  | 5 => (9,4,4,327684,50,7,1039,g213D5)
  | 6 => (12,3,4,458756,50,8,1043,g213D6)
  | 7 => (5,2,4,0,0,8,0,g213D7)
  | 8 => (1,1,4,0,0,0,0,g213D8)
  | 9 => (1,0,4,0,0,0,0,g213D9)
  | _ => emptyPacking
def g213I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 8 293 1 12 4 6 g213H6
  | 7 => lookupShort 14 83 4 13 4 7 g213H7
  | 8 => lookupShort 4 67 2 10 3 5 g213H8
  | 9 => lookupShort 2 17 2 9 0 7 g213H9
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
def g63H6 (j : Nat) := if j=0 then 0x0 else 0
def g63D7 := limbs80 #[#[0xdb7af942208413148050,0x54b081b212b1bffdebfb,0x9aa89a9896b2d6b2c9a8,0x41000aa12ba8ca98cba8,0x4cbbbad9b83745e46392,0xc01c8060b0c68e402848,0x5311a180887820104462,0x817704c9033e01201f12,0x34dc10f8b094b021fc44,0xbf3091d80d60]]
def g63H7 := limbs80 #[#[0x18006a00001804400035,0x0,0x40000000000000000000,0x82c]]
def g63D8 := limbs80 #[#[0x3282a02844090420887f,0x22f8cca47042200098a4,0xc08509700711449d55,0x700a400e6984082a319e,0x4074041f3a60e1e1495,0xd4e12df88099db00c7a8,0x5]]
def g63H8 := limbs80 #[#[0x3042800623121981ca18,0xc2e8b0ee24300,0x9500216d840e10009621,0x453230127]]
def g63D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g63H9 := limbs80 #[#[0x138600000004a01,0x24c00000040400,0x218000000384,0x1a13044800c6000,0x6980104039380282000,0x2232e425b8030e0,0x800800000000a0002140,0x482000000000074]]
def g63L : Nat → Packing
  | 5 => (1,4,5,0,0,0,0,g63D5)
  | 6 => (4,3,5,0,0,6,0,g63D6)
  | 7 => (12,2,5,393222,51,8,1045,g63D7)
  | 8 => (9,1,5,65537,0,8,1044,g63D8)
  | 9 => (1,0,5,0,0,0,0,g63D9)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 2 0 2 0 0 g63H6
  | 7 => lookupShort 1 37 0 7 2 3 g63H7
  | 8 => lookupShort 5 29 3 9 4 3 g63H8
  | 9 => lookupShort 6 67 3 9 4 3 g63H9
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
def g95D6 := limbs80 #[#[0x99520595205412050120,0xabf2fd495054950d5120,0x13548d5087ebd5deed5f,0x24d50c550e548e5480dd,0x15d32dc2a5c1adc125c,0xd3730aa26221b148f878,0x104730a0832485c7843b,0x8083410098c11802800e,0x36836433415a080001]]
def g95H6 (j : Nat) := if j=0 then 0x803a022413 else 0
def g95D7 := limbs80 #[#[0x9403fffb7eff5054120,0x5524d941650d90164254,0x653d50d54058a3625d49,0x82800f627589d527994d,0xac9428a3e1b8ba4c1e89,0x39c430f1e87bf1d0d961,0xc0fa928a046010b22aa6,0xc40c9015b9004ac80c25,0x416f0092a00a88239810,0x5f048e010fb8067c0234,0x5b119e037920a]]
def g95H7 := limbs80 #[#[0x21000006dc4002,0x9480001079280000,0x14000000002000000000,0x60c0000000000000000,0x60504a3d980000000,0x36a0000000000,0x5464c0,0x4980000ca80,0x10b00,0x44a9e97aa036580000,0x8500000000000108]]
def g95D8 := limbs80 #[#[0xc79aa407fd43faa1fd20,0x98d13568298d131ea414,0x1ad046]]
def g95H8 := limbs80 #[#[0x37280000001da3232,0x4011c0001e2101709898,0x9af6a02d87832,0x27012028210103c00840,0x2403800c2a2fd052ec0e,0x3298c006002]]
def g95D9 (j : Nat) := if j=0 then 0x1542317f else 0
def g95H9 := limbs80 #[#[0x149200000000004000,0x628000000015000,0x31000000000000000008,0xd80]]
def g95L : Nat → Packing
  | 5 => (2,4,4,0,0,3,0,g95D5)
  | 6 => (12,3,4,458759,51,8,1036,g95D6)
  | 7 => (17,2,4,262147,34,9,1040,g95D7)
  | 8 => (3,1,4,0,0,7,0,g95D8)
  | 9 => (1,0,4,0,0,0,0,g95D9)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 11 0 5 1 2 g95H6
  | 7 => lookupShort 6 97 3 9 4 3 g95H7
  | 8 => lookupShort 8 41 4 10 5 3 g95H8
  | 9 => lookupShort 2 37 0 7 2 3 g95H9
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
def g159D6 := limbs80 #[#[0x50910549424406550910,0x44152541105095044265,0x509404836454910d8950,0x50120549404815150120,0x48152541205455048351,0xd5150483515412058550,0x595205d9544837154120,0x48176d45205c35148370,0xd935448170d5120ddb51,0x58351d8b5154172d4550,0xafabbade8f9fa3e8bd62,0xe6b8edeb5acef2ebeada,0x82ca7fabdaf2fcaeab9e,0x76c8c72c8c5aea98aa89,0x70946ec8f3b04f5ee8c,0x48e921b0b74ec960f011,0x92a81330857ec849aa43,0xa28482b0462b04223060,0x4304e9aa4e9aa4ba284a,0x1701462e539aa509aa4d,0x3701a1701852e5913015,0x5e2a910762a0d8481200,0x8cb556a852c89401ccd6,0x7a913795c5206f473361,0x20023b0d165f1981b55,0x507b1ac36363a081d460,0x4080268b0022c339385a,0x4020121684800b050242,0x6e846013611ae030080,0xc8690d5840316100da08,0x46db0a6c207a109d0800,0x6db035023fb448dc04ac],#[0x1602c0401fa1a8100be8,0x6036c0b0]]
def g159H6 (j : Nat) := if j=0 then 0x384d1020000000 else 0
set_option maxRecDepth 16000 in
def g159D7 := limbs80 #[#[0x54110509104851019510,0x59510589105491054510,0x5012019520d891099510,0x58520551205452054120,0xd5120d45209952059520,0x5495054550d9120d8520,0xd4550d41505895058550,0xd4551d8950d8550d4950,0xd4b5058b5058750d8151,0xbebf3f9ecee6f2f58351,0xfefb7bafcfdfefd7dbbd,0xefefeff5f7f577fbddad,0x8b0ee638573004b901f,0xa1ae250573520a91935,0x38aa418773841ba2005d,0x46e42376211bb202ed88,0x2ea49174249ba0c9dc02,0xa459172209b90e45c802,0x86577232aa918e594baa,0x63b6431cb2191d50c8aa,0x1176492b8247dccd4ee8,0x376388bb1cb994e5aca7,0x764d6b2a6cd9134ae099,0x40dba209dc1022eaa91,0x449ba20cdd1060e883b7,0xa2a93445d1122ec8a570,0x8b93a7dcd83ee6b25726,0xb238bd9178ee0ba7705c,0x24645d1e36e8c9574717,0x4885c1f22e501374896b,0x98dc83c2e41e1420c9b9,0xf994278ca159520aea10],#[0xd44bc2a25bf64164aa0a,0xc4cc2c266351330a8998,0x12a6e66dd6136fa89b8d,0xf56ec92976494ba2585c,0x56e2829714d43a9ef594,0x2a4dbf625a4a92ca5c51,0xe4ec952754b936fd89b9,0x523d72915b948f58a452,0x7805c0410290110007ee,0x80e40cc0b40a30980880,0x16d15714513111c10a0f,0xf21db1d21c91b0198185,0x426525723f2272152031,0x2fc2e52cf2c22b929e28,0x7935d34c33632031730e,0x53e83d03bb3a73963873,0x48246544d43541a4063f,0x14f44d94c44b24a9498,0x75a258556454652d5175,0x6466366236065ea5d65b,0xec6d46c66b069467865d,0x277976f75773e72770b6,0x82d8167fd7e37cc7ad79,0xc58b089988587085783e,0x9c26213060ec0118d78,0x800540a208070fe40ae5,0x64041042e200a1c11412,0xc447c5618422a3a00b82,0x268a0c022325632446a5,0x2365440d45812dc36027,0xebc0c83ac4883ac48966,0x2202332233223d9b826a],#[0xda5438bfb241d1a445e0,0x49e0c4bc643cd18a7842,0x79a0827b889b1c21cf08,0xc12804023e22440f3e24,0x90319f0467c11ead0acd,0x4d9fb148b61117903197,0x12380803de0019332cc6,0x2400804f823a7c04b4f2,0x5e504c93842a790929e4,0xc12532122f012e115845,0x6050e8646e02b66026a7,0x92be4883ac4893f62913,0x8c02b84209e49003ea0c,0x48e029e1c08b670243e0,0x551423f0c6d5c31d3c8,0xf733ca8a37fea44511f,0x192bd18afef82930e31,0xde80eba3147a259933f3,0x5535cf4403bf089d11d8,0xf2263a48b7ad435d35d4,0xf32207c91320fbd2a45c,0xa48880c79131d7f898c4,0x2635cf3a48bb7b011557,0x7f90f79a8891f9131e72,0x439b96a2ec5f5112e849,0x4a754322c6c7bc886a3c,0xa91574c]]
def g159H7 := limbs80 #[#[0x700fe0a9a00419241000,0xa000000000028488fe2,0xb800000408800000000,0x8006828000000000006,0x600040e00020,0x100060d423,0x64a00060a0000000000,0x700008600040da8500,0xb000000000000000000,0x48d68364b0006,0x44c80000000,0x4800000000000402000,0x4e0400000000000f08ec,0x8e2210000006cd64d50,0x80b08206a2944ae8c000,0x20782980000000c0084,0x706e26c4b80000000000,0xe800000000000000000,0x601e,0x405c0921042000000,0x2800000221800490000,0x5000483800009b480000,0x6030006a100060,0x380000cf46800000000,0x4810000000000000002,0x20000]]
def g159D8 := limbs80 #[#[0xfbfb7d47505455048110,0x908aa801b1bfffefdf7d,0xb2823283b102b108a888,0xb09aa81aa013b2833282,0x3292b2923293b212b213,0xa924a923b0aba823b293,0xb032b145a942b0c3b125,0xa90ca102b057b1b9a8b3,0xaa1caa1cb09da89ca89c,0xb0ada8aca8ad329cb29d,0xb12cb12da92ca92db0ac,0x980c80d800cb05cb14d,0x63cc6e0cf1682583f868,0x94c997c2c25349c92421,0x172113f47aced9cd3726,0xad256ea713fa654988f5,0x56fad99a933e63ec1975,0x9309a0bc077d6f4dda39,0x2a229889e4230238c628,0xf11044860e01284843b,0xc428c920071410521822,0x129c892c9dd445482c08,0x225e50259f090455fe01,0x21ff28250a75c4a075a,0x3b217130f15220f94441,0xf8f44c65c4865c49bf24,0x2485dc48fa02197c072,0x4c7ce01ca029e0214097,0xabe0444280ad010fde10,0xa91d4458eef89357f024,0xaf070139fe7018f3c712,0x18f50187e92023575c09],#[0xc84d79604b7ac094f50,0x822bbe103df6ee0273ef,0x7fbc0c09da0209036f84,0x5ec088ad012f0b04c]]
def g159H8 := limbs80 #[#[0x404012042c08a0408180,0x5c0011c00008180c0030,0xc98d10280800034b8a0e,0xb201ac90b1a29c80002,0x3540038316640a30e1c,0x150f0000580000041,0x52098000025c09000,0x9b094000463800000000,0xc2a6417c20c02c58528,0x19c056000a1ef12c0008,0x8a82a4808b11c000521e,0x28af480000d4b035e06c,0x44b0b580bac45c6a,0x98001545080002254000,0xdb2c59400000080,0x22d718c22000023840,0x32b61470,0x90523a91cc000ea5f190,0x308e0004a7454e1a0048,0x42f231213e000c0e000,0x6c000058000000000000,0xbc81d000347400000001,0x3905400091dc1911a60,0x8e502bc24c0000430705,0xc38f52ea1c00da1694c9,0x61071a3833c0c,0x600022bc00081180015b,0x47100020c1854d0,0x28c00000051200,0x830e0080100000,0x407c08a0000000000,0x400000090da0c5077050],#[0x214d219600a000003807,0x8c00000011c80c81ad86,0x1e407a14c81e00082261,0x213415d81200020208,0x9e80a43a70a209402e0,0xc12689821601800012c7,0x40e8d2b806214224e846,0xaa58a00d846001a05708,0x83d107433605e250c2,0x12a383881b82ec0,0x9d23185168b605b443c,0x14294755344900d60e6,0x400195ac1f000149e000,0xd6ef0da5a904c60e613,0x302380d000425c0ac00,0x3f80480020b321d00000,0x5b09e00000062560d50,0x8c2000230000182e45a0,0x800204e0a0014839e434,0xa000810a53c21508b000,0xf80020d2000000614954,0x6c000000657c00086854,0x1e60d40018e400000014,0x11888a8330000000217c,0xc1a00004cb84b000203b,0x117000091a5517546000,0x184080b800,0x294b01600,0x10026c0010c900000,0x1610002a9a2a40]]
def g159D9 := limbs80 #[#[0xd51ffa87f543fa41fd10,0x51b0259b138a803fea3f,0x410202544526488e00,0xe1463a59220131a48a5,0x248a02051539228]]
def g159H9 := limbs80 #[#[0x1800301100031814601,0x7c0534c88e8624594120,0xe2d00006a4fa500,0x21b40402141d022d2d0,0x82856400000080f08100,0xd1e0000008a8c84,0xcc0b0000ab45a4120000,0x40dc2b41e000000503c0,0xa1e034234306a090746c,0x600004200000000091bc,0x80200000048849441,0xc0e520000000000,0xbc2542d000815e16c18c,0x4a982050a80106e00001,0xaa00000082492986d845,0x787085121f059862000c,0xe0841f629da090b000e0,0x62808c17c11000805a9f,0x7c1c228c070009314505,0x82f057c27c19031c6f08,0x2e40a528c13116a31c03,0x101410841001a8a24550,0x49842600044416104b46,0xa3460a1e965856c2982a,0xe2048c42c406409c]]
def g159D10 (j : Nat) := if j=0 then 0x2080513f else 0
def g159H10 := limbs80 #[#[0x32940e180b0b1591,0x70a6000680800123,0x2000002a402000000008,0x400018311425]]
def g159L : Nat → Packing
  | 5 => (2,5,5,0,0,3,0,g159D5)
  | 6 => (33,4,5,1376283,85,9,1052,g159D6)
  | 7 => (107,3,5,1638437,86,12,1081,g159D7)
  | 8 => (50,2,5,458758,51,11,1058,g159D8)
  | 9 => (6,1,5,0,0,8,0,g159D9)
  | 10 => (1,0,5,0,0,0,0,g159D10)
  | _ => emptyPacking
def g159I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 17 0 6 1 3 g159H6
  | 7 => lookupShort 17 173 3 12 6 4 g159H7
  | 8 => lookupShort 59 349 7 13 7 4 g159H8
  | 9 => lookupShort 28 149 7 12 6 4 g159H9
  | 10 => lookupShort 4 31 2 9 3 4 g159H10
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
def g190D7 := limbs80 #[#[0xfb7afd47505455048110,0x46aa21b21fffeefdfcfb,0x15b100b253b1b0b246aa,0x25b129a928a924b29ca8,0x9ea89e9894b054b14aaa,0x9208d6501d0b83400fa8,0x9a6cba41127cb798cad4,0x243051d9086082370b6,0x1d10f461014a858f1401,0x502422310838d1708b86,0x47c0436027c6050f3989,0x4445680519de0c7cce09,0xed807be40253f998309d,0xa7127580d6033f99831f,0x71389f85228c7852297c,0x5f2f4]]
def g190H7 := limbs80 #[#[0x2a000000440000000,0x120000]]
def g190D8 := limbs80 #[#[0xa63d42a8520a20553fef,0x1fd99490cac5c03a8d51,0x4329084288e8c190d826,0xb803bd99061123060081,0x9b019f5014003a6d9041,0x1a6a070eda133f]]
def g190H8 := limbs80 #[#[0xf1c00000000000a00434,0x3218300000010f02d1,0x1000000000000000000,0x11,0xb12100000410052800,0x300000e7404000000000,0x400013005822f1b84007,0x148c000010c87c]]
def g190D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g190H9 := limbs80 #[#[0x1cc00000000230000000,0x0,0x7800084000000000000,0x10000000000000000000,0x1,0x7400000004c940,0x0,0x72000000000000,0x44000000000000900000,0x27000000001,0x49000,0x38]]
def g190L : Nat → Packing
  | 6 => (3,3,5,0,0,7,0,g190D6)
  | 7 => (18,2,5,524294,51,9,1056,g190D7)
  | 8 => (8,1,5,131073,16,8,1043,g190D8)
  | 9 => (1,0,5,0,0,0,0,g190D9)
  | _ => emptyPacking
def g190I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 17 0 6 2 2 g190H7
  | 8 => lookupShort 6 67 4 9 5 2 g190H8
  | 9 => lookupShort 3 127 0 7 3 2 g190H9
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
def g207H7 (j : Nat) := if j=0 then 0x4 else 0
def g207D8 := limbs80 #[#[0xa38c2461a403faa1fd20,0x1e851c6121c]]
def g207H8 := limbs80 #[#[0xd33000800,0x31c800002000]]
def g207D9 (j : Nat) := if j=0 then 0x5431021bf else 0
def g207H9 (j : Nat) := if j=0 then 0xbcd else 0
def g207L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g207D6)
  | 7 => (5,2,4,0,0,8,0,g207D7)
  | 8 => (2,1,4,0,0,6,0,g207D8)
  | 9 => (1,0,4,0,0,0,0,g207D9)
  | _ => emptyPacking
def g207I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 2 0 0 g207H7
  | 8 => lookupShort 1 23 0 6 3 1 g207H8
  | 9 => lookupShort 1 3 0 4 1 1 g207H9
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
def g235H6 (j : Nat) := if j=0 then 0x4b0003620 else 0
def g235D7 := limbs80 #[#[0xf80fea17f547fa83f910,0x918110201388905a6e4,0x118208246082]]
def g235H7 := limbs80 #[#[0x121000000032000400,0x8c00000000,0x64000]]
def g235D8 (j : Nat) := if j=0 then 0x841013f else 0
def g235H8 := limbs80 #[#[0xc800000000035000081b,0x4]]
def g235L : Nat → Packing
  | 5 => (3,3,4,0,0,5,0,g235D5)
  | 6 => (5,2,4,0,0,7,0,g235D6)
  | 7 => (4,1,4,0,0,7,0,g235D7)
  | 8 => (1,0,4,0,0,0,0,g235D8)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 11 0 5 2 1 g235H6
  | 7 => lookupShort 1 31 0 6 3 1 g235H7
  | 8 => lookupShort 1 17 0 5 2 1 g235H8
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
def g238D6 := limbs80 #[#[0x54120509205411050110,0xba9375414050940d8d20,0xa102a99fd7b3d7deee76,0xaa3ea130bac4a936a91c,0x3e54500aa958a96aaa28,0x1c344c604325c9b15bab,0x642c040100300b0d8450,0x800391003c04]]
def g238H6 (j : Nat) := if j=0 then 0x8 else 0
def g238D7 := limbs80 #[#[0xedf10541425013048110,0x2a803fffbf7f3efd7bef,0xd8c9ca78e5306a985540,0x166d8832a4194203b100,0x28a914508baa05952cca,0x76264a1375418aca4564,0xa2614123b041d8a8ecac,0x4285615270a8a8550c2,0xe0e4340a021060130280,0x99ea6f98a591424810c3,0x436ed2314b8abca0a568,0x2844998210b40afbbb8e,0x894ce11f8c08d2d18706,0xc4410e2b2e4122cac34,0x4015e046ff0085d08c8a,0x401004340e886914f48,0x981f6421ae1097084010,0xc42539cc209ce1c2437d,0xf902d9fc20997c243bc,0xa623cc0a31ac220df091,0xe010b220078e8930a871,0x601b]]
def g238H7 := limbs80 #[#[0x66124a182ca0238089d8,0x6aa202166000]]
def g238D8 := limbs80 #[#[0xa814c290510620443ffd,0x110700542a834c690d50,0x30860d54f483baf2499,0x9288d23224b0869031aa,0x808f340a402a814500a9,0x99f7e00d7642418fc0eb,0x270ff448c047111f600,0x2fb1]]
def g238H8 := limbs80 #[#[0x2bc68e104e0c804a080,0xa002488c024dc9b3282c,0x22400006c0343343ad9,0xa8ac708666b5066b1a0c,0x1d2154035c120a63465b,0xc4311400b8d653c39ee0,0x23f]]
def g238D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g238H9 := limbs80 #[#[0xc03301440008c0000030,0xc403480010,0x57000000000000000000,0x90041640000000000,0x5380000a0560ca1c00,0x2c800001a800000000]]
def g238L : Nat → Packing
  | 5 => (1,4,5,0,0,0,0,g238D5)
  | 6 => (10,3,5,524295,51,7,1032,g238D6)
  | 7 => (29,2,5,589831,67,10,1056,g238D7)
  | 8 => (11,1,5,131073,16,8,1046,g238D8)
  | 9 => (1,0,5,0,0,0,0,g238D9)
  | _ => emptyPacking
def g238I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 2 0 2 0 0 g238H6
  | 7 => lookupShort 3 17 3 7 4 1 g238H7
  | 8 => lookupShort 11 53 6 8 5 1 g238H8
  | 9 => lookupShort 4 71 2 7 4 1 g238H9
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
def g246D6 := limbs80 #[#[0x59541549415454150521,0x62847e7dbe9e7f36fb3b,0xa55426aa865481b96954,0xd08cf9b2c3a3401dc76a,0x288138068694287e4238,0x405010000406e110d0]]
def g246H6 (j : Nat) := if j=0 then 0x3 else 0
def g246D7 := limbs80 #[#[0x9413fff7befd5450521,0x16555513625509951459,0x61b595d5275503618d95,0x8437158802709003d86d,0x1c888fc1deee5652c136,0xc041494c654752329697,0x8f8073e014b450d26d83,0x6bcc0253ce01dff880c,0xf7089af2048fe101dfa8,0xa40e9c09583117847260,0xa1c24aee]]
def g246H7 := limbs80 #[#[0x36360e8000006b0c042,0x70000c31520701300000]]
def g246D8 := limbs80 #[#[0xc69a9007f553fa83fd21,0x90d145a832c871da3591,0x11a4cc5]]
def g246H8 := limbs80 #[#[0xd4000320000000020e50,0x32c01,0x971c0000000000031400,0x40000025400018047,0x180002c0402510300000,0x98022ab0000000000003,0x350c00b60ba101]]
def g246D9 (j : Nat) := if j=0 then 0x1654321bf else 0
def g246H9 (j : Nat) := if j=0 then 0x375859480000 else 0
def g246L : Nat → Packing
  | 5 => (2,4,4,0,0,4,0,g246D5)
  | 6 => (8,3,4,458756,50,7,1033,g246D6)
  | 7 => (14,2,4,262147,34,9,1047,g246D7)
  | 8 => (3,1,4,0,0,7,0,g246D8)
  | 9 => (1,0,4,0,0,0,0,g246D9)
  | _ => emptyPacking
def g246I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 3 0 3 1 0 g246H6
  | 7 => lookupShort 3 23 0 7 3 2 g246H7
  | 8 => lookupShort 6 67 3 8 4 2 g246H8
  | 9 => lookupShort 1 11 0 6 2 2 g246H9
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
def g127H10 (j : Nat) := if j=0 then 0x18 else 0
def g127D11 (j : Nat) := if j=0 then 0xeac8246047f else 0
def g127H11 (j : Nat) := if j=0 then 0xa304010000 else 0
def g127L : Nat → Packing
  | 9 => (2,2,4,0,0,6,0,g127D9)
  | 10 => (4,1,4,0,0,7,0,g127D10)
  | 11 => (1,0,4,0,0,0,0,g127D11)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupShort 1 2 0 3 1 0 g127H10
  | 11 => lookupShort 1 11 0 4 2 0 g127H11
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
def g223D7 := limbs80 #[#[0xe5d86509206617650920,0xa5d6450d206416450d20,0x5914358120e614258120,0xe1162581205d16258120,0xa61625c142e418759120,0xe0b805d94261b825c142,0xe1d625096061d6250960,0x61980509605c98050960,0xe418650960e498050960,0x6496450d60e418750960,0x7aeaaab9ea6137458960,0xd6ac7abaaba6b6ab2eb2,0x3b4c4fa2f2aeaade2daa,0x2e3287d650d4ca1b3843,0x21034015e8001d0039a2,0x868630ce8e4906d30ed9,0xfa066744f7e89f4c3431,0xd3a0a4f252ae4a2ed035,0x9a059740a16992dd04,0x41e0d65e250dc5019058,0x18b405e4e367af9549d4,0x1dc15d6d558a3cea5f2,0xd0b1681005c190ebe4f8,0x4143082e995820a80e00,0x202c3016d0aa503c4bf8,0xb9890fd0217222e45611,0xda045e6243c22b115888,0x90b7210df21cf9084e90,0x1d8890158448082fc87b,0xac448093862bc1]]
set_option maxRecDepth 16000 in
def g223D8 := limbs80 #[#[0x50120589404814250120,0x48186509205d94248176,0x509604816450d20e0142,0x58120589604814358120,0x48184581205d16048164,0x5d9644817459120e1160,0x5912061d644818059120,0x481765d120e1d6448287,0xdd962509805894261176,0x5c1425d970509625c142,0x509805d942e097050986,0x5db7050b825d942e0176,0x509606016450d86dc142,0x58180509605c94258162,0xa1d42581875096061942,0x58960591435838750960,0x581435c960dd16258174,0x7d6ba7f3fa75c7f50f72,0xebbd579edddafb575fab,0xdcfaeb576abcfd7eaf75,0x5cbf95f27df5bbb75eea,0xabd3fa6edddafb5767e7,0xc07eafcdeebd97aef57e,0xa4c30312c80bbbb00eae,0xba12dae84caa193132c3,0xaa2846c0b21097084b7,0xc2ec317c8085b2c2a8c3,0x252a2c3485f25244b148,0x6b2a1562325389c94c3f,0x2cb36870cc33bb30c2c9,0xa0342ec002c83c3b20b8,0xeff2811bca05330c0d0c],#[0x3084ccba1347303d0cc0,0x462dc21722e854cc9153,0xbc4c0663301d0bb0a772,0xc80c672e251c808f3301,0x20e52e338cb8d0aec34e,0xd7287b4bb1cab0472ec1,0x2891fc822172088bca22,0xa04c8260330906cb242b,0x1c94942e520dc82a2f28,0x3471f0f146c3c5230d25,0xd1f252c9c84af70f1c6c,0x72533fc84c672531bc84,0x5510cb506b2140acc4ef,0x42c9530ac9634c2564f2,0xcb36ab0cdbcbb36ad30c,0x326724c9bc832aaecd98,0xf724f99c934f724cbfc8,0x4e18cbad1eecb2bc940,0xf2bc93aaf04e99c938af,0x4a00057250a6c1426320,0x1cc1861500fa0b20760,0x3763342fe2b227c23420,0x4a5124d24924484043b6,0x867063e6005e85b85785,0x7da7b077c74c7126e06a,0x7093490c8cc88c83c800,0x6a72a4ea169f69c49a49,0xbe8bb0b90b46b1eaecab,0x62d22ceecbcc88c5ac26,0xeea4e74e50e20dd4da4d,0xfa4f86f50f34f10edceb,0xc708706b043016feefd0],#[0xb1f51c519f17b1370f90,0x34530f2d92bf28926f22,0x8b45141d3f53c3385365,0xe11f0877c95334f74c14,0x91610f0064340a258381,0x3942c18c1134130b058b,0x5283407c21650dcc1304,0x14130a87526d2e882a8d,0x25a3a17183846b349584,0x94b58cb10af4d2c02988,0x606d10a661a248508e1d,0xc88c208e637108a8aa28,0x2f20a0e5bc8271f810c7,0x93888a17fd6424120f3d,0x904a5fcc129f977c8271,0x18e7e012f788262331cf,0xf23299f71259ffe0641,0xa9f8490489c7b34462f3,0x1849dfd208e37fb48234,0x3e41157ebc41157abc41,0xe80c615e508cb7300946,0x8b5f4063df6ba08ac049,0x98bb304c2b9c08a35e20,0xa7df4128e70225c9f10,0x68238e87c08a7c08df98,0x970231f31f413effd22,0xf88089bf348229df11cf,0xa0064a3232f9631c591e,0xec945afa20159763420f,0xe869047972822fc43181,0xcfbf04da71c08ada073e,0xefd20891d018e47d0442],#[0x391d0196dc8083cfa031,0x2903367a031ef7e38116,0x127b187c47b88089dc29,0x187c473e20223c036018,0x87e8121c04deb008ae0,0xcef88eb2c63de14358,0x8e8c93f8044ddd710467,0x6e24d8d08ba376a650c3,0x9e801957c0d2216d0b18,0xa8088c035f03488d028f,0x323e01be01af81a445f,0x8031ef0a1c7da18f2df8,0x1066f0020f3f400c91f,0x67e158fb5de564478]]
def g223H8 := limbs80 #[#[0x4a24d018c9581953a045,0x240f000243287,0x181000010400474470c,0x11a952b62b30008b800,0x18000004480000000000,0x316454405b0a008]]
def g223D9 := limbs80 #[#[0x5812050d205092050120,0xdd1205d9205d12059120,0x5d9425c14258942dd920,0x5096059143dd942dc142,0xdc9605c9605896050d60,0xdbf6bcfeffbfaefbae7f,0xeebb7ebfabe9f7fdfb77,0xfdbeffbbebfabe7effbe,0x10e6a10e6a103fefebf7,0x13cdbb04cbb067c005eb,0xb243c0243c1296b2418b,0xb012bb032b1003c12d9b,0xa0d2ba0e0b20eea18d3b,0x3068c3068bb047c20d3b,0xb111bb090bb0a4b20a9c,0x2180c31c1c3140c390ab,0x33e8b93eac03c0c2201c,0xa45ca1c4f43bcec3bdac,0x12a8b1280c24d0a1ccbb,0x1305c328fbb28ebb2a9c,0x2e8c0244c330ebb328b,0xb024c0384c0369c12c5c,0x130bb0b4c20f4ba0f4b,0x3914c3922bb12cba134c,0x3154bb149c391543908c,0x3bd5c2194c2189c2194c,0xa4b0a1ca2ba46dc3becc,0x2ecc32acbb289c2494b,0x81b8118090002dc02ecc,0x4f848c4183942f82b822,0x407d47606f86785e8570,0xcac0a88a149749248bc8],#[0xd20cd8cacc5cc0cbc4b4,0x40fe8f74ecce78dccd70,0x130d2992051ad1310d90,0x6a95f156d4e544d3f538,0x219999158a980d7b5735,0x1d31cc9c25bb5b49aa1a,0xfedf7def1e89e51dd9d8,0xce33a2ce20a1860d2059,0x59b08284787924ca4463,0x4383e8d2f0c36942c219,0x134758a2e88684cba982,0x8431460179a0850ae34b,0x38f94486431190c6c978,0x455218e31161488ab187,0x4007f011c589b813a212,0x511ef414048b9de180a3,0x85405bff141029dfc804,0x45cbf9b1235fff83202,0x157f280453d9e04b38e8,0x24028bcfe550281fda01,0xc03d3e7489a7f1044bf8,0x33fc780cf3dce025fb5,0x7bee2041ff78a081535c,0x7e4e44c339e9891d204,0xc04404bd00c1d011da31,0x811500935c818dea0197,0x46cef106009297c061bf,0x311ca8920dfc057c6f60,0xbd780abfce0915eb4069,0x4050b5e10453f2c7d014,0x8e7cc1237d08190b37,0xdf404e67bfd013afcee9],#[0xd6f0281ea324c5012afd,0x748e5fc126c7b402317d,0x9879c139f118270b9f21,0x123607d5118fd263028b,0xc75040ffe2071fcd0c90,0xc0fe8265fcf4980241f,0x680ece72827bfa093741,0x4780e64c9c40a4faa827,0x124798d845bc2f84aff,0x404aac24b932cfd6d0a1,0x636663c8604c3fad1028,0xf84acb2e923108c1d81,0x6ee045]]
def g223H9 := limbs80 #[#[0x110209003026000420,0x5c040110100020,0xd00000001b000000c130,0x55300000000000004,0x39000000000000000525,0xc1e000000c218174,0x43485c80c00011f80d00,0x9be000000000000000,0xc4246400000083c0,0x40300000000052000000,0x44c0000000009a5c57,0xd0000000000000004400,0x850000000a39c1,0x9e031181c0742585d453,0xe4220000040000000000,0xc48000000000c58c3,0x414816000000,0x86293900042a0000,0x83d00,0xcbe401c45503000,0x840282cc5a0,0xc05c1100000000000000,0x9c3b000000c5f000000,0x433000c320000000000,0x83000000c6000046700,0xc30000000000,0x30000000000000000000,0x4f02f000000c2,0x2e00000081000059c026,0x6c520000004154630004,0x53d0d000004686643,0x200000000081a44e000],#[0x2d0000000000005,0x80f000c4300000000000,0x449109,0xd00000000000000019e0,0x83800059d00000000051,0x428000000c1f,0x6000000000c0e0004810,0x20000441000c9c46812,0x86000c3f855ca8c06,0xf018012c5bc515800000,0x92400000000000086523,0x44000000c3548090880b,0xc1c0000000000004,0xc2b00,0x2900000045e,0x12f84a0001830000000,0x0,0x371b3454c27000000856,0x47000000000000d38c,0xc19c4b00000000000,0xc3a13f000000,0x2400000086100a0000,0x5900000]]
def g223D10 := limbs80 #[#[0xff5f9f7f7f5814350920,0x9649ac4b508ffffbefe,0xd81ba01742a866580ca0,0x6e5958b9a17142c6ec05,0x137662eccdc18b83543c,0xe001d72faec75d0eb2,0xa7c9c86395a458ec2a07,0xe3b5cc9aeeb029296a1,0x28885930cb71d440fcbc,0xe246472851b9858a8699,0x2204e5c61d8c60344262,0x701dff7801d7064e9160,0x70fb9880a40e9f0999ef,0xaee900501fcf5050e940,0x143ea02aa40267e1008,0x1557c039f7c013079cc,0x265ba78104bfd04cdbf,0x151ed4098fe380e7b5,0x7f4600297758422f3ce0,0x3f51c050]]
def g223H10 := limbs80 #[#[0xb300040105140047,0xe0c10c4000148ad03440,0x623704749a24c000000,0x123800004c0100d91,0x3200004e800000,0x400000e000000004b6f4,0x60ad10a43e2980f10660,0x6430b107b13d02000043,0x9600800000041c000001,0x80dd0910bf0631030f80,0xeb2da43b0a40000016e,0x540030a105212f0040a8,0xb0700001240000010870,0xd343000000000000013,0x440000020024d50c94da,0x610e03d01d08a09d2328,0x30f40000000e,0x0,0xf05800000007c0000000,0x8208d0b800000211f00,0x5202690300030d403b,0x26340000011100,0x24066a4440010cf0ec00,0x7713344800203513509b,0x14431180000011210,0x30c41140000000020c,0x2812a06b2e0000002630,0xf0b40000034dd0160fd0,0x106f02c01b02400105]]
def g223D11 := limbs80 #[#[0x60ff483dd43efd0bbd42,0x8838641ad21150a803fd,0x584c1e6883161906166,0x41c89a50838641c78e21,0xb96318286]]
def g223H11 := limbs80 #[#[0x140000000002c220608,0x30b96000000000c900,0x18700,0x82000032600e70440000,0x6d8db980120880000001,0xb40000004901f9546400,0x30800002260200000,0x400000010e004a20c000,0x6000000000000062c001,0x20600a20008]]
def g223D12 (j : Nat) := if j=0 then 0x18a3104837f else 0
def g223H12 := limbs80 #[#[0x208030400020f021351,0x16f2c0290]]
def g223L : Nat → Packing
  | 7 => (26,5,5,983061,69,9,1048,g223D7)
  | 8 => (105,4,5,2687022,102,12,1096,g223D8)
  | 9 => (80,3,5,1769492,85,12,1086,g223D9)
  | 10 => (23,2,5,524292,50,10,1057,g223D10)
  | 11 => (5,1,5,0,0,8,0,g223D11)
  | 12 => (1,0,5,0,0,0,0,g223D12)
  | _ => emptyPacking
def g223I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupShort 7 47 5 9 5 2 g223H8
  | 9 => lookupShort 35 353 4 12 7 3 g223H9
  | 10 => lookupShort 27 179 6 12 7 3 g223H10
  | 11 => lookupShort 8 83 3 9 5 2 g223H11
  | 12 => lookupShort 2 17 1 8 3 3 g223H12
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
def g239D8 := limbs80 #[#[0x58d325912158d2158521,0x58952589515855154951,0xdcd5298d525915258d52,0x54d6258d615496158d53,0xcbee7b7e6f5c564dcd62,0xe9fa3e7f9de6f97d7f37,0xf77dbf5fcfedfb5ebfad,0x201cb1814b20ff5fbfed,0xb90b2958b215cb1958b,0x2a8eb29c9bb0d6b20ddc,0x2300c2407bb240c22ccb,0x8adc0845c1c49bb316b,0x2122b1924b1126a9168c,0x3102c310bbb10abb120b,0x2b5ab235eb1b52b2983c,0x1a6ac0a52b2bdab2212b,0x20c6d1382f0780b002ac,0x465063b0de32cb428497,0x741b869d915d95a4fd35,0xa126493238892137fde3,0x818f005a2fb9ac9ac299,0xd0d0886f060d2c0a7862,0x89a8ec6a349415278d01,0x5379a1ec28704f89120c,0x220d78b868206831c750,0x8fc108c4421e0a1d0727,0x21022422ccd064b4602e,0x9009803f6493dc08c7f0,0xe0c4015b9121fb40a1ff,0xdf7448c8ab8310ff0436,0x85320043fc0088df1880,0xf8481dcb1904fc71102b],#[0xb224f6434f66635f2112,0x43c60825f21433414fc7,0x843dfa5f0450ef9639f0,0x23d6c9df006359e08827,0xafd8c0]]
def g239H8 (j : Nat) := if j=0 then 0xd64 else 0
def g239D9 := limbs80 #[#[0x58d6258553549514c921,0x5f7f7fb7d7dfe638c964,0x5258d7fffdfdfdfe7eff,0x649758e55641758c4564,0x29610a5440965a1591d5,0xd419640858c256209548,0xa5848376005d80375005,0x526590a16320dc891522,0x552135954376205d8916,0x459641858c6153195886,0x5944376105d84375105d,0x39588c37139596677519,0x6536590c3733898ce163,0x837360dc58376305d8d1,0x91216340dc9037563595,0xdc9c376405d91165465,0x2785c9e371785c5c3757,0x972865c62375785d5e37,0x8ad722b5889975865ce1,0x2002d536b58ced525b5d,0x804886c0c21582584004,0x9411c2063a86f0c81682,0x1b2318600b394c2804d0,0x64de96922a2e41e7bcea,0x8bd1702cd56aa894ba8,0xe4dbf36e6a6ce9953186,0x21bc21818ff1f1bcf764,0x9ce09872964a47d8c115,0xb2b275eab1d50a6144a7,0xd059771fe26c0f79ae6d,0xa0370e34b700bf58ea0,0x5160f150cc4380d36104],#[0x4483c44a42cb0549c6f3,0x41f04d07d3c90b87a141,0xb1c60ac1874a918cc509,0x8c0584c2420983010646,0x83e6c3139ef36189c5e3,0x8dccd089208110220440,0x2df810ef308ef308ed11,0x8098086f1088a3884460,0x8e1f44a5ec189d809809,0xcffc10279d6684012180,0x1808b73ce404e7e4809a,0x73e0439f0219de0259f3,0x1b1e746240578239eb08,0xd18ae08cfe08e3831568,0x5088b9a8448b42b648fb,0x9cfc508ab8b433c221fc,0x8023ec735086be72845,0xa5860c87b6122e2d0e2d,0xe014f60128e380115809,0x7908c13b64c97fd60131,0xa091941fc245bfb8e04d,0xdef8060e20c71c1897e5,0xecdb19e791255e0c808c,0x44aed55cca0dc258654,0x9feb98023007c60c83f2,0x8792419b08d3f44064]]
def g239H9 := limbs80 #[#[0x5500000000210800,0x1400c600c991ca420000,0x0,0xc300000000001c00cd00,0x8c000000c55b0000001e,0xdf0097900000410000,0xe0002200000000000000,0x8e00000000,0xa100d3000000000000,0x8f000000160000000000,0x18d200da4708000000,0x0,0x84dd00000000,0x1900004b]]
def g239D10 := limbs80 #[#[0x663563a32932fffbf7ef,0x62d52d32d61d51d21164,0x61b89c2600d65d63d53d,0x7057432d5e9b421b4b84,0x90abe08607148431b024,0x2e68b4746247151f3631,0x530067cc057980a9cd8b,0x4af7c019a80afd403280,0x1e080ff9e076c4073f00,0x262fe4009cf96004efec,0xbe748]]
def g239H10 := limbs80 #[#[0x2c3520280e8b304441a,0xc44b080428108280031,0x916e3429b9f63a3c00,0x32001b6b203c80000286,0x1d07b98e41554cb5fc1c,0x37a155b8b400ca5a3,0x104b1549c412ac81e230,0xb800f8376793c10e85fb,0x728b514cf000a8249003,0x14d11610024f0b8830,0x460ee2c880071a0c9ad0,0x32e00d582b5c30]]
def g239D11 (j : Nat) := if j=0 then 0x8c19201a37f else 0
def g239H11 := limbs80 #[#[0x3b0192ac81ef403200,0x5a7bb1878048]]
def g239L : Nat → Packing
  | 7 => (3,4,6,0,0,6,0,g239D7)
  | 8 => (35,3,6,1507346,85,10,1080,g239D8)
  | 9 => (76,2,6,786443,68,11,1083,g239D9)
  | 10 => (14,1,6,262145,32,9,1049,g239D10)
  | 11 => (1,0,6,0,0,0,0,g239D11)
  | _ => emptyPacking
def g239I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupShort 1 3 0 4 2 0 g239H8
  | 9 => lookupShort 8 131 3 8 6 0 g239H9
  | 10 => lookupShort 19 89 7 9 7 0 g239H10
  | 11 => lookupShort 3 19 5 6 4 0 g239H11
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
def g254D7 := limbs80 #[#[0x59772585105977258110,0x589514c52054d514c520,0x549614c52058d514c520,0x54d615452058d614c520,0xdd161545205956154520,0x545315812061b7454520,0x58951581205493158120,0x59552581205955158120,0x58981581206156258120,0x54d625453158d4254531,0x58d52585315916254931,0x54d615454058d514c540,0x6456558150549614c550,0x59772581505918158150,0x641655855154d4258551,0x54d514c560643815d951,0x61d644c560589514c560,0x643815496061d6454560,0x75bbab9db96aa7a8fa67,0xad9dd8ed1ed1dcbac9ec,0xf25f1ef15f0df0be8edb,0xb8fb1f9af99f95f85f45,0x4092ca82a6540fd4fd1f,0x681d195059499ee83537,0x6ab23e3e8d95f2ad3b85,0xeb2c6858a31747107a58,0x41bcfdd548eeaad5644c,0x99b8594ce2a65e9622cc,0x9f8684f6f268e1a23b0a,0xb65944daa6197a1431d0,0x65956bb44459631f2b18,0x58d89742dc9a16ecb1af],#[0x49db2c6e59654aca9c16,0x1543d098140009d13ac6,0x3dce735cbc2a4931f06e,0x665855d9695453d4950e,0x89210805f0781cc6e1a9,0xa8a8e9fa769ba5993630,0x40e013f00bc6e3b56bc,0xaa0d43fc1013b6052072,0xc01e05e0c4980e811f44,0x19c46215c200d3c0762e,0x8141416e19219a16c462,0x7a23c146205c4b82284,0xc07dc56248112805648,0x8c3680180160460784a6,0xa40be099435c03036c4,0xac441e90afb88cc3884e,0x10e981007e2201d62209,0x4fe1103d310770c6bf0,0xf60963ec24c678447844,0xda08077b1d7831037831,0xa20b5c0e8a102dc15381,0xa0d0a1d0b550bbf98a5,0x2414a0a785199250759a,0xbf66357c82d542000007,0x870d086c21b0f7b598c0,0x196]]
def g254H7 (j : Nat) := if j=0 then 0x3 else 0
set_option maxRecDepth 16000 in
def g254D8 := limbs80 #[#[0x4c11054530441214c110,0x44132541104855044161,0x59550441615411054950,0x5451054d514418654110,0x44173549105955244165,0x54560441325811048560,0x58110589604415258110,0x44173581105956044164,0xdc960441835811060960,0x58110e05604437358110,0x4413258510e0d6044382,0x59561441635851054961,0x58d10e09614437258510,0x443825cd1061d6544187,0x5977244153dc910e0976,0x4c5205453148185dc910,0x483744c5205853148152,0x58951481615452054d51,0x54520595514816354520,0x4838354520dd15148186,0x54560481315812059552,0x58120589604815258120,0x48185581206056048165,0x58d614815258520e0960,0x58520615614816558520,0x483825d920e0d6148374,0x4c9614878154d2159774,0x5852158d614855258521,0x4856458921e016148565,0x61d6548773589215cd62,0xdc1215877048553dc121,0x4c586dd52161b7048562],#[0x589514c5535453150951,0x54931595514c56354531,0x4c56554931591524c562,0x5d9544c775549315d952,0x58531549614c54258531,0x4c77258531595614c563,0x5d5644c5805893159162,0xdc131e1d654c58759531,0x501514c540587704c551,0x58d51501615454058531,0x48550615615018654540,0x54186485505852154152,0x58531541524c55061d21,0x4c55061d31541654c550,0x5416254950e1d3154382,0x4c56054121581505d952,0x58150589605415258150,0x54171581505956054164,0x6096054181581505c960,0x58150dc9605437158150,0x5415258550e096054381,0x61d61541715855059561,0x58550e09615437258550,0x5418758950e1d6154383,0x605655438758950e0562,0x5c550e01655418259550,0x541815d9505d97154165,0x59772543805d95060976,0x585515d9425456350951,0x545655855154d6154542,0xe01615477358551dc961,0x5895154d625478358551],#[0x5458059551dcd6254580,0x58770547815d951e0565,0x595526056554b8158952,0x54962dc552e057654b81,0x54531581624856060371,0x4c56059131581524c560,0x583754c56061d3158165,0x589515815354560e1d31,0x54560595515816454560,0x58187545605c95158171,0xe1d515838354560dc951,0x58960e05525816554960,0x5817559160dc96258175,0x609655818159560dd564,0x5c560e01655837559560,0x581655c5605917158162,0xe0d71583735c5605cd71,0x5096160f7158164dc560,0x58773549615955258575,0xe05655858059561e0152,0xdc16154b70587815d561,0x58b825c1625d56458982,0x6077558b835c56259171,0x5c5655c971595715c165,0x17e84dc9656077059783,0x67dcf79bf2fe3fc7d8ef,0xed7baef5beafd2f9fd3f,0xafb5d6aecfd9eb3b5fab,0xbaf6fedf5bdb776eadbd,0xb7f2fddfabbf77aeeddb,0xef3be75cdf97f1fdfebf,0x5deb5d5fa7f4f69dcfb9],#[0xedfdbdb6f6aebfd7daf7,0xae6bcbf9772be3fc7b8e,0xbdd77adf55e9fcfb9ef3,0xe67caf8ff1ddfbb6f5fe,0x3d5f9ff3de77ce79bf35,0xd7b8f6bed3d8faef5beb,0xd5fa9f17df7bdf79eefd,0xfe1f7beefdcfb7f6bec7,0x603b53200ff9febfcff5,0x6506cea901dc58c0b2aa,0xb207de58835e2ec0f4d,0x425c846c2c8334d650fb,0x49faea24fd64187eb20a,0xc1519730978ba89bfdd4,0x952276ba8fc15cc79dae,0xcb1c51594e00f264603,0x3c5d4e8c72a730975393,0x17acb14f165887eb244,0xb04f1658924cb405158a,0x63472bc86612e4a0e6f0,0x6baa5415cd2682ca916d,0x3e5d531f2c89cf9644d7,0xae32a6d407934f7dbaa6,0xcad926456c8b22b4158d,0x86566ec32b46dd95a32e,0x6bb2cb2619627acab0df,0x41dd58a0aeac50563647,0xa0572cceed756365c2b1,0xb4ab965a776b2d782e45,0x65a622cb51cf58e8ddac,0x441d711e4e9172cb50ed,0x1e4faca725c6f964b45],#[0x1127240da9520614cb76,0x60b257305d0b102e8548,0x860593bb02c95d8164ee,0x1cb02a065815cf0c0ae5,0x615883dcf2a108395084,0x42aaca217d6210beb107,0x623117311bfc1089b658,0x951189ba88c45d44626e,0x4b20b106545e22ca2e6f,0xdae144ad30a2569641bb,0x82a2ca3b75631cabc289,0xa423d952086b2904358c,0x91267abb058be5430432,0x6cc13a76189d430a4e3f,0x3654941b2a480f96280,0xeeaaca6f7d6237beb11b,0xa7b7d653dbec29cdf588,0x7429cca994df648e9132,0x1c2954bdd0aeeac6572f,0x29618b14f0a58a5852c7,0xba5ee85c31962c53c316,0xa66a774348bba16d4594,0x963353c319a9618ce2ac,0x1ba1fd2594f837266431,0x29e150a02ca84a774438,0xb0732a883391457abaa0,0x6e151656ebab1b6e654d,0x647faab2bf5f589f8372,0xab2c25a59212aacaff69,0x5a5921a22c5106f9684a,0x29072b0ce78586aab2c3,0x5037d7281aab2c55a592],#[0x658baab2c3d559616ff0,0xac941d5e460eab230755,0x38e0dcaa2cae7579283a,0xdeeac6ee27907507cbba,0xcf00d977a12c83d54595,0x658e0acabd85e55e5830,0x6cbc88964245eacb2151,0x86e4e3ea7231ac165920,0x6d870d341595930bcac7,0xfa83907d3dc8be27e1a,0x909406cbca85656564f2,0xbc9cbb960a644b212c27,0x49e1679cf0b3c8390983,0xd887213a2f959c1bc9ce,0x76e6795b667c2db33e0e,0x85b9a8b2dbd9592df32a,0x3c3dcb161ee58f0b72c5,0x85e56ed470b78c185ba6,0xacac9841196bd09cb5d,0xb8cc564c69cb25f54597,0x91c163c3e03161f0182c,0x8cb6384e5b1037278953,0xb15935e02c9ad0164d50,0x518f0ba70375d380bae9,0xbb0c564d961c2ea3ddd7,0x62c912c864b16176202e,0x6cbe48465b2582cb92cd,0x196572ccb23975790c80,0x34b723996b90cc37c865,0xba26d92d16ac16896647,0x91d037c86797e4f3aaee,0xdcaa943595461ac6a24d],#[0xb45952c1f2aa63f91501,0x541f20a82190465bbaa5,0x8ad656457cca9abe654d,0x6561bab1b0dd58d8332c,0xeb22d5d5518a46eac351,0x3d5d9722eeab71f755aa,0x945f2aba2d965e16c82f,0xd22f955f81bab2c05d5,0x92a4a8c85254596881b2,0xcb2548de4e86a3294951,0x8642b8fb215b0164ab9,0x741f2bc4f565e11ec857,0xbbd5391db7ab2ee30597,0x90e034c96f9a6437c9f2,0xec85828596d562c56a21,0x7657901b21667793b10,0x9cb723c6c785e562b273,0x9d4af83e91bc9f403e43,0x9208d8c302ec60c155ae,0x6c188f1e083f8b041e9b,0x635945662e62b8d8511c,0xd9332a358d651a98b98d,0xa6dc38236e0a91b71544,0x933bd8a99bf0e08df1ac,0xdc89e63e44eb1b22749b,0xeb594a772c653bd62294,0xab4aca5589652bdea915,0x65f89632ed6a99723e58,0x9132d2c918d6594c34aa,0xbc8a0e06490302c67c97,0x6e58db34f226ba591354,0xbb5aa6dd89656dd6b2b6],#[0x2e2979170acb2b7e258d,0x5277c6b13fec549fd2f2,0xcb1c621e59db4ac4edad,0xca6467d0f22fb59928da,0xfeb2cb718962b795c8cf,0x5835965c5acb2e1d654e,0x91c8acc8e436e0f4ab32,0x6b2aaee58d54e723955b,0x6b54e891f24cd896560d,0xa92f23435965a0c4b1d1,0x3b48792ac74c15623e4a,0x92de6cc16f566436d2f2,0x800e401a00010b216473,0x3140ae028408601b005,0x53413304440f103900d7,0xf41e3070419a05cc1610,0x2750950234087420d07,0x31e0c182f00b782c70a8,0xae0e843960dcc35a0cec,0xb10003ec0f843c60ee43,0x126c4791154435107c40,0x530534146c4ef13584be,0xf85d716d859e16405781,0x868f19b064b18d061617,0x72e1c5c6f21b346b11a6,0xaf1e3077c1da475e1d1c,0x8210882220047df1f207,0x23188b6227488d21c085,0x484916242c90023bc8d9,0xa099425f8966253492c2,0x8a1427e09de27009b526,0xa8a29b0a612920a3b28b],#[0xf22b8cac92ae4aa72a54,0x92d9cb512cccb192c30a,0x3180c31300cbd62e7cb7,0x538d1733b0cb5324cc7c,0x14e2337b0dca364cd783,0xf183bd4ec73a74e7539,0x53f8cfb03e00f623ce,0xe042e109941e905640cd,0x745f1166450911f43fd0,0x48c520047591b2466d18,0xc512ee4b5d29e49c1257,0xbd3c54e853784d393314,0xd4a8521d45750d94154f,0x53054894fd53ad4d152d,0xd556a158c55b95605521,0x8590d628585960b58015,0x5b7d6cb5af56a05a1166,0xdad74f5ccd7165c1d6f1,0x297e85f517c05e6d77b5,0x58af626587b616182e60,0x96064f992464398f8636,0xfe67599b8668d98d65dd,0x86a6da8369ada4f68959,0x6d15b1d6c0daee6b3dab,0xf79bc46eddb966dfdb63,0x7dc4d7101c267025beb6,0x1cb972b9c9171fdc7471,0xd3c7495d0e73ddcec734,0xcc76d5d8b75add5d751d,0xe78c5e16781ddef7791d,0x7b21e9c79e1e5e792de3,0xdf9f6a7d3df237c19ee8],#[0xf60268005fea7f31f9c7,0xe0d582f60a0820e05b80,0x1b28672179853612f83f,0x26886e21288261ec873e,0x8aca2a58a0225f89062,0x8cfa3268c5a2ff8b9a2d,0xf8e3d88ee23ad8e22369,0x9e486919a452908a3fd8,0x253b94624f793864c492,0x5e8973e5a7964e576956,0x7e99a264f990a625984e,0xc9bba6d99b126ae9a5e6,0x9e027729d4a72f9c6e6f,0x8e8039fba7d49ed679f,0xde8afa282881a186846a,0x68f8a3a68e1a3428c8a2,0x98ca5f6957a4e2926a44,0x43a8a2a0ba7c29d2a6b2,0x3ab76abeaa92a7fa97ea,0xadc6b62ad2ab33ac56af,0xf96bcfaefebb0ae86b80,0x2ec6bb11ac2db07ac01a,0x60e3c204d0a013ec9eb2,0x1f89212c240fb4085109,0xc0f82035e0380412e021,0x1f075e0689704f060d2,0xa05a8698904e09360e0d,0x81205c0886b040781482,0x99c3383d2411015b850,0x688a8381a07018392b0a,0xd8b50ba0c22d84137a1,0x85536a55888397090048],#[0x48c024188e098278080,0xaa794349eb0d26c19006,0x48710dd17a084ff0a04,0x185a03092c9680a00a,0x80458208d881239256,0x292424903588c3423f84,0x240fc0282083844f00a9,0x42117b08e300ec0a8030,0xc8d04106ac164282c223,0xd89c40221e0f926c3006,0xa84cc042538041ae089,0x21e63ac01357300bb006,0xb40900132a654350f83c,0x1807f8693aa814e8a013,0x8dc1041106308f859412,0xd1a40b0238281120b416,0x332542e098a724e48813,0xd61ecc0095198160360,0x80846b18c39c27810a52,0xc0a1c30747e8e684d12,0x8112c2a0bc8542304640,0x9c1064410991e43647d0,0x887a57802134af00426b,0x1b40afedd12cfaa48927,0x90212c45622794133093,0x8bdf028397c5902101e4,0x42b3839a808579413bc9,0x5a44ae9b24195df99841,0xb88b277112610a610a7e,0x49822a184ce4f88c3f93,0x22631634fe4a268cdaf1,0x93e22c93e225ce448f28],#[0x84d9baa24f83ac455c,0x141b8090138090133f80,0x2ef262205de4c480a5e4,0x1696b2179159b2129e88,0x2e189e00a40ab7e81979,0xe291080869adc2257921,0x21010d5e484b35b84477,0x79212c6455e484aefc52,0x2cbf1608085e7dbe0425,0x848fc848c7486d1d7921,0x12202dba6301480f4160,0xebc582021568781163f2,0xa1f2247e424d78b04042,0x498685ce60901263163d,0x4daf8865fd263dbd4805,0xa8328788441975f84028,0x9848a1f48c72be21d271,0x921cd21765c98e690b7e,0x8811022056623a798937,0x931ec0e111b87dd4ca40,0x840ac45de4c5b1d21c77,0x6f98507be0d2247da04c,0xabe60c7622b114f1b489,0x625f1088169e0054640,0xa131de222fc098cf08b3,0x84f942a38700a0da059f,0x859d48d451d7c42c7920,0xc806443001afd1841488,0x22185fd18680886f7e7,0x2c34c70e8d506afe620b,0x9e0c505a02227d49ec46,0x2d2808894d3690870ced],#[0xd4658571b0fb35347830,0xc21bfa0391826e88c345,0x6fffb811ddfcd00b70e9,0x16e1341dba1c02fd7b84,0x8f5dcd691c0229e87d98,0x6c19e2915a359ba2e861,0x662019dfccfd5ddfccb9,0xe0b709a0edd0f50cefb2,0x3e19846597cc88ba19d0,0xdb8678a404bfc668ba1b,0x193105a9c20378a7f32e,0x81547d7f251554ac9fe1,0xfba153685f438b6840be,0x2432054fb414288a9b42,0x142f5ec140521f6c249c,0x7b87c7d0044d00b7fcb4,0x4050c07d1440767710a1,0x7e037928001445bf67a8,0xe48a0d9da4142cff243c,0xff920e442cf5bc9167ab,0xbd30ba19bcc5f42154ba,0x9f81800859a974402294,0x6803fb28234bab70211,0xc44ed9e40844f6e89e00,0x157c42579460f5f8483b,0x9442789456117be88502,0x9bd906015e051d844278,0xd681021412159f9050de,0xce240c9bc212024046ff,0xc107ec3c506e7ce100a4,0x393c43b8898f90547ecb,0xa3b8551de223dd092f82],#[0x84d842b7a6a83b7d6483,0xb1086e7c6284a4163f9e,0xc441520bf710109b1087,0xc4ec509248e474252ede,0x44066df090c2e742a3f7,0x19e48496e1502133ff68,0x7cead904263641063d42,0xe424378208f84246878c,0x28be9e0434289e201476,0x42f8db00899f9f20b514,0x645ee0446d72630d0706,0x267ed40646e60c79eb00,0x5f4f620214beb663b721,0xdf843e7d00839537e114,0x147b44c96226e5ed132c,0x141c1c8028c7e61245b1,0x22051e8638c58ac45ee6,0x99d898d017bfc620e316,0xbf131e6506340405e94c,0x84780b7d0434059d898e,0x898cafea2284a5c7f2c6,0xe22f184c2205de84c79d,0x1e70627013809517141d,0xca810d1616e75492e88c,0x50baec8001f8147ad1a3,0x4d72fc90808600bf1c1d,0xd07d1d51db0414ff204,0x5105d681466fc32f6281,0x8e2e05137b17d19960e0,0x408367a72c808513ad02,0x6a95776b091e6e1074fd,0x4004e01a0f9a683c8929],#[0x293117e4b7021b25fe06,0x3800e051dbd705d01c50,0x2008062ff0146cf9628,0x4808403d4128d527041a,0x4051d88a0f46201486f0,0x6316325c0616fa086f78,0x18fe8352e7cd31cd212,0x84f619b948e7fa0a8c0,0x925d1183204d7e005468,0x479b419e53003773f2,0x7f384427b9228c21bcc1,0x3528a2eca946676daa33,0x64e7e2e51080fbf2884f,0x7e0d41b7c210c9dda15,0xb92c24ebfa8156662f62,0x9a8c73429b98768294a5,0x1c5a5446b92c29a09d73,0xfb050695145716397dcc,0x820af3e6c99b093660ad,0x89b5e751e5b2f9e65775,0xea8c8eea21bf775479b0,0x998426cc13b8dd079713,0x648b651a1c590ea404bd,0xcb435843cd91381ecd9,0x385968401678200b3c10,0x3f4834731a10d0d0d264,0x53a3085c880a3f00ea48,0x66740ed191fc401d480c,0x3b3706975b6a387f730,0x26ea404b0e584c7c0e83,0x8bb6f8732364dec6c786,0x12d6768d9eadc0848ab6],#[0x9e687cd0c4fe6166c6c2,0x2cba1f343e685524bf50,0xfcb7428ea12ee8dacba,0xa36bc9e485210d97089c,0x31ddecc424756213f0d0]]
def g254H8 := limbs80 #[#[0x344000000000006,0xc6800000,0x2b200000000000000000,0xa7400000000000000000,0x1c0066000000000c5,0x2180000000004e00,0x1d60000000000000000,0x3c000000000000000000,0x0,0x1322400000000000000,0x0,0xa0000,0xd480,0x0,0x0,0x0,0xc60000000010300000,0x2640000000000000000,0x63000019f0000000000,0x780000000000000,0x1a1000000,0xa000000000000000,0x693200000000000000,0x4091400007680000,0xca80000000000000,0x680,0x0,0x118000,0x0,0x80000000001000000000,0x324000000000000003,0x309a300000000000],#[0x25,0x0,0x50000000000000024c,0x0,0x200000001800003b0000,0x15,0x4b00000004d8000,0x0,0x370000000000019100,0xcb80000004f0000000,0x102008d00000,0x0,0x0,0x0,0x1380,0x0,0x0,0x71000000000000000000]]
set_option maxRecDepth 16000 in
def g254D9 := limbs80 #[#[0x541104c9104c11048510,0x5811054d105491054510,0x5911058d105891058510,0x5d5105cd105c91059510,0xdcd10dc910991105d910,0x545204c520dd910dd510,0x58920585205812054920,0xdd1205d9205d52059520,0x5852154d21549214c921,0x595215912158d2158921,0x991215d9215d5215cd21,0xdd921dd521dcd21dc121,0x55131549315453150931,0x59531591315893158531,0x991315d9315d5315c131,0xdd931dd531dc931dc131,0x5954058540545404c540,0x59542dd941dd541dcd41,0x58150549504c55048550,0x5c550595505895058550,0xdc950dc5505d9505c950,0x5855154d5150951dd950,0x5c1515955158d5158951,0xdc951dc1515d9515c951,0x5955258952dd951dcd51,0xdc552dc1525d9525c552,0x545604c56048560dd952,0x59560591605896054960,0xdc5605d5605c9605c560,0x5496150961dd560dc960,0x5c9615c1615956158d61,0xdcd61dc961dc1615d561],#[0x5c5625c16259162dd561,0xdd562dc562dc1625d562,0x5c5655c165dd564dc564,0xdc965dc565dc1655c965,0xbeef7bbedfafe7f9de6f,0xdef77dbf5fcfeffbfafd,0xebbabe7f9ee777fdfb7d,0xf3fbfefbbdeefbaed7af,0xfbbedfafdff7bddf6fd5,0xff7fcfeffafe7f7fd7ef,0x61f6962195d6407ffffe,0x9642451654b5d644b018,0xd4d65576563348153315,0x101b9210159646207835,0xe64019d6401b96101b95,0x14576014775014575019,0x203b96103b9210347760,0x783034773034573038d5,0x38d65039e64039d64032,0x60325860347760345760,0xb8107b95107b92107278,0x7477207457207756207b,0x50727830747730745730,0x78507477507457507756,0xad6200ad5200ad32002,0x60041760023850021850,0x38204238600218600437,0x44373044173048953042,0x6048965049a640499640,0x38604218604437604417,0x82382084372084172082,0x50843730841730871630],#[0x38508437508417508716,0x53d72050987022381022,0x30d0987093d720909870,0x983120b860d0b850d0b8,0x62381060986120985120,0x20e09870a23810a09870,0xb850e36640e35640e0b8,0x33564130982130b860e0,0x50b09861309851336641,0x7751135751137750b357,0xc09870c2d760c31750c3,0x60f0b830f0b820f0b870,0x986140983140982140b8,0xb82104381102381100,0x3150982150b85100b831,0x38219b15219098515098,0x7377416457519756519b,0x61885651837741a37741,0xd751b1f86181d86183d7,0xc31751c35651f1f851b3,0x61d0b811d0b871c09871,0xb851e3f821e0b811e0b8,0xb8d524b27814b47714b0,0x2488f854b47724b75624,0x9835209825255654c855,0x23165523664523564520,0x64a31764a85624a09865,0x9815313864a11864a337,0xe8f804e0986533165530,0x5113855127805113824,0x385510b82510b8151478,0x96d62690982540981543],#[0x46b0a876a61646a0a876,0x164700a876b55656b616,0x30983730982736164736,0x56c6d626c0985732d657,0xf726d0a876c0d866c556,0xe0985740981740f856d6,0x26f77806f63756e61756,0x9817527807257756f0f8,0xc3d522c41612c0982750,0x62c09852c09832c3d622,0xd5223ad3223238023098,0x3437323417323716323a,0x42043752341752371652,0xf75203d7520966420956,0x13d73213f76203d76203,0x4219564211f83213f732,0xf76213d7621856521966,0x43d73241f86211d86213,0x5243d75241f83243f732,0x987222381221f85243f7,0x83564280b80280987250,0x2d0b86280b852836642,0x9852d36642d35642d098,0xb37752635752609862d0,0x72731752737752b35752,0xb83290b80290b8727098,0xe09832e09802e0b86290,0x52a0b832a0b802a09862,0x9852f09832f09802f0b8,0xc09823c41613c41513c0,0x63c09853c36643c35643,0xa6431996431a56331098],#[0x14376314176318965319,0x53443723423863121863,0x38534437534417534716,0xd09803d6164353375322,0x63d09853d36643d35643,0x5753b377536357536098,0x72d763731753737753b3,0x2390b80390b873709873,0x9823e09803e0b86390b8,0xa0b823a0b803a09863e0,0x53f09823f09803f0b853,0x98345098644098544098,0xe0985460983460986450,0x45e09835e09825e41615,0x9865e31655e36645e356,0x78953574372572380570,0x45823835743735771635,0x5645f09835f09805f616,0x609865f31655f36645f3,0x6563176567e64567d645,0x980602d7659556559337,0x3664603564600982600,0x35a8b815a09866031656,0xb805d1b835d23815d138,0xd38835d0b825d43815d0,0x2610980610b835d3b835,0x9827d23817a098361098,0x709857d2d657d09837d0,0x57e09837e09807e55657,0x9827f09807f2f7578098,0x973817909857f2d657f0,0x801b837c23817c0f837],#[0x98166098380098280098,0x70986663165663d62660,0x4670983673d626709806,0x98667316567366467356,0x31380631f81621f80620,0x1650b80651f826587826,0x981680980683f82650b8,0x30985850981851f82820,0x58609838609808661648,0x980871f8284617581098,0x90985880983880981870,0x18915858815838809818,0x9828d09818d13858a158,0xe09828e09808e1b838b0,0x18f09808f15848f09838,0x1520136848f35848f098,0x3c16203c13203c16201c,0x207c18603c18303c1820,0x38207c18207c15207c13,0x7c18507c38307c18307c,0x208bd6204bd3204c3850,0x56202b55202bd5208bd3,0x24b7502497502a96302b,0x6024976022b850229850,0x562052b86022986024b7,0x52b83054b7305497305b,0x6054b760549760591650,0xb73094973092b8605298,0x94b75094975092b83094,0x5124963124953122b850,0xb820f4b820e2b820e496,0x94b82102b82104b820f2],#[0x519c18119c15119c1311,0x55216bd6116bd5116c18,0x6298516497516b56216b,0x6162986164976162b851,0x15317b56217bd61172b8,0x74976179165172b83179,0x31ab5521a2b861729861,0x9751a79651a2b831a796,0xcb5821c2b811c2b851a4,0x540bd6140bd514049871,0xb86402986402b8540298,0x12b8341915341bd61412,0x3422b864129864191654,0xb85427965422b8342796,0xbc1314bc1214b2b81432,0x24bc3814bc1814bc1714,0xd6148c3824bc1824bc17,0x84b7348b56248b53248b,0x6489165482b834829834,0xb86482986484b7648497,0x9bd61492b87482987482,0x4492b82494b724991524,0x97649916549a26449a16,0x92b86492986494b76494,0x24cbd714c2b874929874,0x9634c2b824c4b724c915,0xf2b874c29874c2b834c7,0x34f2b824f49724f91524,0x2644fa1644f2b834f497,0x22b864f49764f91654fa,0x24d2b814d91764a49625,0x165502b874d29874db57],#[0xe93814e91814e4976509,0x151c3805193824e91824,0x981519385512b82512b8,0x94b82514982514b81514,0x16a2b85697965692b836,0x9656a4b726a79626abd5,0xa2b856a29856a4b756a7,0x26bbd716b2b876a29876,0xb836b91536b4b726b796,0x7962702b876b29876b2,0x3704973704b727049727,0x975707965702b83704b7,0x32983732b85704b75704,0x16c29857349757379657,0x9757179657179756d2b8,0x44975747965742981744,0x16f49857449817429857,0xb826f79826f7b816f798,0x52981752b8172c380727,0x52c49632c49532c49817,0x9623c49523c2b8238496,0x4bd6431bd6231bd42314,0x530bd5434bd5234bd423,0x562322b8032497630497,0x2916532a26432a16432b,0x6322986324b763249763,0xb75354975352b80352b8,0x64975364976332b85354,0x25ba385362b85364b753,0x15355bd425749625e2b8,0x54976559165554b73559,0x3589153582b80584b765],#[0x964609164562b805c4b7,0xa91845a91825a91805a4,0x37679637649527d2b827,0xb80774b75767965764b7,0x82b807b4b73777963772,0x27979807949547f79547,0xb83642b8147798479798,0x39181639380639180632,0x3834b81652b816593816,0x9718a2b81842b85832b8,0xa4b728a49728a4b718a4,0x28d49728d93858a2b828,0x9748b49728b49828d298,0xe29828e49728e29808e4,0x48e49828e49808e49748,0x5651629808f2b808c498,0x7c56317c58616c58516c,0x51ac5831ac58617c5831,0x56540c7811cc5811cc58,0x2c58641c56341c58640c,0x143c58143c58542c5834,0x5726ac5526ac56249c78,0xc7726bc5726bc7726ac,0x355c58035c58032c5653,0x57576c58058c57655c56,0xf0000c78147c58147c,0x403bc066809a00ee0114,0xfe03c206c00c20152024,0x145826c04a008ec10e01,0x80c3817902dc05860a90,0xd907780ea01c4036a068,0x2358453087010681fa03],#[0x613cc26c04ac0938121c,0xa50b0815c82a905370a2,0x30985fa0bd4173c2df05,0xe1964325863d0c5e1884,0xf80db81b1435106880cc,0x3c7876d0ea61cc038a06,0x820743ff07e00f821ea4,0xcb1162226043b885e108,0x4a4892e121e23c846c88,0xe26bc4d0897e12e02588,0x8914c4291050e89fc13b,0x5820ae9159c2ad05510a,0xa2ddc5b08b4b16622c74,0xe17d62f285d90b9a170,0x6508c8618e0314c61c0c,0x234946838cf019aa32e8,0xc11b4c362c6b90d571a8,0x7480e651c6a38206f30d,0x63d747a10f111dd83af4,0x60206440187ee0fb31f0,0x87b90c82170422c83c90,0x846248b01146225c4464,0x45245e48688f411cc236,0x96792a5251449b092b92,0x64d5c9a4933226104bc4,0xf27ee4f509de93a5270,0xa4b947c28c85108a1394,0xc5484a8694dc299c52f8,0xfe2bce56f8ac895812a9,0xb41165f2c8e5898b0a15,0x25c18b7c16e12d7e5a74,0xe62f8c5e80bc297662e7],#[0xc411868309c6090c0197,0xe6450c7c18dc317c6284,0x9532f2658cca5992f323,0xd0c99ff33c86720cd699,0xa6a44d379a55349468c0,0x1536146bc0d729ac9355,0xdc99b7736a86cf0d989b,0x27074e049be8379a6eac,0x8c38f27198e299c48386,0xe7a9cdf399272c8e4e1c,0x47540e9c1d203a2a7400,0xd93b9276f8ed39d893ad,0xf309e403c527834ef61d,0x87b74f5c9e983d1a79e8,0x8a3ec87d18f941f0c3de,0x1420113fd47f4cfd81f,0x82e504c208140e2813d,0x8d42fa8585094a10141b,0x10a21f1439c86f90d1a1,0xe8a89145a264448688c1,0x4e46768c7117fa2ed459,0x1f0a3c2473a8e2d1b6a3,0xa90fd218a42348168fd1,0xe5498492912422466489,0x2b6254e4a5e944127ca4,0xe97cd2e925ab4b2295dd,0x954d0899b533126454c4,0x38d27004dc89af535026,0xc9e713c1276f4ea09cd1,0x5f507aa0893ff27de4f7,0x47fa8db5190a289441a8,0x8a6294b9a9605282a49d],#[0x55543ca7fd4f229c2534,0x56c2ab95544aa19535aa,0xead655a02b22560aabad,0xa57f4af555e12ba356f,0x658ac8e58d6b125615ac,0x6b4896832cee59b2b31d,0xdd5b76b6696c1ad665a8,0x73e2e4e5c7cb85d6fcad,0x2bc4977e2ed45d5cba31,0xb55f3ebe117b12f495e5,0x80cb0075fe4bf717e52f,0xac32584ab07560b2c0ed,0x66629ac4d588b310261c,0x8fb31d66360c6618c0b1,0x2cad5950b27b64c0c89d,0xa06706cd999a2b31565c,0xa18b4186810cf919e233,0x8d31da56b49068dad141,0x706ab2d4eda90b50869c,0xaf2b5cb6b80d6a9ac8b5,0x4d98db25362a6c26d7f1,0xfb6dc4db09b55b6966cf,0xba437386e50dc59b8336,0xcdfc9be9379a6ed0dd61,0x2071b6e29dc35b83c701,0xd0db9fb7384e619cb039,0xaec95d7dbac87514e939,0x317814ef69dde3b9576c,0xe873ce7796ef241e2cbc,0x4f74ded7bd917acaf51d,0xbc7d30f9d9f2b3e2b7c0,0xfc13f5a7e6efc2df743e],#[0x3012a00a3fe67f96fe91,0x278211038a06040a0810,0xdd41a7830b05ae0a341,0xb0902113c21083e5074e,0x34863d0bc2158428e84c,0x1f843c487310d9a1a443,0xd127623a444e883f102a,0x6f8a8d149e28144ec898,0x33746398c2717522d0c5,0x51cca37f46d38d611a36,0x118fc31ed63d0477e8ec,0x473c8c19127219641d48,0x926724b9c94f926f245e,0x7394b928c24fdc9da936,0x58d4ae8957b2a6253f4a,0xd2f8a5db4b9296f92d2e,0xe19979324e6304c32980,0x6e5cd929ab134be6854c,0xd3a327314e339c3337ea,0x2d9e393bfe7774ed09d4,0x7eb4fb49f173d927a1cf,0x741da82ed03ba0253fbe,0x61a27b448a883d0daa14,0x8f751d3a37546728c051,0x54a8293b5253a469481a,0x87a6b94cea98c52e9a58,0xa38d436a82b4fc29dbd3,0xd550ea8b54e8a963525e,0x7abcf572aad6d580aac,0xb53566faca758feb11d6,0x35db2ba6d717add15b1e,0x31b02f5fdebf1d7bfaf3],#[0xc6f58bfb1576212c2dd8,0x3669ecc3595cb25b6426,0x5eb479687ad0459f4b3a,0xd955af2b5b16aaed435a,0x96fc6deadbbab7036d16,0xc6b94771bee215c26b81,0xeb45d4aba59743ee72dc,0x378aeefbddcdbb6575f2,0xe5bd6b7a72f3f5e68bc9,0xfd35f82beb57cbef7fde,0x381c7024e021bff37f46,0x6ec28b849b080e0d5c14,0x1186206c3bf86f30cae1,0xb8be716762a9c4ff896b,0xf1c78d8e831c06357c65,0x83e13121345013f20ee3,0x51c011212f01a078184b,0x496168304b820e3800d0,0x3060d9206824a14470e8,0x9e0382560584c1044040,0x1f0f80dc140624a1a618,0x2226e92468040c88603c,0x8220f180a41c0a885100,0x509803a081e4601bc29,0x8609c070e7856028004c,0x2b27e01a2f0747c95a12,0x3f8400113815204a00ec,0x208e050b51e2109c024,0x126087c2104a2303a63,0xe184506103a1c4a471,0xc0520d83a030bf06414,0x8746c9d4259882508444],#[0x1810e1c4301141a1e86d,0x20620160203510848a56,0x890dd15818202330b221,0x8b42e158200a41d0d25a,0x11a7a9b066248002cc25,0x32118314c9348331500a,0x3c0858c0cc890d90f8a6,0x442c90a0b81724c90a28,0x669f1ec916072683d0a2,0xafb9325a2543b74e412a,0x4fa24800a87183f34a8d,0xaf7d8b20d18fa411426b,0xb8087a2fa704960682d7,0x1e29e1f12619f96737a8,0x644bc0151838f23b412a,0x8c2f0875afe0991a5f82,0x3bea0c6997e0993ce402,0x4d1e90fbd60c791fe099,0xa3fe6c901662691fea24,0x2126beb045af5d09819,0x122c3f70a0c7a90f1ee5,0x7f8a245af5d0909987c5,0xef0450717d4883e28915,0x8bfcb19899cf88af8c49,0x1608c4ff005099f40993,0x447f94084dad608b3eff,0x23df5122653c90995ad0,0x49c3263dc42d7b45065e,0x7111c447111c447111c4,0x140655e3491325f5a8ca,0x8a0ddf90a0e7f02187be,0x91fb0489957c349149f3],#[0xb8850781f09132ae3a48,0xeb121216f6242572931d,0xc1e4b76042fbce8284b7,0x331d24cbce8283170820,0x319c45ae2141e388a0d,0x64949d8909cfec4834fd,0x84388ac224fc131e7d02,0x3fd2d2050f61103e5463,0x3346d8489945f805072a,0x80850f848990bc7b0a0,0x8020e3c23c6b241c3eec,0x9498e7c70224f8e04467,0x1afc0878c9041ecc21d7,0x25bc2a2471411c44bf02,0xe9444cb98e122655bc2a,0x93e381115feec042850f,0x1cf8d2445f810f3dda8c,0xe7c69224f8e044af293,0x1abf6241a7d724c9bc69,0x895e52639f1a488bf02,0x1ff5352234f8d2449f1c,0x7fdb040299f3fe42a65,0xa6af4843270e32492234,0x1e45436395bfe22a1bd2,0x922344f8fc0911b58398,0x8442428f024458fcdfa4,0x854cc9c38c92488d1aff,0x446767f8b812a143feca,0x8d7f24f1ea4484e952f2,0xde4b258950c19b157a41,0x4a8c1f6e9f90a99f4d08,0xa445df8244be31249f5c],#[0xb492233a8c1fd8952366,0x81a1bea91937895113f7,0x2fc0863dc43cf8503c9b,0x2446f8489939c50419b1,0x6488cadfe34922334f8d,0x46ffdc01119b7522277a,0xc0e1a311090c7116ea44,0x2fe0124f3822413fd488,0x3ce089bc4a888fc8c821,0x8951209fea4469f1a489,0x232e5fa488cd3e349137,0x415b97a1c47021ce22b2,0x2080872ffc7260033aba,0xfc726133e9a10bfd463,0x43ad92c60ffd0982850f,0x48882fc80284bc88e7d0,0xa30f02445097e488ca3d,0xf359277ce854cb27af12,0x54307fd33b100a68388a,0x30320fae254577d7e000,0xae742a65e735510216be,0xa99c5f900509c7080a3,0x477b120ddec4832f16d5,0xeed464124e251b7fd026,0x8440bb848193bd80993b,0xfa0879e40c72e5c507b8,0xde0141e78131cb97141c,0x3ac9066f8920c1f1020c,0xb241a0247b120c3a8319,0x41e3d514193fe681088e,0x7b120c8103e014183e01,0x33c818c8143e01419026],#[0xe04c72fc05064fd8a821,0xa117e35224bc3b45099,0xae2516b2416b24123f11,0x88b21b1670628e8c480a,0x86bf021b9eba233668af,0x4f0a8881238a08814fa0,0xa6e208447b120c3e498d,0xf11102c3f087df76a324,0x740a3223ec00a1338315,0xf293183cd70a130fc21f,0xd42cb355ea108167062a,0xa0d3b158eae251539e53,0x9bed75646fb5d5939f34,0x11df56b0085af9105819,0x4416066a3e84ae37e882,0xca5f9105819b29c2237e,0xc11a8fa12ce2157d8b20,0xf925819a5fdc0426fa43,0x173004473c9f1ef42a65,0x514e211a4f241a3924cb,0xb700859c4207fb507e6d,0xa0e8028d8f492052532,0xf9105819b7d21e08d8f6,0xc8df3f2649867a3e84ad,0x1923d8bac9dab147f56a,0xb233fb80848e0c51fc9c,0x48ff24b032f6ac51fd5a,0xf4594e112383147f2706,0x4fd0319c456115844b41,0x7d1939e3b82114e654a3,0x51778316c17240a46cd,0x846fa9e0c9984fc1916e],#[0xa7822ea9e08a80b1d3c0,0x3f54f0466ff892c0cda,0xb66be8c8997f42cfc00d,0x6e1096e0512029bf0051,0xbdfa109042a8c9e11501,0x8e3f4252c7f096e8fd09,0x46e4c51fc5c992e8fd09,0x54f046f7e8a8212a2b06,0x6f3c2700a41f54f046dc,0x15110b5f24b0329d6742,0xabe4960668fe4e0c9ce5,0xc930cdce515110b1c188,0x8a3f8b9326a9e08b9f65,0xc81919e0283ca7088dc9,0xc8693820f9264e0846fc,0xd3f0a6840840886fa9e0,0x507e208387c41073e821,0x84cdc98a3f8b93245f42,0x9b7d4f045331fa1318be,0x15110a1cf24b033419d0,0xb032b72628fe2e4c9ce5,0x8c99e924465dc428ff24,0x79866cb04ff522317e48,0x66c4bf02183cdda28449,0x6b7c0283cf0263e71410,0x4083078bb450937e6a44,0x88ccd9c4084ce40c64fc,0xd4f903203ed141c13fd4,0xe42a68dc422e5fa488cc,0x6693e3a911b7109b98a7,0x10c1f93d35215b8e0302,0x318fc75222f722635f8],#[0x4427f49124f5e25464f9,0x233668833624714119b3,0xc92f172042066c48e28,0x43c5444277800327793e,0x6ff682247fe829a03034,0xf7f00064ef0629aa7823,0x243c40830f7831d63831,0x27dc6d02170c611299e1,0xeaa8fd1900874fc1e265,0xe28916bcb7ff1bc4c0d3,0x3533ee121b3e6f0810a3,0xa3e2bbb806543a7fc950,0x84bf0142673ffa293033,0xaa02129fc05067f9a226,0x8fb0202935cb90a111ff,0xf1d0114226dc98f7108,0xd5028f2f2140520bf00a,0xa13edc8546275c2271,0x546257c2277ac18e1eef,0x1c69d2819663d2195a18,0xe7e04c640b2b26396914,0x845df848637e90f7e121,0x264de34872d22831cfe2,0xd0284de34868e2820d78,0x3c23be22204df0263d6e,0x321ef88af88af88af88a,0xfa6a71a4c8817e9a9c69,0x4855bf445cb72e947245,0x4d7088f59a3785dfb1be,0x2d09c6bfddb43902d45,0x4555c3902d69f2f93639,0x6c2a0b802619ac23febf],#[0xa85c816be786809a15bf,0x77e5604798e4bcfd2f89,0xa84604680d29ac6ecca2,0x66997a72c5643890896f,0xacc1d9a013feffc6d9b8,0xc1a645d56b8c0901ff28,0x646e30254f7ee3e2b716,0x8d8b11b72d573f23eae0,0x33076662fe190384068d,0x28a244058ef62924378,0x4cd1b98ed6791d9f9074,0x6ad8f8f9488fd0f91726,0x96796cc91f9be0d04244,0xb92e5b3261371816db3,0x50fd874930cd16f9ea23,0xcaf2a110ecece6f64958,0x19995e18a6849618a684,0x1a912f81e0e392312b5e,0x4d0b55b4a16c2cfa7822,0xc3665ada50da166a4308,0x8fa04c996e54c9998b30,0x6294909a29fd02270086,0x2e7fc91bb2202698ffc3,0x52cd1af38fac9ba3b093,0x5f96099060fe8c0471ac,0x5065b7fd0265a7e68109,0x263bd846ef55d2427354,0xf3f992646fbe04c9df0,0xd25bbb1216bf24c707e9,0xa9ba65406527aa037142,0xf205a23f2f6d53b24205,0x81923709075b436c6bb3],#[0x2193ff42f06e0674fc7,0x121674687021a1674687,0x7d239680cebe0439eb81,0xbd7d8491f291e106664a,0x8749a466c4fc4d10338f,0x8509df96940659e610fb,0xe080d1317ff08047b788,0xd3f00fc64e0b425be52b,0x9090b8dcdbf70704485a,0x45cf2969d34a03433e3b,0x4f8a125a3d51420fd620,0x204287dc7e5ec2491097,0x46ffa1970226787ff263,0x6f4d0d3f812a650c4336,0x1f8a122347bc5b202543,0x8100a67eca77a1533b7d,0x5a0ce6fdb5211243465f,0xd1a2be30823a7d384f,0xe0895aad20cb1fdac480,0x2bee488cf58ae044cd3c,0x2463bbf7c80a3789513b,0x9c7ffcd7b1148922bf61,0x63205be4113b871dc911,0x4840b3e7c3810199bf02,0x87af1f76c7205a23bf8,0x1796033810faf960318c,0x40674ffe040653f98161,0x12488ef0e0666ce41fe0,0xa2b2f8484e06858fd7da,0xfcbc080cd9fed6c42205,0x1ffe8402387ff808994b,0xa3e02548cf01fe040669],#[0x41694fa7f0c240105a5,0xf5f4dc080d11fdbaf108,0x4937dc212f3de02846,0xa0c57ff60024858fd7ec,0xd2028e7fafd002474780,0xa1c788cbbc24c91e2373,0xe1da9b19bbd7168ca147,0x4f6da0995bf69b4d8ce1,0x848b33fa604f7d3025,0xbc8592e7f6c14cbbf4b8,0x96c54c0d01f8fbde6067,0xa089b1f1f280049aff7f,0x24f5fd09234f290455f1,0x79a8a101f80a0d3db093,0xce10633780506df02638,0x83a7f2d165f82664d286,0x12ded56b00867a8e9554,0x43fb12fafd8577d5482,0x584eb80aaa92dd18ea06,0xad1ce994ecf61bd87c9,0x3509cd3401111d59cbef,0xc7ab004253d26802155f,0xb0332695f1e3f686069,0x151cd00443be410699af,0xe5675700be6802195c14,0x20836e6be20cb58e972c,0xb92051abd99e680219df,0x3088ce8c7b0984deb644,0xde0c99e4c53fc30893f6,0x9584d40036b513a7110c,0xdb78ca1fd687fb08a93c,0xc201633dec1b4ad3a548],#[0x83326df459e959f9c02a,0x9e4c58dc97e4cadce755,0xf0033d4560c82eaa4109,0x802170f355e308f9f401,0x86bbe101479e4c44fe45,0x43b39097ec2e3d6709fd,0x491cd74619d9239af49,0x2d3e2391810ce57d8484,0xa35fa90f3c988b9cfa13,0xbf4047cfa2f8997efc82,0x4488d0c07e2382a4df6a,0x222000088275920e5f4e,0xcb5db03493c408347a79,0x69564fa12604427afaf4,0xe2041c3e0141e3ec4836,0x5a08687c02838fc098c1,0xc067f36ccf810fcf168a,0x2233851fb845407fc008,0x3c2028efe6a04dd89a79,0x3448223bc189a9f20643,0xb11033f79306457a920d,0xc94b3ea48ba410f5e69,0x649fc10cafe8051b53e4,0x10ff5224d69c18cbf360,0xffc99c42cfee2041ecf7,0xd566166d73e166610d41,0x30e315864f6e9736504f,0x7d407b35786a1a3b31bd,0x8b0ff245786a1a3b3063,0x38843cbfd513913436d9,0x25107d8470b39387ee23,0x63b37357958463818155],#[0xa3b3265c87a366a20c38,0xc902cc9e7453d9532e52,0x8242199e9c889086af59,0x41210c4a3cc9085e7982,0x85d2a576a864842f3cc1,0x4343fa6d321594380065,0x126a5c38d54b4db311d9,0x9186a6d9882e179cc756,0xc2abf1e1158c31bce2bb,0x2be57609]]
set_option maxRecDepth 16000 in
def g254H9 := limbs80 #[#[0x20040f008070000a,0x12c0206c0f0002013425,0x4751041700c000ac01,0x74110b802024200b00e,0x2c00004070241f0a803,0x9400038000080e0000f,0x589d0087802c080d802,0x18090a01507c082e403,0x4350d0140002400402,0x9c080680212c0005447,0x11003060010083f0100a,0x840003800260072f016,0xd0d10301f0149d00431,0x1ac0301c080503a14852,0x6a0cc3e010b001861,0x198ff010030590d00406,0x1c42078b0010011902d,0xf0000000030e58e01a33,0x157a1b2468000aaf4162,0x23111e93cd6963a000,0x299f47b37c94bd9e558,0xa40020b9c39de1d980,0x358bd5c1a04fe30ae7,0x2190001c53624552540,0x728c003e438d22bc0000,0x3e0000dca44901c48f32,0xf93709f149797254a24a,0x25a117302aaba2a96321,0x59a4050224200003f421,0xf838dd340503dd4a88db,0x323610349bdfb1986590,0x2aee540d410d2edc34df],#[0x52133d68bed8a85fd612,0xf31b53e4e9d615ad2b23,0x1f0e2f10b2e7c1093f35,0xa6bf29aa169daf2630ff,0xd56aabd11d1675d23321,0x1ff12a666a651489a613,0x4f96531f68ce4dc731c0,0x834aad72534929aebf93,0x54607ae8027a90f56320,0x3f3e41ac5b53d5c960ad,0x25348dd614482194d783,0x5a5e100451532e239c00,0x5d42414e20c58f2dc0d2,0x9576e5a2ce37409fd776,0x9cf2c169352565504322,0x8903400220650a30e976,0x763532a9235da8d73383,0x64da98452dfea11c0456,0x1144d05903cda55e00a8,0xe1be189e794f2d979531,0xa9d45913b3f030057c21,0xe83feb882a245f43c4ad,0x41053ee3afc273209905,0x21b0084c8da1b17e3336,0xa41b693908623de8a245,0x73f8a71a6eb8e2c85bc4,0x25a62e1f5640e7f3c2c1,0xc55814a223b09b533c91,0xc40f0b3242e68435d073,0x755560ea3bd5a85c650,0xc5d4b33734160268542a,0xc177e463611ece931cf4],#[0x1dc0c40000f62f400cdc,0xd22713b1292465676e3c,0xd04f2eb12c81706660e1,0x11340033045df49,0xd43a9231a1b511829294,0x76220a30013d00954ee1,0xc804b466d46239917c4f,0x4797b5ec002669e2a4de,0xa0b65f7ab10ed1b91571,0x2de822e59d224000bc,0x631425c0680454514000,0x81a81e000205e22397e0,0xe486c41c43b26a2d52f,0x27767bda85b80032c7,0x34c201000151c8700,0x5010cde5d585aa400,0x8d2144da597b803b7638,0x40034fa16e3915d495ae,0xdbcd8ae5160b96187,0x843b961f1ca08bde7660,0x22560f28ec0025900023,0x618a8a382df607f3c800,0x661590168f348add9570,0x74e33d82800004122022,0x16300517b95d1c532d39,0xe703b95653b8cc650835,0x9989115af8a505215b15,0x8c00024fd710194e636,0x6d4d000083c000e2418f,0xc41a67c06d4bc35a1243,0xaab1dbd4ebe62fc02442,0x5c3eb51b2885fbe62118],#[0x1a4a0c1deecfb4752b51,0xe10bd64796d64906a2d,0x7863f47056f6700722b9,0x80025cd50405647ee6c3,0x32e223564cd54f55e52,0xcad53120a590dc00346f,0x89fa19e4b01870d9db10,0x2a702c0490824b81e562,0x800340327e4439b0285,0x23456895c8b3c0012984,0xa475f04841829a0dc343,0x9126e8f8adba8c4d5317,0x452d25d29c3a54440020,0x26040022db9f]]
set_option maxRecDepth 16000 in
def g254D10 := limbs80 #[#[0x54142505404c52148110,0xdbd65591625856054951,0xffffbfbfbf7f7f7fafbf,0x84c00964c259283741,0xd61075441d2108580215,0x773015cc0772015c81,0x5d80775015d416640559,0x16588595218580477601,0x5271dc5e160715d84575,0xd16575991d56471dc9d1,0xca8d62a1dc68776715d9,0x7584877021dd68d65a1d,0x3215cc99622654899322,0x775215d4966425590877,0x4dd5131dc0c776215d88,0x5d4d66435590c7723758,0x51dcd4776315d8c77531,0x7287586077081dd94775,0x16648559207738454e07,0xcac770b1dda057684596,0x1dd6cd65b1dcecd63b1d,0x495592596291dc647709,0x770c1dda457694596566,0x74775d1dc74775c1dc70,0xdcb8771e1dc39775d5dc,0x95c8256209548253201,0x750959425730958c2553,0x6561195446531195d825,0x95256149545253149594,0x95c5e561794c5e521795,0x1a9486a576795c9e5627,0x552a9dc6a571a9546a53],#[0xa775a95d6a772a95caa,0x594a5732958ca553295c,0x39508e570395d8a57529,0x6439550e57239588e552,0x6576395d4e565395d0e5,0xa25708959565635954d,0x95ce2563895ca2562895,0x2b95c2e576895d225648,0x554b95cee572b954ae54,0x6657099595a575b95d2e,0x5d72571c95c32576995c,0xe9dc7a571e9dc3a570e9,0x9dd3a574e9dcba572,0x82e814c08702d80fc04a,0x819b0b48524248104071,0x3099447c21f0fc876438,0xfc3581968bf05aa2a814,0x2c90e08283f01e80e886,0xa4e508272930492c47a2,0x30b97c0b8e5a02b91548,0x8e046e23571a38cde647,0x14071f94f7878b3af1cd,0x192488f945e22510d484,0x34502a76d3549834b125,0xcf5620ada5592a0d4b0a,0xc33602af6576cb885b2a,0xb4a59f6ccf65231dd8a6,0xedf96edb701b38d816ac,0xb3b89d58e7c729b8d5c2,0xcfe17debe61efaf4b78,0x86c36614106d828c0ae0,0x4371e18dcc6362c913b8],#[0x99ccc765dd2b693f4936,0x28333fb9edced6713352,0x1a76d32695d484a31510,0xeeba35a8ac1d57aa7551,0x3b6d5aced2d66fb1cd7,0xf4af757a2bc55d6ee6d7,0x8c4c4de1d70b181ebf75,0xe6bb305951c98641b1d5,0x5aa6d3c692f459a06ce9,0xcedab69db32d856bbf5a,0x19c5ee1ef0477d3bb8dc,0xb031227e1202862860f9,0x87836134941420834284,0xd614381fc101b001526,0x862483207060c4010881,0x40d1c2080e050e88441,0x62343a0743208442585e,0xa0900816438d1308004c,0xb2886454014f80c8e3f0,0x91c1c8a6130a1f230643,0x860258a84517074f2553,0xa205e00040888a934da5,0x452fca1e032c2e3c3c05,0xf85004922af8709b6c48,0x584cedc00f7f1480a17f,0x32d1141fd0318a23f280,0xb111e6846b9f649d145f,0xaf18c851e7d7aa460064,0x18a2a3fcf0026778036f,0xf99c0453bea28918e6fb,0x40fdc0a08cbf1482463e,0xfd2e05047debd570242],#[0x52e05049cbff29302425,0x8c4f428d3e3e02823edc,0xe1e24232fc1e53890933,0x3d61c410334ffe028230,0x9504c4fcca828a6ff2c1,0x96c48479c94a43f4937f,0x26e7e2a13cf5dc48461e,0x49022b5d08d390d4f521,0x2077fcc2b23eff2fc2d8,0x2e7f1930123aefac1549,0x7d7aec851e79ed09b059,0x24971fe7844d3f08091b,0x4963e31448c3fdf22032,0xbfcf37048e3f35885b00,0x2d08b952a7dd7a118c91,0x40d5673f7c47c894ef8d,0x4480fe1aa18408d31d9b,0xa3c1af8376a5839f4f28,0x8996829802272cee7035,0x16d0b2ac8e311bc4858f,0x11db6f784ca14f84c85d,0xd67fd41242894bfc568c,0x8db584564acec9914419,0x1cb89422488eb0a8a3af,0xb2d08911d6005c811a17,0xe2461f5ea09200898be6,0x479e779a304883faed61,0x8f3ae0451032525f9a30,0x689fe049c06499e28aa2,0x5185671211abcb24c860,0x33aff01111412671c1e8,0x383f0e20819d39fb0410],#[0x81111904aee90d16081a,0x57e1c25dfeab19047df7,0xb8590fe2a134f9edd0a3,0x455f8129167e048454c1,0x44252afd889c9227e048,0xf9e07b1139256c63c2a6,0x500955e396048444d3b,0xdf9eb104001297ff6bb4,0x8a283cff2c5140f24a45,0xe714505e1c8826639fe5,0x9888a45cf95a2099afb9,0x66b1425efc47752ee94a,0xcbf8eeb57904a5f3c477,0x86741319e73affa19048,0x5cab2067ef00aeb633f7,0xa49424b2f8706206608e,0xbfcc03dd424b27fd7e09,0xf0c904946ffc1f6a122c,0x3f5d7f1780a0943fffc2,0x6bfca826af1e18bb80d1,0xb9ff9a5ba200296681e2,0x68f0c0c62b3f47cc2062,0xc484826e0709d631fa91,0xf78a8523fb6242365e25,0x71e4948a1f8749603346,0x966d1fd4124759fd4124,0xacc3bfa8248f1fde08c,0x4ab23aff10b71183e882,0x19300bf69636665fe31,0x63c3a844c9e3fd47a23b,0x1ebc8bb55fc3591f7094,0xb4d54acce74f30f04a42],#[0x376a53b9e3c0038192bb,0xf04c7bf3dc29a1126df8,0x5f57c4d5f04c75f04c75,0x900049a5ca3024c2cd1,0x658147b70bf136e318e5,0xea08241dbf04ceca675d,0xffc4332253b9fb488ba7,0x2e41ea340682cf829329,0x3e8a24cc787b0da1459d,0xcaccdbf95d04a205288,0xc902229a346bed22f734,0x1890905d74f941033d78,0x1de7094dc53e4dbfd25,0x384c654bc4f97c4b8909,0xcea65df1d814200941de,0x15a67cfc120440434d37,0x8146bcd0e87502c0d700,0xf531c7b1074500d03cce,0xa]]
set_option maxRecDepth 16000 in
def g254H10 := limbs80 #[#[0x19184085040100001087,0x40c72431c10c00850070,0x2000070430010840050c,0x400115f0010540c2001,0x61ad08b02a0030800830,0x205090c0338054704100,0x8204f0c5000202005282,0x62441430042800830001,0x5480870c30071410410c,0x401060c510474314748d,0x8024b1070010cd0422,0x8102932b34400b25104,0x802832020c41c191b089,0x14412802477560090411,0xb030160cd34100c0414d,0xd340804c2820c8103006,0x7b000440141c1280d013,0x5003ca34200f04688eb8,0xcf0412420509404501c4,0x70c904904c2023820521,0x1a33000378c00123,0xb8aab2afc00119fd8080,0x79918c8fe44a80000004,0x98022300013ba0004dba,0xe5ec2cc1a234a0000180,0x507c8f38003b24000b7a,0xc68c724b5c787b1954c4,0x429065c000000e6,0x61b23939cdcd0d2c00,0x217633917000000130d0,0xd6718db1b96a8c3a0001,0x922b2bd896626e8a1501],#[0x78d0000000000b79a86,0xc42e4000000210c00000,0x184e7e158000000467eb,0x118000000b18ab04001a,0x98b124000090388d0000,0x43ce22511f409843c54a,0x72f450fc1ee407982000,0xcf4780005cad6d00034e,0xa380e000706629e08e4a,0xa9000000006ed2900013,0x4acbdc7c1b6,0xefae39c,0x32c00095bc0b80005e9,0x8000000046aadf96e800,0x98000187679b7d255107,0xb8c81e632d9b931d794a,0x50c3ea0000c4b27348c8,0x50e00014780000004,0x82c4e9e809230,0x8853a73ea75502000c2a,0x9a6b3dd48a8c0beaf9d3,0x9800030da54846144fc5,0x4108500bc2bb4a667b63,0x8241cb000154c000000e,0x10922e2000001c268,0xc0010060004c4312e000,0x54d5e10759f28d0d280f,0x861ba9b5e62a1980008a,0x8ff28ec00031431a76,0x30b44f49900000000000,0xdb957cb9a0762e21850,0x80021a600000023bf494],#[0xf633b94000000150,0x195faf0282400,0x1ad1000632c000a7a00,0x910420000000ab046500,0x1de7000017c0000250,0x46751222300044a4,0x1094d850002704415229,0x4936a57b28f91ccf0000,0xa400000000000000001a,0x409bcf660b,0x88fb865ad00000000000,0xf180006b241632eb4cd7,0x19700001144001,0xc00000000035ec000136,0x3bb493000e1c0251,0xe30000000ca510400,0x1dee00090cc2c80,0x9550000000d480000,0x97f80039c6000c0c8c5c,0x282c000f360a09bee000,0x337b9ec00066d,0x4f1e2257d5042c000000,0xc1a41319c404212c77,0x77b3078290a50194b980,0x28b00049e1524cb20002,0x1c00012e00000010d3,0x38800000002050000d70,0x7000000037463a76d1a,0x8ac001d9405,0x52000000041600,0x3aa1f300014814ac0000,0xcb080000000008692680],#[0x40000000000000000000,0x600000021d8000cbcd72,0x8000051bf5380004eb1b,0xe513e800183fdc408069,0xb20001cd900000000002,0x5050884ab61925f80006,0x817c450001,0x693f00000025e60006e3,0xb40268ccece0d3302f2c,0x9d64700020e40005e24b,0xc50a21c4c00026b33b3b,0xc4e54e00022276d3c,0x131a5d73e0504,0x53b0200f0649da08e975,0x43374b6443cacb4adb75,0x705371c2f4dd334001a5,0x40d53ba1a44d286306f6,0x6ba1438d9c4878ba35ea,0x63a656a0004a5c,0x20b40001f800025b0000,0xac574207424c50f2000,0x21da52813a000147400,0xe1c98ee943800015c000,0xefa9e535aa3ec0880030,0x1260d64b49c2641189c6,0x9274ada9d20009420000,0x2fec9e00038080012e7,0xf00065912f530845b000,0x323dc2465,0x4000000103082a00000,0x998000000000000129c0,0x630000000001a9a928e],#[0x86a0000a8c0ab,0x2f4000000000,0xd36c32708f5b8a679000,0x62903c703d15,0x3ac001249c5300000,0x12ee0003ba11140000,0xadf8000308000f2c8000,0x40015a300045971fa000,0x3532855c0001fb00022a,0x181881500063e846db1,0xf90729040c4fab100000,0x37f5182ed45f81ce4d58,0x12bb54c8e8bacab448b0,0x48d323c0ce44325e228a,0x709147088b45fc950000,0x465bc0a010c112d490c2,0x19930006c74c9697d4c,0x2121b91139000071c0,0x37600000013a84500000,0x76e0c18d12e678ce5990,0xf4c80cc163ec0cca99a7,0xc5f02ac0018ba0000a5,0xb4000217000246800000,0xb100022bc4d0000f1078,0x3150fac1a00047281059,0xc29037800221a000f342,0x24be5531580a980033dd,0x40bb1099035037492000,0x800259485b000018151,0x9727289225f23e1afb27,0x6266b8a00000011630,0xcfc0008b9b13322e9e10],#[0x912000213f21dc57413e,0xe46400036a800245e0f0,0x8d2847a4000000931e7b,0xe162a6780001a33533b1,0xde480e9f80da45a0f458,0x27714789146012,0x41d8b1683c00000082e8,0xc0ae4e3a2c89f0341179,0x2000f274545352127e08,0x16be1c642e82c99c730a,0xfaf0581263ba0fe000c1,0x22433412d06406b87ea5,0xd2d5bac0e941b5708ad8,0xc44000055de6006aa1f9,0xc0012420005b6e361af0,0x900012b68d82fc426c66,0xe81800001add,0x600004184000000a3580,0x23f00303600077464701,0xc8d0002c4800183aa354,0x80010ae0000002020001,0x10e22af,0x66418262a48a4c61800,0x958d8cae80004a750700,0x31540006cfcb5e1,0x64b731e0000,0x456b3d499d000046c,0x1e00087ba70dc4ad7b,0x2000000353c0004c682b,0x530b9b0b74061ac61c10,0xc300027de093ec400067,0x227cf260700067f40002],#[0xa05d778519a3e8b70b76,0x208e501d62a4eb2e7d4a,0x12015600022851b3c4f,0xc72d80019b9a9303a000,0x2d98e00048f440c00096,0x42e400000093080140,0x926000e7413d30cfdaa0,0x810800000025f49ba231,0x23320008fb4910001a59,0x2c6f212000000000,0x15000a0dcb6ba9800000,0x4dd69ea883548404f97a,0x59c2ad9440001b75b971,0x20c155ca7e3d70c461c4,0x391a3b906852637793ca,0x1a2257a8b8780b307108,0xd53993b2590142896c00,0xffa6f4dd60f06122f9ce,0x82000197a00037200c53,0x4d35c2e15c49b16a0009,0x612c5f9e1ba11890e91d,0x1ca51370000507012,0xf0003c4c000000ae0800,0x1b8daad4000308000181,0x60000003c1200000067,0x68f9e3a9300005000009,0x84e000228e41df1d8f10,0x8000001d9793a0002255,0x11d0001c180001c40bb,0x4b8c00000034bc65400,0xc1c000000000025a00,0x5d0000000000440f5fc0],#[0xa4200049983980000002,0xcc0e9354f9132000284b,0x1ad4e5341f041e63590a,0x8c42c3a926c905cd9547,0xea1441d20496acc00199,0xcb5644400000000041,0x7000000d447da4f40000,0x8fa0002bcc000c7e0,0x73833bf08be785bc8000,0xa00015e4baa070000000,0x2c58000000039286f59,0xb451872bb7a1500,0x8000000081400000000,0xcb3031000388a0000,0x20324ab94851c8000,0x8538002dbc1f1,0x20e7000000000018e000,0x1d1f127092f00004875b,0x45d00000831580a,0x83c000000c192c1552a0,0x3880000012d054b7,0x2644001ae498642d3530,0x9ee28720000001185000,0xc88800010871026ae710,0x12dc50b0000001934cf,0x71a15d922a00061d40,0xd3a0001636b0a4020000,0x8b40000000000d692b02,0xcb5c320000000,0x8e4574041600086f000,0x384b800069180cc00000,0xc0500015ac0004c904],#[0x62200011f800337e0,0x2910003450000e907410,0x362c0002ccd7d0003dd3,0x185a56a8001351221cdc,0x6b101b424b000000000,0x3d5d721c800000000000,0x3380011fe00038725710,0x1862074cf66fb2a942d5,0x17b8003c0a000e5b8000,0x40010c195500020b2045,0xd491db0ccff81a000558,0xe401600009a827525064,0x5700100001e800000061,0x2a4b8edcfe50aac0ce,0x53f80000000000000,0x2c3c0000000e2cc67482,0xe000135a1dc04dadb000,0xa64ec001b0252790bb04,0x1a7b0000000000000c4,0x8ac75c3ac00001ac0c00,0x2794ed2]]
def g254D11 := limbs80 #[#[0xa8540a4144132164ffef,0x542ac3546a0d31a43582,0x2a08802b2d64aa958aa9,0x2ef77331d54933b97488,0x811283ddeab3177ab4e2,0x8280050c040184068685,0x315131a0a1018020007,0xf9b40cd0061f1c0b1e1b,0x5f8004cfee0076fc9021,0xbdfc9021fc803bdcf404,0xbfe0b70499018fe39384,0xe00a0ffc00267fe38b04,0x4019e805be7900141f30,0x1cd043]]
def g254H11 := limbs80 #[#[0x40058002503172204a83,0x40014082165c0980,0xc1810c00309000028104,0x8d383c002261c191060,0x4065000200404810612,0xcd800c92002550410040,0x397000003d40000004d1,0x128400000a1e00019,0x5e000007190008f40000,0x413e800966000002a80,0x34f3468d78d800633cf2,0xe800000868000020be00,0x2d00024115e8e84b03b0,0x16b2c438c6044e0012da,0xd9079488c33308d27a0b,0x13e63a70ea4d90d77af,0xd6963443170000006f60,0x42429d21400281001915,0xace75bab38000010f000,0xe90004b20010500022,0x98eacaa9c6a0000001f0,0x8cf60c2fa574006a4001,0xdc0003463736a5d,0xa621a4d726a4a8edcb40,0x128ab0000ee399e286,0xe0000000089c0000069c,0x58000700000005605408,0x1d040000823f07a1321,0x5452c8962a8e96b60101,0xfe54ab40968f96c0ef04,0x138340001c00128c84ea,0xd88002b9086a255a6484],#[0x85000000097001,0x106c0003056000,0x44bd3e0000,0xca8103c000122000000,0x9ed2ce6a06cc001a4000,0x141664d4aa180041550,0x223a50006180008be8e0,0xe9500087926257ce88fe,0x42625ff4062607356f36,0x15c84d49b0011740069,0x85e888000005a7497890,0x1160000010d0000000e4,0x6834a6c171700000000,0x4200d9b1056000000000,0x91a0011f398c631bf97c,0x3f88a41f968002ab,0x2754a384f2f00000,0x4c0004039a55700080e0,0x2460000000000000018b,0x116e0150c5a00b200000,0x11ae20b00093a0012946,0x5b753a220010440cb745,0x4000004ee00043c55471,0x8f799a8706a65c0a]]
def g254D12 (j : Nat) := if j=0 then 0x305080c101003ff else 0
def g254H12 := limbs80 #[#[0x18a000000140000012,0x109869d4400019,0xb12000082559800000e0,0x1d24e560000000000009,0xa20001841fa10c000,0x1800000000001160]]
def g254L : Nat → Packing
  | 6 => (1,6,7,0,0,0,0,g254D6)
  | 7 => (42,5,7,1900580,86,10,1082,g254D7)
  | 8 => (422,4,7,7471341,120,14,1253,g254D8)
  | 9 => (798,3,7,3276944,104,15,1226,g254D9)
  | 10 => (186,2,7,655375,68,13,1125,g254D10)
  | 11 => (18,1,7,131073,16,9,1052,g254D11)
  | 12 => (1,0,7,0,0,0,0,g254D12)
  | _ => emptyPacking
def g254I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 2 0 0 g254H7
  | 8 => lookupShort 13 443 1 9 6 1 g254H8
  | 9 => lookupShort 141 613 10 12 9 1 g254H9
  | 10 => lookupShort 266 1579 6 13 10 1 g254H10
  | 11 => lookupShort 61 367 7 11 8 1 g254H11
  | 12 => lookupShort 5 59 1 8 5 1 g254H12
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
def g255D9 := limbs80 #[#[0x5d162505215916250521,0x5d172505215d96250521,0x61976505215d97250521,0x61172585215d17258521,0xe517258521e117258521,0x61d76585215d97458521,0x5db94585215db8458521,0x61164589215d16458921,0x5d97458921e1d6458921,0x61d76589216117458921,0x66175591215db8458921,0x611625c521591625c521,0x5d5645c521e11625c521,0x619755c5215d9645c521,0x619765c521e19755c521,0x5d7845c5215d5845c521,0x5d1645c9215db845c521,0x611745c9215d9645c921,0x619765c921e19745c921,0xe19745c9325db845c921,0xe19755cd325db845c932,0x5d564589425d7845cd32,0xe1d645894261d6458942,0x68575589425917358942,0x619745c94261d7658942,0x619765c942e19745c942,0x619915d542e9d865d542,0x619935d542e8d915d542,0x5d162e054259162e0542,0x5d172e05425d962e0542,0x65975e05425d972e0542,0x693825c561e91825c561],#[0x68b845c961e91825c961,0x6857559162687945c961,0x593915c962687845c962,0x687945c962693915c962,0x5d172e056268b915d162,0x65174e056265172e0562,0x68575e11625d594e0562,0x591625097165173e0963,0xe5975509716597550971,0x68b9458d726879458971,0x6caf63db1dd5768bf25f,0x3bcbdb5ed5766bb2fd97,0xef35795dc9ee4ef0bf7d,0xd7d55e9af4bba57d1ee8,0xbf753b69daeecf7677a,0xd2be55f1af8afc3de1df,0xfa2fcd3e59f1cf8afa73,0x1f8bfc4fca7e33f0bf54,0x4e02be1c056c380bd750,0x9c69c0dcbb0177a700eb,0x181d2c3039597053b0e0,0xcacb049d8608e74c0e9e,0xb089d760f4b081a065c2,0x4da7189b502a55d84ceb,0x52d5b08584ed05c0c38d,0x42ea6275d8bd0ba97b57,0xc7936a0d2ad4199d7631,0x6ed0da6d32055a63eaf4,0x748cb8e13b43a336870,0x7cb8f8d971f52ea3c96e,0x929976244b68409edc7c,0xfb426934e5126a08c4cb],#[0x47172c8d26a112cd4210,0xf68952699310da2423b6,0x535d9faababf07b72a1,0xee2858bacf3d768492ed,0x39ebb524175a41363441,0xda2951a654934ca086d1,0x85da7711b2ee2a5d5c0a,0x9774b34ee665d9cafd3b,0xafb2cf16e99dc4cb3b7d,0x62b49ec5658baae07b77,0xc86c5911d8b10fb1604b,0xda544ca4901b1681f62c,0x22d24537a798f2ed2df5,0xb4839768e92ed10e5da3,0x6d757d0aeb38e5da99cb,0x3578362ad95da034bb3e,0xc70cd98619b19d9afc1b,0x734bece18fdbb71fb76a,0xfc0ca098064032000576,0xa1e61c41a41821561220,0x3142e62c629826424621,0x684324083da3b038034a,0x25945665284fa4c64a44,0x7066d06a266e6386085d,0x2a8027da7b479476e72e,0x89268fc8ce89c87c8528,0xa5ca26a089d69b697694,0xe8bb8b8cb60af6acaa92,0xcd0acc8c90c5ac3ac12b,0xde2dc0da6d8cd72d46d2,0x3cf22eeaec8e5ce30e0e,0x302affcfc4fa6f86f5ef],#[0x17f15112d0f50c909106,0x3f2f129b2612291ef1b7,0xf4eb49345941f3e53973,0x701d3e0008103880480f,0xfa84a034a0d3e02078f0,0x2511340f8067e07115c0,0x7400742b801b80606c8,0x1996c38021d0ee82c130,0x509803e81a2134624c0e,0x201a4149820080822ec1,0x44894434041644682085,0x18899706ce6504123538,0x16660c01d02e780f264e,0x43a00d913043e43f10d8,0x804760cd0101e40e9224,0x1006818914b01c061a88,0x1b83847401f020109846,0xaf06d0740dc87b505c8,0x2ac3b21c0760353c05e,0x9244e7872c4680c23db,0x9d5c38034158a8721aa,0x6224c12041817a0d082d,0x2095e814e5cf041141d0,0x5a24e1d70df063c0b91,0x83c23707702492ed8225,0xa834fda98fbeb4c74e24,0x39a9073a10fdc1507ce0,0x1aad0b750b6e851e6b18,0x5baa0cc9146dcc62e6a4,0x920c2b8b18ea107e0630,0xf4820e05630cc06c8007,0x40e2f4c8be843cc32c74],#[0x2c7aa3541e458818e388,0xd9231a31e2086484aae,0x4834f6a63068d5079ea3,0xcc83eda8c7ed3241a346,0xe711830780426cca19bc,0x779c462f5047388e6508,0x97e098ebc89730873148,0xe70249ca16c650ca1e31,0x22fc131d791039e00421,0x45074ea920e5d5241992,0xdff3f5e324ce34862f0,0x3e6fa6358f50cec9a200,0x77ad5075e45a8b05bf24,0xdcc090f808084864c183,0x4301980cc07ef9c1180,0x9a5ac9a27302798144e6,0xd8506e60400004ff9741,0x13381df711b9810c070f,0x5b0607f10e9e0b60cc9,0xb526306bf583012f456f,0x51cc7a435e10b4e00a8e,0x301bfc41d9d4251edc01,0xefea30d0fc8e8387f188,0x6648c30006ff51850001,0x81668c0cf0435c2800af,0x530c96061a3010f0d1a1,0xee369460a79993]]
def g255H9 (j : Nat) := if j=0 then 0x64009 else 0
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x505215c9414856250521,0x48586505215d94148575,0xe1d41487865052161d41,0x585215d1614857258521,0x48587585216116148576,0xe1161485975852165161,0x58521e51614878758521,0x48574589215916248797,0x61d6248584589215d962,0x58921e11624859458921,0x48575591215d16448787,0x6616448587591215d964,0x59121e1d644869859121,0x485625c521e616448797,0x5d971485755c52159171,0x5c52161971485845c521,0x485645c921e197148784,0x61172485765c9215d172,0x5c92165172485865c921,0x485765d121e197248784,0xa6174485985d12161974,0x5d121e5974487865d121,0x487865d5216197548798,0x66176485875d92161976,0x611215d9844857561121,0x485966112161d8448586,0xe5d84487966112165d84,0x61921651864858761921,0x4859461d21e5d8648794,0x5d7844879661d21e5187,0xe192165b8448576e1121,0x4c996e1d216538748594],#[0x661644c987591325d164,0x5c932591724ca9859132,0x4cb865c932e11724c974,0xe11734c9755cd3259173,0x5cd32e51734cb865cd32,0x4cb865d132a61744cb96,0xe59874cb9461d32e1975,0xe11325db844c975e1132,0x4c994e193265f844c996,0x5cd62509645894265f86,0x589425d5625097458942,0x509875894260d6250976,0xe1d62509935894264562,0x58d425d9635097358d42,0x509635c942e616350998,0x60d72509765c9425d172,0x5c94264572509865c942,0x509755cd42e197250993,0xe5973509985cd4260d73,0x5d5426197550b985cd42,0x509965d54264d7550991,0x61d76509865d942e1975,0x6054258981509985d942,0x50987605426198150972,0x61d865098760d4261983,0x6194264d865099161942,0x5099361d42e5d8650b91,0x58b8150b9661d42e4587,0xe05425d78150972e0542,0x50997e054265b8150976,0x6478750997e194264786,0x509615c94258596e1d42],#[0x585985096165d4258576,0xe5d425878750961a6142,0x5c561509715879850961,0x585765c961e097158582,0x64572585845c96160972,0x5c96166172585945c961,0x587945c961e117258698,0x61d825857660961e6172,0x61d61649875879460961,0x58992e1d616538258792,0x5d172589645c9625d564,0x5c96261172589835c962,0x589945c96264d7258991,0xe517258b915c962e1172,0x5cd6260d73589645cd62,0x58b845cd626617358984,0x6117458b985cd62e5173,0x5d16266174589925d162,0x58b935d162e457458a98,0x66175589915d562e6174,0x605625c9815896460562,0x5896460d6261d8158976,0x5d5845898760d625d983,0x61d6261d845897661162,0x58b9161d626518758993,0x5d38158972e0562e5187,0xe11625d78458994e0562,0x58d94e1d626478758991,0x5cf8258f9261d63e4973,0x50971589425c594e0963,0x5c591509715d9425c575,0x591625c7965097165942],#[0x58971651625c59158971,0x5cb8458d72611635cb94,0x5d1835cb9858d72e5163,0xe05725d9845c97660d72,0x5c991e1172653835c994,0x64b865cd94e097365386,0x61975e59825d79460975,0x7ee7de77e6fe5fe3ff92,0xbeb7eafe9fe97e7fe7f6,0xed7eceebfebf6beebdeb,0xfaef6ef5eef6eeedf6de,0x7f2ff1feff6feefe6fb6,0xf4ef3ff3f73ef3df3bf3,0x6bf6af5ef5bf5af57f4f,0xef7e777f7776ff6f76ef,0xf9af97f97795f8ff8f78,0xb6faf7aefaaf9f79ef9b,0x7fbf7be7bb7bafb7fb77,0xfcffcf7cefce7cbfcafc,0xdafda7d7fd77d6fd67d5,0xafea7e7fe6fe2fdefde7,0x2003fa7f7ff6ff67ee7e,0xe0a96bb022a2e801b6b,0xba8a25aec24a0ba891ab,0x70c2670c3099c2ea2a70,0x8c3855f308136ac309dc,0xc2eab368c30b9d3082d6,0x6fc3179baea5f6abb2cd,0xac2ea6e74ba281f2c89f,0xe58cb9b9f70e6e7cc39b,0xc94b2e7092bb1c1672e6,0x7d75c31f5d30c7d68c39],#[0x3b8474e8968c31f94f2c,0xec692ba31932ecce68bb,0xabdd32eccf68bb3348b4,0xec00bcba8030ae8006eb,0xcb802370e008cc3802ea,0xf4e0036d38019f2e0066,0xdc3006330c01acbb004d,0xdf4c0167cb0059b2c018,0x80c300e170c0284c3008,0xd748041ed400deb0e03,0x449cb811232e048bd201,0x19272e0648cb8187f4e0,0x81ed301c7f4c051ed38,0x223708088cc2022b2e8,0xc0b1ed40266aec0967ca,0x302e02ec0b84ba82cb74,0x4e0b49cb82d232e0b81d,0xcb83e02ec0f84ba83c7f,0xf440d1ed383d272e0f48,0x8c38457aec1162ba844d,0x6b0e0a0cd3845270e114,0xdd20387b48101fd2032,0x2330824bab2090334812,0x59abb09692ea258dc209,0xa0a74e28a4ba8a07b502,0x2a7bd38a07f4c287abb0,0x9e930c261ed30a9eaec,0xe291fd20a4a74e299ac3,0xa04eeb42131ed20adef4,0xe13b2ba84ee30813b8b,0xcb84d732e137fc384dfb,0x308142bd384cab4e135d],#[0xcd40515b2e1498bb0522,0xfaec1682ba858af4c161,0x47cb8591b2e167fd3059,0x5faec1982ba864774e16,0x81cd38651f2e1946cb86,0x6877481798c3854df421,0x2c98bb0b2aae82c1cd20,0xb6b3422d1cd40b09b4e,0xc2d79c30b5e30c2daac2,0xb0bc9f4e2f27d30b55f2,0x4e2f1dd30bd1f2c2f78b,0xd08c4734c3278bb0c9e7,0x7483027d38c2630c2e37,0x4bb06c73483379d38c07,0xfb301d6cc387503301c9,0xd488463482100d4878,0xc67481f00d4088334222,0xf0bd107c37421f15d307,0x7cff4c1f47d107d27421,0x2014d308063482001d38,0xd02b44230cd088c0352,0x83801d48d4f330346cc3,0x40e433423900d48e0634,0x42360dd08d84f4e3600d,0xd20dcf74e3601d30d927,0x3423a00d48dc4b4e3718,0xfcb1086748420ad10e83,0x5524141cb100f72e433,0x1fd0914034e461fd0910,0xfb2c5040cb13c034c47,0xb01d39440352503ccb94,0xf5b30e3d16d20f05f483],#[0x3f13d20f9b74e3d15d20,0x924f72e483dd38fc0748,0x84b00d39287744491fd0,0x31347f424c01d3948034,0x485401d314c03484e00d,0xbaaca6aecb1a4baac407,0xb48b329d3aca6aecb2a4,0xecbaaa62eca9aaba2a47,0x3342af01d42ac0352ae4,0xdd0ab07744ac00d42bc,0x3342b01cd12b4174cac,0xb98bb2d66aecb704d32c,0xf00352bb6cbb2ec7344b,0xb900d42f13aecbc0cd0a,0xae84b4eba1cd12e84f4e,0xebe04d32f43342bd00d4,0xb30d02eac33dcbafd3f2,0x48c400d2308074ec33eb,0xbabe6e2c8f9a4babf007,0x72cfa50cb3ea62ecf9a2,0xcd0bf80750fd4ecb3ed4,0x6aed00a4bac000350fe0,0x50bac0833430290babfe,0x6aae85900d44093aed02,0xa79c31689b4e5998bb16,0x70734c5b78bb16c9f4c5,0x5f45cb17e7aea5d1cd21,0x180234c6145c31846b4c,0x25694bb1542348621ad2,0x2160574c5719d215c075,0x526418d2190534c5818d,0xcb1a5032c6812d398c03],#[0x74c6b01d39a80352693e,0x1d21b4074e6c16d21940,0xe2c89100d219c034c660,0x57cba4aaae8925dcb246,0xe22e89f3dcba50ff2c93,0xf46cba7dfaec9f82baa7,0x81e2eca01dd3a7c734e9,0xa240cb284774ca046cb2,0xa8c0352a23ccba88fb2c,0x875b8b21d4074ca401d3,0x21ce8aea6fb8b21bccf4,0x4876b8b21d8af4c73b8b,0xd31c2e32e6eb8c39b8cf,0xf4c7498c39caab2e70b8,0xcd09ddff4c741dd09d0a,0x62ec7caaba1f2aae8811,0xaaba2089f4e7faaba1fe,0xaab2c7daac31f4cf4882,0x1dd0a009f4e8098c31f,0xe67aea781cd0a0de74e8,0x850ad11ec2f447a6cc39,0x21dcf0c8472c32127aea,0xc950ad12202f448600d4,0x3a24bf468a3dcba58ff2,0x428d73d3a245f428925d,0xd0a39b30e8e17d42305b,0x74c8f13d0a3db74e8e15,0xdd3a40ff4c9001d0a41b,0x7744983dcba5c574c973,0xd0a6c77449900d3a68,0x34c9d01d0a98074ea5,0x801d329c03429e1dd127],#[0x815f2ee198bb3840742a,0xee3dcbb8d3f2ee25bca3,0x3bd0b28ef46ca3b9e2e8,0xaf000d4bbcf32eef6cbb,0xb328074ef03ebb3c102e,0xecc80ad233972c8ce98b,0xd332e62eccb27d3b2262,0xb08c798d3b1ae328c62b,0x7d3b2662ecc998d331ea,0xaf4ccc98bb3307342cd2,0x90bab427aead10ad0b3c,0x8174cd300d4355caead4,0x55bca390134cd60ad135,0x6c2b44db3dcbb993f2ee,0xd800d436c134cdb4ebb3,0x3702b44dc5ccb36262ec,0xed794bb35c0350dc04d3,0x2368174cd913d3b65db0,0x44dd00d4b684b4eda18d,0xcbba1472ee704d33742b,0xaecf240babc8f72ee94f,0x1d137cbf46de01d3bc8f,0x574ceb15d33a80348ec3,0x1d0bd00748f300d0bb4,0x5b2ed0401d3428f2ed0a,0x600d44153aed050ad141,0x2d3f2d0855ca41c0b4f0,0xd3cbb4313f2d0901d34,0x3e102eaf844ca3dc0743,0x8f608d23d4074ef83ebb,0x344007490f01d3438034,0x2e0f06d24481b491106d],#[0xba2d6732eaa3bd22ca3b,0x2ecb89cbb2d8e748b5ae,0xed22f43f48b99ccc2d27,0x2b0ec060bb30192eac00,0xa6cb3e88748c10ed3b01,0x672ed01a6bac06732cfb,0x49cc39e6fb4671bed09c,0x2e1f0c8a86c322a9b0c8,0xc5a6bab4a1f0c8b86c32,0xbc61b42f1b4d1b16d342,0xc8bc0c322a72ed0386d1,0x30346e7c0d0b9f030,0xc020c034004c806e0078,0x25821503c406840b8012,0xd1418b02e805600a181,0x207ec0f2c1d4038606c8,0x9d850909b01268231043,0x199431785ed0b4e15f02,0x40e6c1c3837b86e20d4e,0xfd87e20fa01eb83cb876,0x21884218830103e20303,0xf117622a844b088510e6,0xa78932122c23c447008c,0x27704e009a8131025ac4,0x414a629085128a1313f6,0x758acd156c2a5c53c0a6,0x2df05b48b3e165c2c405,0x180e2f845e70baf1726,0x500c8218e431686208c2,0x34ec6878cf619ae32e06,0x21b8636786c28d6f1aaa,0x500e751cb438f47008de],#[0x3c3877a8ede1d943acc7,0x41f443e207b88f4e1e56,0x31103f202a40047ea8fc,0x438086410b4213442008,0x422d04524897111a21f8,0x13120923da47288d7118,0x4ad494c128024c849109,0xe26764c7497f92de2596,0xee93b427264de09b0934,0x5168a1f942628264fe89,0xa29dc5344a59149428ec,0xd295852ace551ca93150,0x58d4b0d15fe2bc6570ca,0xc2d845aa8b4796772cb0,0xaf97422e4a5c28b7796d,0x5f40bdd17a72f1a5dd4b,0x730b060f0c0f18012fdc,0x8198e431a262dcc4a187,0x661ccb6995232586464c,0x833e26798ce799bc3342,0x4a9a7f34c86900d121a0,0x6c7cd839aeb359e6aa4d,0x337706e74dbb9b5e366e,0x241c2e38407020df71bd,0x72fce529c9438f87180e,0xf3ad87488e849cf239a8,0x491e4b3c627840eeb1da,0x7d48f9a9f223e127b18f,0x83fd67f30fd61f903ed8,0x50208540d68135016200,0x84a908920f841ae82e90,0x7436a86410bb2160428a],#[0x34224e446c88790fc21d,0x8dcd1a1a2ff457c8a191,0xb48d0912921ba3f94786,0xb725394a369361259a47,0x98452fa25db4b8496852,0xb4d509a29337264c4c5c,0xafa7424e429c0537226c,0x9fc13e927b84f409df13,0x250d2a14541ea8235020,0x8028e651a4a2e9451288,0xa6194ada9475264a4654,0x45442a81d4f529d0534e,0x542a945502a9bd52e2a3,0xaca15822ae0559aaaed5,0xf5790ae815c4ab6f569e,0x6e2cb4592ab1a9613abe,0xb6d56c1ad575a5eb3ed6,0x55cd4b92d70f2e035bbe,0xad2f305e2ebb9d75a2e8,0xc0757fcafd25f58bdfd7,0x461dec2d583f30676086,0x7b1ef6378c58589a311,0xcae5943b26e649cc8b99,0xa66c0cd01995b30965c2,0x1f341167c0cf059cbb37,0xd315a53b48568e4d145a,0x26a80d4b5a8934f769ae,0xf2b5bc6b52d62dab8355,0xd9b5b27b63f6c4ed801a,0xe6dd4db25b5b36a26d02,0xcb37806ec8dd15b95b70,0xe185c1cb8146fcadf15b],#[0x67280e461c7438c57128,0x1fb9ff73a8e6edccab96,0xeb5dd613aa2751ae9d1d,0xe76c8ed31d963b1975f2,0x143c0877d2eed5dcbbb7,0xf39de613c9e78eaf105e,0x17b68f641eb43d357a1c,0x3d3e5f7c84f8a5f02bde,0xfc5df7abee17d90fa9df,0xb7f2efe01fb1bf507e64,0x31c04080430035ff4bfc,0x3be06e40bf8133020a0,0x182fb05820a3c12f821d,0x1041ff83c107020d3419,0xb6e165c29884d509221,0x887290dce1ad4339861f,0x37443088350fea1ed43b,0x15ea2a1450489b512722,0x58cf7192230ec5e98b5b,0xda47888eb91c8e37546a,0x1d244d486190451f8e3,0x1f41a41c42041f383bc0,0x3ac141e3c3819c1ffc04,0xc119c1820006044b4174,0x7c0d006c053817c2380,0x505041301b2c3b03815c,0x81d811741801e0d00fa0,0x10407740c0481201aac1,0x90401340840e81f806a,0xd44510405b8190d00142,0x6986341dc1401814f00,0x3ac0e0588e800d415839],#[0x41e44818e128171c45c,0x4c0ef06d0610488d01a,0x3a1378204740f1c1d15d,0xa06005ccc820d87586e4,0xc280ff06215c84802c41,0x94c480400b513512b020,0x81ad44906d8201460681,0x84382a83800048646182,0x480800720940784a9845,0x604105214b0764c8cb98,0x1789a982dc280a89608f,0xc16812507d4280e4184,0x684246c90446047c4164,0x81742010704846d46284,0x4416c87c1bec1008cc39,0x8d044e88a943ac201824,0x81601641fc1604e4264b,0xea80d0150da42b42908e,0x1580c605f0420ea0190,0x46c1608a41b80a608ac6,0x64c441ce476820431475,0xc860176071c201e50a80,0x11d80e02e87686c4c81e,0x885c120901c8140494,0x10880cc86cc30c261181,0x9388e50e21390f24180a,0x6c4b103909814a82c82c,0xc9150e50908cf446c460,0x84e0f384083803140c12,0x1813c1d781c8fc844156,0x419081541983ec29c04c,0x863c181e850d02e4b606],#[0xb2c1e848c3c1c1c08457,0x80f480c562c0a0a900c8,0xb742449386d1a80dc08,0xe887415286a05418a10d,0xc0ae86250447009c09a8,0x432030a2243088d2041d,0x723ccca9100a9a9fe8f6,0xe656248143a7dea25826,0x47d406db083002221ff,0xa8db0e1ce30a2b7f0d9c,0x45269f13c6a89a19fe,0xe8cb8287b7c81d9b2c28,0x10dffd360ec8034029e3,0xa680286e7fd19c2ce005,0x99e9f417859c00a225ee,0x638992f00688ff987540,0x28447c950a1334d79325,0xa84cca3f8b89191f60a,0xc68f80631d88289effcd,0x102242879efac085a24a,0x8c9fc50430828957e4fe,0x800934025d35a288a1c1,0xf7fd90610513d872e1,0x1a084d7bf940c849259c,0xe6151e144f7837fd78d2,0x3fb70fef4850e037e037,0x5109fff195042301135b,0x486a3a4397b6efaa3860,0xae452688bc5481a485cf,0xc4847f30210c0a9bad80,0x8303c8f1c1c00843d7,0x9c188b8479c188b8478e],#[0x39181e465c23abd08147,0xc8e4732a8647239d8432,0x8efe26463e62c05206c8,0x1ee0c917819468fec083,0x1c1903dc18f171c030ea,0x1e471da0c757a1028c38,0x610c8e46472387ee1418,0xe63a3e41d470f4b32127,0x13af4864cbf7f0551853,0x57f9946855942ce99599,0x7b9ebc893d790c3e91fb,0xd81c974287d23a3e90d4,0x1741d6a91f9979c5d076,0xe1f70a845942ad3e63e7,0x2579546a793328fbc698,0xc6a7a9b62194a5d3a63c,0xd31a634c66f034187d7c,0xbf71d4677d4880a42e9,0xfb544f91614429f90ea3,0x52ef81e44ed2193223f,0x245ebc879c18a4a0770a,0xc80a30e3f31cf5e43a1d,0x9beef608477b3d810997,0xdf722684e6aba0ca3b31,0xe8219df65a5255286c8c,0xc2fe960ca1763e33152e,0xdc4083af2c18fadf2064,0x8e1f1020d7741137410e,0x51abcc483bf8238bc012,0x96521a97dcd820e4f809,0x21dd5a06a4ce50464bb9,0x38f8464e7e8241e72823],#[0xc818e2f83a8c03f4f990,0x4ce0c417ea1f3f4120db,0xf9b32379708c88f8d018,0x20d77a222f443de88611,0x57198a954ae5e9092f21,0xe8875edc63ee1903261f,0xe50464f7d590623d044d,0x30840e3e1191ef204a3c,0x83e3c80a393f0751ca0d,0x7fd19468fcc0184e7d43,0xb3246dfd83217b708c99,0x427b15063f4b848a9d39,0xcbe52424bc8483ae5646,0xa55061e88c7855b9a139,0x6b910fdc84830f4463a7,0x8be4c5193ec683b6ac10,0x187a231c628c787c84a3,0x2428e314635c887ee424,0xd04644fa90326c44373c,0xd478f459a136db028fbe,0xe7fc8c727b424292cc2f,0x21a47ac726c6868c7621,0x18bc04835704dc121762,0xc167a41e05c9074fb74,0x9923b231a028e8ec7b11,0x4f0d87a92ac31a8f3ea9,0x522f221a47ac72e8d20e,0x62994786e8146a7cbe40,0xa8c15490de0c79e40c78,0x1edf2398d491f6a6313f,0x347b89075cc81925e424,0x56083a4883d918f3fe46],#[0x3d118c9f3120dbc818f5,0x428c7a0864a764186c8c,0x428bb79541e6566373c0,0x210a29dc1ef5309eb5c8,0xf88c124cc057f91a827d,0xa0a105fe6da0a19c2882,0x11f8100515cd5741dbf6,0xc3ee31cb026877e02793,0xb1bbf074f07400002894,0x4463e3f0351c3d828f48,0xe2fa628def525e291bf,0xf8a907f3a8e30f87280b,0x2e31f8b2126f00c0a93d,0xec2f5418bf550758d413,0xfa8848da5dcca3a73120,0x15e083cf6463cfc818f2,0x214e6836782080af0418,0x5086fe8e1427de34e0a9,0xcfa63dbf8312a931f4d0,0xbdb8e8f3fe463af8463a,0x28917bb378fa72687a,0xe5d2800d60e7fcea9bef,0xee21e228050f05c22bf4,0x4e0c60013f7cba010518,0x800144730009aaafc50f,0xf406a3d71050fc88fb7d,0xa60da2b502814fb110e0,0xd9a50e30a2a0f2cc8149,0x9f6143ddeb01466fc829,0xb1e45cca282a6f78004f,0x9c99070ecc8321e18261,0x320644b8a651f7b59192],#[0x64e3c80a3a3af83a933c,0xc71d8510fc349953a736,0x8861a5f84851bde4028c,0x904f4954627c46a315e0,0xf72120c3d118c443e00a,0xb910d97c42b0ccec54a3,0x31e9ea5123a412b6cd06,0x63cf206389ee00c36e98,0xfa98c1b66835e44386f0,0xcc8e9043d043087d31d7,0x2cd8abba084420ff0d32,0x6af8a3a7e9a0ea35f0d3,0xf2040a92f311cb6e1073,0x4e0af3119da097988d2f,0xf899799411da097988ed,0x4ce0a933edc30996b86d,0xb1f3b79074f030509f7d,0x86e02939ddf46e61638c,0x1144e8e9f3ab1051037f,0xc97ca5c7ce6bacf09200,0xbecbe61788970427d6bf,0x1ba846110e0c3a82109d,0xd21910cce2f17910aafd,0x3337ddbe4443014def93,0x50607cc82d48187fee0,0x7b6cc84ebfc495686579,0x3994bbbb9344ba39834f,0x33f0b0d0ff910d050a1c,0xed1662e161a59070ff87,0xc7c1190cfd789346a416,0x7f5c066627d9062217bf,0x27e28815251e13465236],#[0x442870f58c7dfad29aca,0xc3f291a21441bffa2421,0x9537d30eafa4d3949cdd,0x1680414741f994a61a94,0x7e0a1c16fc0ed18016e3,0x2a3473bb85d860d706d1,0x397a21c84019de8c3b3e,0xc281f78f4a1554c997b6,0x526bfb504142bbeaac0a,0x697c02b0e63c8777a2b6,0xcac2d0bbf1a245333949,0xfbbe71a1a94e414203fc,0x1a62463ff0a28152a3c9,0xf82c4421a6249f1cd123,0xb25718676826d37f147e,0x21ec12bd06832734d07d,0x464e69a0f67168c33b41,0xb8b209721b5c4175738d,0xc68bc0a82b13593041c,0xacea1f5e32947b2841ea,0x61893435d34355e40561,0x40aa35bfe008a459e18a,0x2a8e5a096c273b790777,0xb0751308b862c798eef0,0x18ba89845c3671c78322,0x37fa52343361e4650291,0xd183021803bfc552ca53,0xa8c221fb87704b2b3fe5,0x102922ff22002939c9cb,0x42b7cbf711186713f01,0x97010297de4106eff554,0xe0d68fecc8871851317b],#[0x1d3d020f9a192ff9d850,0x5492b8439bf680a395c2,0xd3e3102f00061c9ca29,0x367c820e35c18ea7ea03,0xe31845377a150cb4ea08,0xfe8028ea7c00618107d2,0x39f164c0a443d3a820dc,0x9b81594a4f3e310c0529,0x433bf70550be7e9500a4,0xfdc96518f5368f5840cc,0xacec052912fc3c05291c,0xde078b5265e9c6c0aa96,0x80a3c76041d1e1346520,0x656673eaa587b810677e,0x7831530aa0ce61701871,0xc0a3061c1074f5740420,0xc658eee32947ae20aedd,0xff1546b717e6145054d1,0x6051c36414172d655235,0xebe79946955a752918e5,0x71947dff7c1432c71963,0x38ec3b9d815870f608ef,0xb3a8eb5fcc759f4c662f,0xe9794c21e821a3a41650,0xd478733f01b0e6fe4028,0x1f0ba12bd6b81f998040,0xa8a32981ebe180048614,0xf6f3a7054cb2851697c3,0x96ae328367f00090a029,0x3a9327841187ac2e83ef,0x4c2e84251f43a130e8c8,0x1a26a9e63974d0e84d6],#[0xae180048606301bf7cbc,0x8537e54aecfb030225df,0xa663055dbaa1decf8004,0xa6a3fd18c1576ea7939a,0x718b80344cdf153d2986,0x2d5f3a001b09d36bc00b,0x6ec18e3561c2f061b09d,0xba06044831abf99b0a0c,0xd9e3dd5e88e7c1ad1fd9,0x96cf84458fa53d4f8b34,0x1b91937a9400b2b937a,0xd98d551762617c01a94,0x5181c310a6a8014fec00,0x8887b73e9beeaf4435e0,0x9f8b537dd5e]]
def g255H10 := limbs80 #[#[0xa3c9806c280800618100,0x880109ce9d24046890,0x8c5438e000c60b160e,0xa000000018b0585f7004,0x28000087c00804000996,0xcc5c0bf2b38d7758c09b,0xad8839cc00601c8e8b83,0x46b2a001105792103b4,0x72354757d5700089c280,0x814f0fd00001a6375738,0x40034c4afac8bc84d54c,0x2cb16600183003cf0020,0x292000db9455586fda23,0xe000cb000ce8e91b6642,0xf2a29800000d10679b63,0x56e1400000543d413d3,0x5096810024b5076c4300,0xc0da2888e352ec00075a,0x6180082b4002ce4d84c8,0x5939432bb64c4485b244,0x3f8800060dd000000000,0x2e0a88e40598b542c266,0x8900096a610c4490021,0x909f3b9446b94b9a61a2,0x98d233c0dcc597d7c72a,0xf868ae54151521e866e,0xcf40043400000000000,0xa40]]
set_option maxRecDepth 16000 in
def g255D11 := limbs80 #[#[0x59121589215852150521,0x5d5215d1215c9215c521,0x61d2161921611215d921,0x50d32e1d21e1921e1121,0x5cd325c9325913258d32,0x61932611325d5325d132,0x58942e1932e113261d32,0x5d5425cd425c94258d42,0x6194260d42605425d942,0xe1942e0d42e054261d42,0x5c9615c56150961e1d42,0xe1d61e096161d6160961,0x5d1625cd625c96259162,0x6116260d62605625d562,0xe1162e0d62e056261d62,0xe096361d635cd63e1d62,0x5d17258d725897150971,0xe05726117260d7260572,0xe0973e1972e1172e0d72,0x619756097560575e1973,0xf7fefedfbbef77eebcff,0xef7fefddf7bdf6febfcf,0xbdf6bebfd77abf3fe7bc,0xfbff7beefd5f9feffdf7,0xbff3fdff7febfbff77ed,0x524baaa497509ffffeff,0xba1d6564368aea4cf5d9,0x7939a8aeaf4e5d98a8,0x8600f2ea0235c8046b10,0x2670e00c61c019c30031,0x2804ce10098c2018d720,0x4c61c0b6bb017975022f],#[0x8820bcb81159702670e0,0x2cbb0433840863081235,0x202696404670c10c6182,0x697604eaea08be10116c,0x704232e08be1c116c382,0x5f0814b6102aaba05139,0xc14be18296c30555760a,0x95d4480cc06019806272,0x8612ba8c039712072c24,0x3c30725860e032e30065,0xa0198103b0e20861841,0x1971a0328340e5c501ca,0x1c0328380e58581ca0b0,0x328b905d9599c12a0196,0xb4065d710bb2e25755c0,0x5d60a6bac001925e0724,0x917c21255742482ed053,0xc2102b861e5f0c4955d8,0x30f942657084c3e50815,0x7532072c583e58995c31,0xe4f0c54065cc80cb1925,0x2860065cd00ca1a03942,0x4b5c9296b12503963007,0xd0d80cba501964a4aea9,0x96c39b697636eaea6e05,0xb1d139736232e6cbe1cd,0x13963a5f0c74b618eaab,0x63e4b0c7c0659326ba9e,0x33080761d010c320278,0xe9c0645381cba3039146,0x645401cb24039148032,0x5c80ca392d7272032ca0],#[0x9c8b101977242ece495d,0x312f8462aae8c5a59188,0x175600328e935d5909ca,0x6682eccc8e1d810c3b06,0x2ecec95d5d80c8bb1d87,0xf00e51c01c8b80197764,0x5da380ca470194780322,0x400ca48417684032d1c7,0xbb490191923f0d0c065a,0xf019494032328065a48e,0x767e4aeafc0651f94b9b,0x60724f83e49e80cbbf21,0x2938064a600cb4b01949,0x255d8005c94f0b969c17,0x100caba019587012b0c0,0x4acb819587032b280656,0xa029586092b081255902,0x91870523280a4610148b,0x40b23081645902c8cb82,0x2b220e46582c8c305919,0xc0df5d41c2c203857407,0x665c19bc383358706e2e,0x18ccc03359806372e0c,0x2c20695910c37300cda6,0x637860c6b0c1975d834,0x6980c333018d66030dcb,0x126b0c25f5d448dcc063,0xaec246e5c49ac3891b96,0x24d65c49bcb093596126,0x61843ec3073576186f2e,0x50dca0a199810bb0e21c,0xca0a359414372e28d61c],#[0xb3594166f2e28d65c51b,0x91532b04aa550951acb0,0x2e2eca5f5d54c8b92995,0x2ea4665d49bc3a935875,0x4da6148ccc2935985237,0xd15c8c12b9591563730a,0x9acc2b1b94566f08ad75,0x22c1b98566d30ac66615,0x717658faeab06e5161ac,0x1806b24b46e5d61ac3ac,0x332d0175da048b140959,0x906564609acc401b9680,0x459091acc411b9482e2c,0xc8c4b21391962523284a,0x8bb117d75230ae846264,0x911997226f0e44d61c8b,0xd76286d3044d66088dcb,0x326d30506e58a1bc3145,0xaea8645c90c8b1213576,0x84d61d08dcb21358642f,0x5ccdc8c89b35764a372e,0xdc8c39b91933723066e4,0xc19d91633b232276465c,0xc91963b230c76464cec8,0x7638faea72260ce44b99,0x8332e70de1ce1ac39c71,0x6786e60e0ccc1c1b973,0x86e58f1bc31e35863d13,0x1913ebaa21b983c33307,0x8dcba2358744372c88d6,0xb1f7d863efb267df644f,0x5d8740e30c81f660fbec],#[0x74637268c6e4518ccc20,0x6f228cd64518dcba3358,0xe8cd65d19bc9a3359346,0x6e5920dc9a41b91486f2,0xd21ac9a43791486b2290,0x8b9353796486b2c90de4,0xb51b946a6b08d5c591ac,0xb976a6b0ed5c5d9abeba,0x632306c6464589aba391,0x306ca46518c8c2319193,0xc86e5191bc2327164651,0x611b38b2361b98643330,0xb38bb367d756c3728d8d,0xc8b3718760372ed8d61d,0x38584663726ce464998d,0x98666b30cd761d9b8cb3,0xe3722dc6e6199b4c3319,0xeddc5d9bbebab71b936,0x1f64da3ec8b41b976e6b,0x4dc1ac8b87d9868fb28d,0x1ac2445d74886b28e0d6,0x2425d74846b0d1175da2,0x5d748a3731086e5211bc,0x68abaed146e5229ac245,0x372319761a18dcb45358,0xea46e5a31ac3465d768c,0x66115cccc29999753330,0x20cccb409998573328ae,0xcc23299863d330e72665,0x50007000680002661214,0x6400b4813501f803140,0xe052e099410f01ec0374],#[0xd9038b06a40c9017e82b,0x127823b8442082c0f781,0xad6153028d84f209a0,0x2406290c0817702de859,0x1bec37106c60d2a1a003,0xf3e1e183b707420e3e,0x50085c10501ffc3f407d,0x25c04a7892e11f423344,0x3149c28a050009e01362,0x890af415a82ad854a8a7,0x2ef85ce8b7716ac2cdc5,0xb1900317461b8c1417ea,0xd20d781ab4349867c0cb,0x38f87128dfe1bba36fc6,0x91dca3af074f8e781cbe,0xdf0f951ee83d4c7950f0,0x424c82d1032202a3fa47,0x62306457489090f9218c,0x56126d248448708f211b,0x4ea89b49355261c4b889,0x629745230a27141727b4,0xe715a82ae8551ca8b94f,0x5a1cb34963b2c2e5810a,0xf2e945c88b7396b72d44,0x34183830085f24bda976,0x65b4ca1191131c462acc,0xd345267d0ce619aa331e,0x7c9ade35746a14d351a4,0x6ebcdc81b6e369e6cb8d,0x638de7130e119bfe37be,0xad1d313a08736ce5a9c9,0x7868ef99dc83b3c75f0e],#[0x53dd07b0cf4d1e6d3c80,0xe39fa03f187d9cf9d9f1,0x818d01f202440187f90f,0x42088389059209a40fe,0xf121c0433e86090b2a13,0x89a11272237443487fd0,0x46288bc916c22bb451c,0xeb23a647188dc91a9233,0x9255232a43948428fd91,0x4ac494fd28624e7496c,0x27a6264bfc97752da259,0x9c5d372a6c44d3899fd3,0x850029f713d3275e4e7a,0xb929325206a305444284,0xa88d50229e95376a6654,0x155e0ab25554aa70548e,0xe82ba256faad6159f2b1,0xb2d9643ac5a585caff55,0x15b48b5f96a02d1159b6,0x56ae865cceb8f97002dd,0xbe0d7b12f335e06bb797,0x36070c05d7fb2fcb5f54,0x7230c26142c225837305,0xc67d8b3b1426236c3dd8,0xe64c6c90d90b31f36384,0xb233416630cbb9963328,0xd08d9fcb3d96760cdf59,0xc69f8d359a4fb4726890,0xfdb5d86b6ad629aae353,0xdb7db5f36866cc4d8a1a,0x86f56de11ba9b7326e04,0x6eb8a970e6e0f9c0537d],#[0xe68dcc0395c7260e411c,0x374a8e8d5d0dba01739e,0xa23b1475e4eb41d4f3a7,0xefc1de2bba7770aedadd,0xc7966f209e31bc407840,0xc43d6d7aaaf4a1e863ce,0xf979f193e067bc2f6d9e,0x57e52fc2df763ec27d22,0xa3ff97faefea5fbc3f5,0x37205cc08680d301120,0xc837b064e0b941418215,0x53c27f8495089e101c1d,0xe4a1b3c33386030b3e1,0x68877107e1fd43db8779,0x9144ff899f125623b445,0x17322d145828abd14ce2,0x68cf9195e31ac6108be1,0xd8c77b8e831c3236946a,0x22d2440c84f90391f9e3,0x960e0e980f80491591c9,0x460362040c07c60b4148,0xe101040fd0e07c1a40a0,0x40d38730e10181583503,0x5d838210e202c0b06703,0x82f012820168301203a0,0x5c61486207010424117,0xd03d0508c41805407003,0xe1e0240074680818887,0x42a8383a0fc0ef030572,0xe0d10520c11c3b20e821,0x510ec1084e0b8390441f,0xa43a0e10d83f06482c3],#[0x6068402981947447e096,0x306c14f068108a899241,0xb10f8552374610d205a2,0x81c168824770806009a1,0xc0b0198120304a80600f,0xb0ca1082ed0483a14088,0x5ac1017a2124b4209086,0x86c1e86f0678601e1100,0x8288680c60c42d026087,0x2a14827c1c8520a2744a,0x1525b07e1505f6248460,0x28707086434410c20901,0xe4702a1040884908492e,0x4c08882a360dc07013c0,0x132030bc4b208c210b04,0x40444b09603859206c62,0x221f424368350cd0648f,0x401a441a170961852287,0xe943d330c1a7a1f8899f,0x216de022212821f3cb,0xa833f3ffef1703473b3e,0x931483437fe4ab3b9981,0xa8695ddd641042a7fd41,0xa77f8f9d4310490b8206,0xca2d6006bcc6d2c03201,0xebd750c0025027ffd3b8,0x61800898fca3300ccb,0x81a3be50dc03303fe0c4,0xc5ae3628006a4c75c039,0xcfb800678d34a740cc1e,0x482ec6dcf114006a8f5,0x96178e00d0691f5f97b0],#[0x53e5f0049487cc6c0cdd,0xbe2e2067ac61f01957f8,0x4e81917f31fc0080925f,0x7aead41200faf6008f1f,0x7ef7a041223f0d8322fd,0x1a673ec82313ffb120a2,0x33af88183ecb940fc88,0xe607ae360644fff91702,0x3ee0e4851cf49cc10ad3,0x6069ea8449ffbc652048,0xbc1103ffea54080cecfe,0x1267e7f40008eb381126,0x261c9801b27ef5fe3520,0x44ffca8d201213e01ca1,0x70cf1b80685fba1fa402,0x9b2a6a0cad5e1b0654f8,0x6043057e005b7fbc881a,0x20122feb000a19c00fa2,0x20066d3e14881227e80c,0xae9d0328ff00008d9d27,0x81157fec81144e6b8456,0xcc6c0cb1ccd3a0661eb3,0x2811ceec0916909e084c,0x3faa3b8044088e8fdd03,0x10a5c3e881943e698321,0x601a42ba79032c398590,0x5c98124113dfd574adfd,0x68887f8ef5019e137fa,0x21a624a846affe1804ca,0x8708b3c3c114dbbc1630,0xbd5902085de163c228e7,0xf0895cbd00659cd4223],#[0x1666f008dee4d0082176,0x32b578cc0330a4fcd402,0x808c4c5f41a0850acc38,0x731b0330474e81946b98,0xac004363d197800862fd,0xf501c085b3b2e133be69,0x810e0078a1fa4fa088f7,0x5f760b1c08700bfee863,0x26c110356ee8bad82483,0xa0953f9354823861fc37,0xd77ff18c0861ff0b8a42,0x37411d3ffd22002181a5,0x33035cdcf060f0490be7,0x5f3c630222bebf054480,0x4006baf80e85d067f79b,0x360f42180070c1bf5fc3,0xe960676fa495e59cd430,0xffa3964c0d004d6e3efa,0x8606a5ffc22291a0098b,0xb8937801a2bff8ca4912,0x6506fff9610340069ef,0x901a47a24bc0d0df90c,0x6ac3e40c01a768ffade8,0xcb1d660686c3e4301983,0xd1f30d40cda610c3fbf,0x88df648326bfa7d8d01,0xfc17b265095b98435fd3,0xa066af8fce2510c40d53,0xe00d69ff18a0654f2f18,0x354ac2180471837d3f05,0x421801a4bff598e68b00,0x1afde28ad84021e3fc54],#[0x5700941fff4d9a1ba180,0x8bfc092d0086dffef468,0x5c2900860aff0f6d4033,0x465f73088b11d442363e,0x821f3fac7881996238a8,0x20fcc0d42313f4c54682,0xbe80342fe98440f6483,0x598441f5cc40464f3f86,0x180651793f68a88043ef,0x5623a8846ae3500ca1c2,0x9cecc1417810e071ae11,0x410bd1d31a066eff240c,0xe40cd5f96481955a7fb2,0xb341042f7ed1064a8869,0x8aac02195fa2e2410b09,0x8dec8407f0338042e3cd,0xfaa96fb85e746746139d,0x7c4092cc96e31a4019dd,0xfcb5101215f88ac085aa,0xbc4047979219a88430fa,0x3b0021a3f2d39ccb3f13,0xa890c5eb2d50337bc71,0xae049338c329ccd2fe63,0x3a177d0888a1fe0c0319,0x6bee1094c384961fe026,0xaa88b3e04c8b1f8300c6,0x671fe4322a8630e12513,0x39fe86103a1abcb04065,0xdaf102287e5ca670e01a,0x50197b68700cbbc0c645,0x6455e3c88a781e45af28,0xd993f2a63a4ecc7da72a],#[0x8b4f9a1840e86ed8a4cd,0x384380659f811106bc40,0x4a840f84889967a31115,0x4864fca98e1ba683c49c,0x860fcb2a64e6cf24a0e,0x3ae0434e52a243dbc59c,0x5421bffe604234343db0,0x90adf87f1e60e674787c,0x84fea01a603a1e577917,0x99cda618a486bbcce514,0x2d7e5385219931f51219,0x685477798c4850ebe123,0x74fe4fe50890c2fc5b0c,0x11191dde6312169f9890,0x90a6fec5684e243cfe48,0xa06b9f8523234b0f718,0x1194088cfff6caa9b2d3,0x4045a69d72399bdaad97,0x9d601b31fdb896260104,0xf3ee54901aa9bc450603,0xa273f7f85f9c50265027,0x403a406b8ebfc52900ce,0x32972f734066ef4c972e,0x41e7cbf92900cfd8fceb,0xdba8310a816fc1939975,0x4245101a5bb69d8a0cca,0xc220337bd080c227cbff,0x5f84483393ab01211bfc,0x30384a782159e46834cb,0xe54767a1408642fe8d03,0x4fe14403447cf17d6019,0x8a4086f7ceae900864f9],#[0xe66c87f4e9140cfcfe26,0xd37af55e8840d29a75c8,0xb854901acbcff3a92033,0x1a1bdfd0480850806fd7,0x4127fb1922430ba4de8a,0xd408557c0ae7b7042022,0xa14c08515f9888b0c5db,0x46567fc780043434be,0x154d37f05443014c9ffa,0x10b09baa084c3a9ac98,0x7154aea3aa084371e0a,0xea54108ddc380655b81d,0x5fe44543fc88cfe6a0d9,0xa4846cc3583288f82228,0xcd770241b4852d8a5f70,0x5111cb460e660f968c1c,0x84f7ea4cb8f91d20ada8,0x867ea4ca91fff1e8a267,0x38a8d08d4d7e8a14286e,0xe4d8220690ffd125c8cd,0x1e4668ebf190e660ebf6,0xa62357c4b02919cbfc71,0x81980438c01d137f42,0x5ceab287f656c39995ff,0xf440988fbef6f401a426,0xc14542864f2cd68019d7,0x47d7fc0b9a5001114c5,0xcfed841a6c01ae63d790,0x2cc42801a34adfe1171b,0x52fa932c543e6000a54f,0x8b828a850de614eaa93b,0xf04653fad4e1751c12e9],#[0x4f7e8dc0b300088deebc,0x4e86e97d6a4cb86482aa,0x850c5fc11d65d7d81f07,0xdd00fad49989fc9eec2,0x40718268a1e9f9cc8a85,0x4426900b964e79a28796,0xd6b3ba090511d24fd7a2,0x29124620f68a7fa743fb,0x70a1bbac4b0a89a26b5c,0x18a11bc3d78997de6f02,0x1050ecf65b83850d0fad,0x3ea507e76ec183ff9c42,0xa50ccead4a13a5f5db26,0x41fc42b385087f7daec0,0xa1d3f55e2658b7d7899,0x62e9f7872155fe60505,0x356a509a2dc155203ea5,0xcc4b8399fdfa57029435,0x3f98ed11b79c5b11abff,0x2c7fa5180287a03e0909,0xc5b1199eab0d21380510,0x8dc1fa9121a7f8711379,0x2329218f01f92ededa25,0x1623e3d84cb9a86e7f60,0xc4866ff12c00e67df794,0x947f1d8180069d74d115,0xa0402a5360e96b2a043,0x3327d628c9007c12128f,0xa9929f58a32d7f97c332,0xeccf29b24309fa2a1800,0x921a358a324e5afd88da,0x327721e0519a5e5fb352],#[0x4237bf12c0444698f8f2,0x88097fe842919e5eaee2,0x8a84243e3e898125402,0x7060050c351d6546b45e,0x693fe00a177727aa2c39,0x6887d68c5085fa6bc4cb,0xdf718588e5ff86ed2c02,0xdde92890f5fa78588cdb,0xc50e0ee853123143c3a3,0xfa2c281854a0d41dc6ec,0x8bc707117d93fec0285,0x2ac9bfc75344617b409,0xb459f801745ac02ac8dc,0xc9dbfe1884c0034cfc05,0x3bdcd414917cd3585014,0xd5aa4affde0998cd9742,0xcd50da868e96cc650353,0xa3f2355940d6f16a925f,0xa8e1feaf132e74f40519,0x2678ede08b899e71d481,0xff8c853920880cbe625c,0x674453866e24231a2014,0xdd433a810e2edc60cb07,0xd0f4e1839080434413d7,0xfb814999a3df9f36900a,0xa143bb27a8393090f85f,0x93e1e28a89a35d24f672,0xf5606439ba6336c00a1c,0x6b4544]]
set_option maxRecDepth 16000 in
def g255H11 := limbs80 #[#[0xc33c410338d2c2442040,0x10c000408108124a0031,0x2481ca00504800938105,0xc0040583081041044142,0x56448434061004011,0xd70010c200208244094,0xc4000042080280101288,0x142641015506005a013,0x1830c304919e0c02814c,0x480070431a834304400a,0x56865828c300e24a2000,0x80000114724444114805,0x4058528538a0d600000a,0xa63000190708a1c88190,0xe000c41a858000000440,0x88660348582285c7ea00,0x4a3d0a00880c20004f,0x19aa0d680000,0x18c1aed90eb0ab09f0,0x116a75c,0xc0011a3000671e2821d8,0xba458170837c7f4cc818,0xee0cd905c2080000008c,0x600000000aa58e44e0c0,0x2cf24f42941300011258,0x3386a00000009a2007a,0xe09017b06b00062a82c9,0x7a0a0000000000000c62,0x400000a61bce40587c25,0xeb100000248e0bc8dc88,0x219f120c8ad61ba,0xa20000323c57e0],#[0x9148000000000c3c8134,0x6e14768958000,0xf489c5b790d875000000,0x22c80009ed9c,0xf7c7680000010b40d600,0x2a339000eeeb80013970,0x8700000038c41170004,0xa2c22e400000022b83ef,0x1963c352380000027108,0x466a35113ecfa11a000,0x84ee970001a6a8be00,0x8e480000,0xd034074001cfb0,0x8f5470c015002cb98000,0x1147a0403a8000000,0x16e4058000000000,0xfc001dcc839800131e00,0x1584d000228ca1d44101,0x20000108800000000008,0x97dd17278934e000c758,0x115e4968001baa,0x5d09000669b456953000,0x597297150aadf67c08,0x7744781cc16a1941b585,0xc289624b97f913683e8,0x29cd5989ee37b968a27c,0x484c38d18f96081ae7d9,0x140f87b498c86a35715d,0x14dfc0323d01ca424800,0xeaee8c6a75e2dc0014a,0x105c2e000095622406,0x10b3a0c000076e0d80],#[0x10e21846c42e0000c88,0xe06412e8f2c9b8003138,0x68a9c1007080be9c0ec5,0xf80f00008c88d9000020,0xd00000eb5590a3c1d946,0x3571165052cac80011,0x1440000c3c4880160000,0x323e0000002377,0x186c8748be70cb362162,0x26318001bee00082b000,0x1c000000ce8000286222,0xf8a18277943c4f700072,0x5c81ae000c3118421e88,0x8d5b07000225d116c1bf,0x32580000b38463896,0x4099017055633d95a000,0x1b31113881535e730,0x9ecb388696fc186111ec,0x4815cc40249b0a1c4310,0x15b86d000467d2b18a34,0x5029a5a1390000303,0x91f400000042b11a50c2,0xfe44019585c00000060d,0x4b1fc94a00000c000113,0x45c068002328000c9265,0x107e2058,0xf700021561330000,0x4786b42000ea861b8000,0x715f000000000181c000,0x400010a0d7a000012f2d,0xf000000000011e287a8a,0x444b4209f5000416f8],#[0x24200000025a32fc0000,0x474800105200001886db,0x2aac9ff069c7a40019e5,0xa4c05dbbed99290d800,0x64f61f60ec00,0x5700008b33e400000000,0x190000000280853d3a69,0x9fc0a1163128018a0007,0x200eada8c900044c0001,0x419660d37013cf0844b7,0x5c43c0001ce46686bea1,0x38000c3f54f008788c48,0x3c77e24270fb00068202,0x8a6000525f44205d0,0x4f9a68598451f8aa0000,0x181e85f8002c3c000,0xb00000002f18a54e6800,0x50261dcba99b,0xa5c08800111d58100000,0xb31b400041f80000019,0xc2a640c3d44060e70003,0xa19e2f75580006547071,0xe95b804800000011461f,0x5c83b851195010f7ac02,0x1e0d800047bc00153b81,0xbe85a9acf87051500008,0x15e000000223c2320006,0xc2400484051324b78003,0x72bb9a6000,0x25dc0000000ee800,0x4813742502c43e412b97,0x319400094d00067],#[0x1e600047300000000,0x41c4830,0x26a40000000000000000,0x19b3000000005e000000,0xd23f3202000000014400,0x8f9b400015a923511d65,0x9a0a000009e016e2ee0,0x1c5a00000002b8cc8c,0x819317221c81f0000128,0xe86a00001a74e5932d6e,0xc42366eb3cd1b0000665,0xd0000a23c772802aaf9c,0xbce01a08f33b0710e2c5,0x635b4d0250dc47ec0018,0x1b90b8c8be86fd850004,0x39099df00027e0001,0xa1892ed401000000004a,0xc8002036000cb4c4e81f,0x51442000000230199c0b,0xa800032188d0c261f04,0x3169bd09492580000001,0x1098896000636c,0x13b00070e00011d5,0x82a2346424000000000,0x1893000405000000,0x40580000004db80,0x4d80000d900000021a00,0x68135c0008ee0,0x8001a091100000000000,0xda0900043850d1c2b045,0xc95c32c2000c1d000224,0x9d1000000000000045],#[0x5d00003a819b2ec03940,0x64a80000850,0x4f800008211850002834,0x12f0000000000000,0x10fb22400089806b689,0xc8ac5206f800000,0x1044a5000,0x5d614200007780000000,0x433cc72103aff9340000,0x80008ee0008f20002433,0xd94900000030028f60fe,0x50c000107,0x4f9eb000064c8bc5d300,0x17e1bd38c43c44342d61,0x5d9e98f19c16c2056,0x87808800000004bd7758,0x7ae99ed00000038b6000,0x444e90e418800043495a,0x200349e3000615f84110,0x4e2000030c981e0ce0,0x1c8000000cb315579440,0x13ce0c6429ae200001ec,0xc244439864e63a514001,0xb495297e33200b8e20fc,0x88000001889000453026,0xff16ccf0000019d47b45,0xa211e83fc9ecc7662291,0x1128c]]
set_option maxRecDepth 16000 in
def g255D12 := limbs80 #[#[0x5c97158d62585424c921,0xfdfdfeff7fd7eff5d573,0x5040575815d5bffff7fb,0x65c81962075c41d6107,0x8600618117500e100184,0xc382375c4c3870061c03,0xd983873061ccd76345d4,0x55cc55631550c5972125,0x610618517510e1041841,0x96220e0483871061c438,0x88186245d48383265c89,0x5c9038140e1c818720e1,0x445d5038443591038346,0x8370e05c3874061d0d76,0x4386725d9c384725d1c3,0x1d4d76545d5557350e09,0x4606438680e0a0387506,0x40859011869460e51829,0x18708618217608610217,0x9a18738608e17238508e,0x5d861741859061626850,0x2860ca1732858ca18128,0x7348605218728618a176,0xe1874861121744860d21,0x19e1847860de16378605,0xbe0a008005902800086,0xad19217014612a1010d6,0x127725a2312141f01d41,0x34032f31b30a2db2bf2a,0x133f83dc3c139d381365,0x54e74c049047244e42d4,0x5f35c55a857b55a53450],#[0xde6cd6b369466163f611,0xc79c77e7617427277016,0x87c8598378157f87d87b,0xab9859539258f48cd8a2,0x9abda95a62a2f9fd9d59,0xc07bcab9cb79b4bb19ae,0x6ed3cd10cd5ca3c74c3d,0x3e92e62e38e0bdd8d9cd,0x41707c1a03c1700efcec,0xc3a0e05303048410601f,0x81112c041e02d0706d06,0xab0840c34068100390e,0x76060f8160e8218150a,0xc8468611105c2004480,0x180744230a8680304c53,0x10e1b03005018451701c,0x174550f12042e1046069,0x360a0b0070542d4107e,0x820510ed1f1f00a0242e,0x87d2119c380651c4791b,0xf1b8e34049d9c0f28048,0x8f278028bfefd8105037,0x6201249fb01cbf70027,0xc08114fffcb010523cfc,0xef27f80919dccb801247,0x253f7c320053b5c0115,0xb3f004598038c047bcfe,0x241fc5c0990cf1c68090,0xb8130f51808b3f8da1a0,0x2368117f3f1d440245f8,0x8bbfc7910467802ddc1,0x1f95440cc7e6004c3e04],#[0xce80453f30026dae008b,0x90a48fee684f3c1022e,0x790e104a0fc30192f91b,0x6b9823591fae682adc4c,0x422c847bfcbf06cb056a,0xf11682025561d001967f,0x7cb5c0440d09fce064c3,0x1fbf0e4009227b18235,0xff79a59800957874e014,0x1e00b7f30128989c046d,0x13cfeb48108e7f74860a,0x567e008aa731011ae9a0,0x70269e6a40465fa9011,0xcb3e8c0459e6a40463e,0xd0a48d9f60803297f640,0x9fb0899fbd37b22665f1,0xa0b104a4fa8e1c4cc01e,0x34dfddfe971055be07a,0x45ff7078051df9a89002,0x531acb88090bf0b0b802,0x8a240034ae38d0e28609,0x8e17ffaef4c01243eb2,0xd037fce2940913e35c68,0x8bc8a620961197a36a00,0xfd804ebe531e208256f8,0x91413373d0f40104a3f2,0xc6207082581ff3d8c42,0x82adff3f68780209417e,0x7f943ec48255f7cbe3b3,0x491f1ff1e451020961,0x40ef5e3b2004acbf9794,0x7116d104c10788fd0012],#[0x405ff40fa0904a1bfe7c,0x73531880495fcfbe8202,0x7ea20126b0fbea8001a2,0xa9f5c702a0208260fd55,0x17ebee2d0404]]
set_option maxRecDepth 16000 in
def g255H12 := limbs80 #[#[0x840ce200002044003050,0x934014f0631801c76c20,0x8000500100008500100,0x101031422c40c01c3185,0x11070005c02050040011,0x18c1c23c00c09005c454,0x426150d1000050088004,0x1c02a4866f440091584,0x432110c31c028530114,0xbe51244001205104104,0x21874eb0230500490020,0x18843af09ae534853d8,0x126b59e439a4434883c0,0x93000000082400000000,0x3011c2e8a91cae9c000,0x55769c66b64530f53c80,0x48168000031247d58e2e,0xe538841b96a20510c187,0x23a80000000000005136,0x352cf81a40010ac00000,0x54e56580d99a9b4,0x34ef68b39b0c00036340,0x35980010dc00000000,0xc966ba2b134003c8a664,0x4b46743f44310a3324,0x1b86913b564c00082800,0x2107124b6c00226c001,0xa5b48e913a34f2197040,0x5f4500ab81ed67c0563f,0x4a5a525644d4a6067aaf,0x9af892607648e06d133a,0xb6781a84b84adaa552],#[0x96ca937c0025cc000002,0x2ee08442c0018602,0x20fc00119458,0x31e3abd7115bc,0x53b6d25ac9b36ac0000,0x2021441eb92c63947400,0x6d24e62668400346c36a,0xb0590804289ca2f91625,0x28c0016f891803562b4a,0x1135800202229d66de5a,0xf01c000001031b3c6ffd,0x36500015d455c4a007,0xa5078002b74000003260,0x40000010fb9200256203,0x8a400055a49400006b3e,0x12b40000000038e0002,0x21696e00021b70500000,0x2342980015fe6451a170,0xf8314003e6f31e1d66f6,0xf2c85080000021218364,0x32733850074d800,0x9230535f1580026de118,0x24f339d2854c6372e973,0x9ac00336d6a823825f6f,0xe00022e8000000e9b4e7,0xe28543a50000000000a,0x37655233c0711295363f,0x43ca4002c9868f6596c7,0x1815c40000016ef5161,0x220003b40cca421c5400,0x88b3800093c0010ec003,0x12f63351133e00000000],#[0x519c5e326cd65d894000,0x90000003321ae40012da,0x40018540000010e8adc0,0x16b00000f0003deb3f,0x2c19f8740000010bc000,0x80000002100000001b1a,0x343290ee80016186110c,0x645e761c3a303b424001,0xd445016cfc0038640022,0x640000177ec80000012b,0xec0001e51d325920c001,0xc0000000000036a6365b,0x11480033c421400151,0x33096c38000000000000,0x36beca2d051fa24133b5,0x6cf02e2531501cecd800,0x15f0c9400000072b616,0x34100020d25ca8380000,0xb4918c000ad51f70e400,0xe35e21f30d93b32a3356,0x965c002d152b33d58000,0xb5085044b3d308d2ab85,0xc41617c6b800000204d,0xe10148b32fb68ed393b4,0x31ac000000002833b4,0x33600c4000003434164,0x22fc00000059527e6740,0x246296364800004000,0x338c4e8000000002bf4,0x31dd5df4937140000000,0x546472b61959c5267059,0x5050d7080036564d6403],#[0x80030a400230a05e5aa9,0x7180030d40021780009a,0x2e4b00036a24d2455cb9,0x5265c122c6d80000025,0x573560cb2af427800,0x13cf9cf12d6e916f2f0,0x1cb5248d1c2440000,0x5bae5e4e24fc0035d1b3,0xe9cc1a4ea8c23e608003,0x12dc1d93793000002ac5,0x6622c36d62a76013dc00,0x9e3ebb2c00062d8ec002,0xc432458e540025b11bd0,0x504002a380020a169eae,0x842cc6c119a60fb794f6,0x40a3ee1c38820a80025,0xeb000000301a1c753c00,0x70c4c2ba0b19bc000a81,0x49c0034784b40001,0x215ec640000020cc23,0x25a256a2249b8003060,0x15780011fc0015eeac80,0x60400357c00104400319,0x9c30d71e319588000001,0xc028000000003229557c,0x3942c6283697e662d44b,0x800169800028a7204cd,0xc0b899741c0000013bcf,0x7264c000000000045,0xb434684e63c0000013b8,0x55480000000000031550,0x274e3603e3ff14c00391],#[0x8840611400000032b633,0xc8f113f21c38020811c1,0x6cbab046a2d05235fb70,0xe0000000b194980003c3,0x14df87b2]]
def g255D13 := limbs80 #[#[0x854cab8d61a425d7ffdf,0xe1700576ae758eb9562a,0x236f96cae5367d311205,0x41c240701c1a060e82c0,0x80682811054043c0687,0xb0e07c37080c4280a16,0xf6e00efd900efe801c40,0xf66f043f788087ff8019,0x145f2408140799a04e3,0x3ae80c1ff080145f868]]
def g255H13 := limbs80 #[#[0x40001338700011042221,0x8d8000000022050041,0x514,0x4babe000008f400000,0xec000000000000000,0x5e001af0034d00800000,0xe840000000002,0x2c000000000000216000,0xa6c00003d1000,0x35a82000d1c00538,0x1c000,0xd440000000003,0xb30210022400026000,0xcbb3c000000000000000,0x5800000caa5315332003,0x217003,0xdd00000e60008e8b8d84,0xc3e83eb8,0x5480000000c10,0x4f0000000027800000,0xc4c33000,0x43425b00032b0015f000,0xca11100305cff,0xb6002070012902c22000,0x44000000033951800c95,0x177560000000000000,0xe8800000,0x1600280071c00000,0xf80000000c6b48000,0x10e3100000000000,0x2420000056c,0x1b5280063e9c1014147c],#[0x966c10016400000003,0x974b40012c0000306000,0x58d35c422f0e25c940,0x1200000c64005260c000,0x840d000003620000048d,0x3d2e300000000001,0x4830d0000078400000,0x18b414c0000047630954,0xc54c7894dc,0xd5f030040005000000,0x8a00000d3e2745400000,0x3db0000007800000]]
def g255D14 (j : Nat) := if j=0 then 0x41c140c2800387ff else 0
def g255H14 := limbs80 #[#[0x60094000c8000000000c,0x3100880006f1c04,0x180180000002a0200048,0x3b00d2000140]]
def g255L : Nat → Packing
  | 8 => (3,6,8,0,0,7,0,g255D8)
  | 9 => (112,5,8,3211348,103,12,1159,g255D9)
  | 10 => (560,4,8,6422803,121,15,1349,g255D10)
  | 11 => (459,3,8,2555984,103,15,1245,g255D11)
  | 12 => (101,2,8,589834,68,12,1118,g255D12)
  | 13 => (11,1,8,131073,16,9,1052,g255D13)
  | 14 => (1,0,8,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupShort 1 5 0 4 2 0 g255H9
  | 10 => lookupShort 38 191 7 10 7 1 g255H10
  | 11 => lookupShort 180 1069 6 13 10 1 g255H11
  | 12 => lookupShort 147 809 6 12 9 1 g255H12
  | 13 => lookupShort 33 337 4 10 7 1 g255H13
  | 14 => lookupShort 3 41 2 7 4 1 g255H14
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
