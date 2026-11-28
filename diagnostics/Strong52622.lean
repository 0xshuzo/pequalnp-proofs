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
def K5 := extendKnown [] 1 [(10,[16,50])]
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
def K39 := extendKnown K21 4 [(39,[]),(45,[80,33,49]),(75,[16,50,101]),(78,[16,32,48,101]),(90,[96,49,66,16,81]),(102,[16,32,80,48,67,100]),(114,[16,64,82,48,50,99]),(166,[16,32,80,48,67,116,100]),(172,[48,33,81,65,116,100]),(178,[16,64,82,48,50,115,99]),(184,[48,65,82,114,98]),(232,[112,81,98,48,65,67])]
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
def K43 := extendKnown K39 5 [(43,[]),(53,[80,33,67]),(71,[16,50,101]),(101,[80,33,99,67]),(106,[96,49,32,81,66]),(135,[16,50,117,101]),(139,[117,101]),(141,[48,16,33,117,101]),(142,[32,117,101]),(153,[48,16,33,66,117,101]),(154,[64,32,117,101]),(156,[48,33,16,65,117,101]),(201,[48,16,33,98,66,117]),(204,[48,33,16,97,65,117]),(225,[80,97,33,115,66,67]),(226,[80,97,32,115,66,65,67])]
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
def K87 := extendKnown K47 8 [(87,[]),(117,[32,81,64,49,96]),(151,[118]),(157,[49,118]),(205,[49,100,84,117]),(220,[32,49,64,16,97,81,117]),(229,[32,81,96,49,116])]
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
def K199 := extendKnown K174 8 [(199,[]),(214,[32,64,48])]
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
def g213D3 := limbs80 #[#[0x887805915350d2148110,0x4180360709aa26498a40,0x2]]
def g213D4 := limbs80 #[#[0x54d214811050d2148110,0x4c93148110d4d2148110,0xd9131481105093148110,0xdc1654c9105d9544c910,0xf83d0e632cc3ad8ad21e,0x5c21bb21ab214c28ca98,0xea1cdaa3caa34c22bb22,0x440063a71c069ba52c1d,0xaedcb668c676cd5a3364,0x10100800040a0a0480b,0x32100a42c04000000]]
def g213H4 := limbs80 #[#[0x0,0x400000000000000,0x804000000000000f100d,0x33000000]]
def g213D5 := limbs80 #[#[0x481104c5204412148110,0x443534811054d2044143,0x59532441604c91055132,0x54910d5132442654c910,0x443635491058d5244153,0x3ef55eadd3e3f0f58f52,0x54c3f1f0ee76bb1bccf6,0xd50c03747c4c8675309,0x541b55075721d5087553,0xd772345d4a364185906f,0x91137437d90dd643adc8,0x1dd9457658585917447d,0x473dc9c57696d924d729,0x77476dd1d87477dc1cb7,0x30b74b3dca8576835ca0,0xa8fc6e2309800774d15d,0x25b2ad3e9546a14e46a2,0xf1b89bfde8ec703619cc,0xafd71b4d72a1459ecd64,0x8020905ddecf579ec8e1,0x1800a9204000773d2060,0x17023b40503212040128,0xc00fc04879703003f602,0xcc0980990a0200017b88,0x9aa1b0100b210040480,0x41b2160200009b0d9080,0xd05682c0401682003]]
def g213H5 := limbs80 #[#[0xe000482242d520012002,0x321c13c00e3c60f8330c,0x4e000005600678e86b40,0x9bac3006589200043015,0x790000c06c7cc0009920,0x3205182cf0d237,0xc000c8c82906140018e1,0xa06587c361a000405860,0x6c600000000000000c,0x4bc3d000000094100000,0x1e019b120f5830dc05a,0x9e380800000000000002,0x6024001804d250000000,0x1805570000331a0008c6,0x980031c9803000292000,0x4000034000328124783,0x4000000000000061860,0x604]]
def g213D6 := limbs80 #[#[0xd4910549104c91048110,0x624484fefcf8dfdebf9f,0x163c6c705955a989532a,0x57aa2d5472c0e54cca18,0xc7358e3b1cd539ccab59,0x90c732f920782a0c801e,0xcce470e823bdb2c35827,0x84090e4b0610cce905a2,0xa13490a9f32904240e82,0x94010e8067802b9cd81d,0xa7c8253f046f920b6e18,0x67812147c4a79414be04,0x884a608b854340578086,0x39024f]]
def g213H6 := limbs80 #[#[0xe0080000a00220428a8a,0x6000a1836c06199004,0x80100364127ccd051000,0x120000321e0228000,0x23538600008d0f803400,0x4e27732b3e2a0a0cf008,0x2e18580410c2f027801c,0x229327800043141e893c,0x8000005d26403c880073,0x160180017044c78a01c1,0xc01007630ac223800500,0x40468717011410c401f8,0xc3480001152000041a2,0x13434021c03200030c,0xf20b2306430000400a0,0x800000001007c0510006,0x60000000008090804e0e,0x9215ca3368880979a198,0x601a80811c180002016,0x1008868d4f179a3800,0x4f82023800060d7920e0,0x5216623f345730c,0x1c0002004c03bb41800,0xc093872b06b000000018,0x3c0a7c0,0x2b008478a43806d2800,0x991c072c000600c07008,0xd6c1cc02b9a2e0c60014,0x105388c1908c391e1d04,0x4ac871004a01e40368,0xc5a024]]
def g213D7 := limbs80 #[#[0x7f52442faa4887e48110,0x3015007f54910fe99221,0x94301030ba6694235a3f,0xa5011a6690a20e30ba66,0x38da6690a3c8a142a70,0x4]]
def g213H7 := limbs80 #[#[0x1061708a080,0x180800000000000000,0x609101300198120,0x78186001064000000000,0x5c0460002782000400,0xc180011a401c48008000,0x40450c0c10781700149,0x4a3210000000200a00,0x63bc580000002f1a000,0x808a90200000000000,0x3c640d400000,0x42660120004184000000,0x20860000000,0x200c0,0x1c78618000000000000,0x1a18000006e050000,0x12000018200000000000,0x7205f8010001007af,0x104100009c1000,0x400e0000000,0x4d04000000000000000,0xf140000000000000000,0x1ca1,0x12821678400000000000,0x158386,0x0,0x0,0x47119c3a04200406840,0x1844010e00,0x1d000020d60000000000,0x9200000000000001070e,0x100215120000000403f0]]
def g213D8 (j : Nat) := if j=0 then 0x2d2720806fd10 else 0
def g213H8 := limbs80 #[#[0x10403,0xc49c00000000210c0,0x888000500000,0x40400003210000000,0xc0000000000000000000,0x82,0xc00c4620b820300000b4,0x80000324000000000006,0xc0]]
def g213D9 (j : Nat) := if j=0 then 0x219080bf else 0
def g213H9 := limbs80 #[#[0xe10900000c600225808,0x1da5e0aa3c0600000000]]
def g213L : Nat → Packing
  | 3 => (2,6,4,0,0,5,0,g213D3)
  | 4 => (14,5,4,524296,51,7,1029,g213D4)
  | 5 => (38,4,4,917518,68,9,1043,g213D5)
  | 6 => (18,3,4,458756,50,9,1046,g213D6)
  | 7 => (5,2,4,0,0,8,0,g213D7)
  | 8 => (1,1,4,0,0,0,0,g213D8)
  | 9 => (1,0,4,0,0,0,0,g213D9)
  | _ => emptyPacking
def g213I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupShort 1 29 0 10 1 7 g213H4
  | 5 => lookupShort 16 101 4 13 4 7 g213H5
  | 6 => lookupShort 30 149 7 15 6 7 g213H6
  | 7 => lookupShort 17 179 3 14 5 7 g213H7
  | 8 => lookupShort 4 67 2 10 3 5 g213H8
  | 9 => lookupShort 2 17 2 9 0 7 g213H9
  | _ => fun _ => none
def g213 : Forest := ⟨213,9,fun i => g213Y[i]?.getD (0,0),g213C,g213A,g213L,g213I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P3_0 : block g213 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B3 : block g213 3 0 2=true := g213P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P4_0 : block g213 4 0 14=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B4 : block g213 4 0 14=true := g213P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P5_0 : block g213 5 0 4=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P5_4 : block g213 5 4 34=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B5 : block g213 5 0 38=true := (@block_merge g213 5 0 4 34 g213P5_0 g213P5_4)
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
theorem g213P6_7 : block g213 6 7 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B6 : block g213 6 0 18=true := (@block_merge g213 6 0 1 17 g213P6_0 (@block_merge g213 6 1 6 11 g213P6_1 g213P6_7))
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
  · exact g213B3
  · exact g213B4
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
def g95D4 (j : Nat) := if j=0 then 0x1a2b6460b5454120 else 0
def g95D5 := limbs80 #[#[0x54120549404814250120,0x4817655120d515048152,0xd935448170d5120dc165,0xeab9ae3b5acbadaa3e3e,0x917530aa17d943aca3ca,0xec8c98269ba26d9132c8,0x4018e94585e7b260e022,0x1dba72e1bb66ad199222,0x8080000041017]]
def g95H5 (j : Nat) := if j=0 then 0x86 else 0
def g95D6 := limbs80 #[#[0x59120551205412050120,0xd9120d51209952059520,0xd49505895054950d9520,0xeb7d7e7f2f58b50d8950,0x420fd7abbddadf6bf3f7,0x1d650b54803744854869,0x5065541bdc86d5217d94,0x5594937417d905d6419d,0x566d91917061dd885762,0x370415d5c775315d9956,0x11b74461d11f7043dd11,0xdc24574815d9517051dd,0xa25d2d764b5d92677094,0xc2207800774d15d30f74,0x10879389a4b44d220ec5,0x371a8cb61add54a24ca3,0x9d4ba4d1d8ac21f6ee73,0x95c4602f170b1d629743,0x3987c41124205c43700b,0xa8139b04280ad6a00c82,0x4000099104100201da0,0x100d411a0800062c200c,0x4016823415a080202000,0x96160356100009908000,0x3ac2000001]]
def g95H6 := limbs80 #[#[0x88000932902e13f0,0x4c000000000000c424c0,0x5f4d09854200127458,0x8a000000559a8b002c0,0x182c880000009561f620,0x20e0c00d1e055]]
def g95D7 := limbs80 #[#[0x9403fffb7eff5054120,0x5524d941650d90164254,0x643d50d54058a3625d49,0x3d89d627549e653594d,0x224f46b2d12476260a0,0x79a49622fc7736584b15,0x409c08085914571ce218,0x2ad0025640614e07d51,0x24ac01588239810c40c2,0x40a7f6019f008b5043e0,0x3c06f520a1f82460117b,0x4e23]]
def g95H7 := limbs80 #[#[0xa008,0x0,0x0,0xd140000000000000,0x14221f0000000,0x0,0x48b00011400000,0x0,0x0,0xcc5110014c3000000,0x0,0x0,0x820000000,0x61a000,0x18000000000000000000,0x9,0xb1011000000000000,0x40800000000,0x31200000,0x188c000001060,0x0,0x1b40000000000030e,0x7410800da781a2180,0x0,0x140,0x0,0x0,0xd9b25800000000844000,0x0,0x0,0x44000000000000000000,0x0],#[0x0,0x1284000000019480000,0x0,0x0,0x21000000,0x0,0x19000000000,0x326800,0x0,0x2130000000,0x80000000000000000000,0x44000230,0x0,0x850,0x20900000000000000000,0xc2c00,0xc8000000000000000000,0x2,0xc0789400000,0x0,0x0,0x3c00000000d9e27c,0x0,0x1248000000000000,0x0,0x40030a00000000000000,0x1,0xf000000006150000000,0x2,0x12400041200000217,0x24c0000000069800,0x0],#[0x52000000000000000,0x106c0000000000000,0x3008000000000000,0xc14000000000,0x0,0x60e00000,0x40b0000000,0x0,0x0,0x10000000,0x0,0x1030,0x20380000000000,0x28002098000000000000,0x8,0x4480000000000000000,0x41a00,0x9c0000000c0000000000,0x6]]
def g95D8 := limbs80 #[#[0xc79aa407fd43faa1fd20,0x98d13568298d131ea414,0x1ad046]]
def g95H8 := limbs80 #[#[0x80c00d0000050a002e62,0x8a3110010850609a1c00,0x331000104c2f6b0c400,0x828051a800d1c068bd29,0x4050283c0009f2100000,0xc983041e240030d00000,0x20e00300]]
def g95D9 (j : Nat) := if j=0 then 0x1542317f else 0
def g95H9 := limbs80 #[#[0x149200000000004000,0x628000000015000,0x31000000000000000008,0xd80]]
def g95L : Nat → Packing
  | 4 => (1,5,4,0,0,0,0,g95D4)
  | 5 => (13,4,4,589832,67,7,1026,g95D5)
  | 6 => (39,3,4,786446,68,9,1040,g95D6)
  | 7 => (18,2,4,262147,34,9,1040,g95D7)
  | 8 => (3,1,4,0,0,7,0,g95D8)
  | 9 => (1,0,4,0,0,0,0,g95D9)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 4 0 2 g95H5
  | 6 => lookupShort 7 47 4 9 4 3 g95H6
  | 7 => lookupShort 18 599 1 11 6 3 g95H7
  | 8 => lookupShort 8 47 5 10 5 3 g95H8
  | 9 => lookupShort 2 37 0 7 2 3 g95H9
  | _ => fun _ => none
def g95 : Forest := ⟨95,9,fun i => g95Y[i]?.getD (0,0),g95C,g95A,g95L,g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P4_0 : block g95 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B4 : block g95 4 0 1=true := g95P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P5_0 : block g95 5 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B5 : block g95 5 0 13=true := g95P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_0 : block g95 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P6_3 : block g95 6 3 36=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B6 : block g95 6 0 39=true := (@block_merge g95 6 0 3 36 g95P6_0 g95P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_0 : block g95 7 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_10 : block g95 7 10 8=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B7 : block g95 7 0 18=true := (@block_merge g95 7 0 10 8 g95P7_0 g95P7_10)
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
  · exact g95B4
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
def g159C : List ColumnInfo := [(1,0,158,0,8),(2,0,157,0,8),(4,0,155,0,8),(8,0,151,0,8),(16,0,143,0,8),(10,0,149,0,7),(0,2,21,136,6),(0,8,21,130,6),(128,0,31,0,6),(3,0,156,0,5),(5,0,154,0,5),(6,0,153,0,5),(8,2,21,128,5),(17,0,142,0,5),(18,0,141,0,5),(20,0,139,0,5),(128,2,21,8,5),(128,8,21,2,5),(21,0,138,0,4),(130,0,21,0,4),(130,8,21,0,4)]
def g159A : List (List Nat) := [[],[66],[49],[49,66],[32],[32,64],[32,49],[32,49,64],[64,32],[64],[64,49,32],[64,49]]
def g159D4 := limbs80 #[#[0x50c8ae1192d915254110,0x30c4ae13925d152d41]]
def g159D5 := limbs80 #[#[0x19770509106117219510,0x997705091054b7050910,0x60b6454910d915254110,0x50951501205954250120,0x5d552501205515250120,0x549515412050b5150120,0xd5152541205515254120,0xdd15254120d915254120,0x2156154120d515454120,0x60b54541205497154120,0xdd372541205537254120,0x597735452061b5154520,0x6037655120e017655120,0x1d171595201d56558520,0xe0d7159520e017159520,0x6077459520dcb7059520,0xe0176d4520e037459520,0x5c970d512061f65d4520,0xdd37054950e0d71d5120,0x5d152d4150dcd6258550,0xe096458b505d364d4950,0xd4ba93d0f99d2b61f42f,0xaf13dcab3563aad53aa6,0x5568ed159ab2763ac5d8,0xf8ae95cab8d6e2da5b2b,0xd540a9c208b64849ec89,0x920c2cc02764c143240e,0x31d1c800edd050b301a1,0x279cb11ae5c6ab0c5638,0x86ca237e0cbcf2c4ef94,0x7cb19bdd0ce2c865f834,0x4b9dcdd0e97087f36435],#[0x92126115dee8a5b843d7,0x2e2e516e6c89d7644d8c,0x4651a79090839488bca,0xdd924d6c91c18265fc23,0x1d1d78e8e6b747a5c140,0x4dfaf05002986dbba3ad,0x256f09347849d3c94e5e,0x76e94ab90a0dc851161,0xe0300a020060100200,0xe2107c1c064160501204,0x6338c22e8b22a4a12608,0x246912414fd3d4ed394d,0xa57d5753d474fd374a92,0xa6c9aa6899a649825e96,0x37edf37ade376dd372db,0x2c03240128230342a020,0x9916430ac2d03a30354,0x0,0x14050100b213216020,0x7088025040000020,0x2d040000006820000,0x17108004d09808000000,0x5d08000000000]]
def g159H5 (j : Nat) := if j=0 then 0x30029000000000031 else 0
set_option maxRecDepth 16000 in
def g159D6 := limbs80 #[#[0x50910195424417219510,0x44175509105954244152,0x50950443705091099542,0x541105c9504415254110,0x44362545105095144362,0xd91524427654910dc951,0xd89105ca654437259510,0x48142501205d76244174,0x59540481525012054540,0x54120545504835150120,0x48161541205515048152,0x9955048174541205c550,0x54120d51504835154120,0x4837254120dc55048364,0x5d9514816554520dd150,0x54520d91514835154520,0x4837654520dd15148373,0x5d954481705512059554,0x55120dc5544835455120,0x48165585201d56148376,0x5d16548171595201d165,0x59520dc5654837059520,0x48171995205c26548374,0x5c35148165d452059351,0xd45205db5148174d4520,0x48365d4520d935148276,0x5c35448165d5120ddb51,0xd51205db5448171d5120,0x54152545505d76448364,0xd91525416454950d8951,0x58550549615437054950,0x5407458950d896154162],#[0x54b505437458950dc162,0xd41505cb5054162d4150,0x54362d45505cb5154362,0xd935254174d495059352,0xd85505cb6154162d8550,0x54764d89505c76254362,0x59162d4172d81515c351,0x5835158960d457458b50,0x9be3f8fa2fdc960d4572,0xaeeb7abe9fa3e7e9f677,0xbeaf6bbadeb6edaafabd,0xcfb3dcef37cbf2ec7efc,0xdeb6edaf5ed6f5ad5f4f,0xeebaeeab9ee6f9ae3f8e,0x2d4aca53eaf6bcef2fca,0x6c86a6590d3cba96b154,0x64d9109cc1217b74353,0x61652db24707805e0709,0x420c287bd520eb0e8e07,0x430843841146c822fdc8,0xb4784126d0e28d610550,0x841a630831add0629c00,0xcdcca19b194346a90615,0x604b6080daaa0219850,0x42e1c195c18309870253,0x878dc00409870a5b041,0x5438f09871ebee83cb6,0x2000b8426170a4886147,0x98420cf08019610005c,0x2309706570508a85c211,0x82a858d618c26c118c14,0x45e3e1cb46ba96c1842d],#[0xf548cb7c397ab842f5f0,0x8e26c120bd5240970666,0xea91d438538810a72f54,0x1abd52469706753e08ed,0xf64355ac86afd50d5eaa,0x357ae86af994d47ba1aa,0xae892fd5125eaa24bf74,0x6eed50da6c2248f74491,0xdd0ddec11b37863716e8,0xd5b2214d8243470c6ee,0xc11e36874556e88af609,0x85180509b047e3e092a7,0x6554c6c8a98591518c32,0xc130cad7dd14b1b2aa61,0x89c4e0d38dc02727844,0xe3e09fc6b93f1980581f,0x1de8dc23f6f647edac8f,0x13c23e0b8680130f0c26,0x41278482130f102e1df,0x5c8482df01043e1208dc,0x8a130f082e120afc241,0xaeead151d5a13c234198,0xc635c9706c233118366,0x5595822c030098662330,0x16d1c02d27845a4b0cc2,0x6c0326f805e6f00be5e1,0xc88f828f56c91e35ca3b,0x587944b0b297d92409c1,0x92df01265e12351c0462,0x6e8e23dc9c2fc24b5f84,0xe17e19d45c03a5f76751,0x611c55ba38a874715ee4],#[0xb2e3a362b836c6f00d8d,0xba395c74724f08d97dd1,0xaab80746f00dc9a1daaf,0x83791ae4ed7e05d2ec0b,0x87095e05d2bdfb15713,0xe7306e12cc6b95a4784b,0x46e02db2b95c63739aee,0x12931b9d27773a2fee54,0xb2b9622784c0c6e74c9e,0xa508154a15ec5402e130,0xbf62a0bee93c6612841a,0x4a106e94205d285fc150,0x3f053dcdd279fc14e418,0x97cfe0ae8dc05e5d74bf,0xe02f21c05e9574bee2e,0x2b43b9548b74ab10e956,0x7c1672b83c65b05922e0,0x691782ca170998de0341,0x280001309ac9e1351bc0,0x814810c0e20ac06a0420,0x2061ea1d41ba1a019016,0xa2292282264254236218,0x3343243142f82e82c02,0x3fe3da3b839a37036035,0xaa48e47a45e44e43641a,0x653051a50a4fa4e84c64,0x6205e65be59258256c55,0xe46c26a869067664e636,0xc7c479877675872470a6,0x8ca8a888e86a8348187f,0xb498c96493e9289128ec,0xea6ca52a3aa149fe9ec9],#[0xb32b08af4ae0ac6aa8a8,0xf0bcebb6b8eb7eb66b52,0x2c76c66c48c38c28c0cb,0xd22d10cf6cdcccacaec9,0xccdbcdacd92d82d66d4e,0xce62e50e34e12e02de6d,0xef0edeec6eb6e9ee8ee7,0xa2f8af64f46f2cf10f00,0xf041027014ffcfe4fbef,0x1191010df0a708906f05,0xd51bb1a118716914f13f,0x526b24523521b2031e51,0x30f2ff2ed2d72b729d28,0xcf3b539738737735332b,0x148146944f4374273fd3,0x50b4fb4e14d14b94a149,0xb75a758b57155753951d,0x76276175f95e95d95c75,0x6d16c16b169567965f63,0x6174d73d7257137036e9,0xf7f17d37b979d7897717,0x89787986985984783781,0x8140d72020018b98a9,0x856910164a0700258002,0x82d11028d420368c03c2,0x8d0021587428a07826c6,0x118f246104d498260041,0x588b0dc1f18454464626,0x6829f0c5c371b841d020,0x77ea226aaf849195790c,0x305bc85b5df722ef710f,0x2018d85808d07ac2002e],#[0xee0400005c0800b81070,0x15b0800016c20030e87,0xac18b3cc41c8800f0400,0x6140436100941cd87361,0xc4c04000003b8424d853,0x6f62131d0c0180b01ee8,0x19c643941a4324f4646a,0x587bc310c50aa4564234,0x660c7d162370316e8b25,0x3b24b032c0c6d11b25,0x316f50ba2c5d616e98b2,0x219bec14746220440ab9,0x593b152100ee74122ee2,0x16137039611d21548ac8,0xd41407790b6b48680a03,0xb096c3de62b214f66200,0x614d8536100a70200005,0x212cad8c02b415a0804b,0x1815a08000758401361b,0xad04038c0ae50803,0xa0a6c200000194100941,0x72620d86c8435b15e225,0x4100470356100ca0ca09,0x564233421fc1a4427023,0x4682341770234100f650,0xb41006584c851c080558,0xb01dc42cb09908d069,0x10000cf18ad860a18100,0x10002bc177ad63da0938,0x1a83a820001a82b4132,0x8334157021b080402682,0xa70200000100002d876],#[0x15b0d6c334117482000,0x808059080402683a8200,0xc78e066839b0a0364200,0x1bb4200000100321ef5a,0x602000]]
def g159H6 := limbs80 #[#[0x40002,0x0,0x186400000,0x1aaa000000000,0x0,0x2684400000,0x0,0x181f08e0000000000000,0x8800000000000000000,0x1ace00023503002c,0x0,0x0,0x0,0x0,0x123200000000000000,0x1236000000,0x180c0014200000000000,0x102800000000000,0x0,0x0,0x1200000000000000000,0x1a40000000001,0x0,0x0,0x1838000000,0x0,0x0,0x0,0x0,0x0,0x0,0x18020],#[0x83600,0x0,0x15060000000000000000,0x103d822000c0600,0x0,0x10ac0000000,0x6e00,0x184a000000000000000,0x20000000000000000000,0x5103,0x10000000000000000000,0x8,0x0,0xb8000000000000000000,0xa000000000000000000a,0x1c9,0x104e000000000000000,0x60000000000000000000,0x7000000081600086,0x12a0000,0x106c00106a0000,0x0,0x0,0x0,0x0,0x100a000000000000,0x0,0x5d83a00000023c00000,0x0,0x122000000000000002e0,0x0,0x81c000000001060],#[0x126a0,0x0,0x10000000000000000000,0x8560000000000000012,0x0,0x0,0x0,0x84800000,0x21a000000000000,0x189c0000000000000000,0x109f00400000000000,0x0,0x8060000,0x0,0x0,0xe0000000000000000000,0x83e00080000000029,0x58000000000001018000,0x18,0x0,0x14001042000000000000,0x460000340000000008,0x0,0x0,0x12640,0x122a00000,0x2485a000000000000000,0x10,0xa9800000000,0x0,0xe40000000000,0x0],#[0x0,0x0,0x86200182a00000000000,0x81a000000000000,0x102000000000800146a0,0x86800000,0xa9c000000,0x0,0xa59a3e001a0105e00,0x0,0x0,0x188200000000000,0xe000000000000000,0x1a660000000000,0x0,0x0,0x18980000000000000000,0x8a000000000000000000,0xc1a000001,0x4100000000000000000,0x0,0x0,0x4a00000018520000,0x4c00000021c00,0x0,0xba0000000000,0x0,0x40000000054000000,0x80000000000000000000,0x12240000002bc24]]
set_option maxRecDepth 16000 in
def g159D7 := limbs80 #[#[0x54110509104851019510,0x59510589105491054510,0x5012019520d891099510,0x58520551205452054120,0xd5120d45209952059520,0x5495054550d9120d8520,0xd4550d41505895058550,0xd4551d8950d8550d4950,0xd4b5058b5058750d8151,0xbebf3f9ecee6f2f58351,0xfefb7bafcfdfefd7dbbd,0xdfdfebefeff577fbddad,0x61dcc70ae60097203fdf,0x35c4a0ae6a4152326a11,0x54830ee708374400ba14,0xc846ec42376405db1071,0x4922e849374193b8048d,0xb22e4413721c8b90045d,0xb6e46595231cb2976548,0x6c863964323aa191550c,0xec9257048fb99a9dd0c7,0xc71176397329cb594e22,0x9ad654d9b22695c1326e,0x1b74413b82045d5522ec,0x374419ba20c1d1076e08,0x52688ba2245d914ae089,0x274fb9b07dcd64ae4d45,0x717b22f1dc174ee0b917,0xc8ba3c6dd192ae8e2f64,0xb83e45ca026e912d648,0xb90795c83ca841937291,0x284f1942baa416142133],#[0xaa5d427eca13e6509eb,0xaf1d8556e82bf64164aa,0x9544ccea25e5512df3b0,0xdc4ccae266561333a899,0xd0ccae866754332aa199,0xcdc2c26e35137332999d,0xd56e86bf6435eb21b5dc,0x56ec6a97635fb29af594,0x2e893f6449eb22595c12,0xec93d7649fb2a4f59525,0xa7bd653d5bb24f9d9252,0x72b713b2b81cadd4f50e,0xbf7639ebb1cf594ea6a8,0xd764deb2a6a5c53cae09,0x65429ba20adc50cee083,0x441eba20fdc507ae283e,0x6b2b134a5c51cae08bf7,0xe4a936fd89692a4b6762,0xeb1312549852e4dbf626,0xb13b2549d56e4c3f6261,0xa2f9dc1752e4ebf6275e,0x2f259177ec8bcb545e4a,0x92591c52e8e3f64725b2,0x7d899cee0cc974725b23,0xdd19a0e8cbf6465eb233,0xd1e7ec8f6770795ba334,0x1e7ae8f3f7179eb8bca5,0x27ae912b7489eb244fdd,0x7ae522b7291eb148fdd2,0xee05b01e8060000fdca4,0x8d83f41bc0ca05702640,0x3601970bf859c2961350],#[0x12308b042a1fb0f00724,0x5902ac14c8a204ce253,0x71c00d8068831c1828b9,0xb083e40b1f38f1475439,0xcd25692648f846c22710,0x5bcab454429294449da4,0x62730917c4b9c5aa2c29,0x9af8d526883349948c84,0xe7743ab9cdce2e6f936f,0xca0a101a7ec3e21ebcf1,0x5689f445a1d50b484841,0xa6a4cd23a8fe47223111,0x3889b94d1a6352ea95f4,0x531291945ea1a4ff2785,0x15c0ace55a2aa551aa7a,0x15aa2d05656b1e585abd,0x55792bbc5d02df16d4b6,0x5c61db091816bfe5f62f,0x321966c9e64431ed8d2c,0xd3768e3445a04cf5671b,0xb6c9b2cd866b83559a90,0x2e4e71db899c12def6e8,0x33b2dd66e9a74439d9cc,0x98f3e798bc85e24efc77,0xd73e75f06f737b43d69e,0x4900d7fbbf91fa4fc27,0x83f41ba0bd04a82040da,0xa0664c0865c2ee14908b,0x4406212a109a2c208100,0x213e4a48ac5a38007112,0x3e3e10b440301460d612,0x542e22382c10414000f6],#[0xa472f8427a5c4850c02e,0x18660268845214381a04,0x8a1b7458066838844204,0x7eb28a307074b26f59e0,0x96f50933c20190fa8481,0x1e64326f59e08bdc6001,0x1d7b431937b4324cc288,0xc4a7c90250fa8b1807a3,0xe0884f6612cf5e144bca,0x293af321cd053caa648b,0x3bc626b66463e422f3af,0x9c485e3222652fd8a64b,0x56fa0a64da5fd6284737,0x116d991af20449cff204,0xd1514330733c3050363b,0x18399e48289a0bbd4107,0xc86363a8455342123b11,0x503638808c3638808d3c,0x2f9db04f566485fcf200,0x608f13992139492f1025,0xe8411b777b1c11d2dff1,0x22464c91249f1ccb35f,0xbda808cfd9019d0127ea,0xf100a0e684857dcc0281,0x532e43e88c81847b197e,0xdcfa922b77a343287a65,0x7d414f0316236d7a344,0x8811a78465cacb682a67,0x1913862b2446f035e318,0xb199097c314748c79e1a,0x16b1b3644d4236654d17,0xc535d4a2570cc7075b8d],#[0xcf14873c648979512b78,0x8c08bdf92064a4379512,0x74e220cf10d7ef411071,0xc9b310f7b31126784114,0x40e48d7f344440458620,0x21ad05b2b12fe043b612,0x477e01002b413f047bd7,0x4073411f1b04558f18a0,0xbf2212cd047e42bb9848,0xc853415afde822decb24,0xf021a8e10d7d0439a08f,0x2d0126835a310d7c2441,0xa190361bd11f6b2064a4,0x53a80592550a394634e3,0x739128ea3c28b3d71151,0x889991ce0d0d3c728c97,0x110eb238cc8d798871c9,0xa90e7ea02217c031eeb2,0xe682aa09688e9d6255e,0x60322ea1521b48950354,0x4c589d0115750f7a851d,0xb4620d68c6bd521d9c23,0x8a69097012e309101406,0x215f11276d63978ec1d8,0xe]]
set_option maxRecDepth 16000 in
def g159H7 := limbs80 #[#[0xe0447e01001f80c09,0x20d14810020c0f0044c,0x50280c018201e1b0f974,0x20004607098001048038,0x73f1a022010d830a8000,0xebc0a019580f120a0180,0x82c1301b7008011d0f1a,0x4c6100480002001b80,0x1f061d40201118300105,0x6b00014283a040341009,0x5617a60ec02011b000c0,0x147c0c6c15a040009894,0x85621410758040202039,0x462ab200040dfb2362ca,0xfd02d04980c583061240,0x800006ea06603b01a686,0x3ccccb68754134172881,0xdd058a105d13607c8142,0xe00040aa000410906700,0x95880e905b80010000a6,0x2014392ccc0f301520ca,0x4c1a00005169a4900000,0x247f85de95382f88a201,0x1aac607985ae2c5280,0xe9c06a01c124c1578170,0xf872487c0000279009f0,0x6ae80301ee88d2ad81a,0x502974267413313d63c9,0x248cce6c14fac821122,0x20242c5a4da000487800,0xa48a9800083da979858,0x1b033c143806800180d0],#[0xc85ee10aa1e800086174,0x4d0601400040e5802a2e,0x8000a40405910a8000,0x4c22ea24a038000480d0,0xa390806439c22c80008b,0xab489b0000826c0938ae,0x1829b000000020974ca0,0x284f0000046a0d82750b,0x188918827c04d0044c2,0xca04b21b22be83ac0bd,0xfa96b23880008b300314,0x8b1b06c0086000006804,0x360002083203d1a7001,0x104d208c157e868035a,0x20002071848cab9a0780,0x8e2e55c23a40e089de82,0x70a537816c50c0000253,0x562b9873e3b0a6be1290,0x81ca04e0873c0f40da07,0x93c40d456521dc8a025d,0x2e0000a7786da17c82c2,0xc00061000006056093a0,0x83308be24b4928000011,0x3ed01380a818606d6998,0xba0f82536888a69c0840,0x21c4aa5003a05e08cb81,0x8dc04ae15a222e18ca21,0x7d034203c8aca19aa012,0x7004f43d874c29501b22,0xa9c82988aa60ff22e698,0x31e59306221c0b24e18a,0x6e92b40ea0a650d2b9b0],#[0xe8af29f713ca9d20b30e,0x84441d0a69403f02d,0xea6aa07525600ef0280,0x4c6f61b805d405e01001,0x1990a400008e0806,0x4820cc66c12e03d2060,0x9c483048058e8a92114a,0xa95605fc27506402aa05,0xb50b1e06a84c011f841,0x218678168a27210306f4,0xd50ec02c86a020020520,0x80380298e06377813a91,0x9b88ea242a1d946d2033,0x300e3a3f408e0eb680a0,0x6968c6a046b24c488184,0x81982441a48274ad8892,0x45307eb2f888014a0f4a,0x7002611703088ba04ec1,0xac74b1e82b604626781c,0x53215101da0c9857912a,0xb402206391be868c2350,0x20162bcc00402229a904,0xd4a1c119d21b8954003,0x48864a0a9860694986b4,0xa865e0bb40700e7a2d61,0xa0014782e256e055499,0x49834e205007a1cd,0x96095057208b08681700,0xe23f81ca56d8548001c4,0xa22ab809886cca0402b,0x860e308bd05920fc2324,0x985b0043919eb3483c44],#[0x413701161948edd03,0x1060800101fd41c]]
def g159D8 := limbs80 #[#[0xfbfb7d47505455048110,0x908aa801b1bfffefdf7d,0xb2823283b102b108a888,0xb09aa81aa013b2833282,0x3292b2923293b212b213,0xa924a923b0aba823b293,0xb032b145a942b0c3b125,0xa90ca102b057b1b9a8b3,0xaa1caa1cb09da89ca89c,0xb0ada8aca8ad329cb29d,0xb12cb12da92ca92db0ac,0xaa0f011000cb05cb14d,0x23c46d8ca17426c42871,0xdcd11892cc5349b92421,0x2e23e44e838fe1e63986,0xb025d8b45592954f89a9,0x17acef1cc3746a8ce58e,0x6124a3cc5c88d0ae083f,0x292228b16421026dccd9,0x1448284874b08206ca22,0x146801820b82080c7862,0x25b879f089c59302321a,0x2dff80128fc0110ff42,0x70053f92904f73112bb6,0x4b134ea4a25e844a7205,0x82a0793508e4a7388ef2,0x87dc0550fd04596e4ce2,0xa811ff0053fe089684e4,0xfb9c82673d40cfdc8077,0xe30932e71111c8063010,0x189778c222cc5e44462f,0x6e13865ff0455c9027b9],#[0x42ef9940a77a91011a09,0xe50262f6b0982ef9940a,0xe00f516d0a2f2cf81317,0xe40307f2009dff0056bf,0x40287f2009ccffc8097f,0xde3088a]]
set_option maxRecDepth 16000 in
def g159H8 := limbs80 #[#[0xd30200020004200c010,0x8018a14f08624c0490,0x800012040c91c114200,0x800912030d524f040103,0x30020c748b0431401c20,0x10734904344004d00418,0xc214100a5842ac0032c0,0x5fe8a4c2e118d1040c43,0x80000000140c00de2568,0x803e000218c000000000,0x43101a8000d160089017,0x260002000427745c0001,0x6927296507226c00000,0x8a89a0000000000,0x1d00031140002455,0x105b04a000080b604d0,0x3030000207880ff14400,0x99c286010000155bc6e,0x55c1691b700005265496,0x1815c000043800040a70,0x414c000106c000000106,0xc50b700020a350b710a,0xcf196419a15b00000004,0x400000028454a3813401,0x2660239836603e18f00d,0x2130b4000319c806a,0x182b403d001c00082c00,0xc2d804b946a02ec2a319,0x2900000a3c00bc0be03b,0x1426c829085da480004,0x8000c46a065c98e06300,0xafc6740000003a51293],#[0xe13007a45275770000,0x6000201142492b0c1d40,0x3091000120,0x18a57b00000004abf121,0x27012091b15e0001199c,0xe529c5c015d825e18e21,0x456414409041b8000c91,0x32c278000426308115b4,0x40000000000000000010,0x5258000000202a408801,0x5f4000d17c516c96813b,0x248100000009588000d,0x0,0x1ca06b0003156000,0x304500000000000,0x445902141c0000413c0,0x464c000a10c000000000,0x5e7286d16c0009074000,0x831,0x31984482008c00a01e00,0x19045a80000000000000,0x920000000421f01f910e,0x104e021b0a0127c2,0x384bc08c000115c00,0x50384e9058000a14560a,0x31134056067000009cc,0xc96041a00,0xc99c0008a5d2554a6,0xe000251f00000005600,0x257000000000e38,0xc55f142001400,0x2e906942d602b056a07e],#[0x9206081f105900f0517c,0xd1dc000000015cc1,0x26400000000000000000,0x4268,0x6000010b000119200000,0x127800081c542b000014,0x580000c09705dc2b0000,0xc4e118b400440a5,0xb07b0000523003449a00,0x81c0000000468c17a868,0x6f000302c00021ba0000,0xf4a1603a505c000446e0,0x409c000000000081e500,0x59549241a207d0002274,0x2e4910002290058b26e1,0x805c040000000029,0x90000c9cc000000,0x8d000019544780000000,0x4000306cc29504950e90,0x9670aea284848448b09,0x1610a21274000024c0ab,0x8a34000c20257c0,0x9ac00000,0x15000000000000000017,0x46a20a782980008072,0x227e09e00,0xc27c0000000000000000,0x3048800c000,0xa4000293e1b955e00000,0x300c02a809b840206dc2,0x57e047f04250ec000000,0x50c0db04c40594400001],#[0xb000383d42ce00a00020,0x10d80184599033d1f501,0xd1194a9332820000043,0x44540000000000c,0xb2000108f825857a00,0x6000000000010b1000,0x20b0460000000c223,0x2e4000000000000000,0xc2300000002047814800,0x1fc000ca4c08b8a53074,0xde15984321a00001004c,0x3160003a46a80e545401,0xa91519fc10619e908,0x95000000000000000000,0x40000000d22400054890,0xda580000a2a43,0x101984d4000683d04a,0x34000000101341580000,0x116ec952054000289104,0x26f445f044c1da439000,0x4f00000280002197c4f0,0x5fd039009051f8]]
def g159D9 := limbs80 #[#[0xd51ffa87f543fa41fd10,0x51b0259b138a803fea3f,0x410202548526489000,0x101464648a50101a48a5,0x248a02051549228]]
def g159H9 := limbs80 #[#[0x1800301100031814601,0x7c0534c88e8624594120,0xe2d00006a4fa500,0x21b40402141d022d2d0,0x82856400000080f08100,0xd1e0000008a8c84,0xcc0b0000ab45a4120000,0x40dc2b41e000000503c0,0xa1e034234306a090746c,0x600004200000000091bc,0x80200000048849441,0xc0e520000000000,0xbc2542d000815e16c18c,0x4a982050a80106e00001,0xaa00000082492986d845,0x787085121f059862000c,0xe0841f629da090b000e0,0x62808c17c11000805a9f,0x7c1c228c070009314505,0x82f057c27c19031c6f08,0x2e40a528c13116a31c03,0x101410841001a8a24550,0x49842600044416104b46,0xa3460a1e965856c2982a,0xe2048c42c406409c]]
def g159D10 (j : Nat) := if j=0 then 0x2080513f else 0
def g159H10 := limbs80 #[#[0x32940e180b0b1591,0x70a6000680800123,0x2000002a402000000008,0x400018311425]]
def g159L : Nat → Packing
  | 4 => (2,6,5,0,0,3,0,g159D4)
  | 5 => (57,5,5,1900586,86,10,1039,g159D5)
  | 6 => (237,4,5,3211372,103,12,1080,g159D6)
  | 7 => (187,3,5,1703973,86,13,1089,g159D7)
  | 8 => (50,2,5,458758,51,11,1060,g159D8)
  | 9 => (6,1,5,0,0,8,0,g159D9)
  | 10 => (1,0,5,0,0,0,0,g159D10)
  | _ => emptyPacking
def g159I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 11 0 6 1 3 g159H5
  | 6 => lookupShort 25 839 1 12 6 4 g159H6
  | 7 => lookupShort 111 487 9 14 8 4 g159H7
  | 8 => lookupShort 98 631 6 14 8 4 g159H8
  | 9 => lookupShort 28 149 7 12 6 4 g159H9
  | 10 => lookupShort 4 31 2 9 3 4 g159H10
  | _ => fun _ => none
def g159 : Forest := ⟨159,10,fun i => g159Y[i]?.getD (0,0),g159C,g159A,g159L,g159I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P4_0 : block g159 4 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B4 : block g159 4 0 2=true := g159P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P5_0 : block g159 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P5_1 : block g159 5 1 56=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B5 : block g159 5 0 57=true := (@block_merge g159 5 0 1 56 g159P5_0 g159P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P6_0 : block g159 6 0 13=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P6_13 : block g159 6 13 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P6_109 : block g159 6 109 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P6_205 : block g159 6 205 32=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B6 : block g159 6 0 237=true := (@block_merge g159 6 0 109 128 (@block_merge g159 6 0 13 96 g159P6_0 g159P6_13) (@block_merge g159 6 109 96 32 g159P6_109 g159P6_205))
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
theorem g159P7_69 : block g159 7 69 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P7_165 : block g159 7 165 22=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B7 : block g159 7 0 187=true := (@block_merge g159 7 0 69 118 (@block_merge g159 7 0 10 59 g159P7_0 g159P7_10) (@block_merge g159 7 69 96 22 g159P7_69 g159P7_165))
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
  · exact g159B4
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
def g190D5 := limbs80 #[#[0xd935148327d937354520,0x308bd87]]
def g190D6 := limbs80 #[#[0x5952054520541204c520,0x5835154950d9120d4520,0xfaef76b7dafbf5de7f2f,0x6411b91854882eb59523,0xd136486b844d9116e693,0xee5df70c7b865dc18ae,0xb9b32ca61e18138e0880,0x87d10384700850cb46c1,0xc830001d260e06362c0,0x61da0979119080401d21,0x602010097908e051]]
def g190H6 (j : Nat) := if j=0 then 0x5 else 0
def g190D7 := limbs80 #[#[0xfb7afd47505455048110,0x46aa21b21fffeefdfcfb,0x15b100b253b1b0b246aa,0x25b129a928a924b29ca8,0x9ea89e9894b054b14aaa,0x83400fb12eb12ea92fa8,0x36986aa479f8ce4d1c0b,0xd4e6aff64a4ca6370d7a,0x90c1440ec90700d21bb,0x740887a3080a542c78a0,0x4a9088c420e345c22e18,0x8977a486013e602979ca,0x9f904570828daf06bf6c,0xc5ec113df82253f3d030,0x3f0f449dc03700cfcf40,0x5cad271be6c8ab1cd914,0x2c22de109d018]]
def g190H7 := limbs80 #[#[0x2000705890c040859700,0x2b004d58ec810096c,0xb67004680cac30,0x6a0]]
def g190D8 := limbs80 #[#[0xa63d42a8520a20553fef,0x1fd99490cac5c03a8d51,0x4329084288e8c190d826,0xb803bd99061123060081,0x9b019f5014003a6d9041,0x1a6a070eda133f]]
def g190H8 := limbs80 #[#[0x18800000000000000b40,0x4400000004500,0x8000000000001c000000,0x1c10992a0a0080,0x83004480000000000000,0x4880000c74561361,0x0,0x340000000000000810,0xe2100018cc0000000000,0xc3ac4004,0x6058000000000000,0x23c0100c480000000000]]
def g190D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g190H9 := limbs80 #[#[0x1cc00000000230000000,0x0,0x7800084000000000000,0x10000000000000000000,0x1,0x7400000004c940,0x0,0x72000000000000,0x44000000000000900000,0x27000000001,0x49000,0x38]]
def g190L : Nat → Packing
  | 5 => (2,4,5,0,0,3,0,g190D5)
  | 6 => (14,3,5,589832,67,8,1038,g190D6)
  | 7 => (21,2,5,524294,51,9,1056,g190D7)
  | 8 => (8,1,5,131073,16,8,1043,g190D8)
  | 9 => (1,0,5,0,0,0,0,g190D9)
  | _ => emptyPacking
def g190I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 3 0 3 1 0 g190H6
  | 7 => lookupShort 5 29 4 8 4 2 g190H7
  | 8 => lookupShort 7 107 2 9 5 2 g190H8
  | 9 => lookupShort 3 127 0 7 3 2 g190H9
  | _ => fun _ => none
def g190 : Forest := ⟨190,9,fun i => g190Y[i]?.getD (0,0),g190C,g190A,g190L,g190I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P5_0 : block g190 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B5 : block g190 5 0 2=true := g190P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P6_0 : block g190 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P6_2 : block g190 6 2 12=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B6 : block g190 6 0 14=true := (@block_merge g190 6 0 2 12 g190P6_0 g190P6_2)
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
theorem g190P7_15 : block g190 7 15 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B7 : block g190 7 0 21=true := (@block_merge g190 7 0 6 15 g190P7_0 (@block_merge g190 7 6 9 6 g190P7_6 g190P7_15))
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
  · exact g190B5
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
def g238C : List ColumnInfo := [(2,0,236,0,7),(4,0,234,0,7),(8,0,230,0,7),(32,0,206,0,7),(64,0,174,0,7),(128,0,110,0,7),(0,4,42,192,6),(0,32,196,10,6),(2,32,196,8,5),(8,32,196,2,5),(12,0,226,0,5),(34,0,204,0,5),(36,0,202,0,5),(64,4,42,128,5),(68,0,170,0,5),(128,4,42,64,5),(132,0,106,0,5),(10,0,196,0,4),(10,32,196,0,4),(42,0,196,0,4),(66,0,172,0,4),(72,0,166,0,4),(100,0,138,0,4),(136,0,102,0,4),(192,0,42,0,4),(192,4,42,0,4),(196,0,42,0,4)]
def g238A : List (List Nat) := [[],[113,82,99]]
def g238D5 := limbs80 #[#[0x50950483d8dc95254110,0x482da6154254120f2954,0xe115254120e696454950,0x54140ad78155363482da,0xb6785b30603ca54942,0x10]]
def g238D6 := limbs80 #[#[0x50920505205411050110,0x55120549205452054120,0x50940d8d205952059120,0xd9540d89405954054140,0xe7f37d895050950d8142,0x773b5d4df6ef6fafbddb,0x80854c3fcfd7bbd9ebef,0x8005d5495488a5482d50,0x88f50890dc8305c8305c,0xca5d8c475908b5508fdc,0x4635d4665946c55065d8,0x8e555143dd0c6590c3dd,0x981dd126dc921dd5015d,0x96edd187d898b5498e50,0x1a15d5c2dd564d956c54,0x6015d2419da215c9e2dd,0x834148842f0d8280015d,0xed260ae562a44e24d027,0xe9f3d97c7e250a7ebc9c,0xe8b3590c35f2e368b055,0x8283800c897578fbfd8,0x4606333b0b1b10a03018,0x1f80601098221e18a888,0x1065e493c847d08c9c89,0x70100004784200de1,0xe02602c044f0873b420,0x402306234885c136820,0xc440080a020130100800,0x2b22ac8800d223]]
def g238H6 := limbs80 #[#[0xc40508000e80d8b0002,0x7000320000258c000000]]
def g238D7 := limbs80 #[#[0xedf10541425013048110,0x2a803fffbf7f3efd7bef,0xd8c9ca78e5306a985540,0x166d8832a4194203b100,0x28a914508baa05952cca,0x76264a1375418aca4564,0xa2614123b041d8a8ecac,0x5c2c4e15270a8a8550c2,0x858246c56162b0a15859,0x25078164460e83006400,0x4c91e3fced368c72a09e,0x845fa771bf6a1905c152,0xb1eb9a8a869c65a8fe28,0x51004a862650c92baeda,0xc6446c08214bc38c8c3a,0xb921210890d22063f0e2,0x2500b3040745049a248c,0x21a810045fb890be644a,0x4185de4c068cad1a47,0xc383107062d421668c01,0x41446e1219e5c4273708,0x17e0188d7e782135fb80,0xbb5e42457f440d5f104c,0xc61fa18dfc3030c7d608,0x933c431a4b51642fd0,0x23700d7e121ddcc4931f,0x27f464465c211bc]]
def g238H7 := limbs80 #[#[0x10200038000000104c14,0x0,0x88000000000000000a4,0x43,0x1c,0x0,0x0,0x0,0xc7800000000000000,0x2680000007480,0x9602000000000ae00,0x212004a000000000,0x848827a1600000000000,0x32c420964c00,0x300000008c,0x68000000000000002a0,0x2be0000000009b0,0x32a0000000000,0x80050000000000000000,0x9400000000000000002,0x10800000000000000000,0x40c0000000000000,0x220065d9f51e980000,0x8c800000000000,0x3000000000000001d000,0x8d4,0x2400001b20,0x88000000000006140,0x238000023000000000,0x660001f00]]
def g238D8 := limbs80 #[#[0xa814c290510620443ffd,0x978b80542a834c690d50,0x4451fb71e65848b9aea0,0x34c88b490024cb09e680,0xe00ca846142a85a63069,0x3dcfc1dc0077df0067b,0xffde4021fdf2009dc351,0x14c7624df28887f1284c,0x2f982a]]
def g238H8 := limbs80 #[#[0x76d0210001004005c002,0x80301a10004b8e000598,0xa626db0018e5202c00c6,0x4f4c75a97102741c018c,0xa2504578040994794abf,0x12888000022a13c3275,0x4b0e3ccd005052e84c28,0xacf8000155c88031d020,0x4d40c01c]]
def g238D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g238H9 := limbs80 #[#[0xc03301440008c0000030,0xc403480010,0x57000000000000000000,0x90041640000000000,0x5380000a0560ca1c00,0x2c800001a800000000]]
def g238L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g238D5)
  | 6 => (38,3,5,1114131,85,9,1046,g238D6)
  | 7 => (34,2,5,589831,67,10,1067,g238D7)
  | 8 => (11,1,5,131073,16,8,1051,g238D8)
  | 9 => (1,0,5,0,0,0,0,g238D9)
  | _ => emptyPacking
def g238I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 2 29 2 6 3 1 g238H6
  | 7 => lookupShort 12 263 2 9 6 1 g238H7
  | 8 => lookupShort 13 67 6 9 6 1 g238H8
  | 9 => lookupShort 4 71 2 7 4 1 g238H9
  | _ => fun _ => none
def g238 : Forest := ⟨238,9,fun i => g238Y[i]?.getD (0,0),g238C,g238A,g238L,g238I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g238P5_0 : block g238 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B5 : block g238 5 0 7=true := g238P5_0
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
theorem g238P6_5 : block g238 6 5 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B6 : block g238 6 0 38=true := (@block_merge g238 6 0 1 37 g238P6_0 (@block_merge g238 6 1 4 33 g238P6_1 g238P6_5))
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
theorem g238P7_23 : block g238 7 23 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g238B7 : block g238 7 0 34=true := (@block_merge g238 7 0 6 28 g238P7_0 (@block_merge g238 7 6 17 11 g238P7_6 g238P7_23))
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
def g246D5 := limbs80 #[#[0x50521549414854250521,0x50542545415d95448554,0xdc565507625454155151,0xca3c9ea78dda739b363d,0x2e2cab2a85eea1aea2a,0xe5cf0562a98b0b32a507,0x69d19f365c8cc9110010,0xc05010000800284025]]
def g246D6 := limbs80 #[#[0x50941591215512150521,0x59541551415494154541,0xd855458554d9541d8941,0xcddeeef5f7dbddbe7f3b,0x4f0aa252841f9f6fa79f,0x2ea0eb285aa818a9006e,0x90eec22bb0aac829ba82,0xb29aaca6fb125a8483ba,0xd7b8b0aeb0aaa44aa8ab,0xe4efb8b9ee4e9b8b96e4,0x9ee542b948ee4edb93b0,0x281147a3313048002b95,0xb957285328d3d1c8cc5b,0x3f0e833f1e0e56c32d82,0x80508238d56853a9949e,0x8aac040434a1db630dcb,0x1017011cf02bac08d32,0x843b91804a0b01603484,0x6823414040180e58400c,0x301005d2100203a83484,0x2d8778218000]]
def g246H6 := limbs80 #[#[0xa10000a2000000000000,0x4200000000000000,0xd400005100000000,0xc3000046000000000000,0xc400000000c70000,0xe78100,0x900,0x580500000000,0x8a0000000000c80000,0x65b400]]
def g246D7 := limbs80 #[#[0x9413fff7befd5450521,0x16555513625509951459,0x657589d5275503618d95,0x8541f0982400f61b586d,0xe2f067a38990ae4ca08d,0x9232aa4650eb4b8e444b,0xb00a5a286936c1e020a9,0x4ab3c03df10130ec03b,0x5e4091f9203bed00c7d8,0x8475831179564c59e113,0x18e1256eb207570259]]
def g246H7 := limbs80 #[#[0x674a002c0a30c004182,0x5200267c60061a28000,0x1d4005109800d4414000,0x4000005c96ca000844c0,0xa1000050001f64fa40,0x33b2e0009634129542,0x9cc8a1d1c160020d319b,0x14fd6201352d006315c,0x8c800]]
def g246D8 := limbs80 #[#[0xc69a9007f553fa83fd21,0x90d145a832c871da3591,0x11a4cc5]]
def g246H8 := limbs80 #[#[0x150082e5003000f15300,0xa119045c60c6d,0x83000087ee0088000000,0xf560c0090044014b0d00,0x680000cee600]]
def g246D9 (j : Nat) := if j=0 then 0x1654321bf else 0
def g246H9 (j : Nat) := if j=0 then 0x375859480000 else 0
def g246L : Nat → Packing
  | 5 => (11,4,4,458760,51,7,1027,g246D5)
  | 6 => (30,3,4,851980,68,9,1042,g246D6)
  | 7 => (15,2,4,262147,34,9,1047,g246D7)
  | 8 => (3,1,4,0,0,7,0,g246D8)
  | 9 => (1,0,4,0,0,0,0,g246D9)
  | _ => emptyPacking
def g246I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 4 97 0 8 4 2 g246H6
  | 7 => lookupShort 11 67 6 9 5 2 g246H7
  | 8 => lookupShort 6 43 4 8 4 2 g246H8
  | 9 => lookupShort 1 11 0 6 2 2 g246H9
  | _ => fun _ => none
def g246 : Forest := ⟨246,9,fun i => g246Y[i]?.getD (0,0),g246C,g246A,g246L,g246I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P5_0 : block g246 5 0 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B5 : block g246 5 0 11=true := g246P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P6_0 : block g246 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P6_3 : block g246 6 3 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B6 : block g246 6 0 30=true := (@block_merge g246 6 0 3 27 g246P6_0 g246P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P7_0 : block g246 7 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P7_9 : block g246 7 9 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B7 : block g246 7 0 15=true := (@block_merge g246 7 0 9 6 g246P7_0 g246P7_9)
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
def g223C : List ColumnInfo := [(2,0,221,0,11),(8,0,215,0,11),(64,0,159,0,11),(1,0,222,0,10),(4,0,219,0,10),(16,0,207,0,10),(128,0,95,0,10),(0,8,85,130,9),(24,0,199,0,8),(5,0,218,0,7),(17,0,206,0,7),(20,0,203,0,7),(129,0,94,0,7),(132,0,91,0,7),(144,0,79,0,7),(0,4,10,209,5),(0,16,10,197,5),(21,0,202,0,5),(1,4,10,208,4),(1,16,10,196,4),(4,16,10,193,4),(128,4,10,81,4),(133,0,90,0,4),(145,0,78,0,4),(148,0,75,0,4),(5,16,10,192,3),(129,4,10,80,3)]
def g223A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g223D6 := limbs80 #[#[0x41e2a5d9746098059120,0x2e038d5ca725c830eb22,0xc8990c]]
def g223D7 := limbs80 #[#[0x65162501205916250120,0xe5d86509206617650920,0xa5d6450d206416450d20,0x5914358120e614258120,0xe1162581205d16258120,0x5d180591206496458120,0xe4187591206098059120,0xe41845d920e41865d120,0x61b825c142a61625c142,0x61d6250960e0b805d942,0x5c98050960e1d6250960,0xe4980509606198050960,0xe418750960e418650960,0x61374589606496450d60,0xa6b6ab2eb27aeaaab9ea,0x2daad7ad6acfac7abaab,0xf2ef2aeeaebaeaae7ade,0x32887f0883b4c6faafa2,0x7402a34477b289932886,0xb4c56b244034032f4020,0x30d77b0d77b0d54724d1,0xb4143f4137f4563f4566,0x741a2741b57259672583,0xb4e013412174110b4d03,0x2ecc8ae8caae8aab0c1a,0xf24e7724d4f24d9aecb8,0x50751743b070005f24f5,0xfd6a5352d430f1354ba2,0xda558d214805db6fda55,0x9f55d0321bfee1af69b9,0x83e2f3fc1ecfa7e4b7ad,0x982e23344e0f4302fe1f],#[0x300e22b269302b7184cd,0x1243a0d2c432c630c195,0x97616244b89a09438119,0xc08f10c4e110970d679,0x19a4b0d0a696a5a33a5f,0x10a3b9ba329ee483ba4f,0x1765295440340a027a6b,0xfc400507e5f009b78801,0xe80a57e400231fc8041f,0x22fc60222ff404400fe7,0xbfe022cf03d011b7e8c2,0x8e7e80600f803200,0x8e72f004ef3f4038ff9,0x77fe80115fc020ff7000,0x4613ff6022aff98011,0xbe00230079600ca07f9e,0x2027c600ca15f80326ff,0xec590b1337608013e1b,0xd303a830ec82124f440,0x21dd054c]]
def g223H7 (j : Nat) := if j=0 then 0x101 else 0
set_option maxRecDepth 16000 in
def g223D8 := limbs80 #[#[0x50120589404814250120,0x48186509205d94248176,0x509604816450d20e0142,0x58120589604814358120,0x48184581205d16048164,0x5d9644817459120e1160,0x5912061d644818059120,0x481765d120e1d6448287,0x60162509845d92061974,0x5c1425897050b7658942,0x50b825c1426197050976,0xe097650b805d94260176,0x5914361b7050976dc142,0x58172509605894258180,0x61d42581865096060142,0x50d60e1d425828750960,0x58374589605d16258164,0x50f72581845c96050d72,0x75fab7d6ba7f3fa75c7f,0xeaf75ebbd579edddafb5,0x756e7d75abb55e7ebfd7,0x72fe57c9f7f6fadddbaf,0x6efddbfb776bed5d9f9d,0x7deebd97aef57eabd3fa,0x601f5d80ff5fbbf57e6f,0x6665874d8606659017f7,0xe109777425d5d09a5432,0x855586155508d9164213,0x996295a5d862f9010b65,0x929c7e4a6498694be4a5,0x65a592f6d42b0464a813,0x764180596711e1996f76],#[0x181b59406d5d8005907c,0x7b5981e1e50237940aa6,0x9922aa6109a97426de60,0x614ee48c5f842e85d0aa,0x20660380980cc6603b57,0x5d86b19018ce5c4b7901,0x8e618241ea5c679971a5,0x179445ce50f717639660,0x9648565124390442e411,0x585e51409904c066120d,0x861a5b79296d5ca51b90,0x1e49d86927e1e39d878e,0x737909e7e4a6a3909a0e,0x598a20e4a787909cce4a,0x4b09e4ab2196a4d64291,0x16a6199592aa5592d718,0x5d9c3196716619c81767,0x9a879068ce49a3790696,0x5b92860e4a033926e0e4,0x92756e09d31975e7dd97,0x88c641f5b92796e09e33,0xb65cabd9804ae4a25182,0x4118b9446b5d90b97442,0xe8f9058fe4168f90559e,0x82341a01180a4000fe42,0x6ac61456c4ec4583b02e,0x64ac0a349788a8804760,0x4eb4df8d6cd10c8cbf0b,0x2f92651dd141099004f6,0xd96315a14dd4553e9375,0x5a099758f986d7d97756,0xdcdd2dc91c0db75af1a4],#[0xe218a0fe08e001f21ea9,0x253249a43639e2fa2521,0x9068727ea7626e26525c,0x1ac7ebeeb76aaaa1a986,0xb0e7036f5eec6e1ad7ed,0x3cf35b3272c722b1cb16,0x8b6f36575fb5574e3473,0x3b03a6f9d793b88f80f7,0xe43de7d83d1bcc3c33bc,0x441fe1f078bf47edbe73,0x2b9a19c44670c1c4c058,0xa04d9a882e0560f462bd,0x9630b690244d84e994a8,0x98619935961689a63941,0x611b0d45c281a4b92f1,0x7205c20ac162918c2f34,0xe3a1b26518421996ce4f,0x4da770ba1ce8e8729988,0x8c264ec48550e63e2998,0x13ce23a4801249388962,0x89f00a424afc029a6720,0xc9c049dd77ca100249e4,0x4733bcbcf00a405fe23,0x46809017f0008d30b9e0,0x4000919e50800332e7bf,0x23aff9e60011c7ffa8,0xa585f9f748404a9f9f33,0xe779b002381ff0488004,0x1cffd86013d73ab40019,0xe016bec000cbb91fa801,0xe520000681f9fb008cdf,0x2b0023807f6880033d75],#[0xf6200472ff900032cff4,0xcf88053388e48012373f,0x311e5c028309be601486,0xf7900232fde807af9e01,0x97f00a37115858c00943,0x97640293eff1d900a43c,0x4faa7c60047b9c0131bf,0xe002399fd0027bf3ee80,0x1a7f4f33002420061be7,0x808d1db0e80330f5a801,0x8600cd3fd6b4011f6bd0,0x274bd0df35840099908f,0x87e455e60280132fe600,0x4008e7f5804d3fb18011,0x19cfeb0099be8069e73,0x91bbf39a0048cfd0a80,0xfe1c028bfc012cf38240,0x573d0011f7fe90011a33,0x11af3e1009f7f898011a,0x70011f71fc0046dff700,0xa7d8601497fca0138fcf,0x78fc4400491ff8c0046b,0x1bfe00008f7ff10136fe,0x4008e7e8026d8ce20009,0x23d690e100067df1e4,0x381f0b53e7e8095bc7e1,0x71d2f0023172c3e5003,0xcffcd400476ff0066fd0,0xccf7fe007301b7e803,0xdff801cef8009c3f0f84,0x23de4025aff2a000333,0x271ffe00011b50fbf0],#[0x4e0000cf67fe004d77fc,0x958003377a70000660f9,0x26b1c01a083d6600cd9e,0x8b0e8a69997070514369,0x21f37e18e776f442b8a8,0xc8fc6441deb910c847e3,0x21b2b1]]
def g223H8 := limbs80 #[#[0x90000ed801c5003f41,0x240442a006370a0000b0,0x22780e010e13506c,0x838003121400634818,0xd910c20000000001848,0x43258014b00000000006,0x1e864220003a0f000006,0x4000000063fcfd0a85a,0xb11e2e0000188231876,0x8cf39020]]
set_option maxRecDepth 16000 in
def g223D9 := limbs80 #[#[0x5812050d205092050120,0xdd1205d9205d12059120,0x5d9425c14258942dd920,0x5096059143dd942dc142,0xdc9605c9605896050d60,0xdbf6bcfeffbfaefbae7f,0xeebb7ebfabe9f7fdfb77,0xfdbeffbbebfabe7effbe,0x9a8439a840ffffefebf7,0x36ec132ec19f0017ac43,0xf0090f04a5ac9062c4f,0x4aec0cac400f04b66ec9,0x4ae8382c83ba8634eec0,0xa30c1a2ec11f0834ee83,0x46ec242ec292c82a70c1,0x30c7070c5030e42aec4,0xa2e4fab00f0308807086,0x728713d0ef3b0ef6b0cf,0xa2c4a03093428732ee91,0x170ca3eeca3aecaa704a,0xa3009130cc3aecca2c4c,0x9300e1300da704b1700b,0xc2ec2d3083d2e83d2ec0,0x530e48aec4b2e84d3004,0x52ec5270e4550e4230e4,0x570865308627086530c5,0xc28728ae91b70efb30ef,0xb30cab2eca2709252e92,0xdb086db0e4b700bb300b,0x9607604a028000db092,0x871671491290ff0d60c6,0x325823620c1f41d21a81],#[0x33830d2e62c729d28827,0xef3db3ca3be3ab38d364,0x54a348b4724474304033,0x59957a5585315184ee4d,0x9a6756436246025d75bf,0xa77d75773570a6d86c06,0x86b8518348067e87cb7a,0x3690b8f18d18b78a9886,0x6a239fe9e49ad9849589,0xe1e0e2adaabda91a69a4,0xca6c465a5090b66c311,0xf492e0e8c16a40a4c0d,0xe62c89a7834d6317a38d,0x284644a12567e3c56168,0xe405e54a18122ba8198a,0x64c1144585230786c608,0x29bd3fb940294e1a8847,0x1197b9c0880126f3d140,0x18ffffc32200a87e300,0xd62b80241fff0ea00a46,0x231f8f804c3c78008cb1,0x6440291e3e00234fce00,0xb7e58073fd1100a6ff7e,0xabef0700a086bce1702,0x10056978072bc03b7170,0xf0200a1bff4404dfee19,0xd8d02b8fef3cc20527ff,0x5d012baf4798048bbeb3,0xf4039e0140117003bf9,0x78075ff4aa00024abc03,0x32fb8020cfffaec0149e,0xebe058a918025d7601],#[0xedf8065f13a9d0121db7,0xa2f7f900273e79e40052,0xe8036fff40008d7f4800,0xdfe1009e7f2bc400243f,0xf870d61002599f840273,0x98f1f0011cf3dcb8051b,0xa80017fce5c04a77f006,0x155e6da00537fbce9100,0xa6efacf64205666660e0,0xcee80a7bbd004d0cd700,0xdf7e0083ffdf95000a8d,0x3c000a4bfc01317f804a,0xf3f3c014e6f404200b79,0x1187ffa980023b9af010,0x2adf5a692004addfd80,0xf3c528d24009842738f7,0x141fdfc800a1dd78071,0x38009074fdc00a0f1ff0,0xfca4fa78c50b0c943f3a,0x1197f494a0]]
def g223H9 := limbs80 #[#[0x800ca003100006142000,0x200804a0401000400401,0xa0105e0c10432004810c,0x9d80488100000011fc15,0xf0000010004d00390005,0x471c1b84f000c2ad6,0x4a44540e435124908814,0x200086e00000003406d4,0x865d8093d000d1d56a50,0x432c3008344d846,0x83e0000000008290000,0x46600000001100000000,0x89e00000000000dc72,0x8578210000000,0x85d42f00000001206700,0x816c86c68820c5e138,0xf00052f00000056b5700,0x426000409c6201ec1,0x3f82d000dbe000000006,0x808d3983305c00046bd,0x43a0000521e9e6f82200,0xc54000823848181171,0x681c56e0000008319030,0x46c5a5000000d2,0x2bc4b56c441000c28000,0x85fd098050008610008,0x41a00342e80200000004,0x6f00005b453c07060000,0x847c17d9cce943c0a80,0x40c064419c9c00000000,0x36000042d5300004e43d,0x4381885ae3f0004498],#[0xc25c8000041301d40a00,0x8be000000069000000,0x30000000000000000000,0x80b00000000018,0x3952500000083b0449b3,0xe451000c3f000000427a,0x837038000c0f00000099,0x58450000000c63000859,0xc2485647084cc,0x42c86a00000000000092,0xc55000010]]
def g223D10 := limbs80 #[#[0xff5f9f7f7f5814350920,0x9649ac4b508ffffbefe,0xd81ba01742a866580ca0,0x6e5958b9a17142c6ec05,0x137662eccdc18b83543c,0x80f001d72faec75d0eb2,0x2811da66964478f43007,0xefb88d3b08b6aae9e23,0x4c3c38314f72b47709bf,0xe30a9328d19985c44c94,0x942a138ec8111c6222a2,0x43ffb8010b8347105a64,0xa90101c39e6050f3bdc0,0x2005807faa02a594043f,0xd4030c802a7e100118fe,0x8bbc004e7d99800a5f,0x8098237f40546fe0183f,0x4e7e3808bba804eafc7,0xfcc00abb7f00002bbba8,0x5fc0b80293fc2c00151]]
def g223H10 := limbs80 #[#[0x81a00001000000100494,0x34000,0x0,0x84ec3800000000000000,0x0,0xc240000,0x0,0x0,0xc0000000000000000000,0x84100018,0x422000000,0xc0f00043c0000000000,0x80c02c00000000000000,0x1e000000000000000000,0x8000001000000000000c,0xd4,0x846000000000000000,0x44f0000000000000000,0x50700000050f82800000,0x3000000059a000d0e000,0x5ba0000000008,0x42600000000,0xc03000000000,0x1900000000000,0x84300000000000000000,0x9bd000000000000,0x2110000000000,0x0,0xc2d000,0xa0000000000000000000,0xc0b42,0x0],#[0x44c4a0000,0xa09300000000000000,0xd000000412047415,0x2f00089a0000,0x0,0xc1cc3b000,0xc130000000,0x831c2700,0x1284d90cc180c8000c2e,0xd,0x58d00000000000000000,0x4c51,0x93a0000000000,0xc3600000000000,0x0,0x0,0x0,0x820000842000000,0x90000000000000000000,0x42b00000000083,0x8d000000,0x43a00000044b0000000,0x808000000000c1400,0x435000000000000000,0x4330000000000290,0x0,0x81f000000811000,0x0,0x410000000c4500,0x8e000000000000000,0x48c0004070000000,0x900000000],#[0x111000000000d26000,0xc230000000,0x0,0xd10000,0xc4370000000000170000,0x90dc4,0x0,0x8520000000000000000,0xec0200000000000000,0x0,0x48c1b0008b80000,0x3d000d3700000000,0x0,0x1d0000004900000,0xc1900000000,0x36449000832000000000,0x5,0x500000,0x2582100000083f000,0xc160000,0x83e000000d3500000,0x4060008b6000000,0x840000c500000000000,0x0,0x4a6]]
def g223D11 := limbs80 #[#[0x60ff483dd43efd0bbd42,0x1218221f4a7180c003fd,0xa02668c41628601c59a3,0x38218842012079a48c58,0xc96418382284826694]]
def g223H11 := limbs80 #[#[0x140000000002c220608,0x30b96000000000c900,0x18700,0x82000032600e70440000,0x6d8db980120880000001,0xb40000004901f9546400,0x30800002260200000,0x400000010e004a20c000,0x6000000000000062c001,0x20600a20008]]
def g223D12 (j : Nat) := if j=0 then 0x3148310403ff else 0
def g223H12 := limbs80 #[#[0x208030400020f021351,0x16f2c0290]]
def g223L : Nat → Packing
  | 6 => (2,6,5,0,0,5,0,g223D6)
  | 7 => (36,5,5,1441820,85,10,1089,g223D7)
  | 8 => (115,4,5,3145776,102,12,1112,g223D8)
  | 9 => (83,3,5,1835028,85,12,1091,g223D9)
  | 10 => (23,2,5,524292,50,10,1058,g223D10)
  | 11 => (5,1,5,0,0,8,0,g223D11)
  | 12 => (1,0,5,0,0,0,0,g223D12)
  | _ => emptyPacking
def g223I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 5 0 3 1 0 g223H7
  | 8 => lookupShort 11 73 3 10 6 2 g223H8
  | 9 => lookupShort 40 263 6 12 7 3 g223H9
  | 10 => lookupShort 28 587 2 12 7 3 g223H10
  | 11 => lookupShort 8 83 3 9 5 2 g223H11
  | 12 => lookupShort 2 17 1 8 3 3 g223H12
  | _ => fun _ => none
def g223 : Forest := ⟨223,12,fun i => g223Y[i]?.getD (0,0),g223C,g223A,g223L,g223I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P6_0 : block g223 6 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B6 : block g223 6 0 2=true := g223P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P7_0 : block g223 7 0 26=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P7_26 : block g223 7 26 10=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B7 : block g223 7 0 36=true := (@block_merge g223 7 0 26 10 g223P7_0 g223P7_26)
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P8_105 : block g223 8 105 10=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B8 : block g223 8 0 115=true := (@block_merge g223 8 0 28 87 g223P8_0 (@block_merge g223 8 28 77 10 g223P8_28 g223P8_105))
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P9_80 : block g223 9 80 3=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B9 : block g223 9 0 83=true := (@block_merge g223 9 0 54 29 (@block_merge g223 9 0 12 42 g223P9_0 g223P9_12) (@block_merge g223 9 54 26 3 g223P9_54 g223P9_80))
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
  · exact g223B6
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
def g239C : List ColumnInfo := [(1,0,238,0,10),(32,0,207,0,10),(2,0,237,0,9),(4,0,235,0,9),(8,0,231,0,9),(64,0,175,0,9),(128,0,111,0,9),(10,0,229,0,8),(34,0,205,0,8),(40,0,199,0,8),(96,0,143,0,8),(0,4,42,193,7),(0,8,69,162,7),(0,32,196,11,7),(36,0,203,0,7),(130,0,109,0,7),(160,0,79,0,7),(192,0,47,0,7),(2,8,69,160,6),(2,32,196,9,6),(6,0,233,0,6),(8,32,196,3,6),(32,8,69,130,6),(64,4,42,129,6),(66,0,173,0,6),(68,0,171,0,6),(72,0,167,0,6),(128,4,42,65,6),(128,8,69,34,6),(132,0,107,0,6),(136,0,103,0,6),(138,0,101,0,5),(168,0,71,0,5),(192,4,42,1,5),(196,0,43,0,5),(162,8,69,0,4),(100,128,0,11,2)]
def g239A : List (List Nat) := [[]]
def g239D6 (j : Nat) := if j=0 then 0x349f76e4d8159152 else 0
def g239D7 := limbs80 #[#[0xa92c2a8f9558d5258551,0xa5a3f8659152547c6ac8,0xd98159152bcfc9b02b22,0xe00397eecc1ac8a972fd,0xf0512f02181772ba79e8,0x3864cd43e18c1fc0180f,0x128346c4c181467c0e1c,0x600408b]]
def g239H7 (j : Nat) := if j=0 then 0x3 else 0
def g239D8 := limbs80 #[#[0x58d325912158d2158521,0x58952589515855154951,0xdcd5298d525915258d52,0x54d6258d615496158d53,0xcbee7b7e6f5c564dcd62,0xe9fa3e7f9de6f97d7f37,0xf77dbf5fcfedfb5ebfad,0x1814b20ff7fd7effb7df,0x2958b215cb1958b201cb,0x29c9bb0d6b20ddc0b90b,0x2407bb240c22ccb2a8eb,0x845c1c49bb316b2300c,0x1924b1126a916ac08afc,0x310bbb10abb120b2122b,0x235eb1b52b2983c3102c,0xb112b2bdab2212b2b5ab,0x2cc1a6cc0a71c0a28b,0x4630ae1301c82683e03c,0x71722ac4e48b9041c835,0x884b28f10c1f33a26b8c,0x6d2d3d963105e6b61582,0x114a18c1f804f81da393,0x3611109430f8383f078,0x782b0ca1f0c1f476306,0x8cc14961926c6c498509,0x820d619320de3a2889c5,0x2d0b1104c3e8f0bc6189,0x4a1e0841a1e425e84030,0x1220c4346d15205b60a,0xe7660273e5e6098928c3,0x5110481f032202392053,0x2920583fc243ee01b7b8],#[0xec08d6c0906c7f011580,0x75bf60454bf04228e97,0xb3838469efe004567eda,0x800bf5f08d3e64f0230e,0x602517e1d09a3d700019,0x11c7cf6e5c1237006278,0xfb204c7e1d0947fe2a40,0x89be2a4011cfd64098b,0x12008c078f97d8244fbd,0xfb2011e7fd2d2281267f,0xd935b2846c49f92e64d3,0xe7830e]]
def g239H8 (j : Nat) := if j=0 then 0x228d4f9d else 0
def g239D9 := limbs80 #[#[0x58d6258553549514c921,0x5f7f7fb7d7dfe638c964,0x5258d7fffdfdfdfe7eff,0x649758e55641758c4564,0x29610a5440965a1591d5,0xd419640858c256209548,0xa5848376005d80375005,0x526590a16320dc891522,0x552135954376205d8916,0x459641858c6153195886,0x5944376105d84375105d,0x39588c37139596677519,0x6536590c3733898ce163,0x837360dc58376305d8d1,0x91216340dc9037563595,0xdc9c376405d91165465,0x2785c9e371785c5c3757,0x972865c62375785d5e37,0x8ad722b5889975865ce1,0x8002d536b58ced525b5d,0x3542b82381e416811409,0x5884fc4bc4704103bc,0x47f875c6ec6bc67c64c6,0xb74af8a849fc9788f085,0xfcdb0d64cdcc70c04bc0,0x9018fc0f74f1ce9ce44d,0x3612ed27d1ed18d12909,0x315d55794f948d42d3d5,0x99518cd8497cd7396b96,0xd01c65bd5b3dacda6d9c,0xf204dfddf3deb9e21d85,0x5f0d186c861f070217a0],#[0x1d0f1614701c89160c30,0x4c407c544b1c0c61043d,0x812182c346510447940,0x1b09452f1a3210689016,0x3c5028248038208d0874,0x29727d8273f193cc0a2,0x982876e02d3b1f82776e,0xbf00220f10c79048a76e,0xb00afa016cf8095be80b,0xa0143dfc826baeffc04e,0x915acc050008b00a008f,0xee50155f802513de5c00,0x7df900272e77220a6ee3,0x460ff0013df5f20051,0xae1d8131601974036e70,0x5f4029cf7d904e7d3809,0xcc008aff802ab00cfc01,0x46bbc090ec033ef00bbf,0xed0269ddf30047db9ac0,0x204d3d66ce08e4be04a4,0x122d7c0117735808a5e7,0x652fb604d64e04b778,0x3a0a562604df80252f9a,0xe7b240283fcf8026a665,0x4f3c6200469fcc008a7,0xe8c40485c7da116e7ce0,0x9079fc04bbd00883ca,0x8d423ee3594023aee565,0xdd0d4238748d01940f5b,0x3fc20046df85bbc11c6f,0x8f5f2004fbfb1e0008f,0xb028be4ca40a07ebea80],#[0x1dff70]]
def g239H9 := limbs80 #[#[0x241c01280,0x670c80000,0x0,0x0,0x70000000688,0x717200000000000,0x4900000000000000000,0x48000000000428000000,0x35180006aeb000000006,0xf000041c2600000006c4,0x20a1238065000847eda,0x6b80000049efa646800,0x2e2a00000005802e800,0x6d108000000000000]]
def g239D10 := limbs80 #[#[0x663563a32932fffbf7ef,0x62d52d32d61d51d21164,0xb1e0942a00d65d63d53d,0x1187cb6d7cab489dcc84,0x18e16306070e28783027,0x2e6458f3004804847062,0x480ea00cfd0062278d1d,0x403a98073ed303a0063f,0xf17021a803df8004cff3,0x28be4300505f228141f,0xfe190263f380]]
def g239H10 := limbs80 #[#[0x2c3520280e8b304441a,0xc44b080428108280031,0x916e3429b9f63a3c00,0x32001b6b203c80000286,0x1d07b98e41554cb5fc1c,0x37a155b8b400ca5a3,0x104b1549c412ac81e230,0xb800f8376793c10e85fb,0x728b514cf000a8249003,0x14d11610024f0b8830,0x460ee2c880071a0c9ad0,0x32e00d582b5c30]]
def g239D11 (j : Nat) := if j=0 then 0x30a18e00237f else 0
def g239H11 := limbs80 #[#[0x3b0192ac81ef403200,0x5a7bb1878048]]
def g239L : Nat → Packing
  | 6 => (1,5,6,0,0,0,0,g239D6)
  | 7 => (6,4,6,0,0,8,0,g239D7)
  | 8 => (37,3,6,1638418,85,11,1089,g239D8)
  | 9 => (76,2,6,786443,68,12,1082,g239D9)
  | 10 => (14,1,6,262145,32,9,1050,g239D10)
  | 11 => (1,0,6,0,0,0,0,g239D11)
  | _ => emptyPacking
def g239I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 2 0 0 g239H7
  | 8 => lookupShort 1 7 0 5 3 0 g239H8
  | 9 => lookupShort 9 137 3 8 6 0 g239H9
  | 10 => lookupShort 19 89 7 9 7 0 g239H10
  | 11 => lookupShort 3 19 5 6 4 0 g239H11
  | _ => fun _ => none
def g239 : Forest := ⟨239,11,fun i => g239Y[i]?.getD (0,0),g239C,g239A,g239L,g239I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P6_0 : block g239 6 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B6 : block g239 6 0 1=true := g239P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P7_0 : block g239 7 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P7_3 : block g239 7 3 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B7 : block g239 7 0 6=true := (@block_merge g239 7 0 3 3 g239P7_0 g239P7_3)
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
theorem g239P8_33 : block g239 8 33 4=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B8 : block g239 8 0 37=true := (@block_merge g239 8 0 17 20 (@block_merge g239 8 0 1 16 g239P8_0 g239P8_1) (@block_merge g239 8 17 16 4 g239P8_17 g239P8_33))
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
  · exact g239B6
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
def g254C : List ColumnInfo := [(2,0,252,0,10),(4,0,250,0,10),(8,0,246,0,10),(16,0,238,0,10),(32,0,222,0,10),(64,0,190,0,10),(128,0,126,0,10),(0,32,212,10,9),(2,32,212,8,8),(8,32,212,2,8),(34,0,220,0,8),(40,0,214,0,8),(96,0,158,0,8),(0,4,42,208,7),(0,8,84,162,7),(0,16,42,196,7),(6,0,248,0,7),(10,0,212,0,7),(10,32,212,0,7),(12,0,242,0,7),(18,0,236,0,7),(20,0,234,0,7),(24,0,230,0,7),(36,0,218,0,7),(42,0,212,0,7),(48,0,206,0,7),(66,0,188,0,7),(68,0,186,0,7),(72,0,182,0,7),(80,0,174,0,7),(132,0,122,0,7),(136,0,118,0,7),(144,0,110,0,7),(160,0,94,0,7),(2,8,84,160,6),(4,16,42,192,6),(4,32,208,10,6),(16,4,42,192,6),(32,8,84,130,6),(64,4,42,144,6),(64,16,42,132,6),(64,32,148,10,6),(128,4,42,80,6),(128,8,84,34,6),(128,16,42,68,6),(128,32,84,10,6),(130,0,124,0,6),(192,0,62,0,6),(28,0,226,0,5),(68,16,42,128,5),(80,4,42,128,5),(84,0,170,0,5),(130,8,84,32,5),(132,16,42,64,5),(144,4,42,64,5),(148,0,106,0,5),(192,4,42,16,5),(192,16,42,4,5),(14,0,208,0,4),(14,32,208,0,4),(22,0,232,0,4),(60,0,194,0,4),(70,0,184,0,4),(74,0,148,0,4),(74,32,148,0,4),(76,0,178,0,4),(116,0,138,0,4),(138,0,84,0,4),(138,32,84,0,4),(140,0,114,0,4),(196,0,42,0,4),(196,16,42,0,4),(208,4,42,0,4),(212,0,42,0,4)]
def g254A : List (List Nat) := [[],[66]]
def g254D6 := limbs80 #[#[0x545314837454d514c520,0x48165dd1514c520dd163,0x58d614c52058d5258531,0x4c520597745853148374,0x58d5358551481a859774,0x585514837454d6154520,0x48374e0d615452059774,0x61b7454520dd39358551,0x58120589514c560483a1,0x66162545604819858931,0x59560481a15955258120,0x543a3645655812064991,0x59772581506499159560,0xdb05f6a787dc931581a1,0xc95d16e2d70dad9566a4,0xa1bb16d86e997365996b,0xf48f917c4be0dea2f497,0xd9bc5dabaaa9b7f21f05,0xc3018bac93d1c4fd9c07,0xdb01fcb01ecb025c3024,0xc28e0c309ccb068b284c,0xc295dca923c2922c2927,0xb2a96d3229ba1c3d89a0,0xd9d1451b09d9a5ab2ae0,0x8684828001dad51d1ccb,0x9d9b59565452100e0b48,0xb2b0aeacaaa8a6a4a29f,0xd6004c0a20fcbab8b6b4,0xc0400000101f82620580,0x20064200010000a42,0x2c84]]
set_option maxRecDepth 16000 in
def g254D7 := limbs80 #[#[0x59582541106096154110,0x60951581105895158110,0xe096258110e095158110,0x59772581105958258110,0x59772585105978258110,0x589514c52054d514c520,0x595514c52058d514c520,0x595524c520dd1514c520,0xe15524c520619524c520,0x58d614c520549614c520,0xdd1614c520595614c520,0x661654c5205d5654c520,0x597744c520e19754c520,0x61b744c520617744c520,0xe1b744c520e17744c520,0xdd153545205db854c520,0x58d615452054d6154520,0xdd161545205956154520,0xe4d6154520e0d6154520,0xe458654520dd16354520,0x61b74545205977454520,0xdd38354520e1b7454520,0x54531581206456554920,0x58931581205493158120,0x66131581205953158120,0x5895158120e613158120,0x60551581205955158120,0xe0951581206615158120,0xe615158120e4d5158120,0x61562581205955258120,0xe4565581206456558120,0x59581581205898158120],#[0xe0d52585205955258520,0xe456558520dd16358520,0x61774585205977458520,0x5978358520e177458520,0x6098159520dd38358520,0x64565dd120e4d8159520,0x65d6550931e4565dd120,0x58d425453154d4254531,0x54d62545315954254531,0x5916254931e416254531,0x5978054931e416254931,0x595425853158d4258531,0xe41525853158d5258531,0x58d514c54054d514c540,0x58d614c540595514c540,0x661654c540595614c540,0x595615454054d6154540,0xe4d6154540e0d6154540,0x5956148550e458654540,0xe1d7648550e1d6548550,0xdc9614c550549614c550,0x597724c55061d724c550,0x58921581506457654950,0xe5d21581505952158150,0x59131581505493158150,0x6456558150dc93158150,0x5497158150e456558150,0x59171581505897158150,0xe1571581505c97158150,0x59181581505898158150,0xe0981581506098158150,0x60b715815058b7158150],#[0x5977258150e0b7158150,0x649655855061d5258550,0x61d72585505c97158550,0xe0f72585505977258550,0x5d9525c5506098159550,0xe55765c550595725c550,0xe09815d950609815d950,0x64565dc950e4d815d950,0x54d4258551e457650951,0xdcd42585515954258551,0x6416558551e0d4258551,0x643815d9516496558551,0x64565dc1526058059552,0x589514c56054d514c560,0x589524c560dc9514c560,0x61d624c560e15524c560,0xdd5644c56061d644c560,0x61f724c56061d724c560,0xe1f724c560663724c560,0x61d625456064b754c560,0x649655456061d6454560,0xdc971545605c97154560,0x61f725456061d7254560,0xe1f72545606637254560,0x64381549606456554960,0x64575591606577258960,0xe4d81595606098159560,0xe17725c5605d5645c560,0x64585dc96061581dc960,0x5978054961e456554961,0x6438159561dcf8054961,0xe4d715c165e09715c165],#[0x5c980dc565e41725c565,0xd96f8fd87f60980dc565,0xa67a5fa3f9f69de9be97,0xb7aa7a9fa8fa7ea77a6f,0xdb67b57b4fb2fadbad7a,0xbb6ba7b9eb9db97b96b6,0x77c75c6fc5fc3fbd3bba,0xdcf5cf3cd7cbacb7c9ec,0xd75d6dd5bd57d3ed1ed1,0xd5dbadb5d9ed9dd97d8e,0xde67e5be4fe2fe1fddad,0xeb5e9ee9de9be8fe8ee6,0x15f0ff0df0bed9ed5eba,0x5f3af35f2df25f1ef1df,0xf95f8ef85f65f55f4df4,0xd4fd1fb8fb1f9cf9af99,0xd3dd0295b2a12b19507f,0xec4f46532965239fba09,0x93463a37365cabdc0e15,0x62b11fd1d40de9682bac,0x9baac57591452acb629d,0xdc5940119072f2775539,0x12e2ca077b82029cbb00,0xa0b4b7305a4b982dc594,0x75063cd282d2dd41692e,0xa996de588b672ea1139,0x39e54badaca5d71652dc,0xbdbb2a5f49752f3cd317,0x5edd982f3dd297b7e54,0xa5316aca984e5d4c1bf3,0xcb11a84698c8274c6217,0xb7e4ccedaa667716535b],#[0xe2daca6edf98336ecc19,0x66d6da234b9d09a35594,0x833e08d31c84e98d8374,0xfca9f46614f9bf267d19,0xdbe84eadb4274d7953f6,0xf0ef4678dd923c3dd09d,0x61739753d6ec91ece5d4,0x860a8ec305555d82afaa,0xdba0638e5829c32c151f,0x5459439b32c1965650ca,0x39832c1cff860e7ec307,0x6250d860d2ed30730e58,0x751391c2895a5944aeac,0xdca89c5e144e2b0a2745,0xbfe1455fb0a2b4165156,0x3e1b0a2935751461ca8a,0xa2049a6117abb08c2618,0xa81976c30cbc61464974,0x5d30d226586857503229,0x8ae946c534c3889961c1,0x600f422ee9861614d28e,0x84165632011d28f20e58,0x7424a1ba109a69882a6e,0x8b292b0dd0961aca48ff,0xcd69c88d7464569a2226,0x98a34c3ef3861f78c30f,0xc56f1652b76c3134b594,0xa328a9d0940a698ad132,0xfd09496e8ca4bf425253,0xae8ca5f74652f8a3297,0x212ca82a8932714d195,0xa90ed654877c2a15ae85],#[0xa344a1d0a23a5d51d132,0x4d1a316e8d14bf428a4f,0x16e8d2cff46593575431,0x2972ea94a7934904d1a6,0xab6e1965a8ec32d2461d,0x855d86c32e366596ecac,0x6c2af36e55762f0abb15,0x1a69982cac6c007a15f8,0x90d746c2d1656386b2b1,0xcded7976e6fcbb6aa24d,0x657236d3385b589c0234,0xbcb3adb589d6c70ae339,0x4e595e292e4ec6da6756,0xf9af2cf36385775bcb3c,0xaf53965809cb2bfd2e09,0xa18188b2bec4595f1af2,0xac93a35649ce77430339,0x76999c734ccd0f87656,0xaa6acad3456369b2b1b4,0x70535658474c33588e95,0xa18674b2c38be8e148f4,0x5c3453ae1a24df410737,0x15e8e3caf46d8eb868b7,0x35272718a3858e51c9c4,0x73965539b5dc2c724e4e,0xa59f434bcf42e1676aaa,0xd4d288e968c474b443b,0x21e169a0f0b4223a5a40,0xb087474f3565ab9ab2d5,0x75c01a9af17d1d68be8e,0x85b642cadb9be82a45f4,0x3cadc37e82c8cf476107],#[0xa6e4ed0e747662fa3b94,0x3e3b0c9d55764e67bada,0x6a53576508ac327d9595,0x75578bc2ab515d559c2a,0x7d0a6b459565b2c6b335,0xd958e457eeaa8e976550,0x4a1acb2935659334d348,0x12c6ba29568c94a9ae8e,0xa1bb74b2de3124e40d74,0xbd1ccb4e96f4d341750f,0x2ee16fd27277c47a3982,0x67418433a0c149c1e0,0xc205902200c403c01080,0x6342d014609284101d00,0x27212a88e44261e20dc0,0xc405f82e41628ae4530,0xc37e1b48d2c676331191,0x68ffc7b83c51d68e9471,0x2c47c234911885a41920,0x79937098a4bb25892889,0xada5562a714dca345022,0x2e216a8b405962c395d4,0x4ca263730e9838be25d7,0xb36b1afcd4c68633f198,0xce6472938b1c34e086e,0x8c3bf1dd8ece75f3a61d,0xfc8fd27d33da1eacf347,0x85342220f10668204069,0xa30114688b43c21a50b6,0x291148223f11d88dd464,0xda52928493a49924a923,0x3098f4c3a5f92e29644a],#[0x2a7b53c89d54d8a6813,0x4baa55523a8fd462a0e5,0x5582a8d526a8b53da9ad,0xd5feaf75732b79590ac0,0x95a4ace5662b195882c1,0x9973cb965c32de56d4b5,0xf15f0af5178cbbe5daae,0xdd85ec2160cb02d806b,0xc6762fb15d89ec4761fb,0xb27991ec8763fb1dd8de,0x8d0967e33b19a2cc665b,0xd3675b26d646a4b4c5a4,0x74e1170237c9ba8dca6d,0x643ae5d46e847373941c,0xe7ef307923c2ddceed77,0x7d73e7df2ef7f7b83d1d,0xdffcff67f2bf55f8cfbe,0x8834c12e06d02e80d402,0x9219b0c1858428612908,0x538a244a62090fc87843,0x6de35519a8c745c22c91,0x2068fd47ca3cb1d48e1c,0x499649f244917488e427,0x32c5954ca7a527288938,0x1cc6261b3029794b865a,0x133799b0cd4667332e99,0xf4cf6278f3ba9d4ce6a7,0x10ef04a1050428113f19,0x84d1250d80d038d8bd81,0x218eb0048190d00de81b,0x90ed84a08783707c81d8,0x82a12f0050f483704600],#[0xfd0040d60e083a00102b,0x11be85881486f0201e01,0x8350e581011811e12006,0x2015027022286485211b,0x28f886a83f0161ab0800,0xdc08892b0388f71230f,0xe4067814119023022063,0x29e29b786285c0db1230,0x8d98100009f982606785,0xee8b60120309b28d3828,0x50502eb86b0768588500,0x8383742a049e08047039,0x5e01592a18218212d06e,0x215f84427b0f586e0da0,0x1c18198301c11ee86715,0x90f5831859855852002,0x512105085c8389bb8181,0x1700a0fa0ed86037d07,0x504351b01040f60d2834,0xe82d0809e41582704530,0x9288ec1c00f00300582a,0xe80f21020da013802499,0x9994b526542fd02c0628,0xd99183800185585ee8,0x6370414e0a481860ad21,0xe884b7c24830021eca21,0xbf13a1012dd77092c10,0xaff6c5e8cded1e44e850,0x77cbfd9fddb05484860,0x77c1b460043f3f428000,0xe84f7e0e242161fba907,0x6d631c7b068b2832fcd1],#[0xd0a034e047a42f538288,0x8be7055fd045e3ae3211,0x8423ed459a68c60136b6,0xc76c50528349123f2c02,0x836e4c46fc168a10be04,0xd94480a036e065079cc4,0xa8dbec98f9c0f995a263,0x107aa88006fd219df60,0x3bce0d01406dc0ef884,0x72d685460779c1c1762,0x84742087dc1c389307ee,0xc98c10801e10000bc64c,0xefbdb1fbe20baa9d1278,0x620092f04039c1880201,0xf061818604024d080670,0x38f0417b82c0840094,0xf7062ee0c581a2d9,0x517706217030c0803381,0x425e0c401028f751a9e0,0xe78200b410073a19b,0x6683341009ef0400000,0xf783c10883c10000800,0x8a8a900227c144018702,0xd0c302001b0804303274,0x83a15a0b9d0803dd0bd,0x10080002af0400083a20,0x78327432742015781440,0x4e0400022e8568336857,0x516c537435614d840003,0x7b0201ec080,0x8e8d0800000000000000,0x4257d8906c068d0857f1],#[0x7894596167d8906b021c,0x87c432e4a468e7a05075,0x10a3406ce878f2894680,0xe037d210b961cad88cf5,0x27b208af1a4a302ee889,0x5a1ab434fe414317dc84,0x2fe53183dfe0c4259d0d,0x167e4f04542805da1b21,0x34e845c0802df451138,0xd0d58402178266446e04,0x780c51a3a20803dc20b2,0x22703341321acbf94c94,0x321d41addd85a831e6,0x1381878d5069f45f4a65,0xe87504063dda3d418f31,0x26833bc199e0990cd074,0xc31a8a90cdd0d584c840,0xd2153eba2a4386351521,0x3e743642cc1d50748690,0x8690d21a434844e86978,0x74202c784b74202a7854,0x1e0ed06f7822e06e783e,0x1fba100e1e584018bc1c,0xfba]]
def g254H7 := limbs80 #[#[0x31162c0b414c010e900,0x15f4da0020e6c4144000,0x6400030b2650a6541d1,0x8016b483a033fb504580,0x1d7acc80002b1cd37201,0x229c5617]]
set_option maxRecDepth 16000 in
def g254D8 := limbs80 #[#[0x4c11054530441214c110,0x44132541104855044161,0x58950441615411054950,0x54110609504416554110,0x44153545106195044183,0x5cd52441655491059551,0x581104c9604412158110,0x44162581105496044151,0x5cd60441655811059160,0x5811060d604418258110,0x4438158110dcd6044372,0x4c9614438358110e0960,0x5851058d614415258510,0x4438258510dc96144165,0xe0973441875951061d63,0xdc91054f72443825d910,0x481514c5206177244165,0x58931481614c52054931,0x4c5205d531481654c520,0x481864c5206153148176,0xe1931483854c520dd131,0x54520585514815354520,0x481655452058d5148162,0x6195148183545205d951,0x54520e0d514837454520,0x48131581205955248386,0x58960481525812054560,0x58120605604816558120,0x4815258520e096048185,0x60d61481655852058d61,0x58520dd1614818558520,0x4818159520e156148383],#[0x59774483825d920e0565,0x585214c9614878154d21,0x485655852158d6148552,0x5cd624856458921e0161,0xdc12161d654877358921,0x48562dc1215877048553,0x595424c586dd52161b70,0x54531509514c57650931,0x4c56354531589514c553,0x591524c5625493159551,0x549315d9524c56554931,0x4c77554931619524c580,0x5d9544c78654931e0152,0x58531549614c54258531,0x4c77258531595614c563,0xe01624c5805893159162,0x595315d5644c78558931,0x4c551dc131e1d654c587,0x58531501514c54058770,0x4c54061931501654c540,0x501615454054d5150385,0x61951501655454058d51,0x5854058d615038354540,0x50383585406156150165,0xe05655018159540e1561,0x48550e05655098159542,0x54162485505852154152,0x5d921541734855059521,0x48550619215418348550,0x541524c550e1d2154187,0x5c931541654c55058531,0x4c55061d31541764c550],#[0x543824c550dd93154372,0x5d9525416254950e1d31,0x581504c5605412158150,0x54164581505896054152,0x5c960541715815059560,0x58150609605418158150,0x5438158150dc96054371,0x595615415258550e0960,0x585505c9615417158550,0x5438258550dc96154187,0x61d625438758550e0d61,0x59550e1d625438158950,0x54380595506096554181,0x58971541525c550e0565,0x5c5505c971541655c550,0x541655c950e097154176,0x60976541815d9505d972,0xdc950e0576543805d950,0x545635095154d4254565,0xdcd42545765095159542,0x5855154d615454258551,0x5477358551dc96154565,0x54d625478358551e0161,0x58951dcd625458058951,0x54582595516016554780,0x58770547815d951e0565,0x595526016554b8158952,0x54b815d952e056554981,0x6037154962dc55259770,0x4c560545315816248560,0x581644c5605893158152,0x61d31581724c56059531],#[0x4c560dd531583724c560,0x581625456054d5158387,0x5c551581655456059151,0x5456061d515817254560,0x5838754560e0d5158372,0x5d562583815496059552,0x591605d5645837258960,0x58182595606056558375,0xe05655838059560dd565,0x5c56059171581625c560,0x581735c5605c97158165,0xdcd71583725c5605d571,0x5c96059572583835c560,0x58164dc5606057558175,0x5d77258165dc96060f71,0x509616177258181dc960,0x58575509615954258563,0x595525877550961dcd42,0x59561e01525877354961,0x58781595616096558580,0x60b7058552dc161e0575,0x5c562e09705897559162,0x59581dd562e0d7158964,0xdc570595725c1655c570,0xdc165e0d71595725c565,0x59580dc5655cb7159581,0x7d8ef17e84dc96560b71,0x9fd3f67dcf79bf2fe3fc,0xd5f6bdd77adf57e97cff,0xbed75abb3f67aced7faf,0xebdbfb7d6f6dddbab6f6,0x5fbbf57deefddebbb76e],#[0x7ceb9bf2fe3fbfd7f6fe,0x5fa7f4f69dcff9f73de7,0xb6f6aebfd7daf75deb5d,0xb8eefedfbbef7bedfdbd,0xef3ae6bcbf9772be3fc7,0x5eebbd6faaf4fe7fcfb9,0xefddf7bdf77edfdb7aff,0xbe73cdf9af33e57c7f8e,0xbfd77adf59eafcff9ef3,0xde7bbf75ee3dafb4f63e,0xfdafb1f57ea7c5f7def7,0xaff3fd7f87defbbf73ed,0x80b9aa601f699003fe7f,0xc08c0b281baaa403d4b1,0x284b2ac812d8b104222e,0xc81794b90532ac81cc0b,0xba8563aea158eb206e3a,0xaec0d9eb983222ea168f,0x1ca8961aea2292b98861,0xd32c46bcb29180f26260,0x88ba920d72a4794ba91c,0x99acabc88b2aea3ac8ba,0x488b2aeca32cb2bcb12c,0x64bf211129c92d6d70ab,0x5c92b996eeaca5ad2b19,0x97a32c8608cb217e1aea,0x68403c998636ea5e8cba,0x21ab92c86a92b1a167aa,0xc6a9fbb1aa7aec6ae53,0xc31b2e2ca6c77c31a9db,0xaea7a92b19f21aec6d6c,0x6ba9edb70a7a93ba9ea4],#[0x1acaef05c8a085f2c818,0xb8b1b861acae364b2b96,0x992cae686b2b909b2ce1,0x88cb23d96906ee27c9b8,0x185b2d4603c9d08b7253,0x5eca90113f2406f0a90,0x1696e605a4b9817b2c4,0xc057ac301696ec05a4bb,0xa82d172c0544cb015ef0,0xc411deb1049ef2a0b45c,0xcb04f12ca13dab104f6a,0x6e61498b98536f04143a,0xbca85266ea1498ba8526,0x3ac81922ca86a62ca1a3,0xcfc28573b0a15ceb207b,0xf0aca20d6b187f170a16,0x420ca88e5aca2396b188,0xa62aec0e19ca83c432a2,0x2a54c30a95b0a2a21c88,0x8a01b2a2707cb0ac1b30,0xa45dab11176ac44406ca,0x292f6b0a47dab112712c,0xa62cdac91212b2a4bdab,0xba0bb5ac62ea9ba0b3a2,0x70a3558c28d5e70a2da9,0xacb0d5670c3558c30d56,0x76e838c2b28e6a6e8391,0x58c310272ca4059ba106,0x37263f1acb101670c40,0x159ba14a46e84dbeb293,0x5e2aea4e59c294642ca5,0x87e8a9a187b2a561bc89],#[0x2c037268fc2b2a335ac6,0xab1ceb22c712cab0dab1,0xb2db12cab6ceb22db12c,0xcab8ceb22e262c4ba3bc,0xb22f1172ab87bc2ae312,0xf04b3dab92cf12cabcce,0x4b2af712cab9c4b2adf6,0x1324b5c5c8ad71322b5c,0x79c1a6b0aca9bc5c92d7,0x75ac6a513c82881f2ea1,0x606cbab04b20acc2b2a9,0x2b2aad0bcaaa5a30ca,0xc412c83122acac3c2b2b,0xb0b0f22bf68b2b141b2e,0xcd00acab182f2ac20dc9,0x82bd0722ae55c3349a70,0x2ec80acab229720af45c,0xc13304b20c913c831c1b,0xf0ad845c832cff26ca7a,0x9cab587726d6a5c2b61e,0xbf0af86fc1be08f20d71,0xccb23e7a2a6f937cabe1,0x1af0afc6ac2bf30acaf9,0x168c2bf5af0efc6ac3bf,0x8272cff0bcabfd5f0b0,0x3c2b2c1f32c90708cb4,0xc15a2cb0b6ab242edac9,0x709c3c8c19af0f056ac3,0x2470232d0c09cb424372,0xeb196ab248242c91f90b,0xbac69af0b1991bac6642,0x2eb246ab2495a70b1a8b],#[0xeb14384b210e6ac2c924,0x1b2f0e08cb439a2cb0e6,0x36cac40db2310c5c8434,0x8c72311cfc8444ef210f,0x63ac9459cb051630c8c4,0x54ef211433c9c4f16eb1,0x6496b298e5ac6632ac8c,0x9741f2a6521c89887f2a,0x6610c816186ea5d70b2,0x21afa2a66be8a99a41f2,0xc679d6b19e3a2c86accb,0xaa1ea8eea79c2b29e75a,0x6ea6fa1ba9bb22c86ed6,0x8cb1d06320748abb1c27,0x46ea7d90ba9f4672a711,0xc2b2b801b208319ca9de,0xb0b28e2c2c938b0b20e2,0xd90b23a6dac8e71dc9b7,0xd88320ee10c83b90b20e,0x3068b2cc41f2b378ab2c,0x4d0af2b32c3c8cbe2acb,0x4f710c84d4e3253438c8,0x9bc83b20f056b2bdd7ac,0xc93b0ecace41b20f43fc,0xc84f0c723386bc2ce9aa,0x2e9415dc1d0077273d07,0x4c18154f3004fec10197,0x4b3007fcc101fd30c05f,0xb3b9826cae60953cc01d,0x6caec09f4b2826130609,0xb53c902a130c09b3bb02,0x2e13240bf5ca82d4f240],#[0x14ffc104bfb041285c90,0x862cae618e2c28538b06,0xa18e2b2862130618b3b9,0x9876130a18b3ba862cae,0xca1d84c1876cee61db2b,0xc2876ceea1db2ba8778a,0xb2c2b62c98ad4b2a1d84,0xdc1113f2a444fea89118,0x4b2a44b2ba9138aca44f,0x53cc1114b304453ca911,0x7d2a645fdc1117fb0245,0x953cc1154b304553c991,0x278aca4953c992613064,0x48e2c89214f2a4984c29,0x8b3eac42c53c892b8f22,0xc2cb0bb0b3caca2cf8b1,0xb0b1432c2c83c30b20b0,0xea2ee0b28bbeaa42e51c,0xca8ba0f0a2e82c28bac2,0x30c2daebb0b7baca2d51,0xdcb0b5332c2d81c30b60,0x70a2f80c28bebaea2f4,0xaac28d6aaca354dca8be,0x1f30a30a6ba8c2ab0c35,0x14cc0c0932e3074c30c,0xc58f0c3162c30c457303,0x3615cb0cd8aec3325cb0,0x8cabf243214cb0d98aec,0x63914ca8dc572a3425ca,0x98e60f0639e0b18e7caa,0xec3881c18ebbaa63a51c,0xba0edf70c387cc30e29a],#[0xee83e74c30ef1aca3bab,0x4cb1058aec417cb2906a,0xbb243cf3c88f2ab0c401,0xafc90f69b2e3c47c98f3,0xe0f223f49c98fd47223f,0x215c98fdff263f7e498f,0x3607064cdcb193053264,0x52abba13dd70a4d9aba9,0x944532a5262ba949d2ca,0x64edcc913b87224eaac2,0x99414722509acb938f72,0x2243eec890c53265349c,0xc1152af2257aac895fbf,0xb0e54a6ba95127265480,0x2c39569aea5580c11558,0x8b2e5514c99560324556,0x82c321bcaca86f8b1a19,0xe0b0a87e0b2a1d432c86,0x87cc2a21472a8783c2a1,0x2857308814cc221d30c8,0x8cf2a9a30572a8914cb2,0x22d47268c83c1a3382c6,0xa9074c32371aca8d7cc3,0x9a3bcf228e14cb241f2c,0x228f49c9a3d47228f47c,0xc9a3dff268f7e49a3e0f,0x32a9474b2a51d70a9115,0x1c8a4cf72692e1c8a485,0x27269614c9a552726935,0xf4a92c54f2eb014c9a5d,0xbd70ab1b3b92c78ac4b1,0x6b2b92db8ac4b6f4a92d],#[0xe2cf04bab2c12ebd70ab,0x9b85c12e21304b8e2b12,0xa7a070e9ceeb9a6a0f0e,0xe9f7dc3a74572ea063c3,0xba858d309f624c27d8f0,0xe4a5f2a9294532ca315c,0xbb2929aeca4eeb1292c6,0xb2ca47dc3291f30ca4a7,0xdc3a91f30ea447cb2911,0x9acaaa63c3a9d8b0ea77,0x24cb2a98f0caa62c32aa,0x9724a847caaa0532eac,0xf2a93009324aba7caaa,0xf9f706bec6b1afac2e4c,0xc1c6b2b05f70ebe7cc3a,0xb0e6ac6c363c3b058b0e,0x4cec6c92fc532ec463c1,0xb339f706cea6b9b3bbac,0xe4cf46cb339f70ccea6b,0xc1b44972ecf24cbb3eba,0xae6d363c33469acad163,0x5c82be9f2ad225c93498,0x9f22afa6c8abd1f22aff,0xb3c8357d720d414cbb22,0xa9f22daa6c8b689722d5,0x884c1361f304cd7cc132,0x592726d6f5c2b621704d,0xd77dc2b651f2ad67dc2b,0x35acf04d8b2c13614f20,0x4d9a7c2b598f04d662c1,0x13e69f0ad963c13658b0,0xcafadcb13eac6e4f9e0b],#[0x4bbe8f32cfa7dc2beb1a,0x70afb74c2bef76e4fb25,0x5c3bedd30efb3dcabedd,0x8b0f0063c3bf98b0efe7,0x63c2c018b0b0063c3c01,0x18d310062cc400932b00,0x1c7babf746eafcd0babf,0x1f82c50724c9405f70b0,0x4ddb9412c6e507b0b94,0xc11d30f0475c1c131aa7,0xf0862c3c231acb0875c3,0x3c298b0f0ac6b2c298f0,0x70aa6a9c2ac3230a63c,0xc94198d310a62cc4298f,0xaeb1875c1c626ae718c6,0xab2c6d8f071b75c2c626,0x6acb1e63c1c798f0b1b9,0xd0b2470932b1e63c2c7a,0x71b230d7dc2c7742eb19,0x13dc8c3f8f210fc7c8c3,0x98972322b3c848b8f212,0x2925c8c9ecf2127e3c84,0xca097272862c1ca21721,0x32925c8ca4972b2862c2,0x8c4743231163c8ca58b2,0x517c7bac4dd30513d1c,0xcb48d272723c7bac5dd3,0x2ec69f2b29a7e2c6693d,0xb29e147206b82c31a6c,0x47207983c29e2c2ea78e,0x24cb99e6aec67a6ba99d,0x69eea7225ca9a0972e67],#[0x562bb1d5f2ca7580b11d,0xd137206e14cb1d58eec7,0x7e14c81d8572073a6c31,0x9fd8eea7f62ba9fd3724,0x6e014c8203430a7d14ca,0x1b82c6e6e0e0b1b83caa,0xecdcc6b2b729aecdb83c,0xc8b74932cdfa6b2b7e6a,0x726de51c8b791f26ddf3,0xdc9b7ab126deb1c8b792,0xf2a6ea4dc93a09726dea,0x47c93adf304eb63b9ba9,0x66acb2d9bbaca91f20ec,0xc3dc9caf87232b24cacb,0xc493272e49c9cb147232,0x32c6c84bd8ee73174b1c,0x4cf1f2b323dc94c9d305,0x2f514c9a652726983dc8,0xbc5f302f1a7c8bd69b2,0xb3d63c14f51b20f37dc,0xc84fa9f0b3f63c14fe9f,0x72b4462b951097214053,0x5c95118b054425c850df,0x97214563c95118b25442,0x8028403e805000460000,0x67028c04a808580ee018,0x10681e3038006a80c381,0xe0c5c17202b004ec08f8,0xfe07ae0ea41c30367067,0x26504a408e6113021703,0xe160c2b605450a4413d0,0x6d0c8618802fb85da0b5],#[0x3a587190dec1b0834806,0x820243f107bf0f3c1ddc,0xcd1158226443c0851105,0x4cc0969129224a047f88,0xc2aac5390a2f13ea2714,0xa717182d7859b0b0115a,0x6438c62188030185ec8b,0x835786980d0119be32ec,0x411c4c37e46e70d9a1af,0x7968efa1d823a4873e0e,0x840a47f80fbe1f243d7c,0x1721f0435c85b108020b,0x8db118222d4451489991,0x4498c922122e24164784,0x4d265e4bfc96312a7250,0xa37144428184f109c193,0xa5524a7d14d329745234,0x952cd6589cafe95c52af,0xbdb97792e845c08b6c96,0x262c4c43984f303e5fb8,0xe1336065fcca3192231e,0xd5d1a9734ec68f8d0699,0x6e14da61b1e360e6b84,0x9738c270c4dfb1bc7374,0xec49d5f3a50741ce649c,0x87a40f299e213bea7708,0xa93f0e7da0f951eee3da,0x2da04840307fe0fe51f,0x6840106da0b6413081e9,0x2043f887810d0a16e426,0x17522d9457e8a2112f22,0x8f351c9236846908c69],#[0xdc4972921522e2434480,0x2e0259b4ad294e127fa4,0x299e9330263f4c109799,0x2d4e2e9bad36a26ab4d2,0x3f727bf4f3c9de93a927,0x6a27d436284a5054a039,0x9752fea57548f28f6518,0x50b2a0453d0a7454d7a9,0x2ab1554b2a7354b8a911,0xcf5728adbd59a2b1055f,0x646ac6a5898b0d5602ab,0x6b5c969a2d0359c0b2d5,0x655c6eb8616f72dc95b2,0x78d2ef35d8abaa1741ae,0xac0cd7feafdf5f1cbd41,0x3b622ec3ad854b076609,0x8ff31d26344c5f18aeb1,0xcbb1961b29964bcc8b1,0xf4679ece899b03349664,0xa66b48f68b0d0a9a0833,0x2d619aafb52f6a36d3c9,0xb76cf2d915b09b5ee6b6,0xbcd37656e70dc29b7036,0x8e2cdc4cb8687068df89,0xaf72e8e569c99390f71d,0xd4bba637478e869cf139,0xeecbdd7fbae975a2eae5,0x779ceebddc33b69768,0xe663ca778fef161e153c,0x8f559ea2bd227a16f3c1,0x157bfcf715ecd3d7f7ad,0xf55be8b7cd8f96df16be],#[0x4fc75f80beee7da4fafd,0xa87f1efdf1faf3f437e5,0x20401d7ff8ff71fddbf,0xf02ae04fc08980e5017a,0x36822b03fe074c0dd818,0xe341b0833505fa0aec1,0x30a16130c23d843d07ca,0x2d861b0bc2170c2cd855,0x1f0c3c487510e121ac43,0x3124a237c44b8857102e,0x618a771482281c4e5898,0x2f6c5c28b6d166e2bec5,0xd19e232f46408c55185e,0x228df91b62359469a8d1,0x3e8c7bb8f331db23a747,0x3215241f481f8ff31fb2,0x1891fb234a456c88e90e,0x4ecc9b5932f258a4a1c9,0xd29a65264a2a941527b2,0x2796192bb6567caac951,0x5f54bc4974f2dfe5aacb,0x1326263ecc57986b302a,0x299a43344667bccd7997,0x6c1cd729ab5352669ccd,0xf37c26e94db29b45364e,0x5e9c9f38da712ce1d9c0,0x7594e959d0d39da7374e,0x13c2a779cedd9d9b3b0a,0x849ecf3d667a8cf3b9e4,0x7fdcfe49f9d3ed27cf4f,0x7420a831d04ba05d4046,0x46a255440e86ed0b8a13],#[0x8f251c7a34145e28b2d1,0x349de932d23ea44547ee,0xeda5a94b0a95c52aea52,0x9ced37ea6ad4cbe989d2,0xf50dea03d3fba7b94efa,0xfca9cb5306a52d487a8a,0xacbd577aa9754aea89d4,0x55936b195612abcd5706,0x4dae4b5bd6b69d6a2ace,0xbf657c3af395dfabb357,0xd626ec395855b055600a,0x8eb2bb6492c7ed8ccb17,0xd155a03b3cf673acd659,0x76b52d565a89b4cf690e,0x90b6ed6d2ed9b5b18b5f,0xe05dbf2b7b36edadcf5b,0x572b6e4bdc6bb8a37092,0x5bba75747ae82dce5b99,0xefddddabb77765eebc5d,0xd79daf26de41bc597862,0x16bde57b96f625eb1bd2,0xfc3df6cbeb97d12f96df,0xf8066ffbdfc8bf657e9a,0xd9c169826f03de064c07,0xb9e158c28b849f07ce0,0xf882f0f961c6c341864f,0xb3c51f89ef12be237c44,0x1b36348c64d8c0f16c62,0x7909f1fee3c3c7358deb,0xd5c95d925f241e466c88,0x2b5e550ca6b948727de4,0xf98232f465c7cb61961b],#[0x98ccf5999b3256636cc3,0x37f66eecdad9b0b356e6,0x39dc73ac673fce4f9c5f,0xffcfd19f433d86797cf0,0x444e86bd089a0b740b67,0x1a47f47c68e1d18fa2bb,0xebd391a6a34c26959d27,0x52c6a48d471a88750169,0xdab075556a9bd509a9bb,0x47d661ac675836aefd5a,0x5e86bb2d737adf75b36b,0x9b1b7623ec34d81fafa3,0xe9d9a3b2fb6536c8fd8f,0x6c36d5ada77b4536806c,0xdb83b6faedcedb81b6af,0xefdd83baa3740ee5cdc5,0x7bfef5ede93bccf78b6e,0x5c09b8046fe9df9bbea3,0xf840680e383b7062e07,0x8108fc000700de03c134,0x6d6110978207360a895,0xe0ab040228240cac182e,0x19c2b8301fe0f0901a04,0xc270221da1745815093a,0x8e7040b142b8100e07d,0x670c0bfc021aa00c4b41,0x1009486b0041a0781588,0x6941d86e0ba0e40b04e,0xfc0d856034214ab0781b,0x38445020444198203800,0x2841c2098411a11e2144,0x2626ec5f07e14819430],#[0x60d683985e0c43e80831,0x2c3e8790c0104f91203,0x722708120f4201090a8,0xc084106114dc10e07a02,0xc83780784e0080246e08,0x2488882d0553dc49c3c1,0x61ec06880840180509e9,0xe8198690441e4d83ea08,0x60d06f07d12a2a20240,0x23066c144091c93c83e0,0x20c2490ab897104030d4,0xd62209a1002460c92a11,0x1a4a9041380008fc1e43,0xc0287508e018a83f11a1,0x4884a08ec483d43e014,0x624e4a021c2794146010,0x5e4604200252501900b0,0x82888b033024550291e8,0x95029d03b434c750902c,0x5122c302d511c9d05a09,0xfa364de44e153242a21,0x40600484282c1486e0ac,0x484d40502e1644124e03,0x808e98fd244ce1039872,0xc37182634c4949211302,0x8a7162ac68d418c0fe17,0x3a3ba278ab8c80b86e85,0x3f4718c61c430a7e92d2,0x678cda1c0784a80a228a,0x91b902126429850c9074,0x4e051344802083008b08,0x4854862040480226c0a2],#[0x5890c8f6d1c2c486d257,0xb411b4f2a40a929d5a38,0xf0022c7d282840cf3f8b,0x4259be01377e05d6411,0xf9b80848e30006517c5c,0xd28583a43454955f9263,0x443fea8961021d9ff232,0x28000444bc7167cd4a24,0x92f3e83f548d10c5ff35,0x89aa46717ea86a50810e,0x7f1b2641fe83f244748f,0xf14608c09a02bf8d932e,0x9f1a1a143e37d331066c,0x1bfacda08e1cf2eb223f,0x7c4604cd08be45580287,0x780f84919df0928133e7,0x893401983d7889b2cffb,0x51bcaa1044a531f8499f,0x285884e151c5ffa2002a,0x9ea5c7f370109cc03fc0,0x9554d8f12f2a162fa570,0x7fe24c9da2341dccd8b0,0xa0f549b121d6c2cc2d27,0x8782fa453f196505a5a4,0x635f47c84a2d36a32add,0xcb8d7d1f2113a2d36a33,0x8ca9d169b519b3cb4da8,0x9a8b4da8cbdc98a8b4da,0xc9e8ec485039b8a0c026,0x19c066ec30e8b4da8cb4,0x507c343090d5ff962f99,0x5a500a211a3fd0c00a1a],#[0xfb388be8ec489678b573,0xa5259c45ff5162440008,0xf2f22028252e5e440504,0xd6fba238aee22fa3b121,0xaf20c88fcc6bc33432f3,0xff60296524d9b25c487c,0xbefbb8fc884524400051,0x87effa6c932c69a246c,0x50d786306527dde68390,0xc5e1c87e5119ebc21956,0x4c7e1e81333d1f7d5050,0x2bbd7f801880439f87a0,0xbfe1c60021bdffb8c004,0xb20478d2016207dc022c,0x43ff2f020033dccc49ef,0x80043e7a8ffc301001a,0x72fcbc034421a19fe060,0xfe0c0c431b83ab216c08,0x925106e0eac348c43920,0x1f04c03021d9e0ea9144,0x10097951187af505490c,0xf89528417c4a9420bdb9,0xcc0598318451c1e108c2,0xec43dfe01257f7d9a195,0x69e59faec434bd2ac19e,0x1a3d5ad08587fd16b421,0x67d21b64d6924509b3c2,0x534d9ee50a3bad780752,0xb2a55b5872ff78fa9b1a,0x140d80a9a42dfaa6497e,0x6ff1459050111489ee9e,0x4f6edfe28b20a0222915],#[0x6784050ce7e2e0214729,0xf75c8d221a607bd22eae,0x46017b6352668e89b1db,0x21f1a3ede4c0f046c754,0x4c11baa22dde3cca033c,0x7cc2043ac2229da4f108,0xc65068a4be7b4c22965e,0xad87e66166e7e6d8d64a,0x2185f8bf594923541a29,0x77e9c15a8344fa2c91ac,0x1af40f98908ad84400df,0x3d10687cf723d611073e,0x7fbc1fd22885333eae99,0x5c93786696cbf2c57866,0x41a24d37ae6b086ab6df,0x7781c199c06fbbf4e0ad,0x2688344476fe0332d7fd,0xf27f3fa4510a6b6eecfd,0xbc58cc218bdb1fe670cc,0x4c853e9fb006311a9859,0xba411e68761b9f9d70c9,0x96e155ca6833c2d4d15e,0x5f2a5213395eba257ac2,0x6112bbfd19101200d59e,0xc2a0087679ecc810abc5,0xdbf97240c6000352bea5,0x4410d1622bf8f8343119,0x1a99fc044020087d13ed,0xf5ec0450f5ffc0583000,0x10b47d6ef1600b025113,0xb7fcba1443009a673fc4,0x8c23c1225fc2af2c0043],#[0x8953ffa119b012673f,0x1005c40d78eaf8884240,0x56144cae308891fffcec,0x8705480035d347e0427a,0xf2400841f28708b15cab,0xca1dac99b3a3c048a139,0xe5fb28c510cafb08509d,0x7a4151f5a1c2a3e2ec54,0xa444cbaf832d797c0c9d,0x4c387e9a000d08722c05,0x5833473d00e3d6c00489,0xff49c25281a24326c3ca,0x879fb948caf34107ecd,0xac8c295fdc06d1280095,0x3778be447ac4d0f0fd1e,0x1c1bd56843d908e9e008,0xc5a00cadd7c461d933c8,0x2085ca4443f27b4a90b1,0xf2fc54d39a921f567fdb,0x67b0010b2fc46b29c070,0x8bc8c5a20f8a27014a4f,0x5a00cb5f8b40195be91f,0x14d0f5ff3e3384088afc,0xbff57200a1befd510080,0x7ff8000cbdff0c946500,0xbf6510a890f3fa800234,0xb18f758886fe42184b7c,0xfd1f68085b7a020c316,0x82b7eb92840860c5ac6,0x5d7d1033267ea881999e,0x9e69605b2c7c43d232a6,0x243e722c208ebf8aa004],#[0x3a22b2cfc6a822b7265b,0x1a46503ee6f0cc2d4d9d,0x23377b0eeba80469ee9e,0x4ff472b500244479530d,0x563cfc563cc70095959e,0x68a78f0907f296046ced,0x4ff020020433e20930e9,0x7f8410653c78499daac6,0xc105121f1ff03a28a430,0x9f4f204ca7f0092dcfdb,0x85e6afeed8226a911,0x865be8d4305081132fa0,0x11bcc99c9fc1d862bc48,0xb2fbc90b0863f092a5fe,0x2199fc9600214bae4a5,0x80a6efd1a00ca6fed360,0xfb47ccc4c511978f44a0,0xcdf8a487cfc80032cb77,0xcd24289f8800a91d2642,0xb703a67cfa436c88fdf6,0x7d6416a42cb4c993b943,0xf6509206961fd6b4308f,0x762f00cc53d1c4662fa4,0x625024cea94a32351b2d,0x377a700acd28a66d209c,0x431dc5fd19121e2dbe3a,0x7d373fd9891217475c44,0x81599fcaa252d2811584,0xda49a531f780a527fd5b,0x87028ebd7b3465aaa762,0xf355825321fd560949f7,0xa1f531be83c190c37dd2],#[0x445f815078954d57e9a0,0x64c7e141fe09e8342064,0xac010fefead60085f1b4,0xb0810e9fee50aacb67d5,0x8016fde7f377e9513731,0xf784062a473f05d4d8d2,0xf5414322d0706ced0706,0x96e074f687054d20febd,0x5102161259d7e15e0848,0x6bd024e391a44252d3a4,0x3d069228577a3c9e8898,0xd020b9a22ae85a488d2f,0x1ea64bcc94b526a2fe8c,0xfa19a3420298ef773518,0xe85f3f52078490632a0c,0x4345998da454b6ffbdf4,0x5fd59005b0ccf55906e3,0xc23a45e074f42c4db1a5,0x16cd034642193a110368,0x4226cd0e0073e5e6e46d,0x98eda38bf4a770c0779b,0xcb17dc901600a8a78f0e,0x7542f943274a48cf8764,0xd33315111e1d31bb2d95,0x1b82947e8d88707be027,0x7e6c4223825d3110e0c4,0x5c630aa6003e39b10b04,0xf30e98e16e1c18483e03,0xf8fa2fa678e018f30e98,0xa0d1e6bbe84ef6263c04,0xa8284a3220d8152a3edf,0x4030a6ff06ad1454303d],#[0x50befd58dd00c37bd1f0,0xa4360d5a0185b62f350,0xf950616fe324cb176b22,0x458bad69b552606b6367,0x331b90983ed6c4675515,0xb4150006ca9f3f0f848d,0x8852970fda8bceed165f,0x8473eda94633425bf03a,0x56c1cad82f6d82076d14,0x617586d4fb60e56c103e,0x4e7a5b51f3cad8315db,0x74628495b042bb6c295b,0x92c0f95b0857f905476f,0x7b6c169d8534636cf0f2,0xad41a3321db22886e0d1,0x9e882a7a208c87de882a,0x124c4e0645273a2ba212,0x5464511317441d24bb9e,0x73433ad349e034353d10,0x7d219697634424acb685,0xddc61a918ddc61a90359,0x7b50b5da08ce0d51a918,0x761a94db5d9a12ee30d4,0x8d48170b8a28d4ae79a7,0x6abd91464c5d1063736a,0x84878048842b57d841a9,0xca184b6b07ec84879006,0x5b212ef1c3b083536b47,0x7ad4258403c4228e9fea,0xf99100c199c6a4879110,0x990c3c888303c4228c7b,0xaa76752296a33fa06452],#[0x1e1e31d46afb4177862e,0x725de1190d3d1040d03c,0x49cb7d3d1097224ac462,0x2798d0b82452b93a37cd,0x6129f4baa9110c4d4ebb,0x44b39a0fde882d2bd9e,0x14041a9c3e6e42b9a14e,0x1b5db228fce11147b645,0x8452c1d0c222932f8445,0xf98914b0f2220e2f9350,0x58044bc3f32c88847b6b,0xca2f9a91cb3c8a3a777d,0xfda4327167aec89e18a2,0xa924e49147ab7c1cc207,0x57eccba780351ddf1111,0x737c2228d0e048a36f4,0xa2145f673b4a88687911,0x9a3010ff5bca487d12d5,0x8de451a1f32b1d49376a,0x4f85b1944f1acc5352d1,0x986e97d20c2f3324ea4e,0xff34864fbe69947738ef,0xe868e840207064ee7832,0x7ba1c8f0daf6617d785e,0xa351cce56961d1d0d9a1,0xd784000eba295a584572,0xdd0803dd0a3818584e17,0x690d1d0e5ac968ead0b,0x6075d15a81c203ae8a07,0xea3f604000eba206bdf0,0xe7859635100fd984574b,0xc0eba295a584075d152c],#[0x9233448e815b215d4f28,0xfe4083b68a41ab8ad484,0xe336596614dcf333d0aa,0xf51c927a51b9caf12b85,0xb28b559c50b5f5896fdc,0xe5457711ea377a6ee850,0x37d81551c2f79228c493,0xe1919834cd8825ed481b,0x66c699b10040155344e8,0x48bd8ca333f281ca91ba,0x194eb6100622de67100a,0x8205192f5ccb0d6f8805,0xb32738660243e20147d7,0xb990e8613b4658405a0f,0x15179a0fbf68e64063fb,0xdfcc8650f98d0e0c0329,0x106a547d4808493eca2,0xf6106a547d48084dbfd0,0xd8b96437dd073d290ad5,0x961e28c183ee28c20357,0x831fb32232c3465a4795,0x13f68e6575df5ce18343,0x49b2be1418feee643a1a,0x7a03252d66167af98e9c,0x51286f859416f4cd0a5c,0x4344c7421ce2218b442f,0x7742c8e71a8e4c065d33,0x4c6915d57106a4e60071,0x2949770616089d052c41,0x1329b9fbbe832ec1d10,0xc90108c560bd1b5e5457,0x3285bb832a38c393193e],#[0xbef972a482f831e3e8b2,0xae10bf8a11c237fb843,0xa3e3e57b7948cd5697bb,0xa5523c1679420c916e29,0x15302cdb141f17bb5c1d,0xf79418cdff3294254c06,0x244a3b4b5e9263ef2831,0xe7b6140c6766d8a0d2f1,0x5eddc1e7081591ae6a20,0xb851f79418dbfd03192,0x147afc808337ead64265,0xf100a3434f500a413e20,0x30497a06a3e7da434221,0x3d99096e158081c1050c,0x3b50d3c37323322b0c24,0x5e3006526d0527be2d86,0x841cdac7bf990c356b1f,0x30137ef4064379010632,0x1a456cf9f690d0ccf041,0x96c8507dc01b2174b216,0x6367df45844be145e07b,0x915861232d23cacb09cb,0x3f86e64a7ddf6e362199,0xedf716c377db1063b50d,0x3697b4351ffc31d49b41,0x94256ef683e45b41d389,0x8277931e2844f3f40641,0x77d9738577931e284463,0xb1a782859be27242d4b2,0x4c159f12d475cfc3732c,0x57abfa8642a15fdb4242,0xc20214cf63e6200706a7],#[0xbf46008427c8083e7fc3,0x2a5f0a2d62828b494d1b,0x85c4c4fd0a1640c9eb14,0x66f27a0f126085442bed,0x500c6529bc9e83574590,0xd874f04cc840b7e87678,0xe3137bc63cc78c703866,0xe508324b041363083237,0x614ba41291e09630879,0xdc2fba171bee15e1154c,0xbee84c6af850b7dc2fd7,0x5f7fb19470b7dc2138e8,0xd31d37e639d8d846b8d8,0xa32599fe4188a6368aab,0x1c66141ee412a914ff4a,0x8ea1588dc298e9d9983f,0xa97c7801586fb80c245e,0x98646f6a954877c1d802,0xb70a6347eab3309aa331,0x743f742dc298faf90051,0x81e18d85d05d1790345f,0x26d37b18a6e0b863611b,0x31b45c6368abd314ec6c,0xa6368d4c6d175f18da35,0x6974446f76d1a98da26a,0x37c90c0a4d76746330a3,0xc46e06cfc554aa4ef4c4,0xabd311ae3615377636ee,0x5f0b4dec4a6368ba71b0,0x290052977f3364b6a519,0x42ea821be4860525ddce,0x1ccde7090fe4125523c0],#[0x48b75b582fe52edfa9e5,0x18477fa1002918e2dc53,0xaa6c483fdc51e529517d,0xe099ee82ce508327c959,0x662f2ec8551f80161889,0x70c5839a0cae8419d49a,0x5257f3111999d47fa561,0x5423e157f3169fe57c7]]
set_option maxRecDepth 16000 in
def g254H8 := limbs80 #[#[0x4013020001110802211,0x10001000000100100000,0x20000002001100020002,0x1020311001010000004,0x22020022011,0x4c8,0xc83000a460,0x8f600000000,0xc590000b0000cac000,0xf0000000000000000000,0x8b2c7b00025881,0xe000e610008bf000000,0xc22d,0xa8300021300000000000,0x8ef489048000000000,0x2870000,0xf0c4f900000,0x0,0x0,0x0,0x800000003f000000000,0x4060000000000009034,0x0,0x0,0x54af69c45a0188c351c0,0x92,0x0,0x65400004000046a0,0xacb00000000000,0x0,0x870000d0b0000000000,0xa4300000],#[0x580000000000008fc894,0x90000000000000004e50,0x87107e10,0xe1000000000c1c910cb3,0xbc96000000c385110004,0xab200001,0x4e2c88000000000,0x115000b0b0000,0x100c4400000,0x826000000000463,0x4ffc780000,0x65700000000000,0x50000000,0x1020000000000000000,0xb0e42c00000,0x66ce900000061c000c45,0x510000000,0x0,0x454000000000,0xc00000000000000,0x80700000000000,0xcf5000000000,0xc46ecd61e0000000,0x0,0x0,0x0,0x9a2af00,0x8c700000000000025a,0x86899233a356750,0x412000000620cd400,0x0,0xac00000000000430],#[0x8700000000000000,0x0,0x5220000004570000000,0x50487500000045d82e00,0x0,0x7a80c0000008050000,0x0,0x0,0xae000c330,0x8fe4f100000000000000,0x82056000000000000000,0xe3e0,0x4d580d000d1d00000,0x1600000000000041e000,0x8c40000008629,0x0,0xb4c09eae000000000000,0x9194,0xc2f44c00000000,0xee000000eca000000c65,0x4930000004200004d28,0xc50004a4000c980f000,0x0,0x4030000008dd0000,0x8bb0000286dd00000000,0x521c30000000000cdc,0x64f0000000000000,0x2c400,0x46d000ace000000,0x0,0x47d00000000000,0x1000706000000000000],#[0x27ac37000000d,0x40e00000000000,0x91d0500000000088e000,0x4a5810afa000000421c,0xcf24e0000d700000,0xde000000000e47000cd8,0x64100004a0000000000,0x0,0x467000868000,0x6f83d0000000000000,0x4e076b0500000000000,0x307000000000000000,0xd0000000000004010000,0x8a7cd30000004a,0xce7000000000000000,0x2d50006c6c420,0x66200000000000000,0x53000000000000000000,0x4850000004d02,0xe480bd00000000,0x3500000080a284000000,0xa650000000008,0x3080000000008136c800,0xb5000000000000000000,0xc9000000000000427c,0x0,0x840000008fbc5c000000,0xc8c0000,0xc3900002d49c00000,0x431000000ca3,0x40000a28d60000000000,0xa060000f],#[0x0,0xc9e0000000000,0x0,0x85f000000000,0x0,0xce60000000000000cb00,0x8d900000041a000000,0x0,0x5300000000000,0x64aa9000000000000000,0xd000000000000c140004,0xc6e000000000ce,0xcea520a891ac7f00065f,0x108000000000000c,0x51b00000,0x872000000000000000,0xc160000000000000000,0x51e00,0x0,0x89785b8da0000000,0x4e8000ea804f00,0xa0000c926aa000000000,0x1c258ea000000000000c,0x4bc000d1200048a84,0x55000000000000000000,0xa1b1060006,0xc04000c1100000000000,0x8fa000cbe000c956cc,0x83ccfd0006970000,0xc2b10700,0xf2000000000000000000,0x4],#[0x6ab00000000000,0x32000479000074000000,0xf70004,0xccd85200000000000,0x60000000000000,0x0,0x0,0xf88550006be06c000000,0x670f04bc5ecc10000008,0x43,0x0,0x70008800000000000000,0x26400000041,0xac7,0x0,0x8b000000000cc200000,0x9b8e000090f50ae8c918,0x117c778,0x113cd100000000000,0x8f000c8d00000043e481,0x90000000006c10000000,0x4f34b700000000082,0xcb640000000065b,0x91f0000004ab4190000,0xec00000000000000000,0xe3000000000000000000,0xc610000000000000004,0x4ca0000006c200000000,0x490000004b8000c6b000,0x80000000000000000008,0x83a000c7341da3,0xd0c000000ceb000],#[0xb10000004ba0000000,0x0,0xb4a9c90000000000000,0x834e190000,0x2790000000000a100000,0xa7b000250,0x4aa00000000042347c0,0x84d12400080fe608a600,0x15,0x4ecf0000000000000000,0x8b9000000e1d64,0x8cc514000920,0x1230000000000000000,0x31300000042400000,0x10d,0xd000000000cdb0000000,0xe510000000c600080264,0x9f0008df0000e400083b,0xab009d000c47000c,0x0,0x8600000000000042aa42,0x8690000002]]
set_option maxRecDepth 16000 in
def g254D9 := limbs80 #[#[0x541104c9104c11048510,0x5811054d105491054510,0x5911058d105891058510,0x5d5105cd105c91059510,0xdcd10dc910991105d910,0x545204c520dd910dd510,0x58920585205812054920,0xdd1205d9205d52059520,0x5852154d21549214c921,0x595215912158d2158921,0x991215d9215d5215cd21,0xdd921dd521dcd21dc121,0x55131549315453150931,0x59531591315893158531,0x991315d9315d5315c131,0xdd931dd531dc931dc131,0x5954058540545404c540,0x59542dd941dd541dcd41,0x58150549504c55048550,0x5c550595505895058550,0xdc950dc5505d9505c950,0x5855154d5150951dd950,0x5c1515955158d5158951,0xdc951dc1515d9515c951,0x5955258952dd951dcd51,0xdc552dc1525d9525c552,0x545604c56048560dd952,0x59560591605896054960,0xdc5605d5605c9605c560,0x5496150961dd560dc960,0x5c9615c1615956158d61,0xdcd61dc961dc1615d561],#[0x5c5625c16259162dd561,0xdd562dc562dc1625d562,0x5c5655c165dd564dc564,0xdc965dc565dc1655c965,0xbeef7bbedfafe7f9de6f,0xdef77dbf5fcfeffbfafd,0xebbabe7f9ee777fdfb7d,0xf3fbfefbbdeefbaed7af,0xfbbedfafdff7bddf6fd5,0xff7fcfeffafe7f7fd7ef,0x61f6962195d6407ffffe,0x9642451654b5d644b018,0xd4d65576563348153315,0x101b9210159646207835,0xe64019d6401b96101b95,0x14576014775014575019,0x203b96103b9210347760,0x783034773034573038d5,0x38d65039e64039d64032,0x60325860347760345760,0xb8107b95107b92107278,0x7477207457207756207b,0x50727830747730745730,0x78507477507457507756,0xad6200ad5200ad32002,0x60041760023850021850,0x38204238600218600437,0x44373044173048953042,0x6048965049a640499640,0x38604218604437604417,0x82382084372084172082,0x50843730841730871630],#[0x38508437508417508716,0x53d72050987022381022,0x30d0987093d720909870,0x983120b860d0b850d0b8,0x62381060986120985120,0x20e09870a23810a09870,0xb850e36640e35640e0b8,0x33564130982130b860e0,0x50b09861309851336641,0x7751135751137750b357,0xc09870c2d760c31750c3,0x60f0b830f0b820f0b870,0x986140983140982140b8,0xb82104381102381100,0x3150982150b85100b831,0x38219b15219098515098,0x7377416457519756519b,0x61885651837741a37741,0xd751b1f86181d86183d7,0xc31751c35651f1f851b3,0x61d0b811d0b871c09871,0xb851e3f821e0b811e0b8,0xb8d524b27814b47714b0,0x2488f854b47724b75624,0x9835209825255654c855,0x23165523664523564520,0x64a31764a85624a09865,0x9815313864a11864a337,0xe8f804e0986533165530,0x5113855127805113824,0x385510b82510b8151478,0x96d62690982540981543],#[0x46b0a876a61646a0a876,0x164700a876b55656b616,0x30983730982736164736,0x56c6d626c0985732d657,0xf726d0a876c0d866c556,0xe0985740981740f856d6,0x26f77806f63756e61756,0x9817527807257756f0f8,0xc3d522c41612c0982750,0x62c09852c09832c3d622,0xd5223ad3223238023098,0x3437323417323716323a,0x42043752341752371652,0xf75203d7520966420956,0x13d73213f76203d76203,0x4219564211f83213f732,0xf76213d7621856521966,0x43d73241f86211d86213,0x5243d75241f83243f732,0x987222381221f85243f7,0x83564280b80280987250,0x2d0b86280b852836642,0x9852d36642d35642d098,0xb37752635752609862d0,0x72731752737752b35752,0xb83290b80290b8727098,0xe09832e09802e0b86290,0x52a0b832a0b802a09862,0x9852f09832f09802f0b8,0xc09823c41613c41513c0,0x63c09853c36643c35643,0xa6431996431a56331098],#[0x14376314176318965319,0x53443723423863121863,0x38534437534417534716,0xd09803d6164353375322,0x63d09853d36643d35643,0x5753b377536357536098,0x72d763731753737753b3,0x2390b80390b873709873,0x9823e09803e0b86390b8,0xa0b823a0b803a09863e0,0x53f09823f09803f0b853,0x98345098644098544098,0xe0985460983460986450,0x45e09835e09825e41615,0x9865e31655e36645e356,0x78953574372572380570,0x45823835743735771635,0x5645f09835f09805f616,0x609865f31655f36645f3,0x6563176567e64567d645,0x980602d7659556559337,0x3664603564600982600,0x35a8b815a09866031656,0xb805d1b835d23815d138,0xd38835d0b825d43815d0,0x2610980610b835d3b835,0x9827d23817a098361098,0x709857d2d657d09837d0,0x57e09837e09807e55657,0x9827f09807f2f7578098,0x973817909857f2d657f0,0x801b837c23817c0f837],#[0x98166098380098280098,0x70986663165663d62660,0x4670983673d626709806,0x98667316567366467356,0x31380631f81621f80620,0x1650b80651f826587826,0x981680980683f82650b8,0x30985850981851f82820,0x58609838609808661648,0x980871f8284617581098,0x90985880983880981870,0x18915858815838809818,0x9828d09818d13858a158,0xe09828e09808e1b838b0,0x18f09808f15848f09838,0x1520136848f35848f098,0x3c16203c13203c16201c,0x207c18603c18303c1820,0x38207c18207c15207c13,0x7c18507c38307c18307c,0x208bd6204bd3204c3850,0x56202b55202bd5208bd3,0x24b7502497502a96302b,0x6024976022b850229850,0x562052b86022986024b7,0x52b83054b7305497305b,0x6054b760549760591650,0xb73094973092b8605298,0x94b75094975092b83094,0x5124963124953122b850,0xb820f4b820e2b820e496,0x94b82102b82104b820f2],#[0x519c18119c15119c1311,0x55216bd6116bd5116c18,0x6298516497516b56216b,0x6162986164976162b851,0x15317b56217bd61172b8,0x74976179165172b83179,0x31ab5521a2b861729861,0x9751a79651a2b831a796,0xcb5821c2b811c2b851a4,0x540bd6140bd514049871,0xb86402986402b8540298,0x12b8341915341bd61412,0x3422b864129864191654,0xb85427965422b8342796,0xbc1314bc1214b2b81432,0x24bc3814bc1814bc1714,0xd6148c3824bc1824bc17,0x84b7348b56248b53248b,0x6489165482b834829834,0xb86482986484b7648497,0x9bd61492b87482987482,0x4492b82494b724991524,0x97649916549a26449a16,0x92b86492986494b76494,0x24cbd714c2b874929874,0x9634c2b824c4b724c915,0xf2b874c29874c2b834c7,0x34f2b824f49724f91524,0x2644fa1644f2b834f497,0x22b864f49764f91654fa,0x24d2b814d91764a49625,0x165502b874d29874db57],#[0xe93814e91814e4976509,0x151c3805193824e91824,0x981519385512b82512b8,0x94b82514982514b81514,0x16a2b85697965692b836,0x9656a4b726a79626abd5,0xa2b856a29856a4b756a7,0x26bbd716b2b876a29876,0xb836b91536b4b726b796,0x7962702b876b29876b2,0x3704973704b727049727,0x975707965702b83704b7,0x32983732b85704b75704,0x16c29857349757379657,0x9757179657179756d2b8,0x44975747965742981744,0x16f49857449817429857,0xb826f79826f7b816f798,0x52981752b8172c380727,0x52c49632c49532c49817,0x9623c49523c2b8238496,0x4bd6431bd6231bd42314,0x530bd5434bd5234bd423,0x562322b8032497630497,0x2916532a26432a16432b,0x6322986324b763249763,0xb75354975352b80352b8,0x64975364976332b85354,0x25ba385362b85364b753,0x15355bd425749625e2b8,0x54976559165554b73559,0x3589153582b80584b765],#[0x964609164562b805c4b7,0xa91845a91825a91805a4,0x37679637649527d2b827,0xb80774b75767965764b7,0x82b807b4b73777963772,0x27979807949547f79547,0xb83642b8147798479798,0x39181639380639180632,0x3834b81652b816593816,0x9718a2b81842b85832b8,0xa4b728a49728a4b718a4,0x28d49728d93858a2b828,0x9748b49728b49828d298,0xe29828e49728e29808e4,0x48e49828e49808e49748,0x5651629808f2b808c498,0x7c56317c58616c58516c,0x51ac5831ac58617c5831,0x56540c7811cc5811cc58,0x2c58641c56341c58640c,0x143c58143c58542c5834,0x56249c57648c57348c78,0xfc5724cc57649c57249c,0x251c78151c58151c5624,0x5726ac5526ac78251c58,0xbc7756ac5756ac7726ac,0x570c57370c7726bc5726,0x56530c78172c58172c57,0x5c58035c58632c58032c,0x58c57655c56355c5853,0x58147c57576c57376c58,0xac5828ac5728ac78147c],#[0x88004c00230000c7828,0x1870145010500e200ac0,0x25c0236021301e301c00,0x2f902dd02b8029b02830,0x3ab03770356033b031f0,0x46b0444042703fc03d60,0x532050d04e504be04900,0x5df05bc0589056f054f0,0x69e067d0646062705fc0,0x7470735071306f406c90,0x7de07bd0793077d07640,0x8a00870084a082b080a0,0x93b091e08f408d908c30,0xa0f09e209b7098f09610,0xac70ab30a8f0a6e0a3c0,0xb6e0b4d0b340b0d0ae90,0xc180bfd0bd60bb40b940,0xcd30ca30c6f0c540c2e0,0xd950d710d3e0d210cf00,0xe170dfa0ddf0dc40daa0,0xe9f0e890e6a0e470e2c0,0xf720f420f120ee70eca0,0x1c10030fe10fbd0fa00,0xd210af1089106310411,0x18e11661141112b11061,0x2501222120311db11b51,0x34f131c12f712bf12861,0x40713d613af138a136d1,0x4e614b3149b146b14351,0x5b8159315691541150e1,0x67a1650162e160c15d71,0x722170716f116cf16aa1],#[0x7e217bd1798176617471,0x8af188b185c184318221,0x96a1940191d18f718d91,0xa2919f419d319b0198b1,0xaf11ac91aa31a721a4a1,0xbb61b9b1b711b481b231,0xc6b1c481c301c071bdb1,0xd421d1a1cfa1cc91ca01,0xe061de91dbf1d991d6d1,0xeda1eb51e801e581e321,0xf8d1f621f3a1f1f1efa1,0x3e20181feb1fc81fab1,0xe620ce20a5207f20602,0x1932171214f2132210d2,0x252222421ff21de21bd2,0x31722f222c2229922702,0x3ec23b3238a236a233a2,0x49c2480245b243624142,0x529251324f124cb24b12,0x5c5259d257b2558253e2,0x6a42672264b262a25f42,0x75b2746271f26fa26d62,0x82d280827e327ad27852,0x8ea28c228a22876284b2,0x98d29682941292029072,0xa442a1d29ff29dc29b42,0xae22ac42aa82a872a622,0xbb92b832b582b2d2b082,0xc4e2c302c0d2bf12bdc2,0xcf52ccf2cb82c9a2c762,0xdbb2d912d6a2d3a2d1c2,0xe742e4c2e2a2e062dd92],#[0xf282f0a2ee42eb72e912,0xfd12fb22f892f692f482,0xaa3084305b30362ffa2,0x1833153311830f430d03,0x23f320a31e631c531a53,0x30432d532af3289325d3,0x3c433a3337d3355332d3,0x47a3451342c340133dc3,0x537350d34e134bf34a33,0x60b35dd35af3588355f3,0x6e236b13680365f36333,0x7ac378c3762372d37043,0x88838643838380a37d03,0x935391038f538d338a83,0xa0739dc39b3398939603,0xad63aa43a7d3a643a393,0xb913b7b3b563b2b3b063,0xc463c1b3bf63bd33bac3,0xd0f3cea3cc03c913c693,0xdd33dae3d7e3d5c3d313,0xe9b3e783e523e2f3e003,0xf673f433f1c3ef53ec93,0x5640243ff23fca3f9d3,0x146411440e840b740894,0x21641ee41c0419d41774,0x2b2428c4272425742354,0x39c4375434d430c42d64,0x47f4454441e43f143c54,0x53a450444eb44c944aa4,0x5f245cf45af459445774,0x6ba4693465d463a46154,0x7694750472d471046e94],#[0x83a480c47d447a547874,0x8f548d548a6488c486b4,0x9e349b549834964492d4,0xa894a5b4a434a204a074,0xb4e4b2e4b0a4ad24aab4,0xc7b4c304bfc4bba4b874,0xdac4d814d404cf84cc44,0xed04e914e5b4e1d4de14,0xfe64fb14f924f634f1b4,0xe050af5082504a500f4,0x1af519051615142510a5,0x27552545226520851d25,0x33b530d52ef52c1529a5,0x40053cf53a95386535f5,0x4e954bf5490545254225,0x5c655995573553e55115,0x68056495627561155e65,0x775573c571256e156b75,0x848582e580c57d5579a5,0x925590758c4589358675,0xa1859dc59a9598459475,0xb185ae85ac55a9a5a525,0xc3d5c035be25b9b5b615,0xd1a5ce05cae5c865c5f5,0xdee5dbf5d945d6f5d4e5,0xed95eae5e845e555e235,0xfbc5f955f6b5f4b5f055,0x9860636038600b5fe85,0x14f612560f960db60c26,0x247622561f461c661906,0x33b62f762c762a4626d6,0x44263fa63ca63a263726],#[0x546651e64e364a564736,0x62565ee65cf659565626,0x6b2669a6688665f663e6,0x7926750672a66fe66d66,0x8726847682667fe67c86,0x955692e690068e2689d6,0xa0569dc69b36990697f6,0xacb6a9c6a786a576a2c6,0xbb26b906b5a6b2b6b016,0xcc06c916c556c1f6be96,0xdb86d886d4e6d246cf86,0xe9a6e6b6e3a6e106de76,0xf806f606f246eee6ebe6,0x61703770116fef6fbb6,0x147711670e670b470947,0x237720971dc71a871667,0x326730072d0729172667,0x40f73e173b2737773517,0x4f074c37499747174397,0x5e175b87578755275247,0x6c1769a767a764876177,0x7eb779b7753772676f27,0x8ce78a17867783f78127,0x9c479837953793078fb7,0xa947a6a7a3c7a1779ee7,0xb927b637b327afd7ada7,0xc857c547c237bf67bca7,0xd797d4b7d1d7ce67cbc7,0xe407e1c7df47dcb7da27,0xf0d7ef17ebe7e8f7e6d7,0xfdf7fad7f957f697f417,0x918075805380267ff77],#[0x16e8143810880e680b98,0x23d821481d581a5818d8,0x30f82e582ba8293826a8,0x3ea83b983918365833a8,0xe0f080e034e0b8484178,0xa1a850c80ea0447c0301,0x6142561a83e0036e0422,0xc121260f054482a09c39,0x12412c242b0b00f8200d,0xc081a8698161306a0982,0x7c9e0411a0c68862028,0x26f030102e21a8012209,0xa109201c951088500c35,0x84006c2989600830781c,0x86d03014844609fc481b,0x2701587813e168b11289,0xc1d1f4550861c23a1d04,0x80c3d41d1e1002628087,0x6001e18814703087105,0x2620d46e154042f0de18,0x4802187d094420124d06,0xf911203180ce070020e,0x43c894009d2588811802,0x58246619281a05a5414,0xc55258030b6321340a04,0x2d63110c3f0202943a92,0x742d4520a4290d2850b,0xec824c69844e9ea6c20,0x8800c23e1d62e8c89cb1,0x9949a2461105c112408c,0x2a25bc38ca88cd1a75c2,0xb8549699adfc55594ce1],#[0x40a38497f8c7a4600222,0x57b0b80ceb1fc004573c,0xc00d21e1fbb42ebfe803,0xf7669cc0a1aa5e9fc28,0x68bcc42d48ccb832a495,0xc65ced94019b32f39006,0x4bce401989fca1065942,0x8a19db280336f92022d,0x3bdeac046e0fccc93ec8,0xb76400cfdd7b6757c14d,0x9b20021b77847c047ef6,0x8fc4011a177e82c8aafc,0xf6b7a2001a1310f000cd,0xf3e8240246e7d048048e,0x4d5b716641e7d050238,0x91f88824ce3888979df8,0x34ce8c9de95c11947f87,0x8c2b3808c5f46ec8019d,0xc3c0032fb6768a2d0408,0x5e8cc02497d0b190067e,0x1c3f6089093f1041187c,0x721e807d1036e2cc8789,0x7f0024237ff501bccc3f,0xafe0048407cf2011c86a,0x1a27f8e90047ee3888ca,0x873ff6c011925eb0d100,0xfe380001201e6c418f0e,0x244ffda8008e7ef68089,0xf5fc28800cdbffc0a198,0xc71dea70480eff2995cc,0x7d9181a0731e7fa6091b,0xea6008d396b30478e67d],#[0x80230e256608eecc0abf,0x33d11bfb2200332ffa9,0x945a3b51d85cec109b2e,0xcae67ef4cf19973b3745,0x6851fb90e31d1b2737d4,0xb12d8d118af1909cdce2,0x4f1fe320e8c0cf9e7fcd,0x13ecff55524012aec668,0x32efffc464900493a59a,0x1f9f868399f2187e1c6e,0x70c356847f6c80efed90,0x5fc72008d4e6260e69e8,0xc72210d901b1afe90046,0xbe772210c07220a3c6ee,0x200685ffaf1c08048a0,0x227ff21490049eff602,0x8c8023c72c8d6333f2db,0x23b072c2ed99d6d80e3e,0x7823effa16008eb1e480,0x4460686dba168cbbf8a0,0xd80ebf95900476ffd320,0xff2050048e8eb0b33326,0x5f9a2a2332fe2ab00471,0x48b2ef824f9eb24cb4cc,0x16dd3013a237fe0e2ae4,0x5106f76b832084a8836e,0xbc044b4cd8f16dfa6109,0xf4c764ddf2c5990a29a6,0xc8e4f3713b2851e4aa29,0x9fffb26e2a671fa855a,0x3a0a2182636b87004b4d,0x8e89ab8e3f404093b3f5],#[0xac0674fc3c8b2994d1b6,0x33376f0e3248a68aeb4c,0x8e9ca99c8033e7e41a2d,0xe2095a3eb91176bd0c00,0x469286b911e7d71919a,0x4ab7d526212187dd71,0x8f1ca83a56699fae021,0x4707b2506395a1ca8f20,0x20a87bec9204eb5fb080,0x8238efac2411f1fb0130,0xbffb36c010606a1df584,0xc1292c3e892fc884840d,0xcd54fde285231518e58,0x680ca4e17a93d7f5a640,0x4c801987f58482357f5a,0x7e26285567249028afeb,0x32ce4920503fac2411aa,0xafc11032ecfd69a910c1,0xc8302a1287e4c3a91e67,0xf1b822a38f1d920091af,0x920091bff3808200250f,0xca42b3c52be52159f7ea,0xbbc790047b7829065a57,0x38ed004ce9fec84000ce,0x40d05f8951195bf281b9,0x5e3f98c50abbfff69804,0x17aa4a848969f0083034,0x78fb33142be4c3a91e67,0xd7ca2d3373fab1525430,0x79306223575fa6400cc5,0x6de4804085687e502206,0xd53c510c1316fd524012],#[0x57e12484968e02042ecf,0x34668c578c89e9871965,0x24227e763150674f9db1,0x8fc581212ce80947af50,0xc3f68d19733da5ed20ce,0x8cabdfd81156b7598462,0x163cfcb624833179f816,0x710acb3520647cd852ca,0x42053e11aca0fc90830b,0x32c61fe3072cd2e6e20,0x34b58cdd1f49065ee909,0x3a7464897fbd32b19cb9,0xc5f29033263a7c235980,0xd620662ff7482aa0686f,0x802a4087ad3c52ccbdef,0xee44a8488ee1d065c7fa,0x811c3edf1f848480d23b,0x858855cd5761180ffe82,0xcec128f9be182acdef51,0xc5d1010bcfc341ccf90e,0xbca18c76878f06204263,0x308c16bc6e11a9fcc839,0xc884317e10c95b32d6eb,0xd7a349ece632211fbbb1,0x4a6c74ea40cd267dda84,0x8bc05021297ae2f01408,0x43c1d847cf91a6466ddf,0x810cbee435cdea22090b,0x83467fd2a483363c5e45,0xc2e798708fdff944b024,0x10c5e18b322d7e42a11,0x84cfd13d4206717d0536],#[0x93836fc942f0662604ab,0x42dbebc32139e59076c5,0x336ce7e3011b1f0269a,0x861319bcd88617b85be8,0x91e80330f3b808baedc3,0xa5f23d00660fe74992bf,0x7701161c9920cb3f3a4c,0x91ea36a173f23d00665d,0x398f3161bbfefae80337,0xb232f38e1671b159114b,0x5c26d6b351f2ae0b3d5f,0x9ee2185ead3d1915f289,0xb0e870a313e82c6a497d,0xe803367c73a00cc871a8,0x7c10c04991f70116bf5a,0xd9563323dd6d348595fc,0xc7e1003387f3a4c8df2e,0x88fa8584b72d21c854cb,0x42f579e590b95384019a,0x1532f1f8400cfefabc00,0x18d943f9d264576e0c02,0xc649d632c64418d97b24,0xb3f64bcc651af84bb7a3,0xe0541135806b0d605095,0x9df0809111ca9bc666f5,0xe9be8d8574127a361767,0x3abcb0019baa5f0019bc,0x6e40d1b439c6f87e0013,0xe803297d3a00cb160fd4,0xdeb36c047959b6023c74,0x573e8c95fb4be5d20a68,0x824f46c293f357810434],#[0xb75ba103479d37d1b0ae,0x7461052eae7f78911f83,0xf4e80336817461052e41,0x198b9c097bdc324ca05,0x6594bc65a08033d63a74,0x418547db7020c2d7ff55,0xcafe04e60fe04cafb6e0,0x2c0033231783800431e,0x19a00cc5fd19a00cd9ff,0x19a00d05e3cb001983fd,0x10a5fa68604034647e9,0x4fef078f0010c0ff8f0,0x24efa1f4b8e0126ecdbe,0x9c3f2cd265dfeabb1204,0x5dd5bfc042567aa946c1,0xbbf0019752aff840481f,0x84d048201afabcb0019b,0xc19a3ce17e08068cee7,0x401973f58781943fbf2b,0x5d1aca5f23804019fbd1,0x32cf137011cb77813726,0xe7fea20019add3aa4004,0x3fd21200cd1f54848033,0xabd2810925db7804019f,0x587d119fe22800432ff4,0x9c63962128bc3600d332,0xf81855fdd4f018849dad,0x7847d755754810cee89,0x1981ec9418e5686b52b,0x354658c63708c9e5845,0x610468704b04810c3d73,0x684043c3e49202428fe7],#[0x38479d6981a2127dd9df,0xb5aa4079f92ccab1acc,0x2188a68e0fa2d1947e96,0x31093c986959666f0d0,0xd0bcfe15ac5621c77435,0x6611808cf07847b6966a,0x40430bfc2c54950c22bd,0x61233f2ca653363cd268,0x72b115e020c6cd10cf07,0x1afa001e3a463f0d3802,0x7151149587775ecf0185,0x2068376e2da02f61ddb,0x73babaac6024d7f2f852,0x1eb88019f752acc45409,0x708495fcafb636012a3f,0x35268859b8090bfd2aec,0x66de40f91381250f048,0xc9342063d3664cf8621e,0x42177ea9441fc52892f8,0xa88d18eaa647c7ba12,0xfe856d3001a8ded6dbae,0xca2428f3e824024271e3,0x82233c6350c8119d1f35,0x88cb0479c853415be2b,0xff1ca1021b197f8e5000,0x4fc410463f3ffc400532,0x2db9a0690e89f7721052,0xfc7b02646069efa7c681,0x88bbd28d1221c28c8dff,0x7990a45bd0b4149bc77a,0x1e0110a4c6c830242ec4,0x3ba10bcf0b19b4c44445],#[0xe842e724c0b05868172a,0xe01e332afac5916dbbf0,0x440c89cc36b2019ed10b,0x8881a67fdfa205824a7e,0xcf5e690019a23f56fe99,0x38078ccbc1f9e3240468,0x2e7229621486802a3d10,0x7f387c48420b487c8a4b,0x6d1d910febe3e0003254,0x1344303eae84cb510f5e,0x19e88df80426ca0faba1,0x20ce368e88df83745940,0xae8f3c95982387afd282,0x7ffb40211da88dd7126,0x3694b81fc451ae167c46,0x5826026d29fe31194391,0x3a7bb7ecc908056b8c6b,0x42015b7b4ffd051015a1,0x87204adadf8c69cedc32,0x68ea522380bfc61832,0xf97929fc5051015b29f1,0xb3f7b8936b04c0095b23,0xe364f0b91d2a249e9814,0x2b57b769ea0284094481,0x7420d2d09d58f971a48b,0xe15404b71052b5e6de5c,0x9fecd44efc5051015b43,0x91dff121c89817080adb,0xb48ed06b469989ef58e6,0x4f9906966c0d3e641492,0x256a0fa6908dd134ad45,0xbd9bf6734822c63da190],#[0x953299ebe343a0514d33,0x644e07da12e4ca6a0d30,0xd933c350fa09b3a6576f,0x402569086bad6ca5eadb,0xb916796be3611b849a1f,0x5d6c2b396a6e133ea10f,0xbcc5a4250bf4a56677a9,0xf8b2b3cb5f1b092631f,0x3ab4acd5cc3e6ecadcb8,0xf95865332361d6b652e0,0xa97f918750a3106f8941,0x6b591e7e20004a02,0x898c9e441293ff027342,0xca0bda3377f88ca88ccb,0x2b044870b8518d3f24b7,0x433383f10c090a2fd176,0xa3466b4583684eebf75d,0x562be48cab3da1b7ff41,0xaf0112b2cf3f7f5e0225,0x33d7e4b0990cf9679fbf,0x4f560404a54ffcf1b002,0x49c330503fd8b80869a5,0x487be70e50c0c56a4fdd,0xcb0cd194bd39db8c862b,0x4cccfdefe99937bae44a,0xacdf16f16a8d0fdf916e,0x270cadfb40b34d31e411,0xd8a0400d51f438332f75,0x24e6350c49993dbefd,0xfacc042881ae7e07fd4a,0x6cd8e3fbdd8e1c12d893,0xc8664ffe56f515051348],#[0x4012683a5e43307fb74b,0xc9b30841001b17f7f853,0xdfda270f6062b4e7fb75,0x466fc8b337af82100ada,0x4ba37204e8d0d517efa4,0x66ffa084ccc3f3980237,0xd69dff4004966ff04266,0x4ad8f1098c63011347,0x8e9c0349655ffbf0ac1,0xc924df92d9219c77d612,0xd8b8e00ea6adebaf206a,0x2a233affa7f40c60931d,0x667374d0d092193c03f1,0x62e04de78a24a7f53040,0x3c8c9fe54f1dc2800103,0x9802457f5a6400ccb79b,0x2411a0cfa068c1286fc2,0xa43f9ff2000543fac,0x4baff530a408d25fffe4,0x40c8aabc443bf9ef020a,0xa303393fd350024327e4,0x43ffbd75ca2909a9fa21,0x640672dbf2c651015a44,0x31be35a6d51a1c3d3b72,0x34c75e8080cda38f982,0x23ae64011f3fafb62010,0xae500909dbe7fe188009,0x579632880ad4221ffdeb,0xc730476fc38e1460676d,0x6bdfff4b090049df63,0x1184870ffff8f025c204,0x5b15bfb94988d36fe475],#[0x8440d4df5cb67264a42b,0x6497f6220662f87857c0,0x6c8f2ffd44004ab3c902,0xefa104ebcc4c63020082,0xbf4128ffef25421004b3,0xe7c6bc020915f822065b,0x69b51e9047de5c443081,0x2d3ea8074672fa1f1346,0x182060101a9b0d5b1666,0x53fbaa10c1a66a0fffa6,0x34b8a66affc1c325169a,0xfcf10408fb9511546cf9,0x10362fede789048df,0x19f793c4458ff879ee26,0x3afd2190048afeb4c000,0xb06e291840dbe7fed482,0xb47102179e5a38810a87,0xe69332195ed801642f3c,0x2d4c4f6933d4ed8ca6e2,0xa4a722d29e1dd0221d9c,0x60ce2f06d8bd42c7a6b1,0xab9075817a884f04f0ae,0x96ed8f1c692b64106901,0xcd1dc3be40cbde34e6d8,0xd2f18a644b67f1cf6ce8,0x1a6a8d1ffe5633caaf4d,0x8655cc19d39357e59d10,0x96746698d70dbd019913,0x11c298f921a1e3c2920f,0x886510eccd6b35766f1a,0x53e4868788710dbd9983,0x876597f2da131b0c8cd1],#[0xc88078051a5da878e93d,0xfe7e7e71a6931bfbac38,0x4e852241b66461031b68,0xf46a568e350fcee83c35,0xcea5da36c281b2083480,0xd9bebc8e34615778e190,0x375766f1a59071361032,0xc3674f0f283cc367e95,0x2cc8a2f9346c91e1c43a,0x54300262002d3f4a54a8,0x53242fe48bfa99239d29,0x697fa59f0990c20ff17f,0x2aea749a35253c3d1b06,0x6171b2fbe38f19c3f2e3,0xc29a2bba78c86040ed1b,0xc098f2bdf5096298dd2a,0x37483393d592b680879b,0x664425bfea360ccdd72e,0x95c1a712529b76b834e3,0xfdc5fd4c905e92b92333,0xc022185f2f4bbc1321c6,0x81a98af35128577fc40,0x874c08198bffe415e148,0xd60d01e1e99c9c2034b7,0x8ede96843a9a2bfad4c8,0x43fbe2045c851f58a046,0x6ac1425c880792311289,0xe349165cbb3538667079,0x361a889eafc52ca00081,0x49a608ccbff4bf5f8126,0x5682091ab76cd5884a0e,0x2433f14b69248091197e],#[0xafca48040865e0afb9f0,0x369421629df746cb0cd3,0xec4ad93ec1f63e809348,0xf3c70819eb142ada394,0x5759e808fe7d30612a56,0x56925675feb6b346122,0x6ebcb85047271601b53d,0xbf2c6edd33468f9e1046,0x6cacf067a3901b2872f,0x47eaca3bec1188ec7d6b,0xc1500ad86833d1c83586,0x2b61d1a3d0a606b0e2f,0x3e584bd04ddb4f3e0298,0xc4cf728887c55c8d618,0xaf0c2961a072943821e3,0x86975085c6c3021e2697,0x1a5d42152b0c2961a86d,0xa1a5a3394e165d425cb6,0xccf8fe602421be3ee1ad,0xcf7d0175288acbfa1fb4,0xcd6280ba94445bd33253,0x70dc8434217969cb353,0xfa5b111de43867b318bf,0x70e7cb3fb4ccf0de8c6e,0x2707864aca5fc1f43256,0x92b393f4daa342c5bd33,0xe4a2503c32565cf40fa1,0xc6b83f4ccfae5e898544,0x5f643867b3189e78e45a,0xe0ea371706644cbce250,0xc3ab633d46bfd919980c,0xd43f0b51aff646664da9],#[0x3aa43034663b8d862491,0x9586a586663db0d4ed48,0xc2e3bb84b96c3034663a,0x25988741b243e3a36729,0x10de8c6cc5d6436486]]
set_option maxRecDepth 16000 in
def g254H9 := limbs80 #[#[0x104129d208000200600,0x20000002042400100,0x61808004000104045101,0x1000241040000041840,0x80010408002102000000,0x2c00c00000480014c02a,0x1001041241208043208,0x10020010182402002060,0xa5080200800a00120000,0x1181a00242480200221,0x2420030,0x79bd4282af,0x0,0x11a800000000,0x1bc00000,0x10ba0,0x0,0x0,0x0,0x0,0x9714da000000000000,0x463000000000000000,0x0,0xa70001b14,0x4bb80c6000,0x98480030f8000535000,0x476000000000,0x54700,0x0,0x0,0x8000000000000000261e,0x46d800188a436],#[0x0,0x0,0x40b400000000054380,0x0,0x188b0000000,0x908001925,0x8e8000,0xc001882000031000000,0x1b,0x61a80000,0x8d080000000000000,0x0,0x332000,0x0,0x6978001a7400,0x34f000000000000,0xa5549f80011a20,0xeaf8000,0x744400000000030a4000,0xc6fe000000000000068e,0xb4000000000695000188,0x11270000a,0x50ec0000,0x642d34a0000000,0x1380000000000000,0xc0380000000000be,0x69c001a31000000000,0xab800000000000,0x0,0x0,0xc9680000000005440000,0x26311eb],#[0x67c4000000000000,0x0,0x30d1d000000061000000,0x68331a6b,0xd5f80000000000000,0x0,0x0,0x86c000000000000,0x0,0x2cea00000000000,0x13130a980000000000,0x0,0x244800000055e8000000,0x0,0x5c000000000000000000,0x3,0x0,0x1e614d80000000000590,0x309b,0x42a000000,0x10c1000000000,0xc88800000000000,0x8f00000000004fd00000,0x11b091d4a000000118ab,0x10ba0000000,0xb6000421c0fe000,0x45960000000000000000,0xd00000000002a08001d1,0x4791df0aab2459300057,0x3a800000000000000002,0x1556b43e,0x618000],#[0x163f237000,0x7fb2c0d6206cbf800000,0xc228002084000b5,0x0,0x91a0,0x0,0x0,0x868000000000000000,0x24000000000000000000,0xe55d177db4d5d00003,0x45980000,0x141f1c40f78,0x0,0x0,0x6fc0011ca000000000,0x22000000000035e00000,0x46b800000000000024,0x26b73380000,0x20,0x18fd,0x4ea800,0x78000000000063c00022,0x20,0x0,0x0,0x36240000000002568,0xb8000000000a3e,0x371c000000000000000,0x8e9000000000000000,0xf09c0400000000000000,0x0,0x0],#[0x0,0x627c000000000000,0x2454000000000000000,0x235000000000000000,0x215800000000014940,0x548c896187d8b0f18,0x93e0000000,0x0,0x0,0x6b180005e400,0xe5400000000,0xcff80000000000,0x91600010760000005494,0x0,0x0,0x0,0x0,0x13000000000000000,0x40d0000000c628,0x2360000,0x0,0x0,0x355e35000000,0x0,0x1a800000000000000000,0x2,0xa4c0000000000000,0x1130000000,0x0,0x33b600000000,0xbb40000,0x0],#[0x8000001a730000000000,0x8dc,0xc18000000,0x0,0x0,0x0,0x0,0x0,0x19d8102000,0xdc000f21000271800000,0x1300000000010efb1d03,0x35aa00041c03fc000f,0xd50000,0xa37c0000000000000000,0x6fd,0x192b000000000,0xc000000,0x3d0400000000000,0x395800117a0,0x0,0x40000000001650000000,0xb3c0000008a38a0,0x156000,0x648ac9400000000000,0x110000000000000,0x0,0x0,0x0,0x5c3452bc61709d800000,0xf28a8000000000063,0x22540,0x5760000],#[0x4b200000000000000000,0x34d00000c98000000000,0x0,0xec1c2000c1e800000000,0xce0000003050000cf138,0x56000000013880000008,0x25b00000000000000002,0x3191000d6ec72e1ec,0x20000007818000000000,0x26d74a4ae2000615241,0x76000000000000000,0xb800018235c80000,0x0,0x58300019420000000,0x0,0x259c000000000000,0x2e4e000000000000000,0xca900012b800000000,0xc9800000000000000000,0x1,0x3404000f30006c000,0x0,0x3e0000000000000,0x0,0x159c08b00000,0x0,0x316c0002e40005c48,0x12dc0000000000000,0xc000000000156b000000,0x4d8800266867,0x0,0x0],#[0x6a480000000000,0x0,0x0,0x49673bf5be0001b3800,0x0,0xca00000000,0x5ce000000000323d2ef0,0xc3e8000,0x0,0x0,0x0,0x0,0x88480021e80,0x75e0,0x0,0x0,0x0,0x1df3000000000000000,0x1f800000000000000000,0x99b8000000000c,0x0,0x65f8000000,0x26904f000000,0x623b4ae00,0x288400000000000,0x23000,0x0,0x0,0x2100000000,0x50000000000000000000,0x7b840000000a,0x0],#[0x0,0x4b494c165d0000000,0xa08c0000000000001aa2,0xb00000000000002f7241,0x1a2,0x199b4d600,0x0,0x13100000000000000000,0x233aa2f00068d0000,0x0,0x0,0x443800000000,0x2073cda00000000000,0x15180000,0x0,0x26e00046d0000000093,0x0,0x0,0x685c00000000000,0x0,0x14f20000,0x2b68000000,0x0,0x158e000000000000,0x1b0b000000000000000,0xca630000000000000000,0x0,0x4166ac80000000000,0x24f8000000,0x0,0x4c000000000000000000,0x2a],#[0x195200000055605460,0x90e8,0x46ec0000000000000000,0x9e98b41151e56000000,0x0,0xc0a000000000000000,0x35800000000051f00000,0xb,0x4c9447c00000000020cc,0x2bcb2690000000000000,0x0,0x70000000000000000000,0x55,0x14d00000000000,0x9740000000000,0x241c0000000002a02,0x23ac000000000,0x0,0xd2000000000000000000,0x6b0652d8680003a17c,0x0,0x1d120000000000,0x0,0x3138000000000000000,0xd4000000000206000000,0x4b2400090f00010,0x9b00000000000,0x24900000000000,0x0,0x0,0x0,0xd8c00],#[0x55f00000,0xf72679c0000000,0x22da0000000000,0x22b2000000493d650000,0x645,0x196c82f000000000,0x2902f800000000000000,0xb6000147d00000000008,0x8df071c000000d59c,0x0,0x94c80014ec000000,0x2088000000000000,0x0,0x1e0003dcee5776c80000,0x4,0xb8380000000000000000,0x1c4f581800000091b,0x11ec000000,0x0,0x6b000000000000000000,0x2,0xd4500000000000000,0x0,0x0,0x0,0x0,0xa1800000000000000000,0x8a4ee300000004b80008,0x201a,0x3ae582101000001f0000,0x4752cfc000000000,0xa8400000],#[0xdb800000000000000,0x26180,0x0,0x0,0xe0000000544001ae1000,0x677000437244,0x1a00000000005a600000,0xa200000028,0x45a8f300000000000000,0x1a100000001,0x40000000000001aa6000,0x1870000000000000218,0xb6b36000000000000000,0x63800000037,0x16bfd8800000000,0xd9d000000000000097e8,0x4be00000000003074000,0x0,0x0,0x0,0x0,0x19f20,0xe2c8000,0x4856454000000,0xf9208000001b06000000,0x8cc000000027,0x0,0x207c0,0x0,0x6100000000000000,0x11aa000179bad0000000,0x48000000000000000000],#[0xcd,0x1a38c2d80000,0x132400000000000000,0x0,0x11e5,0x0,0x0,0x0,0x30140,0x0,0x4a18000000000612e288,0x0,0xcee000000,0x1f1f00,0x0,0x24880f60000,0x0,0x0,0x8c08000000000000000,0x3530600076a000000000,0x4e780,0xa1a32d0000ccc0000,0x6ba00000000000000,0x1b2f80c8000000,0x0,0x2b9800,0x0,0x2a240,0x0,0x226a0000000000,0x12d7,0xe2f77e0001c0f6fc800],#[0xad800,0x48000000000000062f80,0x48c00000000000000014,0x2924,0x18920000000000,0x0,0x215c000000000000000,0xb7b09000000,0x4c8800000000000000,0x0,0x27a80000000000000,0xc4785ac000000,0x10000000000000000000,0x107,0x430000000000cacd0500,0x414d43ec,0x8540,0x341a0000000000000,0x173200000014108fb54f,0x6804000000000000000,0x79a98000000240000000,0x9e400109981c87f48,0x71600000000000,0x9098000,0x0,0x0,0x359814b000000000000,0xa40007b88000000c5200,0x9,0x21a00000000,0x80000000000000000000,0xc0cda4e0b6c00160b662],#[0x82d0000c4,0x50ca5855c600000,0xb8983100000000,0x197400000000000000,0x62d4000000026598c,0x6dac00093d8000000000,0xb980006545eb0000bd,0x3064000000000000000,0x50d00,0xbd80000000,0xb8a0,0xcc0000000000000,0x101e000f87,0x110c000000000000,0x79cc00000000,0x0,0x0,0x0,0x0,0x0,0x3082000000000000000,0x0,0xc032a8efd00045b80000,0x6c800000000000,0x80000000000000002054,0xcccbf00000008cf,0x0,0x65300e107500,0x4099c0c0,0x0,0x256c0000000000,0x0],#[0xe9418000000000a5b000,0x68000000000000000198,0x2ba8001f2c0002a,0x0,0x0,0x2a98000,0x1c133a,0x0,0x19c400000,0x17000000000000000000,0x10749,0x42c0000004204,0x9130000000000,0x0,0x359000,0x0,0x0,0x1318,0xa3e80000050000000000,0x311983c8b2814a000e67,0x6cb140006d7000173f9f,0x52,0x43900000,0x0,0x95d17c40000000000000,0x184a,0xc780a54000000122000,0x1cc9aa4000000000000,0x4940000000ac780,0x43900000,0x92600000032b40000000,0x12de0000000000000],#[0x0,0x256b0a1a2b800000,0x0,0x2f80,0x9f900000000000000,0x306a0000000000,0x41e800081a,0x0,0xaf9000000000000,0x287c00081200,0x0,0x0,0x0,0x0,0x112c0004cb800000,0x8c00000005f400000000,0x8d9e338001d,0x0,0xd1878a4,0x0,0x22f0000000000,0x0,0x2c000000000000000000,0x19,0x0,0x0,0x2cd795c000000,0x8000001dfd000000000,0x82c0000000000ab,0x0,0x0,0xa3600000000000000000],#[0x14e39018000334b14,0xd73000000,0x1873000000000000,0x700000000001a8b92f80,0xa,0x0,0x116e218f038000000,0xe0000000000000000,0x20000000000000000000,0x23f0000000000000d3,0x451400000000077140,0x18830,0x9e00012e40000000000,0x1620000000000000000,0x18d000,0x2224000000000048000,0xaa700000,0x55600000046800000,0x2829d9c130,0x788000000,0x64860000000000000000,0x31d00004d5800014,0x185000,0x34180000,0x0,0x0,0x40000000000280000000,0x753,0x11f8000000000000000,0x9f000000000030500000,0xeb60000000000a,0xd610000000a290000],#[0xecc8000000,0x0,0x0,0x90000d548003b2a00000,0x5c800000000000000034,0xd4c1cd0,0x0,0x8058ac40808003046000,0x765ba7c0000002b6,0x40000000000000349200,0xb100000000000000004b,0x33fc0000000000001a,0x41d00000000000000,0x74801a40000000000000,0x471,0x0,0x62b400000000,0x0,0x4af00000000000000,0x274,0x8970000000000894,0x0,0x0,0x65d400000000000,0x61000000000000034ea0,0x46e80000000004,0x55bf152,0x0,0x0,0xceb00000016c100,0xaaa00000,0x0],#[0x11380001da49c0000,0xc80000000000,0xe0001b70000000000019,0x12,0x0,0x81619600000000000000,0x243c0000006,0x18e7a4dc378000,0x1ca2000,0x0,0xcfa22f797c00000,0x0,0x198df0d80000011f80,0x0,0x11690000000000000,0x45e4001725000000,0x0,0xc3f00,0x9bc00000000000000000,0x4,0x159aaf4c4d644c000,0x12a000000021fc000000,0x160fc580000002db,0x0,0x0,0x0,0x203e00000062cc,0xd18e0000000000000000,0x500000000000000002a5,0x2a,0x0,0x1c3300000000000],#[0x17600000000000000000,0x1,0x628000,0x0,0x0,0x202200000008700,0x766a1c76650,0x0,0x181d000747000165c,0x13a2000000000,0x0,0xb000000000000000000,0x340e0000000000000a,0x0,0x6f80000000,0x18400000000000000000,0x0,0xcfeab000000000000000,0x3168002c,0x0,0xae823940000000000b0c,0x2720000000,0x0,0x0,0x18880,0x656c0000,0x102a0007548,0x0,0x10aa070294c000000000,0x26c000000000,0x0,0x4300062e00],#[0x0,0x68480000000000000,0x40000000000002198000,0x6ca,0x230a00,0xd7000000000000003b80,0x51a00011,0x10550000,0x80000000000000000000,0x4aa8000000000cca,0x0,0x0,0x70000000000000000000,0xedff,0x1938000000000ccb0000,0xc0000000000002450000,0x233,0x0,0xae00044f400000019880,0x34ab920aff00004caa,0x237a00024a0,0x2ee0000000000000,0x12d0001002949000,0x187000000000,0x1686000000017e00000,0x36100,0x0,0xd91ac040000000000000,0x848c0000003190000000,0x20000000000000000673,0x9c001a4300000000000c,0xd8f6bfe4a2d0900009],#[0x2c100160,0x1742ba40000000e90,0x3a6000e8200025ca,0x0,0x50002500000000000000,0x543800000000018,0x686c02000000001b00,0x2091f58fb00000000000,0x0,0x4b2c00126e,0x7ca,0x0,0x1c0800000000000,0x186557800000000,0xd8b00000000000000,0x0,0xcb18000000000519,0x0,0xaf1000000000000000,0xef000000000000000000,0xabd0003b4910a0008,0xd8b8000e4495dc558000,0x0,0x17,0xcc000000000000000000,0x57900000000000006b,0x3ec000000000000202c0,0x32c1d761971,0x0,0x30dea3d000,0x50000000000413a67800,0x10ce000f1],#[0xf7000000000000000000,0xb2657b80000000008,0x499000000c,0x356f078,0x48b8000000000000000,0x1266000000000000,0x34000000000000000000,0x14,0x10300000000000000000,0x174429e000a420000000,0x2b4400000097b,0x0,0xc62094000036400000,0x0,0x2aa00000000010d60,0xcb800000000000000000,0xa200000000034f4000,0x4f206cc000022cc5800,0x0,0x0,0x0,0x0,0x64700000000000000000,0x8128000000000000,0x1146f88800000,0x130d00,0x46e149785600000000,0x90000000016992f0,0x16200037c8,0x0,0x311000011b000,0x0],#[0x7cfb2e00000000,0x38aa0000006cac0000,0xb3b0,0x80000000000000000000,0x1e40000aaa,0x3828001e6200044e400,0x9c000090800000000000,0x20,0x0,0x1dec0000000,0x8f0000000,0x30000000000000c9d000,0x88100000001c,0x0,0x4d80000000000002b0e0,0x668c000000aee8,0x6bb8000000,0x1814000,0x1ae0990800000,0x6ae717000000000000,0x0,0x0,0x0,0xad40000000000000,0x411c000000000000,0x88000000c8800000018b,0x61,0xa10381ec80004959b7a0,0x2e5bc050002,0x67dc0000000000000290,0x0,0xb800000066e956000000],#[0x155b000172000000061,0x77480,0x113389500000000000,0xa9c00060ac,0x3b22000,0x0,0x0,0x24320129b000000,0x0,0x1dcb96a0000,0x80000000000000000000,0x563d6c,0x0,0xba000000000000000000,0x11cc00017580011,0x1da24e00000000000000,0xc1b0000000,0x62e0000000000,0x45700014c4000000000,0x834800120e00,0x131577f00,0x394600000000000000,0x14000000013840bb0000,0x15c8000000,0xc00000040bc000000000,0x34,0x0,0x1c9600000000,0x0,0x0,0x0,0x630000000],#[0x8e800263a00,0x91180,0x8cc00000000000000000,0xb5a0,0x0,0x27d0000000000000000,0xb6d800000,0x6400000012980008f900,0x22,0x0,0x6b3800000096b0000,0x0,0xa39800,0x0,0x84000000000000000000,0x39780000010,0x0,0x8fd8000000,0x6c000000,0x0,0x22b000000000000,0x60000000000000000000,0xac400000000000000009,0x625,0x0,0x146aaf1ac0000000000,0x3c000000000000000000,0x4a,0x109200000012480000,0x0,0x80000000000000000000,0xc0100000009e0aa0],#[0x62b139000000,0x1afa00,0x26213f8000af500000,0x0,0x0,0x2774000000,0x13f0000000000000,0x0,0xa0e00011dc00000000,0x0,0x0,0x857c714000,0x95f000,0x0,0x688000000000009e00,0x404b66c00000000000,0x0,0x0,0x80000000000000001e84,0x49b55d80000f4371,0x10a600029dc63600,0xac0007b5400000000000,0x69600006,0x0,0xae00000000000000000,0x16f8000000000000,0xc20322318db000000000,0x23da00078,0x7ac1b80004b500000000,0x29c16500000000000000,0x7950001,0xc0000000000000000000],#[0x4aa0000000000329,0x166a00069145f600,0xe6000000192900000,0xa740000000002a400000,0x20100000000004,0x8370000000000,0x2fd0000000000000,0x0,0x0,0x332200000000000,0x0,0x0,0x0,0x90002ac8000000000000,0x1c6,0xb2000000000,0x10c60000003a0a0,0x0,0x2632,0x0,0x8000000000000000000,0x1089000041727e00093,0x559c0,0x0,0xc8416380000000000000,0x3178afe0ab0003604000,0xa3f0a14000000000000,0x0,0x0,0x0,0xe48000001ce00000,0x19fc]]
set_option maxRecDepth 16000 in
def g254D10 := limbs80 #[#[0x54142505404c52148110,0xdbd65591625856054951,0xffffbfbfbf7f7f7fafbf,0x84c00964c259283741,0xd61075441d2108580215,0x773015cc0772015c81,0x5d80775015d416640559,0x16588595218580477601,0x5271dc5e160715d84575,0xd16575991d56471dc9d1,0xca8d62a1dc68776715d9,0x7584877021dd68d65a1d,0x3215cc99622654899322,0x775215d4966425590877,0x4dd5131dc0c776215d88,0x5d4d66435590c7723758,0x51dcd4776315d8c77531,0x7287586077081dd94775,0x16648559207738454e07,0xcac770b1dda057684596,0x1dd6cd65b1dcecd63b1d,0x495592596291dc647709,0x770c1dda457694596566,0x74775d1dc74775c1dc70,0xdcb8771e1dc39775d5dc,0x95c8256209548253201,0x750959425730958c2553,0x6561195446531195d825,0x95256149545253149594,0x95c5e561794c5e521795,0x1a9486a576795c9e5627,0x552a9dc6a571a9546a53],#[0xa775a95d6a772a95caa,0x594a5732958ca553295c,0x39508e570395d8a57529,0x6439550e57239588e552,0x6576395d4e565395d0e5,0xa25708959565635954d,0x95ce2563895ca2562895,0x2b95c2e576895d225648,0x554b95cee572b954ae54,0x6657099595a575b95d2e,0x5d72571c95c32576995c,0xe9dc7a571e9dc3a570e9,0x9dd3a574e9dcba572,0x36015e08502b00e804a,0xe1e90d986502c8138085,0x80b30538278123089c41,0xd83c51ca0d8867830f17,0x63128c8fc45921d90587,0xb445812af14cca0c4e82,0x3459980c7260e2f3171c,0x8f087603959c28dd26c3,0x4449218906c80b3ed9ed,0xc539a99b4b024c51e68c,0x3566aa7d4cca3a50a27,0x2d7bebb15c42d6564eb,0xd19675b30d940c6a61eb,0x3859bccdba6c7b589a70,0x8ee97633aa1cfee65724,0xf3f85f50f7f7a93cbde1,0x6710386bc2aa11105580,0x21c8363a719d8bcc5522,0x6a53179784b165372719],#[0xa3fd1868694029e2ce3a,0x2adb54ca94d4069af49e,0x3b2cd8bec1b5ecae3567,0x46ed1736b82db66d6368,0xc6c4b619307b809be75e,0x6af31f973cabe49b1f58,0xab7d47699b47da02ceb6,0xef6f73db72da56c775ed,0xdce2e5bf22b8c9c33e01,0x6f77bb71d8feb0f4efa1,0x27ee2f5dfa2bcb9e35f0,0xd0b80c0c050d82c1e13e,0x8783610246140c128420,0xd0703e05154242a1382,0x60c0d04e88c34011281,0x4074208872382380c4b,0x5c64214003a040981821,0x20c43b1a15880840d1b0,0xf130d4083d0a45400168,0xe954e0dc92442042a249,0xa311c118093092008310,0xf9269b88258671e45a7,0x9c91e168c8d864600b17,0x493e076261ee8288e37,0x13e616200248fca1f5c9,0xa1c67d90d257f0300009,0x40841247e381005049df,0x69190ea4f681452e7f68,0x144fd6b062192099a748,0xf0c248d4d944c7fdcc5c,0xca8e0a0ffb9bc34682cd,0x5b20a0ff7bb8cc20aeff],#[0xf0af164937fe3a89afee,0x388b24a1fcd0a491c79,0x242fe75cd0a49277dfd,0x2481eb0ba941227eed00,0x4111336d38e48d3b05c7,0x4fec00523fdf692460fe,0x4abfd8009cdef600292,0x63f4cf95a0553a5961e5,0x40293fea20142ebe8724,0x4972048d354348d53ff4,0x1598246e315d7b048d3f,0x33609aa7c465081257d5,0x231ff4735850271aad01,0xda609bbdf0c646dfe8a3,0x10b6ff1d4b0a16b3db94,0x937f4672428a7a7e557c,0xeebda32092bf9fb36520,0x8ec898491afe65810491,0x19217ae3b78f4649def9,0xc1f5b609209b3e7ede3d,0x413430ee25686346feb,0x98e7948cd3be72639168,0x56cfada32a11f3da3060,0xcf0b8e00488ab579f91d,0x580933f1fbc01c0004b9,0xbfdf55e52482541f31de,0xe3dbe1c24923af2b208e,0x3e000a8bedd68811346f,0x90617f81f04161fcb,0x405f3b5f2c0094be7e38,0xf9fb24904a1fef3ca202,0xf3a50054bfd96411c7f1],#[0xae39232fd7e318009167,0x967ca02a1eb5862a1230,0xd222678fdf90444cf5ff,0x4b5cfa4b84804a0dbfa,0xb12dbf2809f79dc49b48,0x7e1409e75c09750907e3,0x1b21ff59230cb579f462,0x4ac87fd648d94fe235,0x1360e8e780092b1b0fb8,0x9f9083266f840695cc60,0xffa81ac49224b0bf8fd2,0xb9b4d1d7f1eb04509250,0x61920933fae30c90495c,0xd052bfd68442a093bf5c,0xc764145f6c38e0a6ee51,0x5496395c8fe4ce1a553f,0xefd7869254eeb0a3f93d,0x8733ad7c4fe924903e4c,0x133865d29a1cce1974a6,0xc96dfc488899bb5fae09,0x55a1504d1ff1fc891a21,0xffd98b87b002ddf3f410,0x924a5ffff0b030108259,0x8ff3d84fc9236be74b22,0x1504c5c621a8d7fb0013,0x1ac77718059bff590a98,0x9ecfe80e1456be281c16,0x987f8c73439245cfc358,0x9ea6ff4402a8ffc02189,0x56090b97369a39ffd540,0xc69039fa1958246e7e86,0xa40fd21958244af8d682],#[0xf086e828b348fe33926e,0xfa19b75e06856904aa,0xe1f78b6941d85827776f,0xab034aef16f92954204,0x192c3c6c99c3347e76a2,0xfc6094598685c74e2a9d,0xd09449c3ffbcd14904ae,0xac8b58ff7168649cbfd6,0x93df18ac9df18ac9df18,0x2f2e41b18675c4728da0,0x1a849bff3bbed63e202e,0x2b448d17fc79047dd924,0xffac738b94c249997fad,0x3e2540824b70e12ab661,0xd8be42675f05d6d0481e,0x53bd75934d185004e0cf,0xbc7fb9ab20937b69d7d8,0xe1263d1dbdfa026684d1,0x44444cc3c7c481904953,0x92348ef7a1586268affe,0x39246e24e90091b1eba5,0x120ff344c3852bf95f34,0x45e5a77be402bdc41d60,0xa03f787ac14ac6ecc682,0xb192efd02def8b261881,0x6d17f249484f71509174,0x21b37e8abfcc]]
set_option maxRecDepth 16000 in
def g254H10 := limbs80 #[#[0xd0002140201020419,0x1022407391a04090200,0x331000633000c0000,0x82f1002210305030114,0x300c0201000300000649,0x20e000103281f000000,0x2291e01090507060214,0x26020a0d6700000f0e02,0x2046a0b0c1100061403,0x100021a010101190c,0xa1e440001040006001c,0x203001b3c0507152f01,0x130025020108251e0103,0x3060201030508060203,0x4090400012800493f03,0xb000b00352304100014,0x4040c9b033506030b04,0xe15040f0602050e087e,0x82a0c5b090e080d0607,0x3000401040002000d01,0xd011f0e002603010021,0x61f2d141a17002a0e0d,0x10b462001209482b5e51,0xd0b240b0049020a04b8,0x1925055c061721000015,0x44286621566034d0028,0x131a090517093d500502,0x36e84400025c1155027a,0x46c00000004592f8e59d,0x29b61a895d03c018,0xc3dd25554280011298b0,0x96fea8130086d6ecf54],#[0xc244400c00000ac00000,0x7fd0588f610b89847cac,0xa24001c12d938003625a,0x30988c5b10549a3ab372,0x80023a25d7000124ea0a,0x260800118f112,0xb8001ad40bfd37aa3c00,0x94daccc06aaa28d,0x3c443b280a9000000000,0x111d8d6801633f2931,0x881800201c18c0000000,0xb247226b740000000aca,0xe679c5949d0000817b76,0x2000000010d2885b6532,0x103200000001,0x76219a6d3d64000245c0,0x2ce00000002339fa914e,0x4540001aae0000000d4c,0x504543a000000,0x880021b000000036b400,0x2eaab4e380d8001593c0,0xb140fc13200000063ed3,0x1603484713b9c0000,0x3828cc6322000eb1397c,0x22dc23e95886400016a7,0xf0000808001a81cdf000,0x8c0000000492bbede716,0x191a0cc35cc,0x5e3e7f00040235fa0,0xbc0ad7aa0001dc79710,0x50344b29470c380023e5,0x2000c86ac745fd93091c],#[0xd800236111e00000031b,0x3fe460000000000000d1,0x116c6c00000009706565,0x22a04400000000000004,0xc260000170000d358000,0x13320000000000001689,0x66d864100002c100003d,0x43db6eacf8f144001d2,0x3e44140000000002c,0xa41c804da2701480000,0x86c87e0adf5685cce063,0xa4d43e8eccc9fa0b9217,0x9ea48af0001d0be31274,0x5c6841b826150aeaf237,0x3f4b8f79589b497f234e,0xf80000a021fc14e8cac6,0x2c4848001a3a2704,0x5d592bcf98000,0xc001c6b96c92484c5a71,0x444d00035a5ac4ca7a9d,0xf6e80030c318,0x2f2ef2572b28696d3980,0xa782b72b38a28000113a,0xdcb8e080000000000006,0xa30c000d56000000208b,0xbe4ec2f45b33d800016b,0x27a41580e84c18002da,0x1a758ee000000000000,0x57f48f27a26353c80000,0x5142138a880034019a44,0xd0de6682fd00bc5765a9,0x91e6a8b566e09b57b114],#[0x1000174400046c02c299,0xbd4152fb325e9940005c,0x127202636200057a07,0x28da00000052cbbd20,0xf000002863d8d1d60005,0x1c0c824cc5a375522,0xae098585e30c6000c7c,0xc7c5e036aba000513f9e,0xd811717e0ab4370128d4,0x3a89c8db8077cc4b47ac,0x4b5807000023951923c0,0x528804f5a71a6a70d825,0xa166887f29f1a1d38f0e,0xa66c29069cf300437ecc,0x6c83614d0a96195c389d,0x5e05384051e00d583c74,0x77fcd18bd302b5fce5e2,0x5c4d92d8d90849e6d4c8,0xc154bee0fc8fc25f278,0x78d228a83a736c9b343a,0x8b38f0970feb1c709122,0x39198e6cc89ebbf97ad8,0x60a7652000c7d683c2,0x4a6aa349f000002e0180,0x8dec223bb830f416840,0xb08390c86ba5f4b241a2,0x3000211b1fe0b990913a,0xe14fc142000000218f2f,0x82701a013a87d552d0,0x1482c10cc914500,0x40700011cf0000,0x80000009460004918000],#[0x34e35000000099ed18,0x3b2cd0a89eb0a76a3400,0x1c10650266962b230c42,0x2078d00e22aa00000024,0x19887f00ae72a9da9c65,0xc83b3c54560000002b92,0x2e584b7b100484000000,0x8a4c55c839b0e904638,0x532e9a1613d800000000,0x6a86280018b4000f2a34,0xbc80ae9e0c6377200000,0xa4a8d5c5c400000025ce,0xabe0529dc62d533b0001,0x615d54aa409078296c0e,0xa42ca2f2e9b2c28950c2,0x890498d9433c001a8267,0x6fc5b74c80006e500011,0xd15f20898cb755980008,0x4c568e52aa0008ce8001,0xa48a88c56880001b4000,0x304b44ec000129e8e03a,0xa813c000971e7541626e,0x47,0x5979544dc0000,0x9816f000000000008c40,0xa43f1a0000c1c8ac9816,0x4000f4a4b2f9c06330c9,0x549b3dd3c81a8fb7985f,0xa52d6121ac6a8a000040,0x99b317644ede4ab7834a,0xc4e85dc5680011ca9c88,0x56aa22158f23f873fc52],#[0x80d218dc4fb9fb2ffa34,0x2060442a6540ee90ce0e,0xdb8559f6361838635ce1,0x2a6bd84962201fe44584,0x9d035249dd6e4ad66269,0x9bf0e70000d4a32f0b22,0x64494b744c50e41451e3,0x3996069a2110552a9000,0x8287d0c51fdd63069d41,0x589f5e5ea6832e091111,0x5d0068136a060673c3e5,0x248c46d33c46a2d08010,0xd1ae63a0f7a24d8b3198,0xa50114ca12c7934ed30a,0xe8ac707511b62dcebc16,0x1d3a0e52816b640001ad,0x8f000199c0011e341ed9,0x1ad4b600000005390,0x41ad8ccbb83280009678,0x957c0012eb1490bb4001,0x4e2e8022a10338083102,0x7274c00015fd5d8001c6,0x68000d352b24000ac254,0x3300020c10ed590bc423,0x3c42e5216c0fa5d89f88,0xf9165993812d4029c949,0xc0000000004b163cb201,0x6c326923a42716af3e3d,0x6cbc61390006b8757e32,0xa843f6c0c21000000001,0xc541d793a00000023f39,0x82508dc543e60a1cd],#[0x23b14401724d63b925cc,0xedf54415c18000a2aef1,0xddc373bc2888e6000301,0xcc0f5cbb80012ea1ba36,0x189bdc0011bd000123f1,0xc0fdc0a09b756c461aa0,0xc106b9e99a985943690a,0x5b46561119815800109c,0x600042efcf00008406c5,0x38184000000000388a2f,0xa5ca1e24e0a10f207efb,0x27b30d498000741c0008,0xb74a561c12902afee49,0x22a20478769780000000,0x2e8403d64d380a2ff98e,0x26207820ab855c852f2d,0x93879583b080ba792d92,0xfbc2f860c872116695d4,0x35f2f793ee7092c3967c,0x6f428b2a726e94d60ed,0x3640524851f6e9086a60,0x5871f809122920b548b4,0xddbb65a124cc8500b852,0xe2582205abac9546dfc0,0x5ce3b217655b4241deb0,0xb5b4042a43a5ae9cf3c,0x5a5d65167c57407873b6,0x1a5699640966286cd53e,0xae0093a98a400069a000,0x1b17528000285d64dc2,0x97bb889ac000906c6480,0x9740000ff800c0014e20],#[0xb460053c199c57927c7c,0x157c80d34ea0c839b010,0x814bd7480709630bd8b6,0xe0b285c000df,0x670000a99a0c13255380,0x93245b8d400fe937be90,0x88a161e2a94bb59798f4,0x81b92d60c90cda68cb38,0x749c6819581b8b8db813,0xfac40259a1ecda800038,0xd8d15197161caa012ec,0xf0003ba1283d7acaa2d,0x580287000610015705f8,0x50232d1828b4d96893e,0xf5b42b0a0ce49e83e000,0xd372e48b14294400023b,0x260500008800002b854a,0xa0800394b5c3187fc,0x4980669384e499e74b00,0x8caa15d990001adbb984,0xf8891eca69cf4680f91a,0xd1bb6730be6373b02523,0xdd7de4f50b6839948210,0x9f2232580002c37e57cf,0x58b58c58940]]
def g254D11 := limbs80 #[#[0xa8540a4144132164ffef,0x542ac3546a0d31a43582,0x320c802b2d64aa958aa9,0x53087a3516c9f4119c9a,0x818583f07335b8ab452a,0x5040180098208068486,0x15131a0a101812020007,0xf7d8060c1f1c0b1e1b03,0x1efe00eeec9026ec804c,0x5f84043ebc8824f98013,0x2b4073fd965097de3902,0x9af9282052ffc96609,0xf61200a6f9250829bfe4,0xd4a08698073ff8904c7]]
def g254H11 := limbs80 #[#[0x40058002503172204a83,0x40014082165c0980,0xc1810c00309000028104,0x8d383c002261c191060,0x4065000200404810612,0xcd800c92002550410040,0x397000003d40000004d1,0x128400000a1e00019,0x5e000007190008f40000,0x413e800966000002a80,0x34f3468d78d800633cf2,0xe800000868000020be00,0x2d00024115e8e84b03b0,0x16b2c438c6044e0012da,0xd9079488c33308d27a0b,0x13e63a70ea4d90d77af,0xd6963443170000006f60,0x42429d21400281001915,0xace75bab38000010f000,0xe90004b20010500022,0x98eacaa9c6a0000001f0,0x8cf60c2fa574006a4001,0xdc0003463736a5d,0xa621a4d726a4a8edcb40,0x128ab0000ee399e286,0xe0000000089c0000069c,0x58000700000005605408,0x1d040000823f07a1321,0x5452c8962a8e96b60101,0xfe54ab40968f96c0ef04,0x138340001c00128c84ea,0xd88002b9086a255a6484],#[0x85000000097001,0x106c0003056000,0x44bd3e0000,0xca8103c000122000000,0x9ed2ce6a06cc001a4000,0x141664d4aa180041550,0x223a50006180008be8e0,0xe9500087926257ce88fe,0x42625ff4062607356f36,0x15c84d49b0011740069,0x85e888000005a7497890,0x1160000010d0000000e4,0x6834a6c171700000000,0x4200d9b1056000000000,0x91a0011f398c631bf97c,0x3f88a41f968002ab,0x2754a384f2f00000,0x4c0004039a55700080e0,0x2460000000000000018b,0x116e0150c5a00b200000,0x11ae20b00093a0012946,0x5b753a220010440cb745,0x4000004ee00043c55471,0x8f799a8706a65c0a]]
def g254D12 (j : Nat) := if j=0 then 0x305080c101003ff else 0
def g254H12 := limbs80 #[#[0x18a000000140000012,0x109869d4400019,0xb12000082559800000e0,0x1d24e560000000000009,0xa20001841fa10c000,0x1800000000001160]]
def g254L : Nat → Packing
  | 6 => (29,6,7,1441814,85,8,1030,g254D6)
  | 7 => (294,5,7,6357187,120,13,1203,g254D7)
  | 8 => (824,4,7,8388935,121,15,1353,g254D8)
  | 9 => (820,3,7,3276944,104,16,1229,g254D9)
  | 10 => (186,2,7,655375,68,13,1128,g254D10)
  | 11 => (18,1,7,131073,16,9,1054,g254D11)
  | 12 => (1,0,7,0,0,0,0,g254D12)
  | _ => emptyPacking
def g254I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 9 47 6 8 5 1 g254H7
  | 8 => lookupShort 94 1399 4 12 9 1 g254H8
  | 9 => lookupShort 276 5647 3 13 10 1 g254H9
  | 10 => lookupShort 274 1361 8 13 10 1 g254H10
  | 11 => lookupShort 61 367 7 11 8 1 g254H11
  | 12 => lookupShort 5 59 1 8 5 1 g254H12
  | _ => fun _ => none
def g254 : Forest := ⟨254,12,fun i => g254Y[i]?.getD (0,0),g254C,g254A,g254L,g254I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P6_0 : block g254 6 0 29=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B6 : block g254 6 0 29=true := g254P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P7_0 : block g254 7 0 18=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P7_18 : block g254 7 18 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P7_114 : block g254 7 114 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P7_210 : block g254 7 210 84=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B7 : block g254 7 0 294=true := (@block_merge g254 7 0 114 180 (@block_merge g254 7 0 18 96 g254P7_0 g254P7_18) (@block_merge g254 7 114 96 84 g254P7_114 g254P7_210))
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
theorem g254P8_338 : block g254 8 338 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_434 : block g254 8 434 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_530 : block g254 8 530 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_626 : block g254 8 626 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_722 : block g254 8 722 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P8_818 : block g254 8 818 6=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B8 : block g254 8 0 824=true := (@block_merge g254 8 0 434 390 (@block_merge g254 8 0 172 262 (@block_merge g254 8 0 76 96 g254P8_0 g254P8_76) (@block_merge g254 8 172 96 166 g254P8_172 (@block_merge g254 8 268 70 96 g254P8_268 g254P8_338))) (@block_merge g254 8 434 192 198 (@block_merge g254 8 434 96 96 g254P8_434 g254P8_530) (@block_merge g254 8 626 96 102 g254P8_626 (@block_merge g254 8 722 96 6 g254P8_722 g254P8_818))))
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
theorem g254P9_765 : block g254 9 765 55=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B9 : block g254 9 0 820=true := (@block_merge g254 9 0 395 425 (@block_merge g254 9 0 107 288 (@block_merge g254 9 0 11 96 g254P9_0 g254P9_11) (@block_merge g254 9 107 96 192 g254P9_107 (@block_merge g254 9 203 96 96 g254P9_203 g254P9_299))) (@block_merge g254 9 395 242 183 (@block_merge g254 9 395 50 192 g254P9_395 (@block_merge g254 9 445 96 96 g254P9_445 g254P9_541)) (@block_merge g254 9 637 96 87 g254P9_637 (@block_merge g254 9 733 32 55 g254P9_733 g254P9_765))))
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
def g255C : List ColumnInfo := [(1,0,254,0,13),(32,0,223,0,13),(2,0,253,0,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(64,0,191,0,12),(128,0,127,0,12),(10,0,245,0,11),(34,0,221,0,11),(40,0,215,0,11),(96,0,159,0,11),(0,8,85,162,10),(0,32,212,11,10),(36,0,219,0,10),(48,0,207,0,10),(130,0,125,0,10),(160,0,95,0,10),(192,0,63,0,10),(2,32,212,9,9),(6,0,249,0,9),(8,32,212,3,9),(12,0,243,0,9),(18,0,237,0,9),(20,0,235,0,9),(24,0,231,0,9),(66,0,189,0,9),(68,0,187,0,9),(72,0,183,0,9),(80,0,175,0,9),(128,8,85,34,9),(132,0,123,0,9),(136,0,119,0,9),(144,0,111,0,9),(0,2,21,232,8),(0,4,42,209,8),(0,16,42,197,8),(100,0,155,0,8),(168,0,87,0,8),(4,8,81,162,7),(4,16,42,193,7),(4,32,208,11,7),(16,4,42,193,7),(16,8,69,162,7),(16,32,196,11,7),(52,0,203,0,7),(64,2,21,168,7),(64,4,42,145,7),(64,8,21,162,7),(64,16,42,133,7),(64,32,148,11,7),(128,2,21,104,7),(128,4,42,81,7),(128,16,42,69,7),(134,0,121,0,7),(146,0,109,0,7),(162,0,85,0,7),(162,8,85,0,7),(164,0,91,0,7),(176,0,79,0,7),(194,0,61,0,7),(196,0,59,0,7),(200,0,55,0,7),(208,0,47,0,7),(22,0,233,0,6),(28,0,227,0,6),(68,16,42,129,6),(70,0,185,0,6),(80,4,42,129,6),(82,0,173,0,6),(84,0,171,0,6),(132,16,42,65,6),(144,4,42,65,6),(148,0,107,0,6),(192,2,21,40,6),(192,4,42,17,6),(196,16,42,1,5),(208,4,42,1,5),(212,0,43,0,5)]
def g255A : List (List Nat) := [[],[66]]
def g255D8 := limbs80 #[#[0xbe095d584591625c521,0x542be0fc36c575591625,0x7550aa57f1d86e8d915d,0x15d542ad5fc761ba3645,0x5d58458ba57f1d86e8d9,0x7e33cf600d55f97ecda1,0x1cc33843f01e0826450f,0xfc00d41490bf40dc26e9,0xc007c069c4f417c07b87,0xc130383f0307b04409f,0x7c]]
set_option maxRecDepth 16000 in
def g255D9 := limbs80 #[#[0x5d162505215916250521,0x5d172505215d96250521,0x61976505215d97250521,0x61172585215d17258521,0xe517258521e117258521,0x61d76585215d97458521,0x5db94585215db8458521,0x61164589215d16458921,0x5d97458921e1d6458921,0x61d76589216117458921,0x66175591215db8458921,0x611625c521591625c521,0x5d5645c521e11625c521,0x619755c5215d9645c521,0x619765c521e19755c521,0x5d7845c5215d5845c521,0x5d1645c9215db845c521,0x611745c9215d9645c921,0x619765c921e19745c921,0xe19745c9325db845c921,0xe19755cd325db845c932,0x5d564589425d7845cd32,0xe1d645894261d6458942,0x68575589425917358942,0x619745c94261d7658942,0x619765c942e19745c942,0x619915d542e9d865d542,0x619935d542e8d915d542,0x5d162e054259162e0542,0x5d172e05425d962e0542,0x65975e05425d972e0542,0x693825c561e91825c561],#[0x68b845c961e91825c961,0x6857559162687945c961,0x593915c962687845c962,0x687945c962693915c962,0x685756116268b915d162,0x5d172e056268d7561162,0x65174e056265172e0562,0x68575e11625d594e0562,0x591625097165173e0963,0xe5975509716597550971,0x68b9458d726879458971,0x6caf63db1dd5768bf25f,0x7bafdb5ed5766bb2fd97,0x7727b93bc2fdf5efa779,0x6bd2ee95f47ba3bcd5e5,0xda76bbb3dd9deb5f557a,0xc57e1ef0ef85fbd7dd4e,0xf8afabfd39e95f2af8d7,0x7ea9f45f9a7cbfe59f1c,0x2ea03f17f89f94fc67e1,0x1f69c061c380c18701a,0x61c13cd381cd7602ff4e,0x1ddc303b98607432e0ab,0xcb85a196095b0c11ee98,0x9ad76115aec1ee610346,0x871aab4e3156a0550bb0,0xf92ea5b0610b09da0b8d,0xec62c5d4c56bb17b1752,0xd7e98f2ad41a5da8335a,0xd0e0dda1b55a640bb4c7,0x92dc0e9d971c27687466,0xb8f9b971f332e3ef5d47],#[0x95972552ec4896d0813d,0x8421f684d469ca28d411,0x476c8e5e591a8d42261a,0xe543ed12a8d32621b448,0x45da0aabb3f5d757e0f6,0x6983dc52c575a28aed09,0xda274576a892eb5026c,0xb815b452b34ca9469941,0x7a770cb4ee2665dc5eba,0x77132ee9869dcd4bb396,0xf6ef62659e31d33b9596,0xc096c5693d8acc5755c0,0xec5990d8b223b1621f62,0x6c4bb4c9594960362d03,0xbb464da48a7f4f3a15da,0x541769082ed1d45da220,0x767ceaeafa45d6820bb5,0xfab66af56c55b6bb4071,0x6ed5ae19b34c33637b35,0x8aece799d9c31fb76e3f,0xddbdbdbb52fb76b030cd,0x53cbc93bb3936f6edcbe,0xdc12e06302000029e5e5,0x9c0ba053025010807002,0xa704de24f11208003a21,0x3bf1c28d4c65e2fe1648,0x933895648622d10787d8,0x65d12d415f0a90524278,0x21bb4d5867f32f98dcc1,0x227ee3db9e38ed074839,0x83a39d18689c43721210,0x43c9ec4e226352be92d4],#[0x5ab2c7d5d0ab653b2931,0x590cc4f60e2fa5762b83,0xd6cf35cda86d14678b30,0xe1d94e91727b871be2dc,0x27edbe9defaf4f790bb,0x4da1f30bd84ac18206b0,0x26d919c7fa3931998b74,0x4f4e73135f9964bca543,0xb4f6a65d25a8b94229ff,0x7e02b4b57baa2d4bea2,0xa24ba23617c0fc23823e,0x63a1584888d24ae1464,0x1fc1780de1ae19841e22,0x888806d0500ab62184de,0x5285f237a0e86e850a4,0x47619a4508807c05e46e,0x60a386cc7406360d45f2,0xb8a8705046de05e4627,0x5c853042a4684206847c,0x7a1b06cc4108d86d06e4,0x61d24224146d0d2c2164,0x850a9299c60057226627,0xe84e0bb40f06947c0ce2,0x87d07d87e615c4ee1f04,0x588588d5c4427f604c6a,0x1449851060c840f30310,0x43386301b414e3608ae2,0x27610237876235c75c6c,0xb8690bc08647c07606c2,0x840c7e8688698680bd88,0x19e140464a8e178400d8,0xc8bc01c0500c48d32180],#[0xa15c4320c46806b44f07,0x4d44f445441c2000621a,0x5a4f056832854c71464c,0x81680c4d687686324e47,0x7c1886c024488493076,0x270284a4248a292a4ee,0x4946906824545742207,0x28e99491074e2588ce44,0x48d24483063781ba1ce,0x1ae63469ae122452e646,0xab8011bbfc00220904c8,0x4008ddff97074000d1bf,0xfa8011c4def5c0091bdd,0xbfe8001977ba80119571,0x3fd740019b7e38a8011f,0xe80034027ffe0e8001a0,0x80019fbfe800194ba74b,0xf00010c1f9f004f1fee2,0x3433f81800021800b7,0xfd206000087cf87fd860,0xf9a400010f3fa08008fa,0xce15ff6f98100034829,0x13f26e00021c3fb68400,0x20676fcbe2d1acc206a0,0xa08fbff1200460af871c,0x42043dff61c0271dacc,0x881a67f410011c9f8818,0xe38776d0819e3826dc40,0x2ea58910348ff3e10011,0x8008edc0bef240cedfc7,0xe10010d9c6400cbbfef8,0x7f1d20df142501acdf5e],#[0x20021023877cb6100353,0xf3ff2011afb87809edfe,0xfcfa50094aff60800855,0x91003407f2240655bf5b,0x86cfd988019bbfe9e59,0x81fc88801985f751880,0x9008d7dc3c04feff1001,0x10c05fe8d9100342f9ff,0xd02bc00404443fcc6100,0xa400021c7c3d57411d1e,0x19a9fec1080086a7f49,0x8fc39b4ff406a6e1ff18,0xc02231fcd23488087000,0x442172a011000035ff46,0x10010d97f8af38048e7c,0xebb05ec88400446be3e6,0xbbc1021f5c14d1c82043,0x9e7ea05ac728110007d3,0x74003423f1961ae20008,0xa0019ebe74003337debe,0xcddfb92fd000d01e1fe8,0x5f85fec404808ff8f000,0x3876940033c7b7400330,0x7e660d50fb792823021d,0xc939a40044000037ff95,0x8019ebf927ea006702be,0xcf3ff9a59602457e19a,0xf1fc3350033d7f24fd40,0x79f000cc087f9a8a1810,0x4297b74c348006828,0x3001affc003021dde8fd,0xbdaa11c0044f7e795803],#[0x8b7e082fd30c0044bbfc,0xa500085c7e3961618008,0x9043f3ff500c004313ff,0xc30d13440870015f168f,0x4393e2fa4d20001102f,0x13e9f6c83683dfe73c40,0x14f9b808800004ffc02,0xd35e1919704c1a00ef8,0x12e28220001bc013c3e,0x656f85122c0ce8f90d8,0x1fa60b41c0c088cf8536,0xf4887073f881683c0221,0x302ac09b914acf9008ed,0x3f30705ced441e1dd81a,0x9c86114b4f8104f07044,0xf7e451e5e]]
def g255H9 (j : Nat) := if j=0 then 0x1200000d2004004c00 else 0
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x505215c9414856250521,0x48586505215d94148575,0xe1d41487865052161d41,0x585215d1614857258521,0x48587585216116148576,0xe1161485975852165161,0x58521e51614878758521,0x48574589215916248797,0x61d6248584589215d962,0x58921e11624859458921,0x48575591215d16448787,0x6616448587591215d964,0x59121e1d644869859121,0x485625c521e616448797,0x5d971485755c52159171,0x5c52161971485845c521,0x485645c921e197148784,0x61172485765c9215d172,0x5c92165172485865c921,0x485765d121e197248784,0xa6174485985d12161974,0x5d121e5974487865d121,0x487865d5216197548798,0x66176485875d92161976,0x611215d9844857561121,0x485966112161d8448586,0xe5d84487966112165d84,0x61921651864858761921,0x4859461d21e5d8648794,0x5d7844879661d21e5187,0xe192165b8448576e1121,0x4c996e1d216538748594],#[0x661644c987591325d164,0x5c932591724ca9859132,0x4cb865c932e11724c974,0xe11734c9755cd3259173,0x5cd32e51734cb865cd32,0x4cb865d132a61744cb96,0xe59874cb9461d32e1975,0xe11325db844c975e1132,0x4c994e193265f844c996,0x5cd62509645894265f86,0x589425d5625097458942,0x509875894260d6250976,0xe1d62509935894264562,0x58d425d9635097358d42,0x509635c942e616350998,0x60d72509765c9425d172,0x5c94264572509865c942,0x509755cd42e197250993,0xe5973509985cd4260d73,0x5d5426197550b985cd42,0x509965d54264d7550991,0x61d76509865d942e1975,0x6054258981509985d942,0x50987605426198150972,0x61d865098760d4261983,0x6194264d865099161942,0x5099361d42e5d8650b91,0x58b8150b9661d42e4587,0xe05425d78150972e0542,0x50997e054265b8150976,0x6478750997e194264786,0x509615c94258596e1d42],#[0x585985096165d4258576,0xe5d425878750961a6142,0x5c561509715879850961,0x585765c961e097158582,0x64572585845c96160972,0x5c96166172585945c961,0x587945c961e117258698,0x61d825857660961e6172,0x61d61649875879460961,0x58992e1d616538258792,0x5d172589645c9625d564,0x5c96261172589835c962,0x589945c96264d7258991,0xe517258b915c962e1172,0x5cd6260d73589645cd62,0x58b845cd626617358984,0x6117458b985cd62e5173,0x5d16266174589925d162,0x58b935d162e457458a98,0x66175589915d562e6174,0x605625c9815896460562,0x5896460d6261d8158976,0x5d5845898760d625d983,0x61d6261d845897661162,0x58b9161d626518758993,0x5d38158972e0562e5187,0xe11625d78458994e0562,0x58d94e1d626478758991,0x5cf8258f9261d63e4973,0x50971589425c594e0963,0x5c591509715d9425c575,0x591625c7965097165942],#[0x58971651625c59158971,0x5cb8458d72611635cb94,0x5d1835cb9858d72e5163,0xe05725d9845c97660d72,0x5c991e1172653835c994,0x64b865cd94e097365386,0x61975e59825d79460975,0x7ee7de77e6fe5fe3ff92,0xbeb7eafe9fe97e7fe7f6,0xed7eceebfebf6beebdeb,0xfaef6ef5eef6eeedf6de,0x7f2ff1feff6feefe6fb6,0xf4ef3ff3f73ef3df3bf3,0x6bf6af5ef5bf5af57f4f,0xef7e777f7776ff6f76ef,0xf9af97f97795f8ff8f78,0xb6faf7aefaaf9f79ef9b,0x7fbf7be7bb7bafb7fb77,0xfcffcf7cefce7cbfcafc,0xdafda7d7fd77d6fd67d5,0xafea7e7fe6fe2fdefde7,0x2003fa7f7ff6ff67ee7e,0xe0a96bb022a2e801b6b,0xba8a25aec24a0ba891ab,0x70c2670c3099c2ea2a70,0x8c3855f308136ac309dc,0xc2eab368c30b9d3082d6,0x6fc3179baea5f6abb2cd,0xac2ea6e74ba281f2c89f,0xe58cb9b9f70e6e7cc39b,0xc94b2e7092bb1c1672e6,0x7d75c31f5d30c7d68c39],#[0x3b8474e8968c31f94f2c,0xec692ba31932ecce68bb,0xabdd32eccf68bb3348b4,0xec00bcba8030ae8006eb,0xcb802370e008cc3802ea,0xf4e0036d38019f2e0066,0xdc3006330c01acbb004d,0xdf4c0167cb0059b2c018,0x80c300e170c0284c3008,0xd748041ed400deb0e03,0x449cb811232e048bd201,0x19272e0648cb8187f4e0,0x81ed301c7f4c051ed38,0x223708088cc2022b2e8,0xc0b1ed40266aec0967ca,0x302e02ec0b84ba82cb74,0x4e0b49cb82d232e0b81d,0xcb83e02ec0f84ba83c7f,0xf440d1ed383d272e0f48,0x8c38457aec1162ba844d,0x6b0e0a0cd3845270e114,0xdd20387b48101fd2032,0x2330824bab2090334812,0x59abb09692ea258dc209,0xa0a74e28a4ba8a07b502,0x2a7bd38a07f4c287abb0,0x9e930c261ed30a9eaec,0xe291fd20a4a74e299ac3,0xa04eeb42131ed20adef4,0xe13b2ba84ee30813b8b,0xcb84d732e137fc384dfb,0x308142bd384cab4e135d],#[0xcd40515b2e1498bb0522,0xfaec1682ba858af4c161,0x47cb8591b2e167fd3059,0x5faec1982ba864774e16,0x81cd38651f2e1946cb86,0x6877481798c3854df421,0x2c98bb0b2aae82c1cd20,0xb6b3422d1cd40b09b4e,0xc2d79c30b5e30c2daac2,0xb0bc9f4e2f27d30b55f2,0x4e2f1dd30bd1f2c2f78b,0xd08c4734c3278bb0c9e7,0x7483027d38c2630c2e37,0x4bb06c73483379d38c07,0xfb301d6cc387503301c9,0xd488463482100d4878,0xc67481f00d4088334222,0xf0bd107c37421f15d307,0x7cff4c1f47d107d27421,0x2014d308063482001d38,0xd02b44230cd088c0352,0x83801d48d4f330346cc3,0x40e433423900d48e0634,0x42360dd08d84f4e3600d,0xd20dcf74e3601d30d927,0x3423a00d48dc4b4e3718,0xfcb1086748420ad10e83,0x5524141cb100f72e433,0x1fd0914034e461fd0910,0xfb2c5040cb13c034c47,0xb01d39440352503ccb94,0xf5b30e3d16d20f05f483],#[0x3f13d20f9b74e3d15d20,0x924f72e483dd38fc0748,0x84b00d39287744491fd0,0x31347f424c01d3948034,0x485401d314c03484e00d,0xbaaca6aecb1a4baac407,0xb48b329d3aca6aecb2a4,0xecbaaa62eca9aaba2a47,0x3342af01d42ac0352ae4,0xdd0ab07744ac00d42bc,0x3342b01cd12b4174cac,0xb98bb2d66aecb704d32c,0xf00352bb6cbb2ec7344b,0xb900d42f13aecbc0cd0a,0xae84b4eba1cd12e84f4e,0xebe04d32f43342bd00d4,0xb30d02eac33dcbafd3f2,0x48c400d2308074ec33eb,0xbabe6e2c8f9a4babf007,0x72cfa50cb3ea62ecf9a2,0xcd0bf80750fd4ecb3ed4,0x6aed00a4bac000350fe0,0x50bac0833430290babfe,0x6aae85900d44093aed02,0xa79c31689b4e5998bb16,0x70734c5b78bb16c9f4c5,0x5f45cb17e7aea5d1cd21,0x180234c6145c31846b4c,0x25694bb1542348621ad2,0x2160574c5719d215c075,0x526418d2190534c5818d,0xcb1a5032c6812d398c03],#[0x74c6b01d39a80352693e,0x1d21b4074e6c16d21940,0xe2c89100d219c034c660,0x57cba4aaae8925dcb246,0xe22e89f3dcba50ff2c93,0xf46cba7dfaec9f82baa7,0x81e2eca01dd3a7c734e9,0xa240cb284774ca046cb2,0xa8c0352a23ccba88fb2c,0x875b8b21d4074ca401d3,0x21ce8aea6fb8b21bccf4,0x4876b8b21d8af4c73b8b,0xd31c2e32e6eb8c39b8cf,0xf4c7498c39caab2e70b8,0xcd09ddff4c741dd09d0a,0x62ec7caaba1f2aae8811,0xaaba2089f4e7faaba1fe,0xaab2c7daac31f4cf4882,0x1dd0a009f4e8098c31f,0xe67aea781cd0a0de74e8,0x850ad11ec2f447a6cc39,0x21dcf0c8472c32127aea,0xc950ad12202f448600d4,0x3a24bf468a3dcba58ff2,0x428d73d3a245f428925d,0xd0a39b30e8e17d42305b,0x74c8f13d0a3db74e8e15,0xdd3a40ff4c9001d0a41b,0x7744983dcba5c574c973,0xd0a6c77449900d3a68,0x34c9d01d0a98074ea5,0x801d329c03429e1dd127],#[0x815f2ee198bb3840742a,0xee3dcbb8d3f2ee25bca3,0x3bd0b28ef46ca3b9e2e8,0xaf000d4bbcf32eef6cbb,0xb328074ef03ebb3c102e,0xecc80ad233972c8ce98b,0xd332e62eccb27d3b2262,0xb08c798d3b1ae328c62b,0x7d3b2662ecc998d331ea,0xaf4ccc98bb3307342cd2,0x90bab427aead10ad0b3c,0x8174cd300d4355caead4,0x55bca390134cd60ad135,0x6c2b44db3dcbb993f2ee,0xd800d436c134cdb4ebb3,0x3702b44dc5ccb36262ec,0xed794bb35c0350dc04d3,0x2368174cd913d3b65db0,0x44dd00d4b684b4eda18d,0xcbba1472ee704d33742b,0xaecf240babc8f72ee94f,0x1d137cbf46de01d3bc8f,0x574ceb15d33a80348ec3,0x1d0bd00748f300d0bb4,0x5b2ed0401d3428f2ed0a,0x600d44153aed050ad141,0x2d3f2d0855ca41c0b4f0,0xd3cbb4313f2d0901d34,0x3e102eaf844ca3dc0743,0x8f608d23d4074ef83ebb,0x344007490f01d3438034,0x2e0f06d24481b491106d],#[0xba2d6732eaa3bd22ca3b,0x2ecb89cbb2d8e748b5ae,0xed22f43f48b99ccc2d27,0x2b0ec060bb30192eac00,0xa6cb3e88748c10ed3b01,0x672ed01a6bac06732cfb,0x49cc39e6fb4671bed09c,0x2e1f0c8a86c322a9b0c8,0xc5a6bab4a1f0c8b86c32,0xbc61b42f1b4d1b16d342,0xc8bc0c322a72ed0386d1,0x30346e7c0d0b9f030,0x5027e03fc0610088008a,0x44824e043807840dc017,0xe601b7833b05f60b201,0x808d8111021183f1077a,0xf685b20afa14dc27e84b,0x1c8c37586aa0cc418d42,0x710481f803df879f0ece,0xcb8949120c2344452086,0x2a045288a1913d0271c4,0x816be2c945840adc1556,0x450c62185a2fdc5e38b9,0x34a06810cea199832c86,0xa1be6372c6cf0d7c1aaa,0x7c8ecc1d2639d471e0e1,0x3ee87c98f641e8e3cb47,0x52116416c823901c1fae,0xd2117722b4445487590b,0x4a1492d122b240647408,0x526c24cbc98692de256e,0x501468287250109e0139],#[0x5604aad952329ec5338a,0x52cb258a8b0a15eb2b58,0xc217432e185b68b56968,0x6208c2098062fc45eb0b,0x632b264e0c8798de3164,0x289a3a33ea6710ccf997,0x6c54d751acd3544699cd,0x437e46f28dc69b5d3678,0x861cd7394e7218e241c2,0x7850ef19db13aee750ce,0xf3da27a9cf391e553c70,0xfa1fbf3ef27d20f8c1ee,0x83d5064a0a240c88050f,0x6438086990bba1574256,0x50226f449888e110621e,0x8cbd18ea2f845a68ac91,0xb47f28f611d6236446a0,0x7124b7492891ed226242,0x96a52c225614a4c94152,0xc4c8a98cd30125e64b8a,0x99270f4de09b35357266,0x9fcd3ed27b24f149d493,0x151d8a2f544928575026,0xeca9b5533ca5cd4a8292,0xa9c9528aa2f541ea7b54,0x25694abd956aaab45526,0x582c5d586cb0395e6ab9,0xb6396ad2d3c5a36b3ad6,0xb5c74b87d701addb5b58,0x9c2f095dbaba8973bae5,0xbfa57e6afae5f06bd657,0xa6152c1f582730206008],#[0xda318d62d6c4e5882b0d,0xcb6195332616424c76d8,0x67eacf219ceb35e6650,0x98b4fc699ed221a2a342,0xd925b0235c96b1ad585a,0x56e5edc3db78b6bb6d06,0x2b382a6ffadf41bd1b77,0xe551c8f38e87190e209c,0xf7426e7b9ce6b99672ea,0x83baca7560ea41d3bba4,0xef01dc5bb6a7692eca5d,0x578f4f17de233c2477e4,0xc33d5f7a54f3e9e69bc9,0xf9e1f28be147bc0f6ade,0x57e5afbedf6e3ebe7d40,0x37403c8020ff59fd03f5,0x5c2099c0fd81a102560,0xf849b089e0f841bd8331,0xc8435e866d0bee161c27,0x11b2223c41f87e50eee1,0xc8b09151227fc4df894d,0x7346c58d1718a62f6c5b,0x1f8e3d347848eb51c923,0x391dd22ca43bc84e9023,0x2c9e3935d26124a7492,0x2aaa547ca7494af288a5,0xf96c72cfa58f4af99595,0x18cc0597c52f1a5d0cb7,0x339665ecca398f9314a6,0x59b65364a6b54d409a33,0x65ce8b9cbd38ba7074de,0x3f2a7c7cf579e573c127],#[0xba1b742e283e503da015,0x5d1cba327458e89bd0f,0x4b7a9515280a4d1491a9,0x8a74d4e0a9b05336a607,0x5c547fa8bb50969f553c,0x5616ab3d540aa19536aa,0x3aced5932b0f55e9ab83,0xc35767ae735bf6b6a56a,0x6126c15d809afdb5f0eb,0xeb2036362c57588bb0df,0x1c5a01b38b6676cb0592,0x6c3ed735ab9b5136982d,0x1b7f56f3add65b7ab67b,0x8bdce2b95571cee255c2,0x78b2efa5db5baf37536e,0x7bea37c8ef765ebdbcfb,0x54605cc0497fdefdc5f8,0x87e70dce179c27983b30,0x8c6878c17165628dc479,0x63e494c8b390471e2e37,0x3e032e1657fca8d94172,0x2343e85c1161781f08f0,0x1503482961b43788067a,0x683e0d62382892b0e088,0x30480600db8670e0bc17,0x24e202701f0280a1c282,0xc60c01a4202858441b4,0xa1558342807410a91446,0xd11f13a0d402992702a4,0x1f7224910989ee0e44a0,0x908688d89fc36c40c6a,0x584301c160898524921b],#[0x7c1ec0c020c601001623,0xe31d6248d28da170850,0x80c08f86ac0817827244,0x100621e1783cb234220b,0x5e8a81b78563626e1a31,0xc4c21a873220fc909354,0x70c04653126f40914a20,0xec1541885a1748d12a12,0x22097a440349d10d0720,0x84680d8281e43c91a4c4,0xd0430e98a34c6268d09c,0x488e90c28c4c58648790,0x4c51301a04448d18a060,0xc884312408f511906214,0x500e88bc348a94d22491,0x6e4aa8faa1a1908682a1,0xa754da85b3184f814a10,0x1480195264594311011a,0x60291276088682b23123,0x38b0828013d1d20c2901,0xc2e45618c05807e1c5c0,0x20d18b0b85187e8bb1f,0x568ac24c19078cea35e2,0x81a8b20a8150ea2e9278,0xb06e30233464a092b065,0x108a0c98af1b3260c081,0x9819144b951911b091a,0xd52ff2750822718008a7,0x6006a0fffee5f065cc00,0x61e04200224bf52fa866,0x79b70e138064035c3f59,0x80d49faf9b0730034c],#[0xc77fa3047affbf7861fc,0x87cfe198679c700d23,0x3054306002279c1cd945,0x8cff4df3a32e000d4cff,0x69400045674fc33d0006,0x7fc341e8003463245f21,0xa36ff8047c3c3bfc4239,0xfc700ceefddec301810f,0xbc006699df20230077d7,0xe8cb4da48c72408c2ff1,0x1ffe191429321006b04b,0x45c65ebf2978200d2,0x5c8001106e8f32c5e83a,0x1fae1d0b30401a91a7f8,0x54eddfecb143ce800117,0x5c00e8401b2bcb3cb9e0,0x78dbc9d0002280bfffa8,0x35db0ff077a000445a0d,0x5204427ffe85c0e0e080,0x4273d80042019fe9408,0xff2f8aa1b01006b27920,0x4f7c3f1cc6aba4006b8f,0xa40068e7fe6a40a88004,0x2b6e4822fb5014f9d53b,0x20118efe5d9210186002,0x8c024ebfe514852d80a0,0x600685fc9c0230f9bf5c,0xffa30203001111f19610,0xcac00cd9fc9a18c00d1e,0x80494f5dbe03003437f3,0x3001107d7d026d17ff41,0xb81200c004463fd11600],#[0x3003477fc16e6006867f,0x459fe1a012034f7f78e0,0x812011e8b03f985b00d3,0x3be50227f1e12011c7ff,0xa520121b7701b7cd8046,0xc9008f5ff462200675e7,0x4318019d7af480469ffc,0xda4023afe97a402387fb,0x8666006a91f06011f7f5,0x4c00444cef008c5f2e11,0x4bff17db8048e7e19629,0x31ef8811b7ebf1e01009,0x23a5affd6020493fd081,0x100359fe8409a7ff8040,0x600200674ffceda5bf00,0xacbbfda518252e203e7f,0x6e540800d2de7f020033,0x2001159f6f02003397e7,0x49fe840995fbe4f76940,0xe58f0400675977fbd182,0xf88023f7e5e6f0400680,0x8019fb2c780100344cdf,0x327fe1144400d1cdf3c5,0x37ff3cd201233e791003,0x9ff1abdc02487fbba04e,0x8c00cf0f83b8530010e3,0xf1c2c370c00406ccf927,0x400d1be75e2380804a4f,0x7ebb17700c088efed800,0x5e02011fbfe5e0400673,0x1003487f2c008019c7f,0xcf3dfe88023a7dff2f0],#[0xc08159450089cfe46080,0xddc06ef3b8b0033822f,0xba630010c1fe5b08801a,0x495e00cf9f296c00cd2f,0x889f3d656380127b8f,0x6e62d4903583d304d280,0x690b75f000660f87a9,0xa5bfcc00195bf02b7520,0x7a000d85fa461fcc8001,0xd38ecc001a1bf53a8c05,0xb34001a0bc13e40019d3,0x78027cff4880033443f0,0xe7fe4a411cf0f204c7f6,0xe5090840875ff5a00236,0x81ffbb50d602000115af,0x16961103513d04adfa01,0x804d5e78480019d3fb73,0x2000cd59f8480019efa7,0x67a000cfb8d700468fd8,0xabe580f04c2000d45ff8,0xff47c580125b397c0019,0xab520006b4ffd000655a,0x600435fe66009e39ca5f,0xa7f0d8b800345bf36b5,0x900034c3e5a34c000088,0xfdacee7400044067947a,0x900033c7efe676000d00,0x98026dfef40046cffa6d,0xd34848001a0ff3004c7f,0xfb9804d5cf0900033e7f,0xe83d000670ff2da00331,0x114dffe685000674ff],#[0x28003463ffc06015080,0x8c91e200466fff32,0x408937ff80180a20a0,0xf1ebf40019810f77c442,0x11080000d25fe880000c,0xb801383fb2a0204347fe,0xdec021bf2eb0c8033dfb,0x5fff00011823f0000663,0x80475b80667ed1380086,0x667fe889c00436fd48,0x61bfef08231e66400a1b,0x1f5a0233600c1df10006,0x70bc60a000008b5b8069,0xd00276fc34000067a78b,0x801387ff8710000ce7f9,0x980447f866c900673fce,0xff79400432ffc0004677,0x22f3c20051bee22011d9,0xfc0008c2fdbe09000002,0x8d7fa004c98f1000661f,0x8e0021afe5009a47ba80,0xb7d100010ad8033bff90,0xa23fe83fe1e440206a,0x7f900279fc91008f7724,0x220ff24009f759c4023c,0xbff00011d1ea17f68610,0x1446f00996fff00011d6,0x3ef924118020455e6c80,0x295dc100bfa1020443b8,0x487d740000d117de0000,0xde000901ffe421c00068,0x431fced002898ffd],#[0xdbf421008f4f00969f34,0xfbb8013dbf380050bd00,0x9d6f3e008d6fce00145,0xe400273fce8013dff900,0x5a1bc181b6bffa004f7f,0xddc1001ae3f3f08fc7b0,0x583f8181a73f0cfffc0,0xbfff0335560800d69ffb,0x5fa3d8019863f7f6011f,0x7380de8f5b32cc00011b,0x24c7fcadf946000690,0x40283e9fa013efd0cd7e,0xa1dfe2981c0021ca5f,0x334bfecb000086297d,0x8f7a0131f9a01317c38f,0xe00431f9a0134f3c1011,0x1e90f2a670001aa84bad,0x4ae4000d09fe684000ce,0x2e1a800ce7df980276ef,0x7bfda021bc07900033e7,0xcfc026bb9804c59f804c,0xd06801a17f2046200492,0xce5fc330000cf1f01,0xd0dffc700019b3f87978,0xd964000d09fea9ba3640,0x35c4008f487fc01417c2,0x7e180446f1ae20047de,0xbd79cd04200023044d40,0x6d52fd7e54c40d606709,0x6206d6ff57f98001a2ba,0x4408700ec5d364fff6ee,0xd13fb98001ae907313f7],#[0x800689ff5cb80091116f,0x689ff5cb800911c3a6a,0xdcf30c00872eb3d63c31,0x756a85bc57cb2206cd7d,0xfb8840878e1d46200342,0x909fbe1e4000cf8f165,0x9761d0a000d33fea3280,0x8a4ffcbdeaa4000d29ff,0x113afe30d9aba10000,0xf007400043ebdc3c7420,0x4cefb6bd88000445bff,0x404548f100231fb98,0x9fe40800cecfefd590b6,0x998008664ff9020033f7,0x8019d2bfe00400ce2c5f,0x22933ff088019dabfe09,0x700272793dfc18f00000,0x21d997f570000087bf7,0xca19eb2065b65fd5c000,0x4ffe0a1000021c3be240,0x44263c400198ff3a004e,0xfe00023f3fe542fd0c20,0x7bcd900288de0132d7,0x43bf7049fd08102217fb,0x8004f7eee004f6fce001,0xfcc600341fe74009effc,0x1a09fd095300087af1af,0x967cc6404600d7fe6300,0x133f901106720229d9c0,0x7e00337bfd4a90b83381,0x1a73fa249b001a034a,0x19b961e003327c725c5b],#[0x7c5e21580043e9cff901,0xc1c08897fe022b000875,0x79ff4c5008e037dbd42f,0x809ed70e0289feb02804,0xab2c00439ef0e027a9f3,0xf00117398ea3808eed1e,0x108906802bf116c46ae4,0x7bf88b6c900220adf87e,0x97240087c756eab40862,0xc200d29d3dd54199df81,0x5f2f0610067affe450a2,0x6000443bfe05a1800110,0x75855e8c048f7ffc80c0,0x8ff59a55809235cc8c04,0x58033505f9842c000885,0x45db541ecb0010f9fd1,0x200445b2fe0b98d3a80,0x83117712004433e69600,0x5c90021db4d3cc01995f,0x8034b799c350067b6ea2,0x7ca1d84019dbfa170030,0xdc7486023ae40f460241,0x220dff4d546500088,0x456c76a02353abf060d,0x82006b97acb6595fa284,0xc910c000a78f61ed9e05,0x1110ff9f211c0864b67,0xf915080e12fb424ff699,0xe0440047ffd3d864500f,0x20f9e9604faf8760438a,0x28008737ffe2a500a002,0x654ffe2b0019a1fe3dd0],#[0xc55c5fec620222be0b00,0x4510112cffe998404363,0x433ffa69021418e9f058,0x620220c0f069f750c04,0xfe0b9820021c0037e1fd,0xb30401a33c32d100339b,0x1a33e2dd200672ffe30,0x4dbc764023c7ff12d704,0x307b7fc200401a0cf360,0x337813190f02638e781,0x5ff84214019cc27780a,0x80a0c27780a0ff83bc05,0xf05803284fb0139ff077,0x11c27d809cff34ec0515,0x8c318d67c80903e0f20,0x664fed5f0019a7d0c8,0xccfc808f673812c4b2fc,0x800ccaff398960010f31,0x19ab1cf6400678fb43,0x357021ef4f3809c3fc19,0x809e3e3a7800cc037f27,0x19cbea8114c01a2d3f3,0xe4c920120044d4b8694c,0x6617f8e7409200444b8f,0x3867a8698033b7de7500,0x16000443bfffa5a34004,0xffe63558401abdffc80a,0xd59fcb8018401a0335,0xc00089ef7fae69eac2,0xa0232d7cb004787f4130,0x3cbf9080a1600044ceba,0xffe2b4004337f6ad2003],#[0x4044cb07c229a6404473,0x6acc604443fc85a55980,0xe74063cfc2409edfd044,0xe2540a00223bfc0c0657,0xd60034aa1f5702145ff1,0x460ffeb30019a93957d,0x7a011a2e47a011d6313c,0x3b000220f0fc30271f0,0xa6cf858200014faffc90,0xb00081000539e1f8604e,0xe8b0401a0f0fc30279bf,0x47653fc50c000876ff1,0x1001137e43013cff9e88,0x2bfd511808faff47500a,0x502001a3bfc31481000d,0xc2021b3c9b4a00670fe4,0x6657d859a00043d34fcc,0xfb7308d281101ff66800,0xf301407fd288400ceeff,0x52c593938da18402a296,0xa00ca53ec04f37b66d00,0xfccf240517e4901397e2,0x19a711e402394fb0139,0xcfbf8fe080470fdbe08,0x7f954c40021e3e38ec80,0x8ec1fffa176020069c,0xff8f11246001113fcf9a,0xc0066aff09f879800d02,0x10fbf8fe08047a0dbf,0x1ebfd2a8400ceefc33a8,0x10f7f8e80338ff78ea01,0x1a39fe9f6b48688110],#[0x19e90ff802822fc72c8,0x8fbc6b88011d03e3f58,0x43cf7cf18011f7f95e80,0x7a42a029c1f866c99950,0x4fbe19bd4da021c2f423,0xbd2c00ce5f9c3a702003,0xd5df495be936000d5184,0x888ffeb9616d8000,0xc0b08100008cc411fc76,0xba47304000d6afd5fa03,0x884cadfce000ce9fa6,0xfabe8000435bfc150400,0x33f3779f386081108,0xfb3d561000088aedffc1,0xa7efeb8e0003383f,0x97866758408ce3f91c68,0x6e426eb00008a043a926,0x685960c6e908408cc782,0x45b7d2de6520006ac7f4,0x920d41cadf95610f920d,0xe8b0400d605dbf29670f,0x81876520808c4f4fad8b,0x8b44894d81500fcfc114,0x132c5d5da5d4682220a1,0xa8d043809d1265ee0901,0xba8faa300808c0122fcb,0x7cc5c934210116294be7,0x3be2e752101146fe47,0x8757b3e2e49a281108fe,0x71eb2003500d3783d540,0xc00e893207cd1315e3fc,0x344809d12652ec9a2050],#[0xc721a205cde4875c4acb,0x4bae2]]
def g255H10 := limbs80 #[#[0x28641090802080208481,0x5cc21b80b1880318503,0x3074c44f008ff6c202,0xa6800cc800003149b400,0x4e4000000000016,0x358000000000035376,0x60,0xaa1e22237197c0000000,0x1d5084f80000000c8a3c,0xcd000000000ab274eb81,0x32050e3860ec8,0xc9050000741b8006a400,0xd18000342c1c0847278c,0x287e240000000d1600,0x3120961d0f721a402b,0x6b60f2570512b0253347,0x72e1154400a600000268,0x3622cc00c416c9a486,0x366002d75021e00000,0xe2cceb3156002ac00229,0x4b75716c00c3a6a95400,0x92461cd585b2be960b1f,0xddedd0000652c5982904,0x974285055ac0c4817b18,0xbb00372c6c00,0xdce6498d8d50800,0x424000653bcbb3397153,0xc712f0012600337001e1,0x2291385d670020bd3944,0xa3a0c003360026506bcf,0x6c915d3654149990036b,0x53000000000ae4fda5],#[0x3239bc00]]
set_option maxRecDepth 16000 in
def g255D11 := limbs80 #[#[0x59121589215852150521,0x5d5215d1215c9215c521,0x61d2161921611215d921,0x50d32e1d21e1921e1121,0x5cd325c9325913258d32,0x61932611325d5325d132,0x58942e1932e113261d32,0x5d5425cd425c94258d42,0x6194260d42605425d942,0xe1942e0d42e054261d42,0x5c9615c56150961e1d42,0xe1d61e096161d6160961,0x5d1625cd625c96259162,0x6116260d62605625d562,0xe1162e0d62e056261d62,0xe096361d635cd63e1d62,0x5d17258d725897150971,0xe05726117260d7260572,0xe0973e1972e1172e0d72,0x619756097560575e1973,0xf7fefedfbbef77eebcff,0xef7fefddf7bdf6febfcf,0xbdf6bebfd77abf3fe7bc,0xfbff7beefd5f9feffdf7,0xbff3fdff7febfbff77ed,0x524baaa497509ffffeff,0xba1d6564368aea4cf5d9,0x7939a8aeaf4e5d98a8,0x8600f2ea0235c8046b10,0x2670e00c61c019c30031,0x2804ce10098c2018d720,0x4c61c0b6bb017975022f],#[0x8820bcb81159702670e0,0x2cbb0433840863081235,0x202696404670c10c6182,0x697604eaea08be10116c,0x704232e08be1c116c382,0x5f0814b6102aaba05139,0xc14be18296c30555760a,0x95d4480cc06019806272,0x8612ba8c039712072c24,0x3c30725860e032e30065,0xa0198103b0e20861841,0x1971a0328340e5c501ca,0x1c0328380e58581ca0b0,0x328b905d9599c12a0196,0xb4065d710bb2e25755c0,0x5d60a6bac001925e0724,0x917c21255742482ed053,0xc2102b861e5f0c4955d8,0x30f942657084c3e50815,0x7532072c583e58995c31,0xe4f0c54065cc80cb1925,0x2860065cd00ca1a03942,0x4b5c9296b12503963007,0xd0d80cba501964a4aea9,0x96c39b697636eaea6e05,0xb1d139736232e6cbe1cd,0x13963a5f0c74b618eaab,0x63e4b0c7c0659326ba9e,0x33080761d010c320278,0xe9c0645381cba3039146,0x645401cb24039148032,0x5c80ca392d7272032ca0],#[0x9c8b101977242ece495d,0x312f8462aae8c5a59188,0x175600328e935d5909ca,0x6682eccc8e1d810c3b06,0x2ecec95d5d80c8bb1d87,0xf00e51c01c8b80197764,0x5da380ca470194780322,0x400ca48417684032d1c7,0xbb490191923f0d0c065a,0xf019494032328065a48e,0x767e4aeafc0651f94b9b,0x60724f83e49e80cbbf21,0x2938064a600cb4b01949,0x255d8005c94f0b969c17,0x100caba019587012b0c0,0x4acb819587032b280656,0xa029586092b081255902,0x91870523280a4610148b,0x40b23081645902c8cb82,0x2b220e46582c8c305919,0xc0df5d41c2c203857407,0x665c19bc383358706e2e,0x18ccc03359806372e0c,0x2c20695910c37300cda6,0x637860c6b0c1975d834,0x6980c333018d66030dcb,0x126b0c25f5d448dcc063,0xaec246e5c49ac3891b96,0x24d65c49bcb093596126,0x61843ec3073576186f2e,0x50dca0a199810bb0e21c,0xca0a359414372e28d61c],#[0xb3594166f2e28d65c51b,0x91532b04aa550951acb0,0x2e2eca5f5d54c8b92995,0x2ea4665d49bc3a935875,0x4da6148ccc2935985237,0xd15c8c12b9591563730a,0x9acc2b1b94566f08ad75,0x22c1b98566d30ac66615,0x717658faeab06e5161ac,0x1806b24b46e5d61ac3ac,0x332d0175da048b140959,0x906564609acc401b9680,0x459091acc411b9482e2c,0xc8c4b21391962523284a,0x8bb117d75230ae846264,0x911997226f0e44d61c8b,0xd76286d3044d66088dcb,0x326d30506e58a1bc3145,0xaea8645c90c8b1213576,0x84d61d08dcb21358642f,0x5ccdc8c89b35764a372e,0xdc8c39b91933723066e4,0xc19d91633b232276465c,0xc91963b230c76464cec8,0x7638faea72260ce44b99,0x8332e70de1ce1ac39c71,0x6786e60e0ccc1c1b973,0x86e58f1bc31e35863d13,0x1913ebaa21b983c33307,0x8dcba2358744372c88d6,0xb1f7d863efb267df644f,0x5d8740e30c81f660fbec],#[0x74637268c6e4518ccc20,0x6f228cd64518dcba3358,0xe8cd65d19bc9a3359346,0x6e5920dc9a41b91486f2,0xd21ac9a43791486b2290,0x8b9353796486b2c90de4,0xb51b946a6b08d5c591ac,0xb976a6b0ed5c5d9abeba,0x632306c6464589aba391,0x306ca46518c8c2319193,0xc86e5191bc2327164651,0x611b38b2361b98643330,0xb38bb367d756c3728d8d,0xc8b3718760372ed8d61d,0x38584663726ce464998d,0x98666b30cd761d9b8cb3,0xe3722dc6e6199b4c3319,0xeddc5d9bbebab71b936,0x1f64da3ec8b41b976e6b,0x4dc1ac8b87d9868fb28d,0x1ac2445d74886b28e0d6,0x2425d74846b0d1175da2,0x5d748a3731086e5211bc,0x68abaed146e5229ac245,0x372319761a18dcb45358,0xea46e5a31ac3465d768c,0x66115cccc29999753330,0x20cccb409998573328ae,0xcc23299863d330e72665,0x4f806c00680002661214,0x68c0b88144021203400,0xb053809e811f020803a4],#[0xd9838506b80c9817b82c,0x1278238843c082c0f681,0xa0afe156029204f609a2,0x4406600c70180c2ee05a,0x1d7c39e07140dc41afc3,0x9107020503f587c20f1a,0xaa890e11ac22a0446085,0x293c51289f3137626204,0x169c2c785790acd1526,0x290c2f180a2f885d90b8,0x34f86868cdd1968320c6,0x81c1e37ac6e10d9d1af0,0x9e8f1b1dd03ac07410e4,0x3fe47ec0fb41f2a3dd47,0x32184422c83510422042,0xeb11af22fc457489110f,0x4ab493d924e246048208,0xd27264db09a0130725b2,0x4f145e286850349f093b,0x567caaa153629f05340a,0xc2d5059e4b1f96162bb0,0xe0979c2ec85cf0b8416d,0x6258c34983830185fccb,0x332d864dcc8298ce316a,0x4f1a6b345c67c4ce8999,0x6e60db59b3336106b4cd,0x38a67088dfa1bd6376e,0xaa1d3539ea7304e511c8,0x7870efd1ddb3b6a762ce,0x63e147b84f551e793c9e,0x61fe33f747e30faf9f3,0x846d070209c40c280d90],#[0x8441887950dea1884284,0x9822fb45b28a9d13ca23,0x8f8d1dd239646ec8d551,0x3498891fd225242a4812,0xf25d84b4a95d92a024f,0x9bb9363a69d4cde99093,0x14ffa9f353bfa74c4e36,0x8328d15154a201427a82,0xa79d4d0a972529ea4854,0x5592aa65530aa305404,0xdf2b9f56eaad35591ab0,0xb23562e2c30580cafad5,0x55b1eb57d694ace3596e,0x7b2ebc5d1eb929705adc,0xbf0d7cf2f765e98bc897,0x16166c21182c30245fde,0xe2b19a62eec51d88e30e,0xcad994132546458c7ed8,0xc6770ce359a7331f65cc,0x7434b36900d155a0e33e,0xd805ae5b5946aa8d479a,0xc6e40db8db5936796c86,0x22b8136fb6deadbbf374,0xe499c7938cd7136e1b1c,0xb73d6e6fdcc839747282,0x743ac37522e9a1d1b3a0,0xef31dce3b72767aec21d,0xe79b4f2b9e36bc3577e2,0xa3de07b6cf619ea3bd1,0xfca1f7ebec77d3af921f,0x7802effb9fda3f967eae,0xc0c14582150332048c05],#[0x94a115c20083a306a60,0x1860b0b9e16742b28503,0xfec3c887570e0a1a8432,0x12d2242c469888910ae1,0x8af71536296c50789d1,0x39c64e8c4717e62edc5b,0x1db239cc6fd8d9b1a8e3,0x790bf20be3ff47ce8f47,0xb0493a921f2352454c88,0x297a511c9eb9383262e4,0x496972c7e57b4ac6952d,0x2a4c2597c92ef65ce4b7,0x3596690cce7995931ee6,0x29c8938826f8cdc09b2f,0xa8cf199dcf3aa6744ce6,0x40a27fe4fd19f4d3dbe7,0x8a203433e8575078a09d,0x2bd20ea39f466e8aed12,0x4dda99e52ffa5874a569,0xc2e0784703c053f3a769,0xc38300db0c0a71142d10,0x1783e19d07040681550c,0x1e86c06034c460a2750e,0xa04783091c29240b03c,0x2b22170880bb021083b,0x50a34258388c4310df0c,0x4e884100788d8204f130,0x94341a8622522412044,0x88421c39224f8868a10e,0x4688e4d90c202270b88c,0x1f0921fa3a5030603a3e,0x865034880c1bc1809a10],#[0xb43e0a8328f43d8812a,0x4e118c92434c0510e927,0x4622c8a89a4410a1d706,0x838070940f0e63606e31,0xc21722092088a0b09c0d,0x4a16228981d91453112,0x2205308c4215c2b4dc0b,0x8305a45c33503315097f,0x65942dd8a034a2e1291e,0xc803457ce3a6e7de834c,0xa6b6f1ec501a03f8e781,0x6a006a2ff23cb8250034,0xdff1638a02457fef025e,0x1f1e821d29af3cbbd068,0x252faebf42108095ee53,0x2f59640993bfff496420,0x400343f5f16815b8ff5a,0x12079e7aa20125bcbe01,0xfe2696c8095bfff5b210,0xc1d0048bff8c690152f9,0x1c098331ec2012267ff,0x5d2cf1fc0533fdfd32ea,0xeb64048559f19c11402,0xe028ca7e0a31d00973fc,0x2527de141800d07cf53,0x13ff3200330ff5be3304,0xf46a0480923a8ce3a012,0x988001a13fe0600332ff,0x241fff46c014b7fe9c,0xc7fcd30f416825efe072,0x7fd0114000d23b8e8011,0x9e76e0142e379500240],#[0x696200068ef60e38001a,0x800198ff879b00529ffa,0xa160148cc0f0023a7fcc,0x90022a7fc12da00068a7,0x80000d5dfc620000342f,0x1b327748040da9fa66b2,0x24aefe3fe400049afc2a,0x64ee9881a67fcfd56000,0x661cfff10b00126bf6f,0xbd60b6b7081b2bfe3600,0x904f06e1fb7081a413c1,0x43cf6ee0009359fe3002,0xf030000923ee1644c009,0xd13feb88180024ef7f,0x661ebcc008cdc7f0c40,0xd03d7c8011abff3200,0xffce0c280127bb7e2c40,0x7cece0049697e1c80334,0xa40d3b1ffd8b40049c3e,0x6afec8003357fb7b6ae0,0x1ebc4be000cd14f90006,0x1e99dba5881a67e9d801,0xd1a8725be1a82044f6,0xffc05c900034d737e720,0xff009e3fe19290003427,0x264ff80004b000698f0,0x1c7402301e6c0460fef3,0xdfd7b08047a677c813ef,0x4fbfae55008f4ccf7027,0x5cfe4c5cd881a6ff9200,0x9f70012473ff71980093,0x76fd817fa37840d23f38],#[0x1b6f0c24000d17f3c002,0x9e32b000095263798012,0xc4fd6813c9c57800240f,0x44c9f201a09fe8a30010,0xa60067ae3f2660067afe,0x77d3cf5812801a83dbf0,0x7dd18a02409b7d406425,0x9f7d9404737c3616c0af,0xfec514048de83871404a,0xb0128099ba5836a024e,0x647fa42d400d13fffad8,0x5bd6592035efc0b4a024,0x55160375dff404c19d66,0xd3b4b01a4b80043f8380,0xfffae89c26402617002f,0xd55012cf722f6c0573,0x2517e1105200689fff95,0xfa8228033cfff9a80e40,0xf402407fd600350034d7,0x38ffff884d6402545e12,0x7ff8ae4940498be2d602,0x3437dfc020033cfe0112,0xf474180086cfe8d8de40,0x20095a7c044de7f008b2,0x78ac749004b55fffd0e9,0xc8024667ff1911001a65,0x4ceb339e49c901af738c,0xd1aa3804406b1df48046,0xa13e7beac808400d69e3,0xa7c1100969fe7c902001,0x338e77c63222012c63e3,0x7e8c9e0281a6bfd73400],#[0xfe1813778fd020019f38,0x2429f2008dbe9f01163,0x7dfe33920092b1ff64c6,0xdfab0032f7afd410019e,0xf3c7cdf48049de7f008a,0x456ebfc34e3002006a1,0x9b5f772101000446f3f8,0x99bed080066aff42e001,0x200348f93d808d1ff0c0,0x4902ff0f4019a3b7e552,0xb6237240d3b1f7f8b400,0x2000cebefdce0047acff,0x19e23f97200cddfcb7,0xcd87dfc5a0024c27cbec,0x32ebf898011fbe9f2000,0x5ac8fc010d6b631e604,0x44026877db99f8651069,0x300600356ffdfeb2f521,0x9c3cf3d9011ebffe11,0x6680256ffd0ff39506c1,0x4737cf5f20291ffef48,0x2664bf8c740242ebcf64,0x4c0068dfe3df5df23040,0x275ffe8d40901243cbb8,0x4ffa1fe990012aff9d80,0x4f730ec028bffa5c014,0x9b0053bc7c8008e79db8,0x42c029bfcb9e00a0ff87,0x46a7000d279db804f4f,0xfffd5e13c40c00134a5f,0x290081b9359847280344,0x8fe0002557d3b66364cc],#[0x699ff963f800913e7f2,0x479c000036443fb0a600,0x9187f94008f5f8cbb7,0x71ff3c670012177ffa80,0xe52ff40019aabf400006,0xf95f1801250bdb39e00c,0x1b847c50fe0002501d,0xc0049cffc13d10d1a280,0x481df0a004798f8fdc,0x976f1e58001a071f8fc0,0x2cbde000cd1afa000033,0x7fb600e0463f62ff904a,0xa71f8011bbdc72c00068,0x8e40004def6dc02000d0,0xd0ff6c01d7fa9fc557,0xaff39080003477b8e418,0x6000675d7ebf208a004b,0x56b582fbc206aaffa74,0x75d7b9a80122b3fd6014,0xabf3a2000675fc5f6004,0x1ebf945c000d07e1f009,0x2457e744000cef7f80,0x65ffe552500248fe074b,0x7f038c80122bfc870006,0x4aeff6f527a10b5001b0,0xb987001a36beff1aad00,0x4e9f3d74a070012fbd0,0x8001ac7fec7cd87702b9,0x1fea38009a1fb403e025,0x681fe207001277f8eb28,0x3ac00913d0bc716ae002,0xe00244f1ea1c0091b3c6],#[0xc008c97fa1c008e3fc28,0x8012ebeb54f0019d0ffd,0x3391e3a002545f3f6b52,0x8fa00242f7a43a00248f,0x6a9e7c7cd8012273f1,0xc3468003397f2e614d90,0xfe009f9d240e00021eb,0xe27904b48ff44000cf7f,0x3affc894b0012b63f345,0x1fd115000346dff9e002,0xc3800d05da38664000d3,0x1b8f5ec48c000d5de85c,0xfa59800991887a58001a,0x3487edfc00066de23e77,0xfee0e003437997c4c800,0x664c2b4fd8900035243,0x67afeb9b0024b75ff200,0x1000344baf4944000221,0x70ffec18000d05d3ff0e,0x34f63f370c640100361,0x67940001a4121e94fa10,0xa4d5f9b17c40206c2f97,0x6aafa8e1d00001a5,0x34fff8c000cf5e1fb0a4,0x2455b974609c0001ad,0xdfafda0000342ff9718,0xf53f00012557fef80009,0x1a23ff616d18001a471,0x3b7970000664feb8e800,0xe3fd260126b3ff9b0003,0x49fd4095bf4498048dc7,0xfc448049bdda04cbbf9b],#[0xeff450241b9e8132feb9,0x71c0a13febd9801997f5,0x49a00d017c6a1301242e,0x40499ea344602477a7d0,0x139ec9e6c0a27ff079b9,0x98ff1a90af003490df38,0x51278090df9ee9825006,0xcd8146fe87988a024edf,0xfe12e904012006c3d93,0x2406cca7f45865200698,0xf756900929f3f8cdde2e,0x15d67808b4bc4400da2b,0x940288801ac2f8e27009,0x915ff3964400cf987f6,0x7fd692910034089ffa90,0x110038673f22d3900343,0xd80486f4f6a65d5a1553,0x85ffdf9b59201296be3b,0xebac9100342e7e274804,0x4f1ff69cd38bc901abb,0xe1f9fb71b1100349bdda,0xde5308801af39d32c00c,0xa87f3eb6d01a43f3db,0xad0260061fcf8c1b4069,0xc2eb1011207bc7d5fca,0x2658389c58c80894775b,0x39f17b602ab3cf43602a,0xe499003367f959620068,0x72c400d133f35a011c3f,0xe04dbfebf14c8049697c,0x258bd7c09d0f80885eb,0xa024e7f9458a0068a3ff],#[0x9abf926400cdbfebf008,0x78fcb029310034d1ff80,0x2321f01123fd1013006,0x12a0068a3ff0255fc49e,0x1447e5871150034e7f95,0x10046dd1f040120fd468,0xfa81297fa3e0080499eb,0x997fd9d4c0240f1f9a4d,0x1207d1f448049bf3e80,0x124e4cece051beafe44,0x9dbf2ac70122719eabc3,0x14e6a0069dfd0f311404,0x577fcea2720068afffe9,0x1dc4012167f3fbdc0402,0x400d11c3fb04400d097f,0x3bd76848801a1bd3f024,0x48d9ac4011f760fc4012,0x29f29b920352f783f020,0x2c00ccbef378e0121bed,0x2801a20f17ca4024c7b4,0xa4785af280488fff7d59,0x590801a83fd3f539a801,0xfff38c09400d3dff02a2,0xd00809231f197f900931,0x8019cbeb21000ce3dff1,0x23d665c20019f3f8e58,0x880471d4f402348fdfe4,0xffaf8987ce890266afaf,0xb3e40246ff3ce1140491,0x3a034effafc1b2012472,0xcbf2e8d01a401a9f2fca,0xd3f9b875a690406b0ca7],#[0x2c7011fdc1c6fd480878,0x68562f14b000438fe2,0x2356b5b003367f95944,0xcfa0275d7d5f008f3388,0x1a08bf7f90e002006b0f,0x8b500200692dbdbf8100,0x2d41001a671b80460ffe,0x484fff20800cc5f86d,0x3308f98dfc0240f98df1,0x340f98dfb00911ed0b00,0x5753d008d1ffef0c6500,0x567c80489ffee86e5012,0x6b8fcb0913100348e,0xfd41580129bf2d401e96,0x85fe945a07e4001aa785,0x13230fe1c79c8224000d,0x7000689f3c09fd01d00,0xdb80f1bcab0001aebd88,0x100356f11f3bfd4d0012,0xc1f4c4400d68df3d37c9,0xb877e0f28010035970ef,0x852e3dbe41001a8]]
set_option maxRecDepth 16000 in
def g255H11 := limbs80 #[#[0xc33c410338d2c2442040,0x10c000408108124a0031,0x2481ca00504800938105,0xc0040583081041044142,0x56448434061004011,0xd70010c200208244094,0xc4000042080280101288,0x142641015506005a013,0x1830c304919e0c02814c,0x480070431a834304400a,0x56865828c300e24a2000,0x80000114724444114805,0x4058528538a0d600000a,0xa63000190708a1c88190,0xe000c41a858000000440,0x88660348582285c7ea00,0x4a3d0a00880c20004f,0x19aa0d680000,0x18c1aed90eb0ab09f0,0x116a75c,0xc0011a3000671e2821d8,0xba458170837c7f4cc818,0xee0cd905c2080000008c,0x600000000aa58e44e0c0,0x2cf24f42941300011258,0x3386a00000009a2007a,0xe09017b06b00062a82c9,0x7a0a0000000000000c62,0x400000a61bce40587c25,0xeb100000248e0bc8dc88,0x219f120c8ad61ba,0xa20000323c57e0],#[0x9148000000000c3c8134,0x6e14768958000,0xf489c5b790d875000000,0x22c80009ed9c,0xf7c7680000010b40d600,0x2a339000eeeb80013970,0x8700000038c41170004,0xa2c22e400000022b83ef,0x1963c352380000027108,0x466a35113ecfa11a000,0x84ee970001a6a8be00,0x8e480000,0xd034074001cfb0,0x8f5470c015002cb98000,0x1147a0403a8000000,0x16e4058000000000,0xfc001dcc839800131e00,0x1584d000228ca1d44101,0x20000108800000000008,0x97dd17278934e000c758,0x115e4968001baa,0x5d09000669b456953000,0x597297150aadf67c08,0x7744781cc16a1941b585,0xc289624b97f913683e8,0x29cd5989ee37b968a27c,0x484c38d18f96081ae7d9,0x140f87b498c86a35715d,0x14dfc0323d01ca424800,0xeaee8c6a75e2dc0014a,0x105c2e000095622406,0x10b3a0c000076e0d80],#[0x10e21846c42e0000c88,0xe06412e8f2c9b8003138,0x68a9c1007080be9c0ec5,0xf80f00008c88d9000020,0xd00000eb5590a3c1d946,0x3571165052cac80011,0x1440000c3c4880160000,0x323e0000002377,0x186c8748be70cb362162,0x26318001bee00082b000,0x1c000000ce8000286222,0xf8a18277943c4f700072,0x5c81ae000c3118421e88,0x8d5b07000225d116c1bf,0x32580000b38463896,0x4099017055633d95a000,0x1b31113881535e730,0x9ecb388696fc186111ec,0x4815cc40249b0a1c4310,0x15b86d000467d2b18a34,0x5029a5a1390000303,0x91f400000042b11a50c2,0xfe44019585c00000060d,0x4b1fc94a00000c000113,0x45c068002328000c9265,0x107e2058,0xf700021561330000,0x4786b42000ea861b8000,0x715f000000000181c000,0x400010a0d7a000012f2d,0xf000000000011e287a8a,0x444b4209f5000416f8],#[0x24200000025a32fc0000,0x474800105200001886db,0x2aac9ff069c7a40019e5,0xa4c05dbbed99290d800,0x64f61f60ec00,0x5700008b33e400000000,0x190000000280853d3a69,0x9fc0a1163128018a0007,0x200eada8c900044c0001,0x419660d37013cf0844b7,0x5c43c0001ce46686bea1,0x38000c3f54f008788c48,0x3c77e24270fb00068202,0x8a6000525f44205d0,0x4f9a68598451f8aa0000,0x181e85f8002c3c000,0xb00000002f18a54e6800,0x50261dcba99b,0xa5c08800111d58100000,0xb31b400041f80000019,0xc2a640c3d44060e70003,0xa19e2f75580006547071,0xe95b804800000011461f,0x5c83b851195010f7ac02,0x1e0d800047bc00153b81,0xbe85a9acf87051500008,0x15e000000223c2320006,0xc2400484051324b78003,0x72bb9a6000,0x25dc0000000ee800,0x4813742502c43e412b97,0x319400094d00067],#[0x1e600047300000000,0x41c4830,0x26a40000000000000000,0x19b3000000005e000000,0xd23f3202000000014400,0x8f9b400015a923511d65,0x9a0a000009e016e2ee0,0x1c5a00000002b8cc8c,0x819317221c81f0000128,0xe86a00001a74e5932d6e,0xc42366eb3cd1b0000665,0xd0000a23c772802aaf9c,0xbce01a08f33b0710e2c5,0x635b4d0250dc47ec0018,0x1b90b8c8be86fd850004,0x39099df00027e0001,0xa1892ed401000000004a,0xc8002036000cb4c4e81f,0x51442000000230199c0b,0xa800032188d0c261f04,0x3169bd09492580000001,0x1098896000636c,0x13b00070e00011d5,0x82a2346424000000000,0x1893000405000000,0x40580000004db80,0x4d80000d900000021a00,0x68135c0008ee0,0x8001a091100000000000,0xda0900043850d1c2b045,0xc95c32c2000c1d000224,0x9d1000000000000045],#[0x5d00003a819b2ec03940,0x64a80000850,0x4f800008211850002834,0x12f0000000000000,0x10fb22400089806b689,0xc8ac5206f800000,0x1044a5000,0x5d614200007780000000,0x433cc72103aff9340000,0x80008ee0008f20002433,0xd94900000030028f60fe,0x50c000107,0x4f9eb000064c8bc5d300,0x17e1bd38c43c44342d61,0x5d9e98f19c16c2056,0x87808800000004bd7758,0x7ae99ed00000038b6000,0x444e90e418800043495a,0x200349e3000615f84110,0x4e2000030c981e0ce0,0x1c8000000cb315579440,0x13ce0c6429ae200001ec,0xc244439864e63a514001,0xb495297e33200b8e20fc,0x88000001889000453026,0xff16ccf0000019d47b45,0xa211e83fc9ecc7662291,0x1128c]]
set_option maxRecDepth 16000 in
def g255D12 := limbs80 #[#[0x5c97158d62585424c921,0xfdfdfeff7fd7eff5d573,0x5040575815d5bffff7fb,0x65c81962075c41d6107,0x8600618117500e100184,0xc382375c4c3870061c03,0xd983873061ccd76345d4,0x55cc55631550c5972125,0x610618517510e1041841,0x96220e0483871061c438,0x88186245d48383265c89,0x5c9038140e1c818720e1,0x445d5038443591038346,0x8370e05c3874061d0d76,0x4386725d9c384725d1c3,0x1d4d76545d5557350e09,0x4606438680e0a0387506,0x40859011869460e51829,0x18708618217608610217,0x9a18738608e17238508e,0x5d861741859061626850,0x2860ca1732858ca18128,0x7348605218728618a176,0xe1874861121744860d21,0x19e1847860de16378605,0xbb09b07a05302400086,0x8216e15212510f0e70d0,0xe2432271fd1df1bf1ac1,0x3313112f42d62a628926,0x183fa3e03c139b376358,0x44ea4c44984724514314,0x5c059e57855b54252850],#[0xb468766d65362960b5da,0xe76974972670c6f06d66,0x8568298097e97c77aa78,0x8b95b92d9048dc8b1884,0x6aaaa7fa49a129e19b59,0xbe9bafb83b5bb32b08ad,0x42d0ece6cb3c81c52c1d,0xe64e32e06dd8da6d6ad,0x1f0d03846170380ec6e9,0x187d0a1b430510f880f6,0x64184025060d2201818c,0xa130ea052220108220a1,0x63436241363017088702,0x81879144612c88921e83,0x1791868a088260951b02,0x9420e60e0701c309849,0x389b218cd3e0b050981c,0x24de7be20a23ea121065,0xbcfcd020533f423ad041,0x60116f9900507b968029,0x80f7fc9a04054e740207,0xe3a00abfc5ffa0415372,0x401effbd30002a3b0077,0x41553f2004f629f80507,0x6000935be004e7c1e776,0x92ef8013dbb00279f85b,0x18fec902603ffe520004,0x6040239f7a40144fa401,0x4bff808293e72809c7fd,0x20fcc8013effe81008e,0x145794098ffa00277f70,0x3900473e30a8149f4318],#[0x3440acce5bf8450ac7f3,0xd7f2f3302cf6bc07bb94,0xdf58f0137740263f3701,0x1eff2d10289fd4e4011,0xd0117df0f3e0682b73af,0xd9f00f7ff4d6c0153fdc,0xa27ff1b0800914f20133,0xf76009d9edc073f0c840,0xe0144c7c000476dbe01c,0xbbd002721e77a414d9ac,0x13cfdc0008ed7df008,0xe7eb88241fdb80139dff,0x5441217fa035f1048037,0x80aa3c803890338dfff3,0x251fbf25080a8f7fc58,0x387f850000943f7c9824,0xff7a700155ff38520054,0x50004b1d7c124c40259d,0x7ffe95a00025efebe011,0xccd480499f85b6000922,0x880ac7f7f98d0004913f,0x907c9fb8202a39cf63,0x997dff5d02055bc7c00,0x237080262feb8390a2a0,0x2bdfd7d52c080250d639,0xf3e1128025c7be799090,0x6802a1bfcd0882009617,0x2aa67fef173802cbfe5d,0xfb991009004d3beeee80,0x801242fe78325004b1bf,0x493bfeda6402a5ebf2b2,0xfb74f100aa7ffde74400],#[0x2004a1bfcd010840130f,0xbd7e560]]
set_option maxRecDepth 16000 in
def g255H12 := limbs80 #[#[0x840ce200002044003050,0x934014f0631801c76c20,0x8000500100008500100,0x101031422c40c01c3185,0x11070005c02050040011,0x18c1c23c00c09005c454,0x426150d1000050088004,0x1c02a4866f440091584,0x432110c31c028530114,0xbe51244001205104104,0x21874eb0230500490020,0x18843af09ae534853d8,0x126b59e439a4434883c0,0x93000000082400000000,0x3011c2e8a91cae9c000,0x55769c66b64530f53c80,0x48168000031247d58e2e,0xe538841b96a20510c187,0x23a80000000000005136,0x352cf81a40010ac00000,0x54e56580d99a9b4,0x34ef68b39b0c00036340,0x35980010dc00000000,0xc966ba2b134003c8a664,0x4b46743f44310a3324,0x1b86913b564c00082800,0x2107124b6c00226c001,0xa5b48e913a34f2197040,0x5f4500ab81ed67c0563f,0x4a5a525644d4a6067aaf,0x9af892607648e06d133a,0xb6781a84b84adaa552],#[0x96ca937c0025cc000002,0x2ee08442c0018602,0x20fc00119458,0x31e3abd7115bc,0x53b6d25ac9b36ac0000,0x2021441eb92c63947400,0x6d24e62668400346c36a,0xb0590804289ca2f91625,0x28c0016f891803562b4a,0x1135800202229d66de5a,0xf01c000001031b3c6ffd,0x36500015d455c4a007,0xa5078002b74000003260,0x40000010fb9200256203,0x8a400055a49400006b3e,0x12b40000000038e0002,0x21696e00021b70500000,0x2342980015fe6451a170,0xf8314003e6f31e1d66f6,0xf2c85080000021218364,0x32733850074d800,0x9230535f1580026de118,0x24f339d2854c6372e973,0x9ac00336d6a823825f6f,0xe00022e8000000e9b4e7,0xe28543a50000000000a,0x37655233c0711295363f,0x43ca4002c9868f6596c7,0x1815c40000016ef5161,0x220003b40cca421c5400,0x88b3800093c0010ec003,0x12f63351133e00000000],#[0x519c5e326cd65d894000,0x90000003321ae40012da,0x40018540000010e8adc0,0x16b00000f0003deb3f,0x2c19f8740000010bc000,0x80000002100000001b1a,0x343290ee80016186110c,0x645e761c3a303b424001,0xd445016cfc0038640022,0x640000177ec80000012b,0xec0001e51d325920c001,0xc0000000000036a6365b,0x11480033c421400151,0x33096c38000000000000,0x36beca2d051fa24133b5,0x6cf02e2531501cecd800,0x15f0c9400000072b616,0x34100020d25ca8380000,0xb4918c000ad51f70e400,0xe35e21f30d93b32a3356,0x965c002d152b33d58000,0xb5085044b3d308d2ab85,0xc41617c6b800000204d,0xe10148b32fb68ed393b4,0x31ac000000002833b4,0x33600c4000003434164,0x22fc00000059527e6740,0x246296364800004000,0x338c4e8000000002bf4,0x31dd5df4937140000000,0x546472b61959c5267059,0x5050d7080036564d6403],#[0x80030a400230a05e5aa9,0x7180030d40021780009a,0x2e4b00036a24d2455cb9,0x5265c122c6d80000025,0x573560cb2af427800,0x13cf9cf12d6e916f2f0,0x1cb5248d1c2440000,0x5bae5e4e24fc0035d1b3,0xe9cc1a4ea8c23e608003,0x12dc1d93793000002ac5,0x6622c36d62a76013dc00,0x9e3ebb2c00062d8ec002,0xc432458e540025b11bd0,0x504002a380020a169eae,0x842cc6c119a60fb794f6,0x40a3ee1c38820a80025,0xeb000000301a1c753c00,0x70c4c2ba0b19bc000a81,0x49c0034784b40001,0x215ec640000020cc23,0x25a256a2249b8003060,0x15780011fc0015eeac80,0x60400357c00104400319,0x9c30d71e319588000001,0xc028000000003229557c,0x3942c6283697e662d44b,0x800169800028a7204cd,0xc0b899741c0000013bcf,0x7264c000000000045,0xb434684e63c0000013b8,0x55480000000000031550,0x274e3603e3ff14c00391],#[0x8840611400000032b633,0xc8f113f21c38020811c1,0x6cbab046a2d05235fb70,0xe0000000b194980003c3,0x14df87b2]]
def g255D13 := limbs80 #[#[0x854cab8d61a425d7ffdf,0xa1600576ae758eb9562a,0x21cee67ac528782f1145,0xc180e221c220e1a06160,0xc1460584068500444301,0xe90082d90204880707c6,0x1f690097fe003bec4043,0xfd38043ff0e020ff8c82,0x277ff3c0097feb1012f,0xff18]]
def g255H13 := limbs80 #[#[0x40001338700011042221,0x8d8000000022050041,0x514,0x4babe000008f400000,0xec000000000000000,0x5e001af0034d00800000,0xe840000000002,0x2c000000000000216000,0xa6c00003d1000,0x35a82000d1c00538,0x1c000,0xd440000000003,0xb30210022400026000,0xcbb3c000000000000000,0x5800000caa5315332003,0x217003,0xdd00000e60008e8b8d84,0xc3e83eb8,0x5480000000c10,0x4f0000000027800000,0xc4c33000,0x43425b00032b0015f000,0xca11100305cff,0xb6002070012902c22000,0x44000000033951800c95,0x177560000000000000,0xe8800000,0x1600280071c00000,0xf80000000c6b48000,0x10e3100000000000,0x2420000056c,0x1b5280063e9c1014147c],#[0x966c10016400000003,0x974b40012c0000306000,0x58d35c422f0e25c940,0x1200000c64005260c000,0x840d000003620000048d,0x3d2e300000000001,0x4830d0000078400000,0x18b414c0000047630954,0xc54c7894dc,0xd5f030040005000000,0x8a00000d3e2745400000,0x3db0000007800000]]
def g255D14 (j : Nat) := if j=0 then 0x70c1418802007ff else 0
def g255H14 := limbs80 #[#[0x60094000c8000000000c,0x3100880006f1c04,0x180180000002a0200048,0x3b00d2000140]]
def g255L : Nat → Packing
  | 8 => (6,6,7,0,0,9,0,g255D8)
  | 9 => (120,5,7,3539030,103,13,1238,g255D9)
  | 10 => (560,4,7,6422803,121,15,1302,g255D10)
  | 11 => (459,3,7,2555984,103,15,1192,g255D11)
  | 12 => (101,2,7,589834,68,12,1106,g255D12)
  | 13 => (11,1,7,131073,16,9,1049,g255D13)
  | 14 => (1,0,7,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupShort 1 17 0 5 3 0 g255H9
  | 10 => lookupShort 40 239 5 10 7 1 g255H10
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_3 : block g255 8 3 3=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B8 : block g255 8 0 6=true := (@block_merge g255 8 0 1 5 g255P8_0 (@block_merge g255 8 1 2 3 g255P8_1 g255P8_3))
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_112 : block g255 9 112 8=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B9 : block g255 9 0 120=true := (@block_merge g255 9 0 100 20 (@block_merge g255 9 0 96 4 g255P9_0 g255P9_96) (@block_merge g255 9 100 12 8 g255P9_100 g255P9_112))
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
