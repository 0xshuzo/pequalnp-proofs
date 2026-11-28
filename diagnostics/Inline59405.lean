import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_59405.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_59405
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
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xfffffffffffffffffffe,0xfffefffffffefffffefe,0xfffefffefefaeca0ffff,0xffffffffffffffffffff,0xfffefffefffffffeffff,0xfefefffefffefefaeca0]))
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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

private def sixWordsP0 : Array Nat := #[44127031003146,44127031068939,150094074742794,22011774566417,39724689458181,150094075005966,44127031266318,150094074808587,39603960619041,150680488804482,145691733197829,39724689589767,71541288091728,176482353815586,176094196531722,36852967145733,37555731497739,44023549141026,176478058782753,143625855959586,143082576183456,176068426367106,141978752811168,141858491891844,44127031001098,150094074740746,143522775434766,18713189552148,24219421442579,36356915987476,37555731695118,176508124004874,147497869672608,176094196564104,144186399555744,39724689984525,149576665432194,144083318767752,176077016432772,167246429454468,18970891522128,36439039672581,36439039804167,176064131334273,41811607363617,74852758208592,176094196597515,142526344331553,15449200820384,6064569319809,11579374436994,37969658905098,30842362071065,142979495395464,143522775237387,6185298166916,8272216072352,11682856306824,37969658912808,7859892912674,36852967153700,147497869672481,39668386235155,11167051285026]
private def sixWordsP1 : Array Nat := #[176508124012584,5652246167841,42357076533408,48438842630178,143625855959074,22011774702099,147394788884616,176478058782725,6185298166145,153991958921346,176482353815562,11682856305282,149705516417058,7756812157064,7756812132392,37941783044256,36439040198925,160623489220740,150809339789472,145290222928032,36305375600676,37426379104296,44564723277984,45127372513314,11553503969416,36356916513820,20920836296724,27543776530452,39045606416544,27543777056796,143625853928453,176132850778129,36456220067342,44087993434385,45127372537986,55057487831073,176490943881221,6186902487329,15423330353312,6051634087044,14895156306080,36305375625348,176508124012554,11684460626466,14341048926368,14353984159904,149576665432098,37555731431946,7846957679138,176546778251281,22063247066117,145157076910113,36456219836552,149686052849674,36439039705220,154120809906209,38530202501256,37555731431434,145157076910209,145824879215652,18713190078492,24219421315089,149705516417184,176490943881252]
private def sixWordsP2 : Array Nat := #[36356916119062,39668386629913,48980016767136,48434547597345,154120809906336,24219421446675,20920836428310,143522775179304,22282361638992]
private def sixWords : Array (Array Nat) := #[sixWordsP0,sixWordsP1,sixWordsP2]
private def sixMenuStartsP0 : Array Nat := #[0,1,19,66,97,113,129,145,161,177,193,211,258,289,306,339,388,451,497,517,595,642,673,689,705,721,737,753,769,785,801,817,833,849,865,881,898,934,1031,1144,1269,1349,1427,1475,1522,1558,1650,1687,1794,1827,1874,1905,1922,1953,1970,2005,2083,2130,2162,2195,2244,2307,2354,2386]
private def sixMenuStartsP1 : Array Nat := #[2419,2465,2484,2546,2577,2593,2609,2627,2675,2721,2738,2770,2803,2850,2881,2899,2945,2961,2979,3025,3042,3073,3090,3125,3203,3251,3299,3350,3443,3491,3540,3604,3666,3698,3731,3779,3828,3889,3905,3921,3937,3953,3970,4003,4049,4066,4099,4147,4193,4212,4274,4306,4337,4354,4387,4433,4449,4465,4481,4497,4513,4529,4545,4563]
private def sixMenuStartsP2 : Array Nat := #[4612,4675,4721,4737,4754,4788,4853,4933,5014,5108,5172,5237,5316,5380,5445,5522,5558,5650,5686,5779,5827,5877,5955,6008,6134,6228,6292,6357,6438,6530,6563,6613,6691,6738,6772,6834,6867,6917,6998,7096,7220,7283,7329,7347,7395,7442,7478,7573,7651,7698,7731,7781,7858,7891,7938,7970,8005,8085,8165,8245,8324,8387,8434,8466]
private def sixMenuStartsP3 : Array Nat := #[8505,8646,8738,8775,8888,9013,9091,9137,9154,9190,9281,9297,9314,9345,9361,9377,9394,9427,9474,9505,9521,9538,9569,9586,9619,9666]
private def sixMenuStarts : Array (Array Nat) := #[sixMenuStartsP0,sixMenuStartsP1,sixMenuStartsP2,sixMenuStartsP3]
private def sixMenuWordsP0 : Array Nat := #[3,3,28,95,24,25,68,24,94,25,14,46,98,7,49,103,7,72,71,1,5,5,15,105,3,28,52,113,3,28,52,117,0,1,5,6,7,6,60,118,7,8,50,75,74,51,121,58,17,76,96,5,29,97,47,26,5,6,1,5,6,69,70,99]
private def sixMenuWordsP1 : Array Nat := #[0,2,49,55,71,72,100,1,2,6,9,16,30,36,73,2,14,16,36,48,0,1,7,9,16,5,6,30,1,9,37,56,104,10,50,57,74,75,106,3,28,4,17,51,58,76,110,111,10,31,28,52,114,28,52,20,4,41,0,1,41,8,15,41]
private def sixMenuWordsP2 : Array Nat := #[60,115,1,6,42,77,116,0,7,0,2,6,0,1,7,42,15,41,61,61,119,4,8,4,8,48,2,11,16,27,30,8,14,27,36,78,7,21,79,5,6,29,120,43,77,2,29,0,2,5,0,2,18,4,8,20,4,31,10,59,122,19,7,46]
private def sixMenuWordsP3 : Array Nat := #[48,55,101,2,15,48,55,102,15,25,56,14,15,56,3,57,107,3,10,51,57,108,109,3,50,58,0,3,51,3,10,59,112,14,31,32,59,49,60,4,15,7,11,46,4,15,24,14,19,31,123,62,39,33,9,22,6,39,0,1,5,1,5,23]
private def sixMenuWordsP4 : Array Nat := #[22,34,82,4,11,35,10,1,2,6,7,7,65,7,43,8,1,8,27,90,91,53,63,21,13,86,88,64,124,5,38,62,9,33,38,80,39,80,81,38,6,6,125,1,6,30,69,0,2,22,23,47,1,2,16,21,36,0,1,7,16,21,23,1]
private def sixMenuWordsP5 : Array Nat := #[2,21,33,10,19,20,53,0,4,8,10,84,0,2,17,85,50,53,63,85,10,13,21,33,64,17,63,0,10,17,31,33,86,10,87,0,13,17,19,20,21,0,13,19,0,34,82,4,19,20,64,79,0,4,10,0,1,4,6,9,35,37,70,2]
private def sixMenuWordsP6 : Array Nat := #[4,9,11,35,37,23,49,65,84,1,6,23,42,0,1,9,37,42,0,2,18,38,43,127,8,65,4,8,38,4,8,18,22,43,4,18,47,0,6,16,27,30,44,5,27,5,9,21,1,7,9,16,21,0,1,7,9,16,89,0,1,9,11,23]
private def sixMenuWordsP7 : Array Nat := #[35,42,44,5,6,30,39,1,39,81,35,1,6,11,1,6,23,7,11,1,2,9,37,89,128,0,2,5,62,129,0,8,18,8,18,1,2,11,2,9,11,35,37,4,66,2,66,130,11,23,1,2,1,6,7,11,22,11,18,34,43,44,0,1]
private def sixMenuWordsP8 : Array Nat := #[11,22,35,0,1,22,44,131,4,32,34,92,0,32,132,4,32,4,20,0,2,3,4,10,20,22,83,126,0,3,13,17,33,53,3,88,3,4,10,19,24,32,34,3,4,10,14,19,31,32,34,4,8,18,23,38,4,9,44,133,1,93,2,27]
private def sixMenuWordsP9 : Array Nat := #[90,91,93,134,54,135,40,136,40,83,7,13,26,5,13,26,5,13,45,12,12,45,87,26,67,5,26,67,5,67]
private def sixMenuWords : Array (Array Nat) := #[sixMenuWordsP0,sixMenuWordsP1,sixMenuWordsP2,sixMenuWordsP3,sixMenuWordsP4,sixMenuWordsP5,sixMenuWordsP6,sixMenuWordsP7,sixMenuWordsP8,sixMenuWordsP9]
private def sixMenuAtP0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,6,1,1,0,0,0,7,0,0,0,0,8,0,0,0,0,0,0]
private def sixMenuAtP1 : Array Nat := #[9,0,0,0,0,0,0,10,0,0,0,11,12,13,14,15,16,17,1,0,18,19,20,21,0,0,0,0,0,22,23,24,0,25,0,26,0,0,27,28,29,0,4,0,0,30,0,0,0,0,31,0,0,0,0,32,0,33,0,31,0,34,0,0]
private def sixMenuAtP2 : Array Nat := #[0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,38,39,40,41,42,43,31,44,0,0,45,1,1,46,1,47,1,1,1,1,1,46,48,0,1,1,49,50,0]
private def sixMenuAtP3 : Array Nat := #[51,52,53,54,0,0,55,0,0,56,57,0,0,58,59,60,61,61,62,0,63,0,64,0,0,0,65,0,66,67,0,68,0,0,0,69,0,0,8,0,7,70,71,72,0,0,0,0,0,73,74,0,0,0,0,0,0,75,65,75,76,77,65,0]
private def sixMenuAtP4 : Array Nat := #[0,0,78,53,0,0,0,0,3,0,0,0,0,53,3,0,53,0,79,0,0,0,0,80,0,0,81,82,0,83,0,3,0,0,80,9,32,32,0,0,0,0,84,0,32,85,86,87,0,0,88,89,0,90,91,92,93,0,94,95,96,0,97,0]
private def sixMenuAtP5 : Array Nat := #[98,0,0,0,99,97,7,8,8,0,0,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,101,0,102,0,103,0,0,0,104,103,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,106,0,0,0]
private def sixMenuAtP6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,106,0,0,0,0,0,107,108,109,110,34,1,1,1,80,111,0,0,112,65,113,114,68,0,0,0,0,0,0,0,0,115,78,14,0,116,117,118,65,0,0,0,53,0,117,0,80,0,0,0,119,51,83]
private def sixMenuAtP7 : Array Nat := #[0,0,0,53,53,51,0,65,0,108,0,0,0,0,0,120,0,121,122,0,0,0,28,28,81,123,0,0,124,0,83,122,122,28,0,53,0,0,0,0,0,0,5,0,0,0,78,125,0,0,126,127,128,129,130,0,35,0,0,0,36,131,0,0]
private def sixMenuAtP8 : Array Nat := #[131,131,0,132,0,0,133,0,0,0,0,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,63,156,157,0,158,159,160,65,161,162,39,116,163,63,69,164,165,166,167,168,169,170,0,171,172,173,65,174,76,175,176]
private def sixMenuAtP9 : Array Nat := #[177,178,179,180,180,181,0,77,182,183,184,185,186,187,0,112,188,188,53,0,189,0,0,0,190,191,192,193,1,194,195,196,197,53,198,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,199,0,0,0,0,0,0,0,0,68,0,200,107,0,201,0,0,0,0,0,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP12 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP13 : Array Nat := #[0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,0,0,202,0,0,0,0,0,0,0,0,0,0,0,0,0,0,203,204,0,0,0,0,0,0,0,0,205,205,0,0,0]
private def sixMenuAtP14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP16 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP17 : Array Nat := #[0,0,0,0,0,206,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,205,0,205,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31]
private def sixMenuAtP18 : Array Nat := #[0,0,0,0,0,0,0,207,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,205,0,0,0,0,0,0,0,0,0,0,202,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP19 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP20 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,208,0,0,0,0,0,0,209,0,0,210,0,0,0,0,0,0,0,211,105,202,122,207,0,207,0,0,0,0,0,0,0,212,213,0,0,0,213,0,0,0,0,0,0,0,0,0,212,213,0,0,0,0]
private def sixMenuAtP21 : Array Nat := #[212,212,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP22 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP23 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP24 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP25 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,108,207,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,108,0,0,207,0,0,0,0,0,0]
private def sixMenuAtP26 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,212,0,212,212,0,212,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP27 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,131,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,207,0,0,0,0,0,0,0,0,0,0,0,212,0,0,0,108,211,0,0,0,0,0,0,0,202]
private def sixMenuAtP28 : Array Nat := #[0,0,0,0,214,0,0,0,0,207,207,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,215,0,0,216,0,0,217,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP29 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP30 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP31 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAt : Array (Array Nat) := #[sixMenuAtP0,sixMenuAtP1,sixMenuAtP2,sixMenuAtP3,sixMenuAtP4,sixMenuAtP5,sixMenuAtP6,sixMenuAtP7,sixMenuAtP8,sixMenuAtP9,sixMenuAtP10,sixMenuAtP11,sixMenuAtP12,sixMenuAtP13,sixMenuAtP14,sixMenuAtP15,sixMenuAtP16,sixMenuAtP17,sixMenuAtP18,sixMenuAtP19,sixMenuAtP20,sixMenuAtP21,sixMenuAtP22,sixMenuAtP23,sixMenuAtP24,sixMenuAtP25,sixMenuAtP26,sixMenuAtP27,sixMenuAtP28,sixMenuAtP29,sixMenuAtP30,sixMenuAtP31]
private def atSix (v : Array (Array Nat)) (i : Nat) : Nat := ((v[i/64]?).getD #[])[i%64]?.getD 0
private def sixOffset : Nat → Nat → Nat
  | 191, 6 => 0
  | 191, 7 => 3
  | 191, 8 => 60
  | 191, 9 => 332
  | 191, 10 => 611
  | 191, 11 => 675
  | 191, 12 => 682
  | 255, 8 => 683
  | 255, 9 => 703
  | 255, 10 => 933
  | 255, 11 => 1421
  | 255, 12 => 1851
  | 255, 13 => 2020
  | 255, 14 => 2038
  | _, _ => 0
private def inlineMenu (m k i : Nat) : List Nat :=
  if m == 191 || m == 255 then
    let mnum := atSix sixMenuAt (sixOffset m k+i)
    let offsetCode := atSix sixMenuStarts mnum
    (List.range (offsetCode % 16)).map (fun j => atSix sixWords (atSix sixMenuWords (offsetCode / 16+j)))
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

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,2]⟩,⟨.or,[5,6]⟩,⟨.or,[1,8]⟩,⟨.or,[6,8]⟩,⟨.or,[3,9]⟩,⟨.or,[1,7]⟩,⟨.or,[7,9]⟩,⟨.and,[13,12]⟩,⟨.and,[11,4]⟩,⟨.and,[5,3]⟩,⟨.and,[2,0]⟩,⟨.and,[14,10]⟩,⟨.or,[15,16]⟩,⟨.or,[20,17]⟩,⟨.or,[21,18]⟩,⟨.or,[22,19]⟩], 23⟩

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
def K5 := extendKnown [] 1 [(17,[66,50])]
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
def K21 := extendKnown K5 4 [(21,[]),(37,[84]),(42,[16,50,84]),(69,[100,84]),(81,[66,50,99,83]),(84,[32,16,65,49,99,83]),(138,[16,50,116,84,101]),(162,[16,82,50,116,100]),(168,[48,16,82,116,100]),(193,[98,50,116,83,84]),(194,[16,98,50,116,83,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) V5 low21 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfdf00fff81fc7e3ffb,0xe01fff03f8fc7ff7c03f])),(BitVec.ofNat 152 (word80 [0x45c09245142904808b,0x81248a28520901170249]))),((BitVec.ofNat 152 (word80 [0xe6a8703ffe007fc7cd,0x50e07ffc00ff8f9aa1c0])),(BitVec.ofNat 152 (word80 [0x96a9b6d618b228112d,0x536dac316450225aa6db]))),((BitVec.ofNat 152 (word80 [0xfbb781ffffff8007f7,0x6f03ffffff000feede07])),(BitVec.ofNat 152 (word80 [0x235249820c0312204,0x6a49304180624408d492]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8])),(BitVec.ofNat 152 (word80 [0x249204100400400,0x4924082008008000924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g39C : List ColumnInfo := [(2,0,37,0,4)]
def g39A : List (List Nat) := [[],[32]]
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
theorem g39G : graphValid g39 (boundsBefore K21) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low39 : Lower true (varsX 39) (graphGoal 39) 5 := lower_forest (g:=g39) (i:=0) (hints:=82) (before_sound K21 V21) g39G g39T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K39 := extendKnown K21 5 [(39,[]),(43,[16,50]),(45,[49]),(46,[16,32,48]),(83,[66,50,101]),(106,[48,97,82,66,65]),(116,[64,81,98,48,49,50]),(139,[16,50,117,101]),(141,[49,117,101]),(142,[16,32,48,117,101]),(180,[80,65,114,48,50,99]),(201,[49,98,66,117]),(210,[16,64,114,48,50,101,83]),(232,[48,97,82,65,114,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V21 low39 (by decide +kernel)
def g51Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6de3fff03fff1ffe6,0xde3fff03fff1ffe6de3f])),(BitVec.ofNat 152 (word80 [0x648490a2850240206,0x48490a28502402064849]))),((BitVec.ofNat 152 (word80 [0x19e9c0fffc07fe3f19,0xe9c0fffc07fe3f19e9c0])),(BitVec.ofNat 152 (word80 [0x50e8db2c3161408450,0xe8db2c3161408450e8db]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xece607fffff8003fec,0xe607fffff8003fece607])),(BitVec.ofNat 152 (word80 [0x8a7b6b04185892808,0xa7b6b04185892808a7b6]))),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8])),(BitVec.ofNat 152 (word80 [0x891524c08206003089,0x1524c082060030891524]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g51C : List ColumnInfo := []
def g51A : List (List Nat) := [[],[80,65]]
def g51D3 (j : Nat) := if j=0 then 0xf else 0
def g51L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g51D3)
  | _ => emptyPacking
def g51I (_ _ : Nat) : Option (Nat × Nat) := none
def g51 : Forest := ⟨51,3,fun i => g51Y[i]?.getD (0,0),g51C,g51A,g51L,g51I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51P3_0 : block g51 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g51B3 : block g51 3 0 1=true := g51P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51T : checkedTables g51 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g51 0 0 0 = true)
  · exact (rfl : block g51 1 0 0 = true)
  · exact (rfl : block g51 2 0 0 = true)
  · exact g51B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g51G : graphValid g51 (boundsBefore K39) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low51 : Lower true (varsX 51) (graphGoal 51) 4 := lower_forest (g:=g51) (i:=0) (hints:=84) (before_sound K39 V39) g51G g51T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K51 := extendKnown K39 4 [(51,[]),(54,[32]),(57,[49,33]),(60,[32,49]),(75,[16,67,101]),(78,[16,32,67,101]),(90,[96,49,32,33,81]),(105,[49,33,100]),(108,[32,49,100]),(147,[117,101]),(150,[32,117,101]),(153,[49,33,117,101]),(156,[32,49,117,101]),(216,[96,49,32,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V51 : Known true K51 := extend_ok (m:=51) V39 low51 (by decide +kernel)
def g53Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf3e58e3ffc1ffcff3e,0x58e3ffc1ffcff3e58e3f])),(BitVec.ofNat 152 (word80 [0x200012490842080200,0x1249084208020001249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfcfa71c7ffe0ff3fcf,0xa71c7ffe0ff3fcfa71c7])),(BitVec.ofNat 152 (word80 [0x400024921084100400,0x2492108410040002492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff0e81f8ffff003ff0,0xe81f8ffff003ff0e81f8])),(BitVec.ofNat 152 (word80 [0x804ec924a108a2a804,0xec924a108a2a804ec924]))),((BitVec.ofNat 152 (word80 [0x19fe00ffffffc001,0x9fe00ffffffc0019fe00])),(BitVec.ofNat 152 (word80 [0xa99c924c210c030a9,0x9c924c210c030a99c924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g53C : List ColumnInfo := [(16,0,37,0,4)]
def g53A : List (List Nat) := [[],[84],[32],[32,84]]
def g53D4 (j : Nat) := if j=0 then 0x1f else 0
def g53L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g53D4)
  | _ => emptyPacking
def g53I (_ _ : Nat) : Option (Nat × Nat) := none
def g53 : Forest := ⟨53,4,fun i => g53Y[i]?.getD (0,0),g53C,g53A,g53L,g53I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53P4_0 : block g53 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g53B4 : block g53 4 0 1=true := g53P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53T : checkedTables g53 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g53 0 0 0 = true)
  · exact (rfl : block g53 1 0 0 = true)
  · exact (rfl : block g53 2 0 0 = true)
  · exact (rfl : block g53 3 0 0 = true)
  · exact g53B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g53G : graphValid g53 (boundsBefore K51) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low53 : Lower true (varsX 53) (graphGoal 53) 5 := lower_forest (g:=g53) (i:=0) (hints:=2) (before_sound K51 V51) g53G g53T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K53 := extendKnown K51 5 [(53,[]),(101,[84,100]),(149,[117,101]),(169,[80,114,50,64,67,100]),(172,[80,16,114,49,66,100]),(195,[96,33,113,64,81]),(202,[16,114,50,67,101,84]),(212,[32,16,97,49,117]),(225,[114,50,84,100,67]),(226,[16,114,50,84,100,67])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V53 : Known true K53 := extend_ok (m:=53) V51 low53 (by decide +kernel)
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
theorem g85G : graphValid g85 (boundsBefore K53) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 7 := lower_forest (g:=g85) (i:=0) (hints:=2) (before_sound K53 V53) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K53 7 [(85,[]),(165,[84,118]),(170,[16,50,84,118]),(197,[100,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V53 low85 (by decide +kernel)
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
theorem g31G : graphValid g31 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 6 := lower_forest (g:=g31) (i:=0) (hints:=4146) (before_sound K85 V85) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K85 6 [(31,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V85 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc01ff87fc3fff00,0xffff1ffed2e680007c1f])),(BitVec.ofNat 152 (word80 [0x222894451108808a4a,0xa02444252268a5294a5]))),((BitVec.ofNat 152 (word80 [0xffffe0007ffc3ffff,0xffffe11773400f83e0])),(BitVec.ofNat 152 (word80 [0x40b018162050082c0c,0x2c140089146346318c63]))),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,0xff001ffce8f541f0001f])),(BitVec.ofNat 152 (word80 [0x84c120980261113010,0x30588900a8d154a5294a]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,0xffffe0005f98fe0003e0])),(BitVec.ofNat 152 (word80 [0x701c0e0438221c060,0x40600e104b9898c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80201000400020080,0x80801000000021084210]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(1,0,46,0,5),(2,0,45,0,5),(4,0,43,0,5),(8,0,39,0,5),(5,0,42,0,4),(10,0,37,0,4)]
def g47A : List (List Nat) := [[],[49],[16,50],[16,32,48],[32],[32,49],[48,16,33],[48,33]]
def g47D4 := limbs80 #[#[0x9bd89544426d6215110,0x31825f635474]]
def g47D5 := limbs80 #[#[0x3527f7bbf6f4050110,0x5f405d50654155045435,0x66ad0941001546b525d4,0xc08024050462b13e3bb,0x4040201642000001201]]
def g47H5 (j : Nat) := if j=0 then 0xa00029000001000080 else 0
def g47D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x3140cc503]]
def g47H6 := limbs80 #[#[0x200e100000003c700002,0x93490500140000c,0x10000815900000000000,0x80000c00000170000c6d,0x840]]
def g47D7 (j : Nat) := if j=0 then 0x1605f else 0
def g47H7 := limbs80 #[#[0x901ca8f4c0000009330f,0x86d44d40011]]
def g47L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g47D4)
  | 5 => (10,2,3,262147,34,7,1030,g47D5)
  | 6 => (3,1,3,0,0,6,0,g47D6)
  | 7 => (1,0,3,0,0,0,0,g47D7)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 13 0 6 2 2 g47H5
  | 6 => lookupShort 4 41 1 8 4 2 g47H6
  | 7 => lookupShort 3 17 2 7 2 3 g47H7
  | _ => fun _ => none
def g47 : Forest := ⟨47,7,fun i => g47Y[i]?.getD (0,0),g47C,g47A,g47L,g47I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P4_0 : block g47 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B4 : block g47 4 0 3=true := g47P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_0 : block g47 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P5_1 : block g47 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B5 : block g47 5 0 10=true := (@block_merge g47 5 0 1 9 g47P5_0 g47P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g47P6_0 : block g47 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g47B6 : block g47 6 0 3=true := g47P6_0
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
theorem low47 : Lower true (varsX 47) (graphGoal 47) 8 := lower_forest (g:=g47) (i:=0) (hints:=4146) (before_sound K31 V31) g47G g47T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K47 := extendKnown K31 8 [(47,[]),(143,[117,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff007fe1ff0fffc03f,0xf0ffffffe85e1a00f0ff])),(BitVec.ofNat 152 (word80 [0xa0501440220028280,0xa2020020880612111111]))),((BitVec.ofNat 152 (word80 [0xffff8001fff0ffffc0,0xff0ff00c35f90f0000])),(BitVec.ofNat 152 (word80 [0xac26158854022b030a,0xc41422420835b9777777]))),((BitVec.ofNat 152 (word80 [0xfffffffe0000ffffff,0xff000fff33b526f00f0f])),(BitVec.ofNat 152 (word80 [0x3008060018440c0403,0x184080303104222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff,0xfffff000134bf8000ff0])),(BitVec.ofNat 152 (word80 [0xc0b058116088b0282c,0xa00b040348e8cccccc]))),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc060018000c03030,0x8c08c08468840888888]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(0,2,21,32,5),(2,0,53,0,5),(16,0,39,0,5),(1,0,54,0,4),(4,0,51,0,4),(32,2,21,0,4)]
def g55A : List (List Nat) := [[],[32]]
def g55D4 (j : Nat) := if j=0 then 0x57d4d20 else 0
def g55D5 (j : Nat) := if j=0 then 0xc8404fd20 else 0
def g55H5 (j : Nat) := if j=0 then 0x3 else 0
def g55D6 (j : Nat) := if j=0 then 0x232a8bf else 0
def g55H6 (j : Nat) := if j=0 then 0x1 else 0
def g55L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g55D4)
  | 5 => (1,1,3,0,0,0,0,g55D5)
  | 6 => (1,0,3,0,0,0,0,g55D6)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g55H5
  | 6 => lookupShort 1 2 0 2 0 0 g55H6
  | _ => fun _ => none
def g55 : Forest := ⟨55,6,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P4_0 : block g55 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B4 : block g55 4 0 1=true := g55P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P5_0 : block g55 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B5 : block g55 5 0 1=true := g55P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55P6_0 : block g55 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g55B6 : block g55 6 0 1=true := g55P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55T : checkedTables g55 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact g55B4
  · exact g55B5
  · exact g55B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K47) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 7 := lower_forest (g:=g55) (i:=0) (hints:=82) (before_sound K47 V47) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K47 7 [(55,[]),(61,[49]),(109,[49,100]),(151,[117,101]),(157,[49,117,101]),(179,[80,65,114,50,99]),(182,[80,65,114,48,50,99]),(185,[80,65,114,49,98]),(188,[80,65,114,48,49,33,97]),(217,[49,98,117]),(218,[16,64,114,48,101,82]),(220,[32,49,96,16,117]),(242,[16,64,114,48,83,99,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V47 low55 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf001ff87fe1fffc01f,0xffffffc3665ce0007fe0])),(BitVec.ofNat 152 (word80 [0xa054051024400a8540,0xa090008a625820318c63]))),((BitVec.ofNat 152 (word80 [0xfffe0007ffe1ffffe0,0xff87ffcb173a60f801f])),(BitVec.ofNat 152 (word80 [0xc11826208804230184,0xc02109002031a65294a5]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffff80001ffffff,0xf0007ffccfd11df0001f])),(BitVec.ofNat 152 (word80 [0x260480130884c0601,0x2c21200c7c008a5294a]))),((BitVec.ofNat 152 (word80 [0x1ffffff,0xffff80004d2fe80003e0])),(BitVec.ofNat 152 (word80 [0xb817045c111702816,0xb005c100d27c9ce739c]))),((BitVec.ofNat 152 (word80 [0xfffffffffffe000000,0x33aa61bfffc00])),(BitVec.ofNat 152 (word80 [0xc0180060001803018,0xc046021180611084210]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(0,16,42,1,5),(16,0,43,0,5),(1,16,42,0,4),(2,0,57,0,4),(8,0,51,0,4)]
def g59A : List (List Nat) := [[],[49]]
def g59D4 (j : Nat) := if j=0 then 0x5bd4941 else 0
def g59D5 := limbs80 #[#[0x260d140ff41fd41fd21,0x2012]]
def g59H5 (j : Nat) := if j=0 then 0x2 else 0
def g59D6 (j : Nat) := if j=0 then 0x18d09f else 0
def g59H6 := limbs80 #[#[0x10000000000000000000,0x3c000000,0x54000000048000]]
def g59L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g59D4)
  | 5 => (3,1,3,0,0,5,0,g59D5)
  | 6 => (1,0,3,0,0,0,0,g59D6)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g59H5
  | 6 => lookupShort 1 43 0 5 2 1 g59H6
  | _ => fun _ => none
def g59 : Forest := ⟨59,6,fun i => g59Y[i]?.getD (0,0),g59C,g59A,g59L,g59I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P4_0 : block g59 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B4 : block g59 4 0 1=true := g59P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P5_0 : block g59 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B5 : block g59 5 0 3=true := g59P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59P6_0 : block g59 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g59B6 : block g59 6 0 1=true := g59P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59T : checkedTables g59 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g59 0 0 0 = true)
  · exact (rfl : block g59 1 0 0 = true)
  · exact (rfl : block g59 2 0 0 = true)
  · exact (rfl : block g59 3 0 0 = true)
  · exact g59B4
  · exact g59B5
  · exact g59B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g59G : graphValid g59 (boundsBefore K55) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low59 : Lower true (varsX 59) (graphGoal 59) 7 := lower_forest (g:=g59) (i:=0) (hints:=4148) (before_sound K55 V55) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K55 7 [(59,[]),(62,[32]),(79,[16,66,50,101]),(91,[16,67,101]),(94,[16,32,67,101]),(121,[80,65,33,99,50]),(122,[96,49,32,81]),(124,[80,65,32,99,49]),(155,[117,101]),(158,[32,117,101]),(248,[96,49,32,81,113,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V55 low59 (by decide +kernel)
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
theorem g87G : graphValid g87 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low87 : Lower true (varsX 87) (graphGoal 87) 8 := lower_forest (g:=g87) (i:=0) (hints:=98) (before_sound K59 V59) g87G g87T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K87 := extendKnown K59 8 [(87,[]),(205,[49,100,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V87 : Known true K87 := extend_ok (m:=87) V59 low87 (by decide +kernel)
def g103Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffc03fe1fe1fff00f,0xf87f87ffff856420703f])),(BitVec.ofNat 152 (word80 [0x50282814404400a0a0,0x51011002098064049249]))),((BitVec.ofNat 152 (word80 [0x7fffc001ffe1ffff0,0x7ff87f01c9c9c381c0])),(BitVec.ofNat 152 (word80 [0x60b03058828042c0c1,0x620a01042181c98db6db]))),((BitVec.ofNat 152 (word80 [0x7ffffffe0001fffff,0xff80007ff233d69c0e07])),(BitVec.ofNat 152 (word80 [0x80c040600308830101,0x800c2208021380892492]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf800000000001fffff,0xffffff80013c2ae00ff8])),(BitVec.ofNat 152 (word80 [0x50282811411140a0a,0x500050402c02724924]))),((BitVec.ofNat 152 (word80 [0xffffffffffffe00000,0xce2917ff000])),(BitVec.ofNat 152 (word80 [0x60303001800180c0c,0x4604460846010724924]))),(0x0,0x0),(0x0,0x0)]
def g103C : List ColumnInfo := [(2,0,101,0,5)]
def g103A : List (List Nat) := [[],[101],[32],[32,101]]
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
def K103 := extendKnown K87 6 [(103,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V87 low103 (by decide +kernel)
def g107Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff007fffc3fff003fe,0x1ff0fff0d8de240f00f0])),(BitVec.ofNat 152 (word80 [0x2a1505048802a0a814,0x41220022981624333333]))),((BitVec.ofNat 152 (word80 [0xffff807ffc3ffffc00,0x1fff0fff3c349bf00f0f])),(BitVec.ofNat 152 (word80 [0xc0606010080c03018,0x80402040180413111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff80003fffffff,0xe0000fff23b56600f00f])),(BitVec.ofNat 152 (word80 [0x30180826111304c120,0x984448021b064666666]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffff,0xfffff000134bf800fff0])),(BitVec.ofNat 152 (word80 [0x40a050482224090240,0x12000904024988888888]))),((BitVec.ofNat 152 (word80 [0xffffffffffc0000000,0xcea8c5ff0000])),(BitVec.ofNat 152 (word80 [0x80c0607000380e0381,0x1c088e0846a8c0cccccc]))),(0x0,0x0),(0x0,0x0)]
def g107C : List ColumnInfo := [(1,0,106,0,5)]
def g107A : List (List Nat) := [[],[96,81]]
def g107D5 (j : Nat) := if j=0 then 0x3f else 0
def g107L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g107D5)
  | _ => emptyPacking
def g107I (_ _ : Nat) : Option (Nat × Nat) := none
def g107 : Forest := ⟨107,5,fun i => g107Y[i]?.getD (0,0),g107C,g107A,g107L,g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P5_0 : block g107 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B5 : block g107 5 0 1=true := g107P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact (rfl : block g107 4 0 0 = true)
  · exact g107B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 6 := lower_forest (g:=g107) (i:=0) (hints:=4149) (before_sound K103 V103) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K103 6 [(107,[]),(110,[32]),(115,[16,67,101]),(118,[16,32,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V103 low107 (by decide +kernel)
def g117Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7fff00ff3fc7ff01f,0xffc7ff1fd62200f0f0ff])),(BitVec.ofNat 152 (word80 [0x102020202008002040,0x80800200000011111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf80ffff003ff8fffe0,0x3ff8ffe3c0d90f0f0f0f])),(BitVec.ofNat 152 (word80 [0x204040404010004081,0x1000400000022222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffc000fffff,0xc000fffc2f0df0000ff0])),(BitVec.ofNat 152 (word80 [0x4282828280a1228102,0xa1228008f0944444444]))),((BitVec.ofNat 152 (word80 [0xfff0000000000fffff,0xffff00002a7a000ff000])),(BitVec.ofNat 152 (word80 [0x830b0b0b0ac24b0a14,0x2c00b0492a7acccccccc]))),((BitVec.ofNat 152 (word80 [0xfffffffffffff00000,0x3996fff00000])),(BitVec.ofNat 152 (word80 [0x40c0c0c03000c0c18,0x3024c092309688888888]))),(0x0,0x0),(0x0,0x0)]
def g117C : List ColumnInfo := [(32,0,85,0,7)]
def g117A : List (List Nat) := [[],[100],[32],[32,100]]
def g117D7 (j : Nat) := if j=0 then 0x3f else 0
def g117L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g117D7)
  | _ => emptyPacking
def g117I (_ _ : Nat) : Option (Nat × Nat) := none
def g117 : Forest := ⟨117,7,fun i => g117Y[i]?.getD (0,0),g117C,g117A,g117L,g117I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117P7_0 : block g117 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g117B7 : block g117 7 0 1=true := g117P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117T : checkedTables g117 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g117 0 0 0 = true)
  · exact (rfl : block g117 1 0 0 = true)
  · exact (rfl : block g117 2 0 0 = true)
  · exact (rfl : block g117 3 0 0 = true)
  · exact (rfl : block g117 4 0 0 = true)
  · exact (rfl : block g117 5 0 0 = true)
  · exact (rfl : block g117 6 0 0 = true)
  · exact g117B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g117G : graphValid g117 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low117 : Lower true (varsX 117) (graphGoal 117) 8 := lower_forest (g:=g117) (i:=0) (hints:=2) (before_sound K107 V107) g117G g117T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K117 := extendKnown K107 8 [(117,[]),(167,[80,49,114,65,16,98]),(171,[80,33,113,67,49,99]),(173,[80,114,67,48,98]),(174,[80,16,114,67,49,50,99]),(181,[84,118]),(199,[96,49,114,65,16,81,82]),(234,[16,114,50,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V117 : Known true K117 := extend_ok (m:=117) V107 low117 (by decide +kernel)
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
theorem g203G : graphValid g203 (boundsBefore K117) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low203 : Lower true (varsX 203) (graphGoal 203) 7 := lower_forest (g:=g203) (i:=0) (hints:=4150) (before_sound K117 V117) g203G g203T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K203 := extendKnown K117 7 [(203,[]),(206,[32]),(211,[16,67,118]),(214,[16,32,67,118]),(233,[48,16,33,98,66,84]),(236,[48,33,16,97,65,84]),(241,[64,113,33,83,32]),(244,[64,113,32,83,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V203 : Known true K203 := extend_ok (m:=203) V117 low203 (by decide +kernel)
def g213Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe03f9fc0fff9ff01,0xfcfe3ff3e4a00f00f0ff])),(BitVec.ofNat 152 (word80 [0x204081008208100204,0x8040020000111111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffc01fff03fe7ffe,0xffc7fcf140f00f0f0f])),(BitVec.ofNat 152 (word80 [0x408102010410200408,0x10080040000222222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf000001ffffc007fff,0xff0007ff1e6000f00ff0])),(BitVec.ofNat 152 (word80 [0x891224520822454891,0x209094805e6888888888]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffe00000007fff,0xfffff8000a1f00fff000])),(BitVec.ofNat 152 (word80 [0x20408041040801020,0x40200100000444444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x19bfff000000])),(BitVec.ofNat 152 (word80 [0xc18301820830060c1,0x82c1260a99b888888888]))),(0x0,0x0)]
def g213C : List ColumnInfo := [(16,0,197,0,7)]
def g213A : List (List Nat) := [[],[116],[98],[98,116],[32],[32,116],[32,96],[32,96,116],[96,32],[96,32,116],[96],[96,116]]
def g213D7 (j : Nat) := if j=0 then 0x3f else 0
def g213L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g213D7)
  | _ => emptyPacking
def g213I (_ _ : Nat) : Option (Nat × Nat) := none
def g213 : Forest := ⟨213,7,fun i => g213Y[i]?.getD (0,0),g213C,g213A,g213L,g213I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213P7_0 : block g213 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g213B7 : block g213 7 0 1=true := g213P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213T : checkedTables g213 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g213 0 0 0 = true)
  · exact (rfl : block g213 1 0 0 = true)
  · exact (rfl : block g213 2 0 0 = true)
  · exact (rfl : block g213 3 0 0 = true)
  · exact (rfl : block g213 4 0 0 = true)
  · exact (rfl : block g213 5 0 0 = true)
  · exact (rfl : block g213 6 0 0 = true)
  · exact g213B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g213G : graphValid g213 (boundsBefore K203) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low213 : Lower true (varsX 213) (graphGoal 213) 8 := lower_forest (g:=g213) (i:=0) (hints:=2) (before_sound K203 V203) g213G g213T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K213 := extendKnown K203 8 [(213,[]),(229,[84,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V213 : Known true K213 := extend_ok (m:=213) V203 low213 (by decide +kernel)
def g227Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fe1fe01fe1fc3ffc,0x7ffe3ff1ecd460071c7])),(BitVec.ofNat 152 (word80 [0x141441414144088028,0x50a04802424506249249]))),((BitVec.ofNat 152 (word80 [0xfe001fffe001ffc3ff,0xf80ffc7fe17493038e38])),(BitVec.ofNat 152 (word80 [0x181881818188100830,0x60c08104095412249249]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffffffe0003ff,0xfff0007ffcc2f51c003f])),(BitVec.ofNat 152 (word80 [0xa0a10a0a0a00a11140,0x810512280082e1492492]))),((BitVec.ofNat 152 (word80 [0xffffe00000000003ff,0xffffff80003b4be00fc0])),(BitVec.ofNat 152 (word80 [0xc0c00c0c0c10c22181,0x2060030902a49492492]))),((BitVec.ofNat 152 (word80 [0xfffffffffffffffc00,0x30628fff000])),(BitVec.ofNat 152 (word80 [0x10010101001000202,0x4080040000000924924]))),(0x0,0x0)]
def g227C : List ColumnInfo := [(1,0,226,0,5)]
def g227A : List (List Nat) := [[],[101],[16],[16,101],[80,97],[80,97,16],[96,81,16],[96,81]]
def g227D5 (j : Nat) := if j=0 then 0x3f else 0
def g227L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g227D5)
  | _ => emptyPacking
def g227I (_ _ : Nat) : Option (Nat × Nat) := none
def g227 : Forest := ⟨227,5,fun i => g227Y[i]?.getD (0,0),g227C,g227A,g227L,g227I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227P5_0 : block g227 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g227B5 : block g227 5 0 1=true := g227P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227T : checkedTables g227 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g227 0 0 0 = true)
  · exact (rfl : block g227 1 0 0 = true)
  · exact (rfl : block g227 2 0 0 = true)
  · exact (rfl : block g227 3 0 0 = true)
  · exact (rfl : block g227 4 0 0 = true)
  · exact g227B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g227G : graphValid g227 (boundsBefore K213) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low227 : Lower true (varsX 227) (graphGoal 227) 6 := lower_forest (g:=g227) (i:=0) (hints:=85) (before_sound K213 V213) g227G g227T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K227 := extendKnown K213 6 [(227,[]),(230,[16,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V227 : Known true K227 := extend_ok (m:=227) V213 low227 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1ffff60acd,0x4aee8000007f01fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044060884,0xce80a142850a14285]))),((BitVec.ofNat 152 (word80 [0xfc003ffffffe021d28,0x11d9d70003f800003f80])),(BitVec.ofNat 152 (word80 [0x304b04500208221d28,0x1c941264c993264c993]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffbf0ca,0x83210b01fc000fe0007f])),(BitVec.ofNat 152 (word80 [0x400c0160809009404a,0x12103142850a142850a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000824f6,0x691ab2fe000000003f80])),(BitVec.ofNat 152 (word80 [0x8090098004e04820c6,0x6012b258b162c58b162c]))),((BitVec.ofNat 152 (word80 [0x93711,0xa287740000000fffc000])),(BitVec.ofNat 152 (word80 [0x2e02e011700803711,0xa28214e1c3870e1c3870]))),((BitVec.ofNat 152 (word80 [0x4c917,0x7e4005fffffff0000000])),(BitVec.ofNat 152 (word80 [0x30030021801008011,0x1e000481020408102040]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(16,0,47,0,8),(1,0,62,0,7),(2,0,61,0,7),(4,0,59,0,7),(8,0,55,0,7),(0,2,21,40,6),(0,8,21,34,6),(0,16,42,5,6),(32,0,31,0,6),(1,16,42,4,5),(2,8,21,32,5),(4,16,42,1,5),(10,0,53,0,5),(32,2,21,8,5),(32,8,21,2,5),(5,0,42,0,4),(5,16,42,0,4),(34,0,21,0,4),(34,8,21,0,4)]
def g63A : List (List Nat) := [[],[49],[32],[32,49]]
def g63D5 := limbs80 #[#[0xd935148327d937354520,0x308bd87]]
def g63D6 := limbs80 #[#[0x5952054520541204c520,0x5835154950d9120d4520,0xfaef76b7dafbf5de7f2f,0x6411b91854882eb59523,0xd136486b844d9116e693,0xee5df70c7b865dc18ae,0xb9b32ca61e18138e0880,0x87d10384700850cb46c1,0xc830001d260e06362c0,0x61da0979119080401d21,0x602010097908e051]]
def g63H6 (j : Nat) := if j=0 then 0x7 else 0
def g63D7 := limbs80 #[#[0xfb7afd47505455048110,0x46aa21b21fffeefdfcfb,0x15b100b253b1b0b246aa,0x25b129a928a924b29ca8,0x9ea89e9894b054b14aaa,0x83400fb12eb12ea92fa8,0x36986aa479f8ce4d1c0b,0xd4e6aff64a4ca6370d7a,0x90c1440ec90700d21bb,0x740887a3080a542c78a0,0x4a9088c420e345c22e18,0x8977a486013e602979ca,0x9f904570828daf06bf6c,0xc5ec113df82253f3d030,0x3f0f449dc03700cfcf40,0x5cad271be6c8ab1cd914,0x2c22de109d018]]
def g63H7 := limbs80 #[#[0x66c000000240063d0b1,0x4580800041f5c5364003,0x100268013f50480228b,0x6200]]
def g63D8 := limbs80 #[#[0xa63d42a8520a20553fef,0x1fd99490cac5c03a8d51,0x4329084288e8c190d826,0xb803bd99061123060081,0x9b019f5014003a6d9041,0x1a6a070eda133f]]
def g63H8 := limbs80 #[#[0x3120,0x0,0x80001884100212000000,0x85080030e0048,0xc58000000000022400,0x10800,0x163830000108ce00000,0x41c00400,0x1040130000018e000,0x43036951300030000,0x31e8a001300000000000,0x228000000]]
def g63D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g63H9 := limbs80 #[#[0x2ec60003,0x0,0x20000001500000,0x1a4000003c00000,0x9800000000a200066000,0x8f1400000000000001,0x88000000000001100,0x0,0x0,0x0,0xf200000000000000]]
def g63L : Nat → Packing
  | 5 => (2,4,5,0,0,3,0,g63D5)
  | 6 => (14,3,5,589832,67,8,1038,g63D6)
  | 7 => (21,2,5,524294,51,9,1056,g63D7)
  | 8 => (8,1,5,131073,16,8,1043,g63D8)
  | 9 => (1,0,5,0,0,0,0,g63D9)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 2 0 3 1 0 g63H6
  | 7 => lookupShort 5 31 3 8 4 2 g63H7
  | 8 => lookupShort 7 107 2 9 5 2 g63H8
  | 9 => lookupShort 3 127 1 7 3 2 g63H9
  | _ => fun _ => none
def g63 : Forest := ⟨63,9,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P5_0 : block g63 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B5 : block g63 5 0 2=true := g63P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_0 : block g63 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P6_2 : block g63 6 2 12=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B6 : block g63 6 0 14=true := (@block_merge g63 6 0 2 12 g63P6_0 g63P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_6 : block g63 7 6 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_15 : block g63 7 15 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 21=true := (@block_merge g63 7 0 6 15 g63P7_0 (@block_merge g63 7 6 9 6 g63P7_6 g63P7_15))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_0 : block g63 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P8_1 : block g63 8 1 7=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B8 : block g63 8 0 8=true := (@block_merge g63 8 0 1 7 g63P8_0 g63P8_1)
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
theorem g63G : graphValid g63 (boundsBefore K227) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 10 := lower_forest (g:=g63) (i:=0) (hints:=4146) (before_sound K227 V227) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K227 10 [(63,[]),(159,[117,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V227 low63 (by decide +kernel)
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
def K95 := extendKnown K63 10 [(95,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g111Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc007ffffe0ffffba64,0xa20b270003f00003f03f])),(BitVec.ofNat 152 (word80 [0x82500a00420440b840,0x22032205145145145145]))),((BitVec.ofNat 152 (word80 [0xfff800ffffffe07518,0xc6663080fc0000fc0fc0])),(BitVec.ofNat 152 (word80 [0x602c028000827508,0x824210030c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xffffff0000ffff2586,0xb1d842ff00003f00003f])),(BitVec.ofNat 152 (word80 [0x80300b0409000506,0x9158008a28a28a28a28a]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000084d,0x6956a9c0000fc0000fc0])),(BitVec.ofNat 152 (word80 [0x1302404c004e040844,0x691429dc71c71c71c71c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1171,0x18b1dc00000ffffff000])),(BitVec.ofNat 152 (word80 [0x240480900890080031,0xa0c420820820820820]))),((BitVec.ofNat 152 (word80 [0xce93,0x4f80057ffff000000000])),(BitVec.ofNat 152 (word80 [0x380700e010e0100291,0x4c800570c30c30c30c30]))),(0x0,0x0),(0x0,0x0)]
def g111C : List ColumnInfo := [(64,0,47,0,8)]
def g111A : List (List Nat) := [[],[32]]
def g111D8 (j : Nat) := if j=0 then 0x7f else 0
def g111L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g111D8)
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
def K111 := extendKnown K95 9 [(111,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V111 : Known true K111 := extend_ok (m:=111) V95 low111 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf801ffe0fffffffec8,0x6980bc140007c00f83ff])),(BitVec.ofNat 152 (word80 [0x5014014200800102c0,0x68000014210842108421]))),((BitVec.ofNat 152 (word80 [0xfffe0000ffc1ff81d5,0x710552a800f801f00000])),(BitVec.ofNat 152 (word80 [0x6018158405041209d5,0x61015220e739ce739ce7]))),((BitVec.ofNat 152 (word80 [0xffffffff0001fffc97,0x857244441f003e007c1f])),(BitVec.ofNat 152 (word80 [0x802006000608040014,0x1604440421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffe000021,0x2e5c7b23e00000007fe0])),(BitVec.ofNat 152 (word80 [0x14058002800581021,0x4143b218c6318c6318c]))),((BitVec.ofNat 152 (word80 [0x44,0x90bf89b000003fff8000])),(BitVec.ofNat 152 (word80 [0x5816008b011602000,0x909e898318c6318c6318]))),((BitVec.ofNat 152 (word80 [0x33a,0x528a034bffffc0000000])),(BitVec.ofNat 152 (word80 [0x6018010c02180400a,0x128a000a108421084210]))),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(2,0,117,0,8)]
def g119A : List (List Nat) := [[],[32]]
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
def K119 := extendKnown K111 9 [(119,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V111 low119 (by decide +kernel)
def g123Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffffffe077ae9,0x101ca00003f8001fff80])),(BitVec.ofNat 152 (word80 [0xa802804800042338a8,0x100c00060c183060c183]))),((BitVec.ofNat 152 (word80 [0xfc003ffc1ffff38508,0x1deaca01fc000fe0007f])),(BitVec.ofNat 152 (word80 [0x301300104048030000,0x1d0ac80a142850a14285]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffc0001ffffad8ce,0x83211e000007f000007f])),(BitVec.ofNat 152 (word80 [0xc1041160889000d8ce,0x80201654a952a54a952a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f6,0x691ab3fe000000003f80])),(BitVec.ofNat 152 (word80 [0x58058002e0480444,0x2912b33870e1c3870e1c]))),((BitVec.ofNat 152 (word80 [0x91711,0xa28774000007ffffc000])),(BitVec.ofNat 152 (word80 [0x26026011300880711,0x228120a142850a142850]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0x38038021c0104c113,0x424004c183060c183060]))),(0x0,0x0),(0x0,0x0)]
def g123C : List ColumnInfo := [(1,0,122,0,7),(2,0,121,0,7),(32,0,91,0,7),(64,0,59,0,7),(0,8,81,34,6),(8,0,115,0,6)]
def g123A : List (List Nat) := [[],[16,67,101],[80,97,67],[96,81]]
def g123D8 (j : Nat) := if j=0 then 0x2c6881bf else 0
def g123L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g123D8)
  | _ => emptyPacking
def g123I (_ _ : Nat) : Option (Nat × Nat) := none
def g123 : Forest := ⟨123,8,fun i => g123Y[i]?.getD (0,0),g123C,g123A,g123L,g123I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8_0 : block g123 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B8 : block g123 8 0 1=true := g123P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123T : checkedTables g123 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g123 0 0 0 = true)
  · exact (rfl : block g123 1 0 0 = true)
  · exact (rfl : block g123 2 0 0 = true)
  · exact (rfl : block g123 3 0 0 = true)
  · exact (rfl : block g123 4 0 0 = true)
  · exact (rfl : block g123 5 0 0 = true)
  · exact (rfl : block g123 6 0 0 = true)
  · exact (rfl : block g123 7 0 0 = true)
  · exact g123B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123G : graphValid g123 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low123 : Lower true (varsX 123) (graphGoal 123) 9 := lower_forest (g:=g123) (i:=0) (hints:=4148) (before_sound K119 V119) g123G g123T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K123 := extendKnown K119 9 [(123,[]),(126,[32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V123 : Known true K123 := extend_ok (m:=123) V119 low123 (by decide +kernel)
def g125Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1fffffa22e,0xa20d4a4003f000fc0fff])),(BitVec.ofNat 152 (word80 [0x48010048400040a008,0x22014201041041041041]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc007fffe0ffff6580,0x846ab680fc003f03f03f])),(BitVec.ofNat 152 (word80 [0x100a00900200804180,0x804a1002082082082082]))),((BitVec.ofNat 152 (word80 [0xffff800000ffe035d6,0xf3d04080000fc0000000])),(BitVec.ofNat 152 (word80 [0x610c22e084450235d6,0xe34040975d75d75d75d7]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000084d,0x6956a9bf00000003ffc0])),(BitVec.ofNat 152 (word80 [0x80500b000016040844,0x4814a88c30c30c30c30c]))),((BitVec.ofNat 152 (word80 [0x1171,0x18b1dc40000ffffc0000])),(BitVec.ofNat 152 (word80 [0x2604c010898080021,0x18b08c68a28a28a28a28]))),((BitVec.ofNat 152 (word80 [0xce93,0x4f80057ffff000000000])),(BitVec.ofNat 152 (word80 [0x380700210e0100613,0x5800570c30c30c30c30]))),(0x0,0x0),(0x0,0x0)]
def g125C : List ColumnInfo := [(0,8,85,32,8),(8,0,117,0,8),(1,0,124,0,7),(4,0,121,0,7),(16,0,109,0,7),(32,8,85,0,7),(64,0,61,0,7),(80,0,45,0,5),(17,0,108,0,4),(20,0,105,0,4),(65,0,60,0,4),(68,0,57,0,4)]
def g125A : List (List Nat) := [[],[100],[32],[32,100]]
def g125D5 := limbs80 #[#[0x4c11054530441314c110,0x4c07558d105d95344153,0xc5ed68df61541304c550,0xa8bb28ab28f53b4e5b74,0x9c1c1b8b2aca997ba86b,0x2404008a9e2c2dca8d5b,0x810075a7467cd95a13,0x3014040002000]]
def g125D6 := limbs80 #[#[0xd8d1058d1054d104c110,0x5853054530541304c530,0xe7f1fd9530d853059530,0x7d3afd6df6df3f7ebbd7,0x8842a6a1ba952621fcfb,0xfb283aca17b185aa618a,0xc22bb0b2c629ba822ea0,0xeea4a3a916ea4db190ce,0xa3ec2b698a8aea63ba92,0xbab9ee6f2a9b36ca8cb2,0x2b8d0ee302bacb2a725,0xcd45d289147a310f0500,0x371a2c95aaa92e8f421d,0x9e4d2531d87c09f4f272,0x80413a800dc38d669f47,0x674db62038c3a3840ea0,0x28201a8375090023ce05,0x9180301ab0ad04683643,0x36100602017e047486ce,0x100a43a825b0ad040000,0x26c2808030]]
def g125H6 := limbs80 #[#[0xc4834969420081003380,0x1a880006b5c755456300,0x4a56a200d20040]]
def g125D7 := limbs80 #[#[0x858d260fffef7bf4c110,0xb165aa9cd86a639509b1,0x2f587aa3f636b1b54c6c,0x26914752e10c5615006b,0xc75226720873ddc0c657,0x36c060834ca8c7589522,0xcf6203bba018b860cc49,0x121ce8099db700efdc20,0x26bf4025570077005278,0x30626fc60afe081cbd25,0x23846e7812]]
def g125H7 := limbs80 #[#[0x50008e8e4aa340846140,0xd004500119c560034079,0x80000437a7b3e2c05131,0x1634cb39d2e000df908,0x898300f002194e0c3342,0x10010785dae7008000a,0x920000001c80043b4891,0xd50835b27]]
def g125D8 := limbs80 #[#[0x469a9007f54ffa61fd10,0x38d145a6415478da8315,0x49c655]]
def g125H8 := limbs80 #[#[0x219d81447485b4100a2c,0xc016b2b20250411421c0,0x34309d00013800099a0,0x12c006cc08]]
def g125D9 (j : Nat) := if j=0 then 0x1643251bf else 0
def g125H9 (j : Nat) := if j=0 then 0xdc80000439005011 else 0
def g125L : Nat → Packing
  | 5 => (11,4,4,458759,51,7,1027,g125D5)
  | 6 => (30,3,4,851979,68,9,1043,g125D6)
  | 7 => (15,2,4,262146,33,9,1046,g125D7)
  | 8 => (3,1,4,0,0,7,0,g125D8)
  | 9 => (1,0,4,0,0,0,0,g125D9)
  | _ => emptyPacking
def g125I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 4 29 4 8 4 2 g125H6
  | 7 => lookupShort 11 59 6 9 5 2 g125H7
  | 8 => lookupShort 6 31 5 8 4 2 g125H8
  | 9 => lookupShort 1 11 0 6 2 2 g125H9
  | _ => fun _ => none
def g125 : Forest := ⟨125,9,fun i => g125Y[i]?.getD (0,0),g125C,g125A,g125L,g125I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P5_0 : block g125 5 0 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B5 : block g125 5 0 11=true := g125P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6_0 : block g125 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6_3 : block g125 6 3 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B6 : block g125 6 0 30=true := (@block_merge g125 6 0 3 27 g125P6_0 g125P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7_0 : block g125 7 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7_9 : block g125 7 9 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B7 : block g125 7 0 15=true := (@block_merge g125 7 0 9 6 g125P7_0 g125P7_9)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P8_0 : block g125 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B8 : block g125 8 0 3=true := g125P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P9_0 : block g125 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B9 : block g125 9 0 1=true := g125P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125T : checkedTables g125 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g125 0 0 0 = true)
  · exact (rfl : block g125 1 0 0 = true)
  · exact (rfl : block g125 2 0 0 = true)
  · exact (rfl : block g125 3 0 0 = true)
  · exact (rfl : block g125 4 0 0 = true)
  · exact g125B5
  · exact g125B6
  · exact g125B7
  · exact g125B8
  · exact g125B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125G : graphValid g125 (boundsBefore K123) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low125 : Lower true (varsX 125) (graphGoal 125) 10 := lower_forest (g:=g125) (i:=0) (hints:=20482) (before_sound K123 V123) g125G g125T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K125 := extendKnown K123 10 [(125,[]),(187,[80,33,113,67,49,99]),(190,[80,16,114,67,49,50,99]),(250,[16,114,67,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V125 : Known true K125 := extend_ok (m:=125) V123 low125 (by decide +kernel)
def g175Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7fff007fffe3ffd33b,0x898c000003f00003f03f])),(BitVec.ofNat 152 (word80 [0x8a2502804844112b,0x89885145145145145145]))),((BitVec.ofNat 152 (word80 [0x87ffff803ffffe0c87,0xc35c0000fc0000fc0fc0])),(BitVec.ofNat 152 (word80 [0x102c060b0280088c83,0xc21c30c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0x7ffffffc003ffebd4,0x9494003f00003f00003f])),(BitVec.ofNat 152 (word80 [0x2130080c0b10902ad4,0x1414a28a28a28a28a28a]))),((BitVec.ofNat 152 (word80 [0x7fffffffffc002136,0x6d700fc0000fc0000fc0])),(BitVec.ofNat 152 (word80 [0x41c030100c00e12134,0x2d60c30c30c30c30c30c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf800000000000014c0,0xc2bf000000ffffff000])),(BitVec.ofNat 152 (word80 [0x20040201001000000,0x10410410410410410]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x2829,0x3203fffffff000000000])),(BitVec.ofNat 152 (word80 [0x40080402002000000,0x20820820820820820]))),(0x0,0x0)]
def g175C : List ColumnInfo := [(1,0,174,0,8),(2,0,173,0,8),(4,0,171,0,8),(8,0,167,0,8),(32,0,143,0,8),(128,0,47,0,8),(5,0,170,0,7),(10,0,165,0,7),(3,0,172,0,5),(6,0,169,0,5),(33,0,142,0,5),(34,0,141,0,5),(129,0,46,0,5),(130,0,45,0,5)]
def g175A : List (List Nat) := [[],[117],[49],[49,117],[16,50],[16,50,117],[16,32,48],[16,32,48,117],[32],[32,117],[32,49],[32,49,117],[48,16,33],[48,16,33,117],[48,33],[48,33,117]]
def g175D4 := limbs80 #[#[0x10b88688965515150110,0x110aa86888660554501,0x2058c0aa468c86605545,0xb983b98]]
def g175D5 := limbs80 #[#[0x21954501105515150110,0x1d970551106055450110,0xe097655110e017655110,0x61e7655110e117655110,0x60554541406037655110,0xdc971595406077055140,0x60772595406077059540,0x6d1da1f43bdc96158154,0x71ad55a6a754da99ce69,0x4b078cd598f319e1ec1f,0xc98a5921790c50e5820,0x59c2a06983332667648d,0xe5cc0c039275f0acde0d,0xec7c9e0b93c27274ae4,0x8c8804003783e2f27ade,0xb7332f2b27231f199490,0x1364b2b9d2cecac4c0bc,0x180a020000010000d36,0x64200014840000000000]]
def g175H5 (j : Nat) := if j=0 then 0x2100ebc50b4edcb8 else 0
def g175D6 := limbs80 #[#[0x50110551404415150110,0x44076551105d54044165,0x5d954441705511059154,0x59110dd9544427655110,0x50154541405d56444165,0x55151503615414058550,0x545405d9515017054540,0x50370551405c55450276,0x5c565501655854055161,0x59540dc5655037059540,0x55361581545856055372,0x8fe3b8df61d81545c760,0xaf6bbadeafa7e7e9ee77,0xcbf1fbf2fabbae7b7abe,0xe3f8edf37ad3f3ecef37,0x287aaa03ecf3bcceebae,0x841c1f72aa383c11f2b,0x20b7c30764307cb287ec,0x30dfc10e1c08f7c209dc,0x89abc30efc10f1c08d7c,0x1135c2974b296a3b1b0b,0x1cfc21d3c11c543912c,0x21e9c11ebc01c9c11cbc,0x24ac0244c3a0ec2225c,0xa353c12d7c02cfc22aac,0xa43dc0b3cc0b19c2b7ca,0x1c53c1455c0c7dc03fca,0xad4cc2c94c0c8dc2c51c,0x4dcc0d23bad93c15adb,0x68ac0e2fb961bc1cddc,0x95d7c05f9b9616c0e2fc,0x6a9b9651c1dd3c15e9b],#[0x9729b96e9c0ea8c0eb9c,0x1f51c1f47c1f56c07a9b,0x60e61702103a0380027c,0xbc344648be16c2a84c88,0x55ca29332324207b8ec1,0xdb1ae34a664c59832d8,0x2174127ecf49dd3a871,0x894f498929a484628a51,0x592b015baae54ca794aa,0xac7587b005ecbb171adb,0x95cb3836e0d89a533b64,0x1bf37d6f75eabc975ae,0x40d0ac6080b0083d05a,0x1440d0e73202e10cb273,0x8a720366d40515201201,0x84e021e5f2b794a7b34c,0xe44ae6b1098ca6c57185,0x1910007ec8446df00445,0x853310ef7118179635f8,0x12d8668200c040250472,0x1a14f31a88be42d9a152,0x8045a9631f121e1e853,0x2015b42ed8400032839b,0x100cb029b0c5ac528,0x88023d8eb11b01bfc448,0x8401008040000032836c,0x14c0bb814050100806f4,0xed87205d8e1c0cf86860,0x582c8018e07db416b182,0xe4168a100630201a825e,0x860403d]]
def g175H6 := limbs80 #[#[0x10c02000000000010,0x1a0000,0x1c27100000,0x0,0x0,0x0,0x1440000,0x0,0x18280000000000000000,0x880000000,0x21e0000,0x60000000000000000,0x14100003c18000000000,0x60300000000000000000,0x70000025d019480064,0x20061600516000000000,0x60000101000000000062,0x21589410000000002,0x80800000008480]]
def g175D7 := limbs80 #[#[0xd9110591105511050110,0x58540551405454054140,0x58154d9540d854059540,0xef5f7fbf5ee7f3bd8154,0xf7f3f7eff773f9dbfdf6,0xb550395100dca25544f,0x6413dd40d7507d941d65,0x57531dd48776115d855,0xc1857595552695457d85,0x1dc61f7082dca0f708bd,0x5015c70b72b15c69b728,0x761c5907d701f5d43d6,0x86376189d85176185d86,0xdd4a17524dd4a16524dd,0x789d961765f5c17d6148,0x716c5c5937578595f154,0x21718ddca13718fdc233,0xc6e361b8586ff60b8dc6,0x85c71171c8d873772b4d,0x21b42d03703a002371c,0x3f0760dc1982e8538941,0xcc9872e4574a1925218,0x725347084cff9e03926d,0x65f6ba1672b053ca153,0x70edc9b034d678ca590b,0x5039f9be2798eddd7b98,0x1254c8f8ff1ae28c3f85,0x5550a7f47a85cef9b73,0x88d8c2f2676b5730ca82,0xf1af85337c0ce64a2ac9,0x549dc85222491a20b439,0x27e60450916b27404ca6],#[0xcf0177e360023ceb8a88,0x99e02b32066700c6620e,0x69046b034b044b045301,0x7cea12ef64e08c79c425,0x5f64bbc214e210d7e086,0x7119b289c02883e0430e,0x52164bc0e467944f8218,0xf7904bab81107fa92247,0x203f0910019bc4677012,0xaf2c400337091580f576,0x19dc091bc04d32866c23,0x15633b8120009f843bd1,0xc10bc5923a22b21388fa,0xe8a18e16a8958b10f810,0x630075e893e302268a10,0xb3b161891a2d32120572,0x116188b16c7080d18]]
def g175H7 := limbs80 #[#[0xf0c40860101c5543003,0x460001840410469011,0x82800001900018c01,0x10e00020070370000000,0x3ec190001024a36,0x5080805805c12a000200,0xa016000812800000081,0x2880e8a2a21b83d852a1,0x3f21000040fa4d028b9,0x2f09c40c54100008a18,0x221800103cc08a0a5555,0x8470c0e220000000000,0x1000000095b20e000,0x31020143000000000000,0x1860b0000806c1b00011,0x2aa740a82bc,0x50ca0fc0010340208880,0x4f028800181a,0x944401d10200040a000,0xcc000819123000000000,0xc1a800000000040f62,0x3002123cc4e80020540,0x28003012848c200,0x284802e8010000000000,0xa000000043c042000000,0x134a28100058d850,0x2d0006090000a2300,0x1a800028800000048840,0x27a000c0100e50470499,0x610c0000008a0086a,0xc11301c41d80000018b4,0x2503800000112750a886],#[0x28000000899000002614,0x203806600041360,0x3430788748861142180,0x125c23000000001b0220,0x64eb56a000841800142e,0xda89c0c0000000000000,0x200000741034040003d6,0x88000000000000000011,0x228404210813ca1d4,0x20440000]]
def g175D8 := limbs80 #[#[0x9403fffbbefd5450110,0x16555513616541364059,0x617545d6435503608d95,0x842b0c003d82d60b595d,0xf1c4cf602ad368938168,0x775275489262a8128883,0x98d1051b3c655972ccd,0x3c68263e544aa501ef11,0xd808b4031f24096ef024,0xe780265280e141433248,0x49437e81cf7e018bd01a,0x5e]]
def g175H8 := limbs80 #[#[0xd654180b146017102001,0x9338d1480451404c32,0x43a806c33000081d8000,0x110440004e88210b782a,0x28450000004a8000544c,0xd6f506c1e0000b00304b,0x14cd000c34d3880c41c,0x80284b4c5d00081b81ac,0xc1dc3981801533000548,0x3204d023c04400569c87,0x2820000814000000c990,0x11c00048300076f8bdc0,0xc138bc000cb8008817,0x4436c10d4500002f4ac0,0x97092ff38c43143419c8,0x2548996b0b540ac38831,0xc0900000002cc8a03dc,0x81f04803e8be00700,0x6a8a203c000426086000,0x476a8030af022c0d00ed,0x85a32f00000b000c2,0x9fc370adc9cc2b88d827,0x483b09b095530c518160,0x4294978bb0003708120c,0x8e88f02ed5ac0fc35468,0xd03c2dcb98]]
def g175D9 := limbs80 #[#[0x30bf3e07f553fa81fd10,0x5bd8822aa4b98545687]]
def g175H9 := limbs80 #[#[0xe1400004810085900e25,0x5a7034155042dc563c00,0x3460000e8b1011211a,0xc44000010fe2304003a9,0x2bf3909915009570d,0xc570c00310c900063821,0x41b0a75400000c8,0x14e8224f0000000000,0xb3cc60000050302a5400,0x32984b200028600007]]
def g175D10 (j : Nat) := if j=0 then 0x547613f else 0
def g175H10 := limbs80 #[#[0x81000035d80000000000,0xb10000000065000000,0x21004502c8000000,0xd51100000000,0xe8c000000000000000]]
def g175L : Nat → Packing
  | 4 => (3,6,4,0,0,5,0,g175D4)
  | 5 => (20,5,4,1114127,84,8,1029,g175D5)
  | 6 => (74,4,4,2097183,85,11,1071,g175D6)
  | 7 => (63,3,4,1048589,68,11,1067,g175D7)
  | 8 => (16,2,4,262147,34,9,1044,g175D8)
  | 9 => (3,1,4,0,0,6,0,g175D9)
  | 10 => (1,0,4,0,0,0,0,g175D10)
  | _ => emptyPacking
def g175I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 2 11 3 7 2 3 g175H5
  | 6 => lookupShort 7 149 1 10 5 3 g175H6
  | 7 => lookupShort 36 239 6 13 7 4 g175H7
  | 8 => lookupShort 32 157 6 12 6 4 g175H8
  | 9 => lookupShort 12 73 5 10 4 4 g175H9
  | 10 => lookupShort 3 53 0 8 2 4 g175H10
  | _ => fun _ => none
def g175 : Forest := ⟨175,10,fun i => g175Y[i]?.getD (0,0),g175C,g175A,g175L,g175I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P4_0 : block g175 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B4 : block g175 4 0 3=true := g175P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P5_0 : block g175 5 0 20=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B5 : block g175 5 0 20=true := g175P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_0 : block g175 6 0 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_5 : block g175 6 5 69=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B6 : block g175 6 0 74=true := (@block_merge g175 6 0 5 69 g175P6_0 g175P6_5)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_0 : block g175 7 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_2 : block g175 7 2 24=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_26 : block g175 7 26 37=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B7 : block g175 7 0 63=true := (@block_merge g175 7 0 2 61 g175P7_0 (@block_merge g175 7 2 24 37 g175P7_2 g175P7_26))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_0 : block g175 8 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_9 : block g175 8 9 7=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B8 : block g175 8 0 16=true := (@block_merge g175 8 0 9 7 g175P8_0 g175P8_9)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P9_0 : block g175 9 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B9 : block g175 9 0 3=true := g175P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P10_0 : block g175 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B10 : block g175 10 0 1=true := g175P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175T : checkedTables g175 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g175 0 0 0 = true)
  · exact (rfl : block g175 1 0 0 = true)
  · exact (rfl : block g175 2 0 0 = true)
  · exact (rfl : block g175 3 0 0 = true)
  · exact g175B4
  · exact g175B5
  · exact g175B6
  · exact g175B7
  · exact g175B8
  · exact g175B9
  · exact g175B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175G : graphValid g175 (boundsBefore K125) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low175 : Lower true (varsX 175) (graphGoal 175) 11 := lower_forest (g:=g175) (i:=0) (hints:=4146) (before_sound K125 V125) g175G g175T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K175 := extendKnown K125 11 [(175,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V175 : Known true K175 := extend_ok (m:=175) V125 low175 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf801ffe0fffffffee8,0x6900bc140007c00f83ff])),(BitVec.ofNat 152 (word80 [0x5014014200800102c0,0x68000014210842108421]))),((BitVec.ofNat 152 (word80 [0xfffe0000ffc1ff81d5,0x630552a800f801f00000])),(BitVec.ofNat 152 (word80 [0x6018158405041209d5,0x63015020e739ce739ce7]))),((BitVec.ofNat 152 (word80 [0xffffffff0001fffc97,0x85f044441f003e007c1f])),(BitVec.ofNat 152 (word80 [0x802006000608040014,0x1604440421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffe000021,0x2edc7b20000000007fe0])),(BitVec.ofNat 152 (word80 [0x5415800a801581021,0x69c3b239ce739ce739c]))),((BitVec.ofNat 152 (word80 [0x44,0x903f89b3e0003fff8000])),(BitVec.ofNat 152 (word80 [0x18060083010602000,0x90148981084210842108]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x33a,0x528a034bffffc0000000])),(BitVec.ofNat 152 (word80 [0x6018010c02180402a,0x8a020a108421084210]))),(0x0,0x0)]
def g183C : List ColumnInfo := [(2,0,181,0,8),(16,0,167,0,8),(1,0,182,0,7),(4,0,179,0,7),(32,0,151,0,7),(128,0,55,0,7),(0,2,21,160,6),(0,16,162,5,6),(1,16,162,4,5),(3,0,180,0,5),(32,2,21,128,5),(128,2,21,32,5),(5,0,162,0,4),(5,16,162,0,4),(33,0,150,0,4),(36,0,147,0,4),(129,0,54,0,4),(132,0,51,0,4),(160,0,21,0,4),(160,2,21,0,4)]
def g183A : List (List Nat) := [[],[117],[32],[32,117],[80,65,114],[80,65,114,32],[112,65,82,32],[112,65,82]]
def g183D4 (j : Nat) := if j=0 then 0x10d597e0554d8d20 else 0
def g183D5 := limbs80 #[#[0xd8d20549404814250120,0x8dd42541405d36348154,0xaea22ca3caeab6ac9eb5,0x30e92e88f02aaa85eea1,0xc68b0f151402aa5070ac,0x80839148801836153223,0xe0601404]]
def g183H5 (j : Nat) := if j=0 then 0x1 else 0
def g183D6 := limbs80 #[#[0x59120551205012050110,0xa7f37d894054140d8d20,0x7ebddecf57937dbcdbdf,0x47508a6c421420ca18fe,0xab299550d2a46d7200ba,0x7562bb2355216ea49752,0x2e14002bae5d8aca8547,0x8961452904e2c8a67852,0x141d140e261bf3e1cdaf,0x8785c1c2120c020006c8,0x8ef023601804c00810c3,0xd508c07b84203d24a730,0x6083e8876915a44bc216,0x23c8802014c421f]]
def g183H6 := limbs80 #[#[0x80,0x4080000,0x106000000000,0x20e0000000000000000,0x2540000000000000000,0x0,0x0,0x30000006440000112140,0xc200000000000,0x2420000000000000,0x0,0xe100000,0x40800,0x600000000000,0x60002000000,0x584000]]
def g183D7 := limbs80 #[#[0xbf7f3d6fef6dd4048110,0x35a861d882b111403fff,0xb1595092c8e501aa1036,0x7e542a01d62baa575515,0x1bf7c37d5924fedec894,0x684785049210ac18498e,0x8090c21972430e2518bc,0x12072c91de20a4444180,0x7540540405f193202be4,0xb8f853c80b7e81131640,0x3fc041f801100ff]]
def g183H7 := limbs80 #[#[0xe0ea54700a102003,0x301cbf0a00000001c90,0x34000000011f86c90000,0x50e89c09002673060bc,0x228a8b90043c0c48b05e,0x244e62c0200149000008,0xc000000000206ca0e82,0x42880000000368c1e044,0x4]]
def g183D8 := limbs80 #[#[0xc6a8a807f503fa41f510,0x70a592180d1890230a14,0x3a58c40a180]]
def g183H8 := limbs80 #[#[0x2080000a321a990be68,0x5c26586d070500000a50,0x60000000000044800000,0x5210345c302b17e40012,0x3000200a380000000059,0xd3000004984]]
def g183D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g183H9 := limbs80 #[#[0x31008c000000000000,0x0,0x34510000000000000000,0x8780003700000004a000,0x186]]
def g183L : Nat → Packing
  | 4 => (1,5,5,0,0,0,0,g183D4)
  | 5 => (9,4,5,393221,51,7,1030,g183D5)
  | 6 => (17,3,5,786439,67,8,1044,g183D6)
  | 7 => (13,2,5,524291,50,8,1052,g183D7)
  | 8 => (3,1,5,0,0,7,0,g183D8)
  | 9 => (1,0,5,0,0,0,0,g183D9)
  | _ => emptyPacking
def g183I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g183H5
  | 6 => lookupShort 4 137 2 9 4 3 g183H6
  | 7 => lookupShort 9 59 6 10 5 3 g183H7
  | 8 => lookupShort 7 47 3 9 4 3 g183H8
  | 9 => lookupShort 2 53 0 7 2 3 g183H9
  | _ => fun _ => none
def g183 : Forest := ⟨183,9,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P4_0 : block g183 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B4 : block g183 4 0 1=true := g183P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P5_0 : block g183 5 0 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B5 : block g183 5 0 9=true := g183P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_0 : block g183 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_1 : block g183 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_5 : block g183 6 5 12=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B6 : block g183 6 0 17=true := (@block_merge g183 6 0 1 16 g183P6_0 (@block_merge g183 6 1 4 12 g183P6_1 g183P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_0 : block g183 7 0 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_5 : block g183 7 5 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_10 : block g183 7 10 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 13=true := (@block_merge g183 7 0 5 8 g183P7_0 (@block_merge g183 7 5 5 3 g183P7_5 g183P7_10))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P8_0 : block g183 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P8_1 : block g183 8 1 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B8 : block g183 8 0 3=true := (@block_merge g183 8 0 1 2 g183P8_0 g183P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P9_0 : block g183 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B9 : block g183 9 0 1=true := g183P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183T : checkedTables g183 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g183 0 0 0 = true)
  · exact (rfl : block g183 1 0 0 = true)
  · exact (rfl : block g183 2 0 0 = true)
  · exact (rfl : block g183 3 0 0 = true)
  · exact g183B4
  · exact g183B5
  · exact g183B6
  · exact g183B7
  · exact g183B8
  · exact g183B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183G : graphValid g183 (boundsBefore K175) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low183 : Lower true (varsX 183) (graphGoal 183) 10 := lower_forest (g:=g183) (i:=0) (hints:=82) (before_sound K175 V175) g183G g183T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K183 := extendKnown K175 10 [(183,[]),(189,[49])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V183 : Known true K183 := extend_ok (m:=183) V175 low183 (by decide +kernel)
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
theorem g207G : graphValid g207 (boundsBefore K183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low207 : Lower true (varsX 207) (graphGoal 207) 10 := lower_forest (g:=g207) (i:=0) (hints:=4146) (before_sound K183 V183) g207G g207T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K207 := extendKnown K183 10 [(207,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V207 : Known true K207 := extend_ok (m:=207) V183 low207 (by decide +kernel)
def g215Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffc01ffc3ffffff22,0x4a4b358000f8000f83ff])),(BitVec.ofNat 152 (word80 [0x2814028804002002,0xa0b1404210842108421]))),((BitVec.ofNat 152 (word80 [0x1ffffe0003fe1ff048,0x3cc78e801f0001f00000])),(BitVec.ofNat 152 (word80 [0x42b0182b1028424248,0x3cc38c9ce739ce739ce7]))),((BitVec.ofNat 152 (word80 [0x1ffffffffc001ffffd,0xa0415803e0003e007c1f])),(BitVec.ofNat 152 (word80 [0x80c0200c00308080fc,0x400808421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffffffffffe00010,0xff2468800007c0007fe0])),(BitVec.ofNat 152 (word80 [0x130241300240130400,0xf52460d294a5294a5294]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe0000000000000000e,0x1132807c0007ffff8000])),(BitVec.ofNat 152 (word80 [0x40080400080040000,0x21084210842108]))),((BitVec.ofNat 152 (word80 [0xc1,0x459c477ffff800000000])),(BitVec.ofNat 152 (word80 [0x180301802301180801,0x41144342108421084210]))),(0x0,0x0)]
def g215C : List ColumnInfo := [(2,0,213,0,8),(16,0,199,0,8),(128,0,87,0,8),(1,0,214,0,7),(4,0,211,0,7),(64,0,151,0,7),(0,2,21,192,6),(3,0,212,0,5),(5,0,210,0,5),(64,2,21,128,5),(65,0,150,0,4),(68,0,147,0,4)]
def g215A : List (List Nat) := [[],[32]]
def g215D5 (j : Nat) := if j=0 then 0x2f4e0d7250110 else 0
def g215D6 := limbs80 #[#[0x379b1280887b14250110,0x9bee6b2241ea5094048,0x36fb9ac8907f1725011,0x471eda96520177dcd625,0x2d03f211a0ae22790b61,0x2c98f970104f1e4204e,0x41622]]
def g215H6 (j : Nat) := if j=0 then 0x8 else 0
def g215D7 := limbs80 #[#[0xffbf7f3befef54048110,0x54062840d880b10d403f,0x226019628ec5250a2b23,0x2a158e51cfcd0ae84684,0xf403222aa387a1781119,0x19f500c202de0241810,0x175248e00af28040e]]
def g215H7 := limbs80 #[#[0xa2300500040001,0xc80000100580,0x110]]
def g215D8 := limbs80 #[#[0x88a4b807f503fa41f510,0x1ca3846481807356838c,0x2a851c612]]
def g215H8 := limbs80 #[#[0x9400001080340000007,0xcf0000003300c8000010,0xa0000c6]]
def g215D9 (j : Nat) := if j=0 then 0x5431201bf else 0
def g215H9 (j : Nat) := if j=0 then 0x2400078002680080000 else 0
def g215L : Nat → Packing
  | 5 => (1,4,4,0,0,0,0,g215D5)
  | 6 => (7,3,4,0,0,8,0,g215D6)
  | 7 => (9,2,4,458755,50,8,1039,g215D7)
  | 8 => (3,1,4,0,0,7,0,g215D8)
  | 9 => (1,0,4,0,0,0,0,g215D9)
  | _ => emptyPacking
def g215I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 2 0 2 0 0 g215H6
  | 7 => lookupShort 2 31 1 6 3 1 g215H7
  | 8 => lookupShort 2 29 0 7 4 1 g215H8
  | 9 => lookupShort 1 19 0 5 2 1 g215H9
  | _ => fun _ => none
def g215 : Forest := ⟨215,9,fun i => g215Y[i]?.getD (0,0),g215C,g215A,g215L,g215I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P5_0 : block g215 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B5 : block g215 5 0 1=true := g215P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P6_0 : block g215 6 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P6_4 : block g215 6 4 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B6 : block g215 6 0 7=true := (@block_merge g215 6 0 4 3 g215P6_0 g215P6_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P7_0 : block g215 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P7_3 : block g215 7 3 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P7_8 : block g215 7 8 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B7 : block g215 7 0 9=true := (@block_merge g215 7 0 3 6 g215P7_0 (@block_merge g215 7 3 5 1 g215P7_3 g215P7_8))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P8_0 : block g215 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P8_1 : block g215 8 1 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B8 : block g215 8 0 3=true := (@block_merge g215 8 0 1 2 g215P8_0 g215P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P9_0 : block g215 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B9 : block g215 9 0 1=true := g215P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215T : checkedTables g215 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g215 0 0 0 = true)
  · exact (rfl : block g215 1 0 0 = true)
  · exact (rfl : block g215 2 0 0 = true)
  · exact (rfl : block g215 3 0 0 = true)
  · exact (rfl : block g215 4 0 0 = true)
  · exact g215B5
  · exact g215B6
  · exact g215B7
  · exact g215B8
  · exact g215B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215G : graphValid g215 (boundsBefore K207) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low215 : Lower true (varsX 215) (graphGoal 215) 10 := lower_forest (g:=g215) (i:=0) (hints:=98) (before_sound K207 V207) g215G g215T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K215 := extendKnown K207 10 [(215,[]),(237,[49,100,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V215 : Known true K215 := extend_ok (m:=215) V207 low215 (by decide +kernel)
def g219Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc007ffffffffe07a2e,0xb0076100000fc003ffc0])),(BitVec.ofNat 152 (word80 [0x81500a024000423a0a,0xb00300030c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xfff800ffe0ffff3142,0xc76a328003f000fc003f])),(BitVec.ofNat 152 (word80 [0x604c008204803042,0x44423205145145145145]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad84,0xb85846c0fc000000003f])),(BitVec.ofNat 152 (word80 [0x981102b0429008984,0xb81840da69a69a69a69a]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6156adc000003f000fc0])),(BitVec.ofNat 152 (word80 [0x2204608c008e040045,0x41542decb2cb2cb2cb2c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x9171,0x18b1d83f00003ffff000])),(BitVec.ofNat 152 (word80 [0xc0180300830088130,0x820c010410410410410]))),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300600c010c0104401,0x3800520820820820820]))),(0x0,0x0)]
def g219C : List ColumnInfo := [(1,0,218,0,7),(2,0,217,0,7),(8,0,211,0,7),(16,0,203,0,7),(64,0,155,0,7),(128,0,91,0,7),(0,8,81,130,6),(0,16,138,65,6),(1,16,138,64,5),(2,8,81,128,5),(9,0,210,0,5),(17,0,202,0,5),(24,0,195,0,5),(64,16,138,1,5),(80,0,139,0,5),(128,8,81,2,5),(136,0,83,0,5),(3,0,216,0,4),(25,0,194,0,4),(65,0,138,0,4),(65,16,138,0,4),(66,0,153,0,4),(81,0,138,0,4),(129,0,90,0,4),(130,0,81,0,4),(130,8,81,0,4),(138,0,81,0,4)]
def g219A : List (List Nat) := [[],[16,67,118]]
def g219D5 := limbs80 #[#[0x55140443cc5515150110,0x443cc5514154110e3965,0x5537154140e396455150,0x50950ccf63dc9515034e,0x40b6785b54603cae0154,0x40]]
def g219D6 := limbs80 #[#[0x59110551105411050110,0x545405414054530d9110,0xd8d40595405514054940,0x50950505505514254d42,0xd8550591505855055150,0xfbf5ee7f37d8154d9150,0xfd6e7f3b97c3df6df5f9,0x8a9850aa33f9eef5f7ba,0x2a8812aa3c0baad4aa19,0x6ba80fb280eb2820aa02,0xfb204eb205caa062a084,0x3bb082bb08ab2087ba04,0x7b8985b9142ba903ba8c,0x1b824db1a16aa1c5b91c,0xaa9c56aa383b8a8fb82a,0x7b849db8402ba4c8aa4d,0x2b8d5fb835eb8342b8d0,0xfce662288f45a1d05000,0x7371a2c85fad154a0459,0x9a04e261228d44a0af67,0xfb2d26672387b759abd4,0x7170602051914edf4b7,0x11a362c7c0c4e203c604,0x263180fa2a116c32301,0x841dc4832857046b7810,0x203c21ea0ea0ee1084e,0x801a7044040100a02404,0x100006d840000e05250,0x808017d10000271086,0x38100438311c09e02602]]
def g219H6 (j : Nat) := if j=0 then 0x98c01a5881000d0083b else 0
def g219D7 := limbs80 #[#[0x9095454950509404c110,0xfffefbf3efebdfd7bfb7,0xaa3694db2a6c95381b1a,0x20ea10854042801a53e8,0x955450a821d900ac81e4,0xaa91e428ea141d860aca,0x500ec19f6063b031d921,0xc95494aa2a55132b2095,0x2b06950ecac9256192a0,0x86b144420dc1e002760d,0x924430f5360c82f4a320,0x1e6715ad6357d5c9534e,0x6a8a4a7b9864a8ba2281,0x46188992e52fdbbed7b2,0x404a854b88d440458787,0xcc1312901c611070c04,0x54428e9c226258318dcb,0xd812de5d4e4c39090171,0xf9343037f112c9120239,0x8480afb82265f745023e,0xd8088f39819e79cc1130,0xf6382467e76030c70863,0x640946d66a91a6109016,0x8abcf12a28e8782518e,0xb4e31c6efa93101efc8e,0x8c7e01257b863006bd13,0x9c03af2863700f75af24,0x2e10]]
def g219H7 := limbs80 #[#[0x8015638062e000000461,0x242000025f26002364,0x582b214f002050b4700,0x8f005070e00000010580,0x9000cf47401065055313,0x680008d28540118d1444,0x1a900000c183619994f8,0x900258000e4a66c01841,0xa600000000000038c,0xcb000000]]
def g219D8 := limbs80 #[#[0xa814c29051048450bffb,0x188c00554aa550a99550,0x49b1fc70675b4b3c3226,0x322a404b20509e445008,0xc80c818bac306a14882d,0xcb04a78e6825fbc80cfb,0x5006148079364f13c497,0x103cd888b003cfc1225f,0x7c88]]
def g219H8 := limbs80 #[#[0x1800000c70021ca2e0,0x2800852691000e0e0836,0x5e90d28fa600144c6280,0x59838d06ace4e866123e,0xd8f000220dc0a0000160,0x200000002a000963e384,0xb0a048752c01070ee279,0x46495d84848400006735,0x300]]
def g219D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g219H9 := limbs80 #[#[0x6700000000000061,0x1100c8000000,0x80000000000015b400a2,0x98000000000000480001,0x4164ae500000780001,0x1180000080029a80]]
def g219L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g219D5)
  | 6 => (38,3,5,1179670,85,9,1050,g219D6)
  | 7 => (34,2,5,655368,67,10,1069,g219D7)
  | 8 => (11,1,5,131073,16,8,1051,g219D8)
  | 9 => (1,0,5,0,0,0,0,g219D9)
  | _ => emptyPacking
def g219I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 2 13 0 6 3 1 g219H6
  | 7 => lookupShort 12 79 5 9 6 1 g219H7
  | 8 => lookupShort 12 67 6 9 6 1 g219H8
  | 9 => lookupShort 4 71 0 7 4 1 g219H9
  | _ => fun _ => none
def g219 : Forest := ⟨219,9,fun i => g219Y[i]?.getD (0,0),g219C,g219A,g219L,g219I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P5_0 : block g219 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B5 : block g219 5 0 7=true := g219P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_0 : block g219 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_1 : block g219 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P6_5 : block g219 6 5 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B6 : block g219 6 0 38=true := (@block_merge g219 6 0 1 37 g219P6_0 (@block_merge g219 6 1 4 33 g219P6_1 g219P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_0 : block g219 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_6 : block g219 7 6 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P7_23 : block g219 7 23 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B7 : block g219 7 0 34=true := (@block_merge g219 7 0 6 28 g219P7_0 (@block_merge g219 7 6 17 11 g219P7_6 g219P7_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P8_0 : block g219 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P8_2 : block g219 8 2 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B8 : block g219 8 0 11=true := (@block_merge g219 8 0 2 9 g219P8_0 g219P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219P9_0 : block g219 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g219B9 : block g219 9 0 1=true := g219P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219T : checkedTables g219 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g219 0 0 0 = true)
  · exact (rfl : block g219 1 0 0 = true)
  · exact (rfl : block g219 2 0 0 = true)
  · exact (rfl : block g219 3 0 0 = true)
  · exact (rfl : block g219 4 0 0 = true)
  · exact g219B5
  · exact g219B6
  · exact g219B7
  · exact g219B8
  · exact g219B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g219G : graphValid g219 (boundsBefore K215) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low219 : Lower true (varsX 219) (graphGoal 219) 10 := lower_forest (g:=g219) (i:=0) (hints:=4148) (before_sound K215 V215) g219G g219T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K219 := extendKnown K215 10 [(219,[]),(222,[32]),(249,[96,81,33]),(252,[96,81,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V219 : Known true K219 := extend_ok (m:=219) V215 low219 (by decide +kernel)
def g221Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf801fffff83ffffeea,0xd60a4140007c00f83ff])),(BitVec.ofNat 152 (word80 [0x9024010090800102c2,0x8400014210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffe007fffc1fffd95,0xa301548c00f801f07c1f])),(BitVec.ofNat 152 (word80 [0x20080a012004020110,0xa1014400421084210842]))),((BitVec.ofNat 152 (word80 [0xffffff800001ff80d7,0xc5f443401f0000000000])),(BitVec.ofNat 152 (word80 [0xc1304c15c1085408d7,0xc5744301ef7bdef7bdef]))),((BitVec.ofNat 152 (word80 [0xfffffffffffe000021,0x2edc7a2000003e007fe0])),(BitVec.ofNat 152 (word80 [0x44110460001181021,0x68c3a0294a5294a5294]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x44,0x903f89b3e0003fff8000])),(BitVec.ofNat 152 (word80 [0x18060180210602004,0x103081a1084210842108]))),((BitVec.ofNat 152 (word80 [0x33a,0x528a034bffffc0000000])),(BitVec.ofNat 152 (word80 [0x60180600421804028,0x28a004a108421084210]))),(0x0,0x0)]
def g221C : List ColumnInfo := [(0,8,85,128,8),(8,0,213,0,8),(16,0,205,0,8),(1,0,220,0,7),(4,0,217,0,7),(64,0,157,0,7),(128,8,85,0,7),(5,0,216,0,4),(65,0,156,0,4),(68,0,153,0,4)]
def g221A : List (List Nat) := [[],[98],[32],[32,96],[96,32],[96]]
def g221D6 := limbs80 #[#[0x26fb9ac8887b14150110,0xdbee6b222177dcd6444,0x820bc527287d86bf1180,0x171e01e3e3c03e3d]]
def g221D7 := limbs80 #[#[0xfd9110bf59110fe50110,0x690884603600ff59110b,0x2481f1cb61881c3c7257,0x78d2571c08571cb61c5,0x92]]
def g221H7 (j : Nat) := if j=0 then 0x8000697 else 0
def g221D8 (j : Nat) := if j=0 then 0xf1a9072b0ffd10 else 0
def g221H8 (j : Nat) := if j=0 then 0xe110100e2 else 0
def g221D9 (j : Nat) := if j=0 then 0x5413261bf else 0
def g221H9 (j : Nat) := if j=0 then 0x4001007 else 0
def g221L : Nat → Packing
  | 6 => (4,3,4,0,0,7,0,g221D6)
  | 7 => (4,2,4,0,0,8,0,g221D7)
  | 8 => (1,1,4,0,0,0,0,g221D8)
  | 9 => (1,0,4,0,0,0,0,g221D9)
  | _ => emptyPacking
def g221I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 7 0 4 2 0 g221H7
  | 8 => lookupShort 1 11 0 6 2 2 g221H8
  | 9 => lookupShort 1 11 0 4 0 2 g221H9
  | _ => fun _ => none
def g221 : Forest := ⟨221,9,fun i => g221Y[i]?.getD (0,0),g221C,g221A,g221L,g221I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221P6_0 : block g221 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221P6_2 : block g221 6 2 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g221B6 : block g221 6 0 4=true := (@block_merge g221 6 0 2 2 g221P6_0 g221P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221P7_0 : block g221 7 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221P7_3 : block g221 7 3 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g221B7 : block g221 7 0 4=true := (@block_merge g221 7 0 3 1 g221P7_0 g221P7_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221P8_0 : block g221 8 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g221B8 : block g221 8 0 1=true := g221P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221P9_0 : block g221 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g221B9 : block g221 9 0 1=true := g221P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221T : checkedTables g221 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g221 0 0 0 = true)
  · exact (rfl : block g221 1 0 0 = true)
  · exact (rfl : block g221 2 0 0 = true)
  · exact (rfl : block g221 3 0 0 = true)
  · exact (rfl : block g221 4 0 0 = true)
  · exact (rfl : block g221 5 0 0 = true)
  · exact g221B6
  · exact g221B7
  · exact g221B8
  · exact g221B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g221G : graphValid g221 (boundsBefore K219) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low221 : Lower true (varsX 221) (graphGoal 221) 10 := lower_forest (g:=g221) (i:=0) (hints:=28674) (before_sound K219 V219) g221G g221T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K221 := extendKnown K219 10 [(221,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V221 : Known true K221 := extend_ok (m:=221) V219 low221 (by decide +kernel)
def g231Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe1fff803ff0ff87fff,0xaf10e1310000f00f00ff])),(BitVec.ofNat 152 (word80 [0x440050280a20110010,0x2310a120111111111111]))),((BitVec.ofNat 152 (word80 [0xfe1ffffc000fff87f8,0x538a2745000f00f00f00])),(BitVec.ofNat 152 (word80 [0x804160302c40a01021,0x530a2305333333333333]))),((BitVec.ofNat 152 (word80 [0x1ffffffff00007ff,0xc42c382f00f00f00f00f])),(BitVec.ofNat 152 (word80 [0x88180403000c22040,0x4428080d222222222222]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffffffffffff800,0x22bd4d20f000000fff0])),(BitVec.ofNat 152 (word80 [0x110a02814005000282,0x154d2444444444444]))),((BitVec.ofNat 152 (word80 [0xffe000000000000000,0x29c4568cf0000fff0000])),(BitVec.ofNat 152 (word80 [0xc03018086044304,0x8c45480444444444444]))),(0x50510980fffff0000000,(BitVec.ofNat 152 (word80 [0x1004020008000400,0x888888888888]))),(0x0,0x0)]
def g231C : List ColumnInfo := [(2,0,229,0,8)]
def g231A : List (List Nat) := [[],[101],[32],[32,101]]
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
def K231 := extendKnown K221 9 [(231,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V231 : Known true K231 := extend_ok (m:=231) V221 low231 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff001ff87fe1fff0da,0x3661a1000007c1f003e0])),(BitVec.ofNat 152 (word80 [0x2a05405102440022da,0x2661000c6318c6318c63]))),((BitVec.ofNat 152 (word80 [0xffffe0007ffe1fff7d,0x8cb108000f83e007c1f])),(BitVec.ofNat 152 (word80 [0xc0180620080404059,0x8031004210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffff80001fff20,0xf4791e001f00000f801f])),(BitVec.ofNat 152 (word80 [0x302604801308848020,0xf4780218c6318c6318c6]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffe00010,0xab842f83e000000fffe0])),(BitVec.ofNat 152 (word80 [0x404809002400090400,0x1842da1084210842108]))),((BitVec.ofNat 152 (word80 [0xe,0x11bac77c00003ff00000])),(BitVec.ofNat 152 (word80 [0x80700e0438110e0804,0x1198c7318c6318c6318c]))),((BitVec.ofNat 152 (word80 [0xc1,0x4514407fffffc0000000])),(BitVec.ofNat 152 (word80 [0x8010004000100000,0x42108421084210]))),(0x0,0x0)]
def g235C : List ColumnInfo := [(1,0,234,0,8),(64,0,171,0,8),(2,0,233,0,7),(32,0,203,0,7),(65,0,170,0,7),(8,0,227,0,6),(128,0,107,0,6),(3,0,232,0,5),(9,0,226,0,5),(10,0,225,0,5),(33,0,202,0,5),(34,0,201,0,5),(40,0,195,0,5),(66,0,169,0,5),(96,0,139,0,5),(129,0,106,0,5),(192,0,43,0,5),(42,0,193,0,4),(67,0,168,0,4),(97,0,138,0,4),(130,0,105,0,4),(160,0,75,0,4)]
def g235A : List (List Nat) := [[],[96,81]]
def g235D4 := limbs80 #[#[0x98a2139398595434c510,0x7550d31442b232f32a86,0x89caac6a1aa288760e49,0x8a2171193a154354510b,0x750d51442b2726c3a86a,0x81c6564cb0c056464e8,0x5282000014a094a]]
def g235D5 := limbs80 #[#[0x4c51054d31441434c510,0x442654c5105d53144165,0x995434417150d1059543,0x54510549514414354510,0x44163545105895144153,0xdd95244176549105cd51,0x54d105d9534416354d10,0x4437459510dd95344265,0x5db5244265c851059721,0xb727c9ea769b976d4d10,0xe5b78db364be2f4bb2e6,0x9a12ba83e4f63d4f33c4,0x3d90c158dc2551c155aa,0x285eb286332822b2806c,0x390ec190dc208fc189f3,0x9a09c2ae0b1257c10c6c,0x2a1cc2a22b9a22b1a22a,0x2b1eb1a9543a14c3a1d4,0x2383c1b87c0b91c1349c,0x2994ba981c25c6c0bc1c,0x2c0ac19ccc09c1c394dc,0x2445c1447c0c48c0c98b,0xc1d01c2606c0cc1c,0x2b12c803416090381406,0xac5026114803b1b8cc5e,0x2f0f83bf1e8e36db2d76,0xa6c359a6512792f93c7e,0x3eaf4799c8e270379b8d,0x90560a042e0889846254,0x19083400a5400c0168,0xc050159080000000,0x116a0801a4480a020000],#[0x908001d08026108bc8ae,0xb0800065840000000002,0x1010000000000000000e]]
def g235H5 := limbs80 #[#[0x840068c02c0000450020,0xc15e02d4]]
def g235D6 := limbs80 #[#[0x549105451050d104c510,0x5951058d105891054d10,0xd4d10d4910c851099510,0x54531595215492154521,0xedd3b58d515495159531,0x767abbedeeeefd7dbe5e,0xfb7d7e9eef6793bdddee,0x9a2a4972860fe7ebf3f8,0x25aa421aea08aa601aea,0x25ea625aa627a8625ea4,0xb7ae211ae2a1ee231ee6,0xf52a4c1ae280ee871ae2,0xbcca9baca906e504aa6,0x2bac42baa42bcca0baca,0x3bae62bac62baa62bae4,0xa2eec32aec3b2c43bee2,0x182ca12eea542ca52aec,0x49ac64bae2482ec184ca,0xb2eec42aec46cca46aca,0x72eea642ca62aecb6aca,0x82ae4886e872ee672ee4,0xf3ee2eaee2daaa4c2ae6,0x266e3126e3136e5092a6,0xb1784b1002d0640016e5,0x2358c32c4a42608b1dc6,0xd5fd6b565414a51a414f,0xb819f2781d26f9b06858,0xa367c9a65a94a438ba1,0xcc5305bf6efb7ac8ac6a,0x4e1f75d9355d0f37ca31,0xffcbe5f5fcaef3aee879,0x8848c943c50981f8447f],#[0xc28242308b0b98418000,0x3510142e0b823d1e121,0x126a8e1104c493d0b0f0,0x88047d80800ef911df1,0x7811a0100110093b0860,0xeb1bf40491238457e808,0xb16d60226d60222904cc,0x8c911c4925245612499e,0xc4436e188b611c443348,0x2e45a3e430f8c5d18639,0x93ab14ad0a0f219b2200,0x53e429ac50c231b1d798,0xa826c8ac840239100564,0x68350b106c8ed910d685,0x303b412d86981da0ad05,0x1b419a0d]]
def g235H6 := limbs80 #[#[0x40000000000541000240,0x8ac00000700000000044,0x680000006b45001a601,0x9280000000048c0000,0x190006788e,0x23e0000000000070000,0x52a40000298000000c60,0x348805,0x20067000000000002380,0x24e0000002c,0x4100000950000,0xc2000000000,0x4e800011b6b8000000,0x810000016000000000,0x840000cca58000000000,0x2,0x70075000000000310000,0x48020c0000000011,0x120002a21455000000,0x9193400000030b871600,0x30000063c000089,0x0,0x64800,0x48000000000000000488,0x7]]
def g235D7 := limbs80 #[#[0xc8652549514c52144052,0xcfbeedfdbbfbebdd4b51,0xd51174c45f211fffefdf,0x84f526058405600550c5,0xd4c65531958867521954,0x28544a66519594656319,0x5132595d952725949952,0xb6244d49115242594e1,0x8a115282d8d13534454d,0x2586496562d854963825,0x15a58d29534a58929524,0xc490c42205000ad85696,0x4dc32cba284901fc6d16,0x5715794b4fd32499103d,0x5e4761cb6ddab679915f,0x657926358a21682dfe7c,0x30038629808e1a367f9a,0x8574758152a32b086261,0x15c03bcc23442c78a10,0xd608b5822dc08179c4a5,0xa7014f9a04a9c054e02a,0xe05b96184d7cd0254e02,0xe810f9028022010010ed,0x3002201000afe00a0087,0xa0110088040044023f00,0x1da456ca488045a81401,0xd62876914f6c881e9]]
def g235H7 := limbs80 #[#[0x19c00c50400a00,0x68000000000a20066c00,0x117002bf,0x0,0x5c40000000000021a000,0xe800003400002000292,0x1660000000c3000000,0x15c000000,0x16840003900000000000,0x0,0x872333e150049b06,0x2f8000000000,0x0,0xea16000,0x0,0x155cd000d80,0x24000000001acde00,0xe3800000000000000000,0x6040000,0x68c00000000000,0xb62755800000000000,0xc0000086000014800000,0x252001,0xdb300000000094000000,0x1200000000033,0x31,0x0,0x0,0x26400000067400,0x7800000000000,0x931e8000000000,0x300000000000],#[0x1b500000000,0x26e001d8000165000000,0x0,0x4c000000000000000000,0xc38000000,0x1110068400000000000,0x109000000000d9000,0x4280000004b0,0x408011c0d00214000,0x58800000]]
def g235D8 := limbs80 #[#[0xea354698f21a42443ffe,0x72b1d1100ea594aa9452,0x30244682184756956493,0x84028021981435001c9,0xc0280238807002bc00c0,0x10]]
def g235H8 := limbs80 #[#[0x803ca040601144002301,0x107104e112452e70,0xa31000407ac0049e24,0x30980000004540000800,0x930f7311df0061a2c003,0x80010a60018f0008a1b1,0x8e1c81814491e0de8c1,0x65000e28d003af52c580,0xf3801a01f52f503b1200,0xe50000117006380082,0x83c1000000000000,0x4b40000516140000000,0x5]]
def g235D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g235H9 := limbs80 #[#[0x120094271cc00023c3c0,0x6a0004885c000000000,0xc000069280038]]
def g235L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g235D4)
  | 5 => (45,4,5,1179673,85,9,1040,g235D5)
  | 6 => (63,3,5,1572883,85,10,1059,g235D6)
  | 7 => (40,2,5,720906,68,10,1048,g235D7)
  | 8 => (10,1,5,131073,16,8,1035,g235D8)
  | 9 => (1,0,5,0,0,0,0,g235D9)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 2 19 3 6 3 1 g235H5
  | 6 => lookupShort 14 211 3 9 6 1 g235H6
  | 7 => lookupShort 18 373 2 9 6 1 g235H7
  | 8 => lookupShort 15 97 6 9 6 1 g235H8
  | 9 => lookupShort 3 29 3 7 4 1 g235H9
  | _ => fun _ => none
def g235 : Forest := ⟨235,9,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P4_0 : block g235 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B4 : block g235 4 0 7=true := g235P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_0 : block g235 5 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_2 : block g235 5 2 43=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B5 : block g235 5 0 45=true := (@block_merge g235 5 0 2 43 g235P5_0 g235P5_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_0 : block g235 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_1 : block g235 6 1 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_20 : block g235 6 20 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B6 : block g235 6 0 63=true := (@block_merge g235 6 0 1 62 g235P6_0 (@block_merge g235 6 1 19 43 g235P6_1 g235P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_7 : block g235 7 7 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_34 : block g235 7 34 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 40=true := (@block_merge g235 7 0 7 33 g235P7_0 (@block_merge g235 7 7 27 6 g235P7_7 g235P7_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_0 : block g235 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_1 : block g235 8 1 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B8 : block g235 8 0 10=true := (@block_merge g235 8 0 1 9 g235P8_0 g235P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P9_0 : block g235 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B9 : block g235 9 0 1=true := g235P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235T : checkedTables g235 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g235 0 0 0 = true)
  · exact (rfl : block g235 1 0 0 = true)
  · exact (rfl : block g235 2 0 0 = true)
  · exact (rfl : block g235 3 0 0 = true)
  · exact g235B4
  · exact g235B5
  · exact g235B6
  · exact g235B7
  · exact g235B8
  · exact g235B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235G : graphValid g235 (boundsBefore K231) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low235 : Lower true (varsX 235) (graphGoal 235) 10 := lower_forest (g:=g235) (i:=0) (hints:=4149) (before_sound K231 V231) g235G g235T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K235 := extendKnown K231 10 [(235,[]),(238,[32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V231 low235 (by decide +kernel)
def g243Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf801fffff83ffffec8,0x4d40ac540007c00f83ff])),(BitVec.ofNat 152 (word80 [0x5014028010800102c0,0x48400014210842108421]))),((BitVec.ofNat 152 (word80 [0xfffe003fffc1ff81d7,0x614150a800f801f07c00])),(BitVec.ofNat 152 (word80 [0x60180b00a0040209c6,0x614140006318c6318c63]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffc00001fffc97,0x85b4474400003e00001f])),(BitVec.ofNat 152 (word80 [0x84210c22c109140017,0x5a44742d6b5ad6b5ad6]))),((BitVec.ofNat 152 (word80 [0xfffffffffffe000021,0x2edc7a201f0000007fe0])),(BitVec.ofNat 152 (word80 [0x140500b0000581021,0x41c3a218c6318c6318c]))),((BitVec.ofNat 152 (word80 [0x44,0x903f89b3e0003fff8000])),(BitVec.ofNat 152 (word80 [0x180600c0210602000,0x901888a1084210842108]))),((BitVec.ofNat 152 (word80 [0x33a,0x528a034bffffc0000000])),(BitVec.ofNat 152 (word80 [0x60180300421804018,0x282014a108421084210]))),(0x0,0x0)]
def g243C : List ColumnInfo := [(1,0,242,0,7),(2,0,241,0,7),(32,0,211,0,7),(64,0,179,0,7),(0,16,162,65,6),(16,0,227,0,6)]
def g243A : List (List Nat) := [[],[96,81]]
def g243D7 := limbs80 #[#[0x8156a6e05d03dca5ed52,0x4a9b]]
def g243D8 (j : Nat) := if j=0 then 0x2c4581bf else 0
def g243H8 (j : Nat) := if j=0 then 0x1c else 0
def g243L : Nat → Packing
  | 7 => (2,1,3,0,0,5,0,g243D7)
  | 8 => (1,0,3,0,0,0,0,g243D8)
  | _ => emptyPacking
def g243I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupShort 1 3 0 3 1 0 g243H8
  | _ => fun _ => none
def g243 : Forest := ⟨243,8,fun i => g243Y[i]?.getD (0,0),g243C,g243A,g243L,g243I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g243P7_0 : block g243 7 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g243B7 : block g243 7 0 2=true := g243P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g243P8_0 : block g243 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g243B8 : block g243 8 0 1=true := g243P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g243T : checkedTables g243 8 := by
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
  · exact g243B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g243G : graphValid g243 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low243 : Lower true (varsX 243) (graphGoal 243) 9 := lower_forest (g:=g243) (i:=0) (hints:=84) (before_sound K235 V235) g243G g243T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K243 := extendKnown K235 9 [(243,[]),(246,[32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V243 : Known true K243 := extend_ok (m:=243) V235 low243 (by decide +kernel)
def g245Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe00ffffe1fff87fc1,0xc930001f003e0f83ff])),(BitVec.ofNat 152 (word80 [0x40201004000100000,0x84210842108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffff007ffe1fff87c4,0x8e060003e007c1f07c1f])),(BitVec.ofNat 152 (word80 [0x80402008000200000,0x108421084210842]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff80001ffff83f,0x2562200000f800007fe0])),(BitVec.ofNat 152 (word80 [0x5108844504514000b7,0x5622a5294a5294a5294]))),((BitVec.ofNat 152 (word80 [0xffffffffffe0000028,0x5bea807c000001ff8000])),(BitVec.ofNat 152 (word80 [0x605028160005811128,0x4aea86318c6318c6318c]))),((BitVec.ofNat 152 (word80 [0x3a,0x681d4f8000fffe000000])),(BitVec.ofNat 152 (word80 [0x806030180886022208,0x681d0421084210842108]))),((BitVec.ofNat 152 (word80 [0x11,0xd530dfffff0000000000])),(BitVec.ofNat 152 (word80 [0x180c0601118044411,0x95005842108421084210]))),(0x0,0x0)]
def g245C : List ColumnInfo := [(16,0,229,0,8),(32,0,213,0,8),(64,0,181,0,8),(128,0,117,0,8),(1,0,244,0,7),(4,0,241,0,7)]
def g245A : List (List Nat) := [[],[84,118],[32],[32,84,118]]
def g245D8 (j : Nat) := if j=0 then 0x2a4c5d0dfd10 else 0
def g245D9 (j : Nat) := if j=0 then 0x2c21a1bf else 0
def g245H9 (j : Nat) := if j=0 then 0x3 else 0
def g245L : Nat → Packing
  | 8 => (1,1,3,0,0,0,0,g245D8)
  | 9 => (1,0,3,0,0,0,0,g245D9)
  | _ => emptyPacking
def g245I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupShort 1 2 0 2 0 0 g245H9
  | _ => fun _ => none
def g245 : Forest := ⟨245,9,fun i => g245Y[i]?.getD (0,0),g245C,g245A,g245L,g245I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P8_0 : block g245 8 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g245B8 : block g245 8 0 1=true := g245P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P9_0 : block g245 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g245B9 : block g245 9 0 1=true := g245P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245T : checkedTables g245 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g245 0 0 0 = true)
  · exact (rfl : block g245 1 0 0 = true)
  · exact (rfl : block g245 2 0 0 = true)
  · exact (rfl : block g245 3 0 0 = true)
  · exact (rfl : block g245 4 0 0 = true)
  · exact (rfl : block g245 5 0 0 = true)
  · exact (rfl : block g245 6 0 0 = true)
  · exact (rfl : block g245 7 0 0 = true)
  · exact g245B8
  · exact g245B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245G : graphValid g245 (boundsBefore K243) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low245 : Lower true (varsX 245) (graphGoal 245) 10 := lower_forest (g:=g245) (i:=0) (hints:=2) (before_sound K243 V243) g245G g245T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K245 := extendKnown K243 10 [(245,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V245 : Known true K245 := extend_ok (m:=245) V243 low245 (by decide +kernel)
def g127Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x886c4e519400000001,0xff0000001ff007fc01ff])),(BitVec.ofNat 152 (word80 [0x2c0e11140028140a,0x5028140a05028140a05]))),((BitVec.ofNat 152 (word80 [0x500784f683100003fe,0x3fe0000003fe00])),(BitVec.ofNat 152 (word80 [0x500604608010984c26,0x130984c26130984c2613]))),((BitVec.ofNat 152 (word80 [0x85107c2ca80007fc00,0x7fc0000ff80001ff])),(BitVec.ofNat 152 (word80 [0x8010402ca000502814,0xa05028140a05028140a]))),((BitVec.ofNat 152 (word80 [0x9a3021be5ce0000000,0xff800000000003fe00])),(BitVec.ofNat 152 (word80 [0x8830219e1ca562b158,0xac562b158ac562b158ac]))),((BitVec.ofNat 152 (word80 [0x69a432c842aff80000,0xffffc0000])),(BitVec.ofNat 152 (word80 [0x498030c0428381c0e0,0x70381c0e070381c0e070]))),((BitVec.ofNat 152 (word80 [0x2740810167d0000000,0xfffffffff000000000])),(BitVec.ofNat 152 (word80 [0x27408000434a050281,0x40a05028140a05028140]))),((BitVec.ofNat 152 (word80 [0x649b8102186fffffff,0xff000000000000000000])),(BitVec.ofNat 152 (word80 [0x24018102086c060301,0x80c06030180c06030180]))),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(2,0,125,0,10),(32,0,95,0,10),(64,0,63,0,10),(0,8,85,34,9),(1,0,126,0,9),(4,0,123,0,9),(8,0,119,0,9),(16,0,111,0,9),(0,16,42,69,7),(5,0,122,0,7),(4,16,42,65,6)]
def g127A : List (List Nat) := [[],[32]]
def g127D8 := limbs80 #[#[0x96270e3c88fa94250120,0xbf6e6]]
def g127D9 := limbs80 #[#[0xd424c2feba241fe50120,0x9281ef50940fba85987d,0xc4a1bc3024180a802ffb,0xc60e5930c72208cf0c89,0x6931c321d7563932c311,0xca4226c15c729081d756,0x236cd5c31]]
def g127H9 (j : Nat) := if j=0 then 0x1 else 0
def g127D10 := limbs80 #[#[0xff503fd20f7cc3dd30,0x190f7a90728447805229,0x49392d384a2922f53121,0x14f69aa0494]]
def g127H10 := limbs80 #[#[0x11000400035100038,0x33c800]]
def g127D11 (j : Nat) := if j=0 then 0xea8c602447f else 0
def g127H11 (j : Nat) := if j=0 then 0x44000600a00000001f3 else 0
def g127L : Nat → Packing
  | 8 => (1,3,4,0,0,0,0,g127D8)
  | 9 => (6,2,4,0,0,8,0,g127D9)
  | 10 => (4,1,4,0,0,8,0,g127D10)
  | 11 => (1,0,4,0,0,0,0,g127D11)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupShort 1 2 0 2 0 0 g127H9
  | 10 => lookupShort 1 29 0 6 3 1 g127H10
  | 11 => lookupShort 1 19 0 5 2 1 g127H11
  | _ => fun _ => none
def g127 : Forest := ⟨127,11,fun i => g127Y[i]?.getD (0,0),g127C,g127A,g127L,g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P8_0 : block g127 8 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B8 : block g127 8 0 1=true := g127P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P9_0 : block g127 9 0 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B9 : block g127 9 0 6=true := g127P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_0 : block g127 10 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_2 : block g127 10 2 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B10 : block g127 10 0 4=true := (@block_merge g127 10 0 2 2 g127P10_0 g127P10_2)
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
  · exact g127B8
  · exact g127B9
  · exact g127B10
  · exact g127B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K245) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 12 := lower_forest (g:=g127) (i:=0) (hints:=4146) (before_sound K245 V245) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K245 12 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V245 low127 (by decide +kernel)
def g191Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fc000003f,0xc03fc03fd1a333cf8109])),(BitVec.ofNat 152 (word80 [0x14141414141414141,0x4141414151a301c50001]))),((BitVec.ofNat 152 (word80 [0x8000003fc000003fc0,0x3fc0050a6cfc0633])),(BitVec.ofNat 152 (word80 [0x84c4c4c4c4c4c4c4c4,0xc4c4c4c4c50a644c0213]))),((BitVec.ofNat 152 (word80 [0x3fc000003fc000,0x3fc0003fe64ccf0f8844])),(BitVec.ofNat 152 (word80 [0x28282828282828282,0x82828282a64c0e0a0004]))),((BitVec.ofNat 152 (word80 [0x403fc000003fc00000,0x3fc038708ff01086])),(BitVec.ofNat 152 (word80 [0x4b0b0b0b0b0b0b0b0b,0xb0b0b0b30608ba01084]))),(0x3fffc0000000f0007fff,(BitVec.ofNat 152 (word80 [0x3c3c3c3c3c3c3c3c3c,0x3c3c3c3c0000f0007ffa]))),((BitVec.ofNat 152 (word80 [0xbfc00000003fffffff,0xc0000000007f000060f8])),(BitVec.ofNat 152 (word80 [0x101010101010101010,0x10101010001000002068]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fffffffffc0000000,0x3f8000007f00])),(BitVec.ofNat 152 (word80 [0x202020202020202020,0x20202020080000004d00]))),(0x0,0x0)]
def g191C : List ColumnInfo := [(16,0,175,0,11),(1,0,190,0,10),(2,0,189,0,10),(4,0,187,0,10),(8,0,183,0,10),(32,0,159,0,10),(128,0,63,0,10),(0,16,170,5,9),(1,16,170,4,8),(4,16,170,1,8),(10,0,181,0,8),(17,0,174,0,8),(18,0,173,0,8),(48,0,143,0,8),(144,0,47,0,8),(0,2,21,168,7),(0,8,21,162,7),(3,0,188,0,7),(5,0,170,0,7),(5,16,170,0,7),(6,0,185,0,7),(9,0,182,0,7),(12,0,179,0,7),(33,0,158,0,7),(34,0,157,0,7),(36,0,155,0,7),(40,0,151,0,7),(129,0,62,0,7),(130,0,61,0,7),(132,0,59,0,7),(136,0,55,0,7),(2,8,21,160,6),(2,16,168,5,6),(8,2,21,160,6),(32,2,21,136,6),(32,8,21,130,6),(32,16,138,5,6),(128,2,21,40,6),(128,8,21,34,6),(128,16,42,5,6),(160,0,31,0,6),(11,0,180,0,5),(34,8,21,128,5),(40,2,21,128,5),(42,0,149,0,5),(130,8,21,32,5),(136,2,21,32,5),(138,0,53,0,5),(160,2,21,8,5),(160,8,21,2,5),(7,16,168,0,4),(35,0,156,0,4),(37,0,138,0,4),(37,16,138,0,4),(38,0,153,0,4),(131,0,60,0,4),(133,0,42,0,4),(133,16,42,0,4),(134,0,57,0,4),(162,0,21,0,4),(162,8,21,0,4),(168,2,21,0,4),(170,0,21,0,4),(38,8,17,128,2),(164,8,17,2,2)]
def g191A : List (List Nat) := [[],[117],[49],[49,117],[32],[32,117],[32,49],[32,49,117]]
def g191D6 := limbs80 #[#[0x41986653a36456558150,0x1483f20b1aa4b0a62a82,0x804c06e61a2681655855,0xc042c87a60ac021b84c1,0xc429]]
set_option maxRecDepth 16000 in
def g191D7 := limbs80 #[#[0xdc961541105895254110,0x6096254110e496154110,0x59772541105d96554110,0x5cd535451061b7254110,0x59772545105d96554510,0x54d514c5205978254510,0x585315412058d514c520,0x61952541205893154120,0x59561541205496154120,0xe4565541205956254120,0x54d61545205498154120,0xdd161545205956154520,0x59774545206416554520,0xe4565dd12061b7454520,0x58d614c550549614c550,0x65952581505493158150,0xe4565581506456558150,0x58b71581505517158150,0x597725815064b7158150,0x649655855061d5458550,0xe4d81595506438258550,0x60962dc55064b8159550,0x643815d9516416558551,0x79de97e86f60961dc151,0xb9ab96b55b1eb1dac7a6,0xfcc7c9ec75bdab9eb9d,0xcd9ad8ed8dd3ad1ed1dd,0xebae9ae1de1bddad9dd9,0x9af95f85f45f1ef1cf0d,0xd6509f5941fd8fb4f9cf,0x6246e884499615c61805,0xc5e8881fa21db5d8a459],#[0xe8da419665e595787742,0x644d928d5e5a201a86c3,0x23a3816e89f27a27d259,0x65a22551d55948556520,0xb8f61296965ac4e8e639,0x461803483b54652c6d65,0x48d07a919d618391650e,0x19163424594e99633675,0x1a148ce84f6793524689,0x3563594c31a24e4e8529,0x64589e659262568168d6,0x58dc2da2860e86581a19,0xac6192b02e82a2fa09e3,0x14621c3183d040000ae8,0x85f8ae1352263dc6d0c0,0xa122a284227b8e69b332,0xb534a644bfd6b2b75209,0xc25835011f4bd975ee29,0xf9f334e604a890f17620,0xc772ed4d97b0d5829fd1,0xa9f48677cc190f10dffb,0x62061b04c27826033f01,0x5d04a2002f427e02e260,0x21fe07a26620037e0170,0x4050f04444f0980bd0d,0x6039e0b10b11441e61fe,0xc1072722684452003a82,0x22f0102f045403811b00,0x233060564470226264,0xd0ae0f80422044a84203,0xdd0b50a04e90d90560e,0x3220a00079f09b0db0b7],#[0x10d20b423139231709c0,0x4742101fa0b12005b521,0x682e01f703c040555270,0x42e305c26c0330944502,0x7670f802700a42a3eb04,0x584b90c60213181f0140,0x42870251e905602a1e07,0xc151fbc020c819f420ca,0x8e80455fce350461fcc6,0xeff3247860c6df490649,0x599b824a165d8d404500,0x17c1047e982ca0001f28,0xb21971d088300afeac80,0x8bdc018fbe250832f7f5,0xe04ccd5e9a601944fc64,0xf2be6400eff88ccc00df,0x7f29116506f874803337,0x20bf04442067e1b68337,0xb0664fc3c853281dfc04,0x745d8849938e8413f849,0x81af360c16f360d8081d,0xc6004bd3842fe009de19,0x1400b792185e6d059e0c,0x80451bc0fc45d7440692,0x6251a10018faa10a3fd6,0x4a306f8630035f82133e,0x8f6b49191e8aa484d398,0x5f00632b7b44077db83d,0x1f93158403d545]]
def g191H7 (j : Nat) := if j=0 then 0x8900a00 else 0
set_option maxRecDepth 16000 in
def g191D8 := limbs80 #[#[0x5411054530441214c110,0x44152541104c95044121,0x58950441615411055150,0x541105cd504416554110,0x44183541106095044176,0xdcd50443725411061950,0x5451054d514413254510,0x44173545105955144162,0xdc95144186545105d951,0x54910589524438254510,0x44187549105d95244165,0xe05534418754d10a1d52,0x5951061d654417559510,0x443825d510e097344387,0x6177244165dc91054f72,0x4c5205453148186dd510,0x48152541204c55048374,0x59550481625412058550,0x54520619504818154120,0x48163545205855148153,0xdd151481865452059551,0x59520601654838354520,0x481815d520e056548187,0x6177448165dd12061975,0x5453158d514c55354531,0x4c587595315d9544c565,0x55131543805d531e1d65,0x4c55058931541614c550,0x54176551505d95254165,0x5956054152581504c560,0x581505c9605417158150,0x5415258550dc96054371],#[0x59561541635855055161,0x585505c9615417158550,0x5438258550dc96154187,0x595625438758550e0d61,0x58950615625418058950,0x5418159550a1d6254187,0xe0565543805955060965,0x5c55055171541525c550,0x541765c5505cd7154165,0x60976541815d950e0d71,0xdc550e0576543805d950,0x54165dc95060b7154162,0x59561545535855160776,0x59551601655477358551,0x547815d951e017654781,0x6037354582dc15158770,0x5c5655c57059580dd951,0x1bd80dc5656077059783,0xe7f4fd9ef37e3fc7d8ef,0xed7baef5beafd4fa7f3f,0xd7b9f73adf59eb3b5fab,0xbfb7f2fd5dfbbd776edd,0x79d737e67cbf93f1fdfe,0x6b6aecfd9da7f3f67dcf,0x8eefedf5b7f6f6dddb7b,0x755e9fd3b9f72ee3fc7b,0xeef9db7aff5eebbd6fad,0x39e6fcd795f1fe3bc6f7,0xf17df7b5f5de7fcf79df,0x3ed7d8fabf53e77cdf99,0x7fcff5fd7f87defbbf7,0x1ab2a405515301b6990],#[0xa812ed720492b2835155,0x3760570bb02b85503dc2,0x74b988b45d820a72c0ae,0x63b5d8b00f2642cd7613,0x8be3aca5cb3862c58c31,0x2c7e01983e40c29f345d,0xd624e68b2a9365914807,0x25c927b45954c932c9d1,0x2961198a7209911944f,0x9015b0c80e97640a0b22,0x2a86cd76428cb2a0abe1,0x9637666b2be82e451057,0x23c9bbb3595e08b2ced1,0x101e4e0d2106f90d9477,0x81a0ee40d61520644ba4,0xc409619104aea9019ce4,0x976047db9823e5cc12ba,0x5fc3022f61811f6ec08f,0x74b5941ccf2c08659604,0x8393f0c1c9d860e7cb28,0xc0b4d540c21c9049065,0x96512aaa98810e482a9b,0x4cc30bbd5945deaa62f2,0xc2e594607b2c2e9b8617,0x850332c309b76184cbb0,0xca321b92161fc90a8fe4,0xb921c07cc0db55d86a42,0x42c2930fe44945b2a3a3,0xf066487c1f2c4e0d9826,0x8845f24400d952307c90,0x24500d962406c91103e4,0xd652daea916d7548ac1f],#[0xaec3161be48c2baa4612,0x89be48c6bb245f5d952e,0x4aa06e85355532963c91,0xca6703743318ca952361,0x5653747ba1c39dd0ca52,0x18cb1ba3e18dd1b0c6ee,0xf0ce44f82f266cd57635,0x8e51b2c7e8d913f46cc1,0x20740d973b0ec81db160,0xd544d21c81e90e40f13f,0x9ab22853551425aca9b4,0x937589489f2ca12d6550,0x5465b2c9d5d824e20c92,0x249f2f914f96c8a7cb59,0x954489cb1a44be493e5b,0x2bcb23aa6191e52ca914,0xc5255161430c94a98747,0x5703b20b8d5655b94b2a,0xa8bb15545606cbae2859,0xb875554c3aaa85957552,0xbc9ad456515e5722aea,0x5ade09a0232abc13955a,0x9a5caecd2a9546d72aa3,0xcd8a3866a2bcb34aae1,0xd86726ab2b925609c8ff,0x33c825a1595cc1b30e47,0x3ce492df720965f924b,0x9865f20bebd856096b2b,0x2cc63992631dc93117e4,0x7914ca7c826036618c4b,0x2dc9b219649997b04cc5,0x819e41955308cea98464],#[0x9c46f26dc4192700ec93,0x208a0f927521c8378364,0x5657e4cc13e83649181b,0x7c93fca641dc1f2cfc8,0xd86641f0c320f4a98479,0xe041f25003d907c06c93,0x25088d848446ba420de4,0x98604b4c1825e608181f,0x84c3074f6181eeb040f6,0x6b26182ed2ca1709730b,0x4aeeac45779612b3dc90,0x225e7b93309eb196da59,0x163293dc898dae44bed3,0x98b29a5954ccecaca537,0x69e640ecef226d699035,0xd5262ca93655248b4a92,0x6d131925798b2accc58,0x3915f98c8af9ae452d87,0x34c933bfe45d1fb22e93,0x8e4a10d724f2c18279,0x12e03d80d2024004a00,0x2b2095820c07401b005a,0xbe11503de0e983520c00,0x81a08628178857214104,0x21c87fa1e507341be86c,0x8a89e4264095a24908c4,0x88bca2e38b402bb0a902,0xdf03630d3c3348c5630,0xfcc3e50f503b88e96393,0x3844310cc41e102e3fc0,0x64ae125248511d045f11,0x526944a4fb93844cd930],#[0x8d960a571157654c94e8,0xd17805d017045ae16765,0x9910636989660c17e45e,0xa966929a18675999c651,0x4e7039bce6df9b146b41,0x67699d547471cc67221c,0x7e29f507c11e987931de,0x6b212682fa07e80c1fcc,0x1a3d88d522e889f22028,0x2636972a578940a4a491,0x8b0a1327dc9e0a71c9ae,0xbea9c2a1aa73a992a4da,0xb1aabfaaeb2b5aac32a,0xb9e2e14b6f2d54b442cb,0x12b008be82f84bc92ebc,0x931a2c58b112c30b08ec,0x33e2cdb3306ca8b22ec7,0x57cd4cb4ccd21b464d08,0x24db5368ed913612d6ab,0xce1eb842dfa379cdd3b7,0xe96ba0ce693978e4938c,0x133bceedc3b04eb2ba76,0x73d6af48bce4f29bc68f,0xbf1cfb33e7ef8c3df8f7,0x103022c03d003bfa6fd4,0xf70aac281085c1cb053c,0x3122c43d10343b70d842,0x19fc5f11674555146c4d,0x17480d1e9475b1bcc6b1,0xcc9b325b490d23648a52,0xcb672c74ac129bca3127,0xd25333cc7b30ecbeb2e3],#[0x113b44e873914def360c,0xb42750633fecfb13d3cf,0x496d201467d15d447d0c,0x3e020c3c0538d4ca52c7,0xd6181583cf080c40ba1,0x4fc1705d0da0b42c177,0xe89f03f06c4ec1022e05,0x558305c86c10a1702184,0x8100844c0e82303206c1,0x7084401990f01e062c27,0xa0901a813050465c1011,0x282d8500a64c1bc1104,0x560113a45e07b83e0ce,0x286836a104ce8141e0fa,0x604e0b6c038141086780,0xf26183e84d066038248,0x8468109860421a41298a,0xa8839323b0664283944a,0x528585508c0fc18c1f06,0x3406c1034001c915c4ec,0x8390850e581c0c48f0b8,0x214451869080a41ec05,0x724e107d140b1c2a8a42,0xf88021b0888291b070a,0xc0830786c1d8ad138242,0x64430084680d20501a80,0x578084f11a321a4c9782,0x849818844040058730d8,0x41060743fe1a4d29a034,0x3d1755a0794850007e87,0x22863444013055078004,0x40a8880a91c85124c019],#[0x8c180512123e608c210a,0xb043086030948f21860,0x8a1812220e88c187a10a,0x7476029380e6b410a050,0x5e404539c107aff448ac,0xa4767221054989fc2641,0x86effe2063287f082c86,0xbbff4c9011f1f83a0102,0x77eee0002179d1e98810,0x77fbd4806a06bbdaf826,0xc3246eff685300213480,0x1a93fe5028020034eff5,0xbfcccd1183f995522110,0xbfcaed11b3aaf988c8d0,0xc45424891f01164fbc88,0x242cd7a1c45425059ef1,0x612011f1f8acb0242302,0x922560df28111346ffd,0x80457cafeccbf5c9127f,0x5e51c36941a02b875832,0xa31803385578e1d60ce0,0x83e6a304a61d60cc9c9,0x89f76020cbe81f13419c,0x3ac1a000960809e0aa0,0x833abe0828042f400bfc,0xb765aba850c58027f875,0x2df519066d07c85c23c,0x961c0ca0063aa1f316a2,0xd62608c7382578433237,0x69d62084cf9fba4c266d,0x42d08f64d926c7aad22c,0xe72008e5fedb5003341e],#[0xe1e28a0021c79c802321,0x852f2625afd28800cc8f,0xffb22c935034c3ed9020,0x7e29451ebfed836a067a,0x8f018d0bcff4010a146b,0x4d4ff04647df85c891a9,0x6ba165acc98f8e88d852,0x47fa5c40cc1eb300652e,0xf8089b85fb08a1cb6832,0x10e6fd44e242eeb6226c,0x16de4e9584f7f54008c8,0xba05a267de4a08bbc941,0xc65b7130651cae522f7c,0x5c976467cd828214be44,0xdaef4728254dc9801491,0x60e18842fd37a50669fc,0x60ca87b02a3060e18840,0xd7c128fefb4b9048ea0c,0xdcae5046b39deebc14df,0xf2f329457fea05804068,0x8c2387fe5c140260d175,0xf2e818a103e80c833bb9,0x3894054dff8502831345,0xd700a00870ffa4064aff,0x7c0130fca3cf206a02bf,0x386e8922610626d12433,0x113fac0142444b002d8,0x6b903677d003fd2988d0,0x1ec19509104458737508,0x7233dbe0f60a2486f7d0,0x8065f940b91a5b04ff2a,0x940b91a0032fe3c8cc5f],#[0x1de55e3b7d106a6fe13f,0x86243c7f7ca20988d19e,0x46755f31191a2dfe90e8,0xe5332341bf9d02670e24,0xffa47e6414c00d45f1eb,0x2ebb09dbfe30a2ac676f,0x61704402945e7c460853,0x3ec04428507d351010a3,0x7c3d0089985cb920042a,0x94409001a97ebf08923a,0x2b8d0d275f5011b39c3,0x88c025a5af13c8ccffa8,0x24971c8c450340d0f238,0x4479f400cabfdfc2c080,0xfac24024f33739ca6804,0xa78c7e88810ea022cc7,0xd83f7e0002131f14a508,0x7ec8a15c8fddb0a171a0,0x76de50594bf0c819242e,0x902db530089ed3ae0033,0x8737c24aa006a1c1bb,0xf979d008834809fe8690,0x43fd621096f4c421033f,0xd11864387e5a0e656d02,0xf77125396a102169aa5f,0x77f818e5c3fa9c0c021e,0x330cca7f846c3e404052,0x9a442661e2a1e47d3aa4,0xdd52850c1fc70273327e,0x3f46a002163e801929c5,0x94558152f05f54469431,0x7ff5a9249034507ac7c7],#[0x5c20671410c8fa9d0428,0x31000043efc049153e7a,0x891bfee1630092cffe2,0x44c82822bf9159248180,0x56ff7022adfee0458fe4,0xbf35814d022296f81021,0xf4c00cd9f402c82822b9,0xc00042f797a60066ef2,0x8bf501c2a953ad13223e,0x377626307fef27234087,0x7ffb22c001a52dfd3003,0xb034089db511b4123b81,0x87db511b41235e657c42,0x419ad2f046fe84768ac0,0xc4fa3e0d3a4087afc198,0xbf3ba80086733076c810,0xc1941facca142d3cf41f,0xcc028d3f88541963b689,0xff5a9c04327f10a832cd,0x307f402f9016e4701168,0x4b281a223c4aacadfea6,0xd843b5f11d1a91bf837a,0x25be3e241428bdbf81c5,0x185e88abdd2265f07445,0xf47805201d7238011532,0x547973cf91756931610c,0x2410c0f4760268523f16,0x6582000bbf9523a8f2e0,0x654482161c1d15120863,0x3c8b7512951a0596111f,0xf96ea25341e375080a5a,0xa5013d9d4997921eee2],#[0x7047245bb24215fd6018,0xb73cd476e0885083f637,0x6f72148019e4cd582a6b,0x96915deafe7b556a1c0f,0x54be29389a97863614fa,0xc00a6496756b2c756a26,0x1f12f5598410c009b9e8,0x2e3000a6f7ffa1600682,0x43cbf07e999810c87c8,0x2dffba28a06]]
def g191H8 := limbs80 #[#[0x66440b0204c821e0c0a0,0x1801f3a0c0270dd86800,0x2470145750001249500,0x3be0a4a212b0441385a4,0x20402e462000efe45000,0x4aac4c0a708157d5000,0x1e42f0dc0055a0615d80,0x26c0d703e1bcad872097,0x20024a0006c68aa10205,0xb2c2c0012230608,0x982dec091800615c1a0,0x80041708c004a665667b,0x6c970680000a0138678e,0xa3ad4001e00008bc0015,0x1c83180081f90f018a98,0x40c0908b000671008,0x26f0014450c42b00000,0xe801d7f1b11ac3a0900,0xe240030f20600132c974,0x80910ab18650d0c156b,0x857b664708951161f08,0xc674]]
set_option maxRecDepth 16000 in
def g191D9 := limbs80 #[#[0x541104c9104c11048510,0x5511054d105491054510,0x5d5105cd105c91059510,0x4c520dd510dcd10dc910,0x5d520595205452054120,0x595315513154531dd120,0x55150549504c5505d531,0x59550589505855058150,0xdc5505d9505c9505c550,0x5855154d51dd950dc950,0x5d9515c1515955158d51,0x5c165dd951dcd51dc151,0x9de6fdc565dc1655c565,0xbfefebf6f7bbedfb3e7f,0xe7b9ddff7edf777dbf5f,0xf7bddf6bd5f3fceeff9f,0xff3fbfebf5fbfeefb7df,0x517549051540fffffbfd,0x3e19b4565714551c0185,0x8410783ad05967595354,0x1397505c550185510614,0x5520e1584385210cedd4,0x30ce5cc33b720ce5c836,0xd9594371640c8e0c33b7,0xe18321860cedd8339760,0x84357210ddd403575008,0x357311854c41f8210ddc,0x7611859446d6410ddcc4,0x87e1841d8610ddd8435,0x2e0c9098714261c21f81,0x46098530260cc0b8524,0xa2d54282e08a0987187e],#[0x98534b550d0982342e14,0x5205e1872f761cb5d870,0xc2e08b0b8720261c8297,0x60ce0982382e18b0b832,0x90656541f58900986382,0x2f743c8e190218640e5d,0x8748a5d522d6550bdd11,0x702e1930b814c2e1d209,0x555193b72719549c3b71,0xa35554812595d555475,0x329658cb592309838c26,0x96578add9a297668261a,0x66c261a4296590260644,0x95611f13827d9e01f557,0xe0a20b8188ee02223808,0x15796354260a50981942,0x1d8654d5d95616555b59,0x8658561962d76587e195,0x602e1d709875ca5d5717,0x260ac3561b02e1980b80,0x1ac2965b0b592c0983b0,0x6556498ddce761539c26,0x980b5259682b7698a5da,0x1a4261ad2965b4b592d0,0xc7e06b5584a44e0e9638,0x20eb3781ac2e02b1b83a,0xee0980b82e0eb3383acc,0x1584c4b5d312d74bc260,0x83c0b61310982c426071,0xc8561322d74c8b5d301b,0x354812d84c8260f20980,0xc38d820e358838d320e],#[0x289621224c848d860e36,0x16216260453f7508f5d4,0x5149e0c53f7314f5cc58,0x4961853f7614f5d85696,0x54cc3e8714f61c527861,0x503f822c9e08b3d6530f,0x8d8642360508d614234c,0x61449614f3d753e2544f,0x45a5951278345a54d189,0x36012278644961913d76,0x1933d814cf61d227814a,0x98d727235c5c8d3170f6,0x56464fdc996952662585,0x664fdd993d7665a59597,0x5a549d897174961d9258,0xe0dd4d63749e09d3f727,0xa06952809e1dd2587749,0x278380f5ce0278280f5c,0x8680f5da0696581d5920,0x7a3601e697668f58a327,0xa59613e8778f61de6985,0x9f6b817da605f3d7685,0x227818a3e0226b827da6,0xd8288fe0623d81889e0a,0x1bda60292782a8fe0a23,0xcfdcaf3d72bcfdc6f3d7,0x60b12582c5d5d2f2782b,0xd191653cf60322580c8f,0x91814a46191918346458,0x727645c999162664e052,0xc09701e4046007c00091,0x1aa060c15e04a40f1032],#[0x6008e422208081de0720,0x80ca43030b482ab0a382,0x10103db0ee438c0d8c34,0x2d4489119844f10f041f,0x6c54314b051913fc4da1,0x5ec17305b2166457515,0x6a11a1465d18f4627183,0x551d047241c246ea1b18,0x91fec7d21eb07821dbc7,0x23448b52254877213482,0x6e098d255c94324388f0,0xca8e2980a2f27ec9cc2,0xcb662d00b252bf4ae52b,0xc48308cbff2f4cbb32e2,0xf33d4cbd326cc853194,0x23738dbd3648d5b3510d,0x39f4e5a38dce2437dcde,0xdacf473c90ef13b24ea8,0x750354024fe33ef0f923,0x511843d10d542a908641,0x1ec47311ac460516244c,0xb74a6927e495d2324841,0x64d793354c512fa4b612,0x51214164fd53cf4ec538,0x4c550853854ba526146e,0x9d5f157515a856155585,0x56fb5b556a959f165158,0x7dc5e9977a5d6173d5c7,0xb16215865610d8276015,0x965a5940646990663718,0x6989a3368359e266b998,0xca5b056b51abd6a99a85],#[0xadc2d6fc1bae6e05b596,0xdd8a7545d0f732dca471,0xea379d9e467845de976e,0xae7df1f557cbdeff7b4d,0x681d205180a5ff97f29f,0x861e15d84ae0f683220a,0xa6e26e88de20c87561ab,0x8a3758d0a3108baa2d18,0xa493916e4368ff63c98e,0x5a595da54894964ea92e,0x9f99a6641983e5e196fa,0x59de274d9c7a6ff9b3e6,0xa296879a11e81c9fe27b,0x70a98ca55e916a3b68c1,0x2aa7a9fea50a8929eda,0x4d86e0817c0783e1030e,0xaf05a0a85a18310f1138,0x4c0f0978185f020842e0,0x8c110aa1b08a84061170,0x4f8600c2604184608350,0x281b01c3dc1886263132,0x13030651900185a0583a,0x440527181c1180276832,0x100d8048a64e1846c338,0xa42d423000b03e828990,0xa00e445030181f0e51d0,0x1040090583c0a0203b0,0xe09a4190e4341c22488a,0x2060761941c8d808870,0x541a44024208ad628324,0x1036c2a9381e98e150a8,0x5016258154088c8700b8],#[0x7a0844891800850d0800,0xe75e2208f1c5511951e2,0xb5122357f68c0f224689,0x20c8ccde743e04040d23,0x3481706fe305a034e7da,0x3a120e04888767f4e010,0xd0cbc43064c7c8c0030b,0x47aa4084c4bc020858bc,0x81a0bf60b20336cf244,0x99a0919fd92640a71c55,0x80cc9f97e1d200671c4e,0x67dc8979cfe04217ed1c,0xffc41e81223e5ea480cc,0x7e314000907ef38013cc,0x9b290e3b142c8799009b,0x2f2824143ed3c28c3968,0x4b6066c782c60428fc7a,0x7e409365a18e3e0899d9,0xc5230332f8708876684a,0x8a85940ae34418f82257,0x491148592bb440597b0,0x68319f033e62290b2dce,0x65d988c782388c7822d,0x9e0041b7cbe2648fe5e0,0x738f8226a5a1a7861593,0xe00a1421ff420e66d1a8,0x46e0901fe514006627f4,0xb0c23eef11b823aff9e0,0xf5878234f11e08a3f8f5,0x721169bb804237e71324,0x30103fffd2b01024a99c,0x8124cff9f6d2a32096c],#[0x764219221d8641d7fa80,0x448cf98ffa1c0248d1a4,0xa1fa6b904412a3fd9be0,0x7d4fc4cabffc5ac49904,0x22aae2f71a246111a23,0xafb0928df1da8911f7b5,0x4fd0724f8e1aa2250d73,0xbc6d4ca8e7f27e981054,0x9424f93c1165c9e0410a,0x4e8fa9e08d7e8122bc4a,0x2bf1a2227c25f8001103,0xd3a48d113f258640840d,0xfb8110480ffe6a000840,0x4905b8077d4050d828f8,0xea9008d740927ffe8530,0x1f62a4824eef937047df,0xaae2e6ba246de4dc11c7,0x18f0d5943b4fa8ab2034,0x6f791680cd1f96400cb4,0xdf602d01993f2ea64067,0x5670fd5733e28d89e30b,0xc7e05a033124f4451428,0xf3eb40e0486fc8b40650,0x18ebf02d0196b9d78322,0x6084cffc02dd9033f794,0xb9021219b49357434b84,0xcbfa6501976efd61145b,0xcd4d212c585de483811,0xa660461e5e045c4fd328,0x260eadb2d9738cb20ca3,0xf6aa0336f26e811edda4,0x3c20286afe45540660e5],#[0x7d28280cc66cf2133b20,0xff088814068cf372832d,0xfc8b40662ff22d01943,0x4feedbd0479e483811c3,0xe98c70e0927bf210a033,0x7b1a7b1499e1f84d2142,0x8ff8700126b4f12832a,0xffe98069003436394990,0x7aae4b4303d860c050c5,0x4d0824017bdf82359f50,0x5d3acba179370240f1fc,0x91ccd9d92c784a4b2872,0x689fe28ec5048d2231c,0xfc628001200be5ffa824,0x210823d968aeff0e9426,0xc9cc1432bd4284243fc4,0x960a1a245f0109338bf6,0xa5fdf1d08518343f6526,0x32a7a70732e36cb47021,0x9c2ff6354004a4fe1961,0xf7dcc14297e3a200067,0x6104e165897e337440d0,0xe5a261cb448d47f032a,0xb9ccb9477febb20301a3,0x81242fe205f0842496,0x8106b5f282f9f8246ff8,0x17cfc12dbc3f24cc824,0x3a5e27a2d60a64fe57c8,0xc121bcf20a0d8ac0d4bf,0x72c12cdd88c0d81403d7,0xf6a79ff10632909a9fb,0xb3c1499d65c2f18920a6],#[0x14dfffe11080543f2e27,0xffe34e24c8251e9ef2f4,0x620672ffc007a20671,0x54df6f80a600ce1f87,0xcbfc3b0220494798ff9c,0xa067e6a0c23d53c68c0c,0x682f8e264aff32092041,0x5e692a00345782d25400,0xb4fdb032c7e698803326,0x3e9e4270ed8dfac801a1,0x8248569c3e14d25c128c,0x347e4dd874d4d0cdefc8,0x9199f5ac0cd8f0eac604,0xfaec9581034cfe3494c0,0xea29099bfac36b6120a9,0xd2bf9023e5048407f520,0x66a77212d7c6181f54c0,0x1feb63b1a8124bf60c02,0xfc800240f57747c3804b,0x210346b8f8952855fd8,0xfa6b00b43013527c25f8,0x93984c40d587f1eb446a,0x8004a1fdc5d688f5f8d,0x7ce0151440a26b1f5f80,0xf41a87181a0fbbec813d,0x63eb812e5ffa14c004a8,0x39ff5660a033eff54804,0x7df600156fffc1bb2689,0xd1bff11ad40002506,0x97fcf321d00561fd648c,0x417edcf8600674e5b26c,0x33010a41aa6751ac602],#[0xf008c0a91116027b7fbf,0xe4b99f60aa631cb011f7,0x628033837f48618a4d16,0xf589b024472803237887,0xe54006b1ebf8270238ef,0xea942ee91101dfda0be8,0x38672e1850c0b4e1a418,0x7fbc2859c7825372de35,0x6fa6389a23e59185819e,0xe4c568ea3be4c568f9c8,0x228f]]
set_option maxRecDepth 16000 in
def g191H9 := limbs80 #[#[0x2805210ca020047000a1,0x8067088c0080c121460,0x2401710650013039cc0,0x216bb20001000203b824,0x462582ed3002001802,0xa063200070ce613a40e,0x200822088259061003fb,0x1b4842c8290902004020,0x60e70458000100ce5,0x37611aa1cf53432bc61a,0x60c5049b10c8,0xc08a21400,0x133900000000000000,0xd6150ac00045ee0000,0x64fa000000010a00,0x264a13e000000,0x684700bc1400000000,0xdc032c66800086fc1c20,0x208fc0849fb386800011,0xdd7053809485360fb20c,0x7196e810505fecfad24d,0x125a0001839000005889,0x2390001840000,0x7700820090000947800c,0x7b1bf47080180000000a,0x70a183f800006241b004,0x19e280e817a86a0f7204,0xc6000000185200fdb6eb,0xc81f606387a00de00051,0x4598000416,0x13646c0000000000202a,0x90000869800112c620f8],#[0xb2000007599082800002,0x1670000000000021d,0xae000000000000008870,0xd81e854c872e45600038,0x82a018e036e0d2965b59,0x8289ba07f80b80000001,0x354c06ae0612,0x68d2000000190fa10207,0x442e000,0x21b46c4d2c72807f90c0,0x6000187a000000134621,0x61574278001026a5f,0x181aa93200001e0,0x8000000410883ca0a20,0x6312a008d6,0x1b724d65e805e60b2020,0x25a350000064d1ba83b7,0x695603261dfc6541,0x58610dc0640000000000,0x598000842b1e600041a9,0x447ec1b0001952c16a8,0x755650681d4102455600,0xc7b004613a,0xc996f0000000154a0000,0x562d1e0002513024c1,0x249200041f782f800,0x14200001e207e8000,0x8405993e6048016c1c60,0x8000418ecf995f000100,0x183e7dd40000001025,0x4301530aa00000011280,0x200034da00051c800009],#[0x980000080f000005921a,0x2f8000057800180a0001,0x880000000000886c1ef6,0xd5c61d197,0x580000618a0000000000,0x1124581ada46e074a3fb,0x30618000843000195b01,0x5546a3d4085a13e53,0x7740d00006070d7b8000,0xc811882f1034d1fd60b8,0x554521e6c31067c12a54,0xae000000127c013b814,0x9f86d821306e3,0x101d800000041bb30b80,0x106548d0082000,0x22000110d800080b4198,0x181b41ea00065e61,0x8758000123800000,0x4140000855621e067,0x31ad86100002820,0x7838e146000000000000,0x4a44d002800000035d,0x29808a00051fa0000000,0x106b8000865e2179,0x587d17d000192a21d800,0x21cc000000e155,0x4814000603f4068,0x397b0001939d0d504e00,0xd550000809a9d,0x5d700000001c360000,0x719c000319886cc1500,0x80000001018000005c00],#[0x45000000000000426905,0x162b000000000000001,0x838017b21500,0xf400060a0000000,0x29f792b80000000000,0x1800000051fe830b4d20,0x41a000003000000cd88,0xc4e00e8886,0x105c69e205be0c684b8,0x966a182008800000000,0x27b80000000000000000,0x57707a0000000949d5e8,0xb248600009d000011098,0x20ac000000085a559a27,0x7900010601218000,0x488c00041f00000,0x41bc000090200000,0x612c000107380e609,0xbb95fc4440000000,0x631a812701f800000018,0x44e482,0x1054892a0000000000,0x817d59e00024060000,0x7e3521f2000014a85f00,0x284e0ce000454f814e17,0x4d800000051bd02d0929,0x3a0ea00000000004a110,0x807982de0d881cf54fc4,0x20184730a5114096402a,0xd400ea0860190951578a,0x3811646241aa03526755,0x266800104c288b84f204],#[0x57871261d876a089,0xca000000000021a40,0x202a85e04e00061e600,0x18c00000000078000000,0x159192e1c0000001c7be,0x130adf4000000107f2a,0x306ec4d8000000000,0x1ee0f000000000000000,0x1cca600061ec81031251,0x800000024f2e1b000004,0x1211354800040d4012,0xd20054523579b58680d8,0x1805c524565616182761,0x835b4dd14c4113845401,0x3ca87e000480a0000001,0x1829800088108a6b,0x145d4c453c87d401c00,0x55edd4f49f4a78,0x48800186800000000,0x84cc175920000000000,0x43ca0e919ca1d84a000,0x88400008568001,0x40c0277800190841340,0x108360ae112e1ce00,0x680000000c4885fb06d,0x96000000192e40ef85ce,0x123c80008068000c1f44,0x2c25340007427019800,0x1f8001801651a866c06e,0xf111c5f0dfab05c518f,0x8c00]]
def g191D10 := limbs80 #[#[0xdbd65551515413148110,0xc6e87fffefefbfbfcfbf,0x32a0326006ed42ed52a8,0xae60ee40ae42aa22a42,0x72a04eea0aea22a80ee6,0xcee4daa4cee2f2c0caea,0xaaa28eeccaecdacae2c8,0x1aa72ac30ee10aeaa2a8,0x8eed0aed1acb22c90ee7,0x3aa43a6422e98ee38ee1,0x7aea3aca3ae63aa63ae4,0xfac2fa62faca7aa27a62,0x3acabaecfae4fac4fae2,0xbae1baed3ae73ac73ae1,0x10c098003ee3bae3bee1,0x2446c3e833c2bc2201a0,0x48747f07586e46685a45,0xbecb70b20a98a0c9788c,0xe8f54e94df4d60d28c90,0xd3a130527d1c91690a8f,0x83179d6d15f55454bd42,0xb9c11b45aa9a059658c5,0x60e2055fadeede25d6dc,0x52a4a64063722d222e18,0x11436082f84c1e025be,0x90901c0c08278642c143,0x8f44207128c5043c1801,0xd864081c4082a0c2e02,0x930a0541185150681f17,0x143514808560d8988900,0x383e8d04c0d1483888b2,0xf0753a334c2652c16072],#[0x235f9604997efb954470,0x440489fea14455f3fc0a,0x351c824df2480140f191,0x2e50ec159f0e0c0a02ce,0x4995660593f1b208d67f,0xae6c2988c743cc09cfbe,0xc40f3b3040473be8c180,0xfe4000a178f802020923,0x63ff2c209ce927f0141f,0x3e780014cfc814463e20,0x2b0280018ffd900029bf,0x6d60573a17f4168e73f9,0x100af6770400917fbd86,0xa7c7d41450128fcef999,0xc050f03f17491256df01,0x800470e6652a056ede7a,0x1676014c713ec0156faa,0x40a010993e9e60f28927,0x3cc7c66c29904b035fc6,0x917cf2b3028097a58ca,0x907fbd1260523b72a35,0x96b99e39611e7f5b424,0x7f20e09049dfab71c10a,0xe5b300160fce390a0124,0x224affc7680900957d3,0x4ebc7c28082401ff3f20,0x90bfc4134048bffe000,0x48ee98d500338fd52e24,0x5677cd75029df675540,0x2c0a8f25ce04f6393e80,0x36f7e039f0a3]]
set_option maxRecDepth 16000 in
def g191H10 := limbs80 #[#[0x60000040830001c6000,0x20010050c11800530420,0x48100008600200004b14,0x456070402c0242009002,0xb1804c43890c704424c5,0x7c019004038219118d2c,0x370310620e004205000,0x21c148104820204a0870,0x10e0089cb08908018404,0x645c79800470804806c3,0xc7e440c22000817050,0x222e81b60962b8c00,0x254e400032c542fc0e7,0x30300000000001d0b86,0x7af4437c000d0540f900,0x4c1004d2b5944f470da3,0x72a91d2d800031125186,0x50f50fb021e0ed00030,0x22300000af982d6ac,0x19e078abc40008212cb3,0xc2a910c32ba0182,0x1005530d06900,0xa66e07400042a20a7000,0x8a00020a1c06b0ec0ac6,0xa000383c000000000020,0xd088008000000040cf8f,0x11e23260a649b00020d5,0xd02aec0f14d0903481c4,0x607548360d6141400042,0x11040322256405,0xa6487f26f49f0000d27c,0x6c44506300020650003c],#[0x12371380265a2c64e,0x5c000882c00000022a6,0x5c000885c00081338550,0x221d000309451,0x2202000308f885,0x32d0622d584580008334,0x5e0d12bb60394c000008,0x310800014f860f403,0xb2820e83dea1c0000000,0x200222dc00059482f78,0x0,0x7359c56700244000000,0x28000209d308604bd219,0x64372811104000000030,0x20ae695daf263e2ea,0x179211000300d84388cd,0x274ce0000000bbbc0006,0xd07c00800cbc26c02f84,0xd449820ebb,0xb4026544b000125ee200,0x40dc000fab400000018,0x283a00bc3ac0b6c00c00,0x456079034d01be25a0a2,0xbe08903fe074e8e60128,0xc82242354df00028f943,0x21800024820077239089,0x10262a7c4510584344,0x3c403019831087a60ec0,0x939f0e3c893c2aa2fe0f,0x68440da,0x81800000,0x70924a3950442176b500],#[0x21300000164b4c86613b,0x992b6000088d12bfc30b,0x181000038,0xc1700000000000000000,0x200000000310374000,0x54000000304800000fd0,0x600601ad0d97aac00002,0xa3c02a0b0c1c4000c2e,0xa8040a8b882ae60a00c9,0x7529e904000306282804,0xc23a0cc6afe4aa00024f,0x24f2d90b51cb74328000,0x2c000000107650f241ac,0x53b3825808f2dcc4,0x61200000000000000,0x9830c400000000460000,0xec3f80002435029e1ff0,0x217e48,0xb89516a2c08b54318000,0xc000080d0000c3c1ad50,0xc03989190d0132d27149,0x1e0002ae142f9a569b4,0xb6c15910fb2d16cac179,0x492d8910003af7833d2,0x341741a0000425c00,0xa0d0e80003cb96223086,0x19f4ff00020db4,0xe4850003285e42400000,0xbc899ea46410ac3bc94,0xe60000001000342c0002,0x813c080bab903f844fc,0xc1c11070000000aa9c00],#[0x16c00001480000000000,0x940000002082cc0e821c,0x18400083d204303,0x49000000083886c3000,0xad8348000430d0444361,0x2026a0500000000d834c,0x8e1411934d4eb412a62,0x4100400018dac08a0fa,0x2014054b,0x163909df0af409800000,0x2120417cb8000107e986,0x2ed162826583305540ed,0x4000302d13f841b440e0,0x305ac3ab07a1a3b82,0xd906c4aae42100010bb,0x8c00003f308b00010ac4,0x30f60001225802620a48,0x3a7040000000091b,0x444000000000004384,0xc000006a02cc50300000,0xab66adc0003af3f2c090,0x1c905f93bf2f843e22c9,0x430c100000000b8c000d,0xd1,0x42a704e0000000000,0xd0f8000c948000c3c4,0x70000000411400000000,0x341641440f500018f,0x38c0940000000000,0x5140cc1bc07f08788985,0x30ce0a088f0c9,0x42b50530324000000],#[0xce41f0b200000000000,0xcc8e821921180a5eb8a0,0x40e8000e0f864b92a445,0x137ea700030de4a30077,0xbfa2600002c400000000,0x2456000000042df8e6e2,0xa642920c5480d10a000,0xe6c19800081ef4c9820e,0xc32d722600032164ab30,0x320c699d4d5000301,0x39201488f0000000010d,0x2c300f922ce9f0000c,0xe8770f2000000000,0x1853038,0xfa003848dc230000003c,0xb80872a5c0f62b28888a,0x8ad243199bf8b9000202,0x4240a72ac000000101f,0x10579c0c00043022ad0,0x209ed3f302c00,0x8a208730c700014a0000,0x350000000c164000809d,0x1d1a924d000000000032,0x495c0000001905000101,0x2828236609f0002903,0x3f024000000000000000,0x8,0x8800000000000000000,0x7d000043b000000000ab,0x82e905d8418000e1f20,0x43500000000000000000,0x124701930bd43b92c0],#[0x4845b0001aac00000d70,0x40000000274000000051,0xc1ba09cc405041020,0xabe209000016c902c4]]
def g191D11 := limbs80 #[#[0x31ff543fd20ff443bd54,0x84841f003fd65ff547fd,0x6c3424102898f8ca3421,0x230d0b07080205004000,0x300400c04342c241098e,0xc0050e2f0d0907040a0,0x7020a05004014342c1c,0x41c1408302c00e310d09,0x42]]
def g191H11 := limbs80 #[#[0x962a2c03082004000c1,0x98000000011a0001018,0x319800e1e1be,0x1af8000000100b000,0xc0cf00000,0x11b91c0000030c18c0,0xec0f800000,0x62b0000000000080200,0x47a00101c210000000,0x461000a4b270,0x13d001ab000000,0x540063100053c0000000,0x260a0000a804daa001d,0x4998259160000005e407,0xe0000a00000041e29400,0x9b4000000000000060,0x9dab0000000031a8220,0x4b29670780033142b,0x10e80000000000,0x3801800000000000dc80,0x24d0008b8006,0xe0010b80000000000000,0x680000000000b4400020,0x268000000000000008,0xc5a0000000067008c,0xa43a0000000000000000,0x180000357157e3bc0070,0x940000000000000000d,0xe08379570280047c,0x52c00000,0x5000091c0e000cb78340,0x6],#[0x80000000000000000000,0x1868008b295a7080087,0x10226460003d62aa0000,0x4e50e642928000001,0x10440021600000000,0x1c5c00614000a880000,0x3508000000000000b0,0x11f8000009300023206c,0x235000000ea,0x1c58002070000000,0x22d471c48364000,0x308000000abc00000,0x34000000018a60cd2400,0x278000012,0x1430]]
def g191D12 (j : Nat) := if j=0 then 0x305080c101003ff else 0
def g191H12 := limbs80 #[#[0x4b0000c0000000a14583,0x159100004481004da300,0xc8465d00826bb1]]
def g191L : Nat → Packing
  | 6 => (3,6,7,0,0,7,0,g191D6)
  | 7 => (57,5,7,2621487,102,11,1144,g191D7)
  | 8 => (272,4,7,6226053,120,14,1254,g191D8)
  | 9 => (279,3,7,2424883,102,14,1170,g191D9)
  | 10 => (64,2,7,524295,51,12,1094,g191D10)
  | 11 => (7,1,7,0,0,9,0,g191D11)
  | 12 => (1,0,7,0,0,0,0,g191D12)
  | _ => emptyPacking
def g191I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 11 0 4 2 0 g191H7
  | 8 => lookupShort 27 137 7 11 6 3 g191H8
  | 9 => lookupShort 133 857 5 14 9 3 g191H9
  | 10 => lookupShort 146 877 6 14 9 3 g191H10
  | 11 => lookupShort 32 331 3 11 6 3 g191H11
  | 12 => lookupShort 4 29 0 8 3 3 g191H12
  | _ => fun _ => none
def g191 : Forest := ⟨191,12,fun i => g191Y[i]?.getD (0,0),g191C,g191A,g191L,g191I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P6_0 : block g191 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P6_1 : block g191 6 1 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B6 : block g191 6 0 3=true := (@block_merge g191 6 0 1 2 g191P6_0 g191P6_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P7_0 : block g191 7 0 30=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P7_30 : block g191 7 30 27=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B7 : block g191 7 0 57=true := (@block_merge g191 7 0 30 27 g191P7_0 g191P7_30)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_0 : block g191 8 0 49=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_49 : block g191 8 49 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_145 : block g191 8 145 86=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_231 : block g191 8 231 41=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B8 : block g191 8 0 272=true := (@block_merge g191 8 0 145 127 (@block_merge g191 8 0 49 96 g191P8_0 g191P8_49) (@block_merge g191 8 145 86 41 g191P8_145 g191P8_231))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_0 : block g191 9 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_9 : block g191 9 9 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_105 : block g191 9 105 60=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_165 : block g191 9 165 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_261 : block g191 9 261 9=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_270 : block g191 9 270 9=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B9 : block g191 9 0 279=true := (@block_merge g191 9 0 165 114 (@block_merge g191 9 0 9 156 g191P9_0 (@block_merge g191 9 9 96 60 g191P9_9 g191P9_105)) (@block_merge g191 9 165 96 18 g191P9_165 (@block_merge g191 9 261 9 9 g191P9_261 g191P9_270)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_0 : block g191 10 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_4 : block g191 10 4 35=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_39 : block g191 10 39 25=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B10 : block g191 10 0 64=true := (@block_merge g191 10 0 4 60 g191P10_0 (@block_merge g191 10 4 35 25 g191P10_4 g191P10_39))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P11_0 : block g191 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P11_1 : block g191 11 1 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B11 : block g191 11 0 7=true := (@block_merge g191 11 0 1 6 g191P11_0 g191P11_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P12_0 : block g191 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B12 : block g191 12 0 1=true := g191P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191T : checkedTables g191 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g191 0 0 0 = true)
  · exact (rfl : block g191 1 0 0 = true)
  · exact (rfl : block g191 2 0 0 = true)
  · exact (rfl : block g191 3 0 0 = true)
  · exact (rfl : block g191 4 0 0 = true)
  · exact (rfl : block g191 5 0 0 = true)
  · exact g191B6
  · exact g191B7
  · exact g191B8
  · exact g191B9
  · exact g191B10
  · exact g191B11
  · exact g191B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191G : graphValid g191 (boundsBefore K127) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low191 : Lower true (varsX 191) (graphGoal 191) 13 := lower_forest (g:=g191) (i:=0) (hints:=4146) (before_sound K127 V127) g191G g191T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K191 := extendKnown K127 13 [(191,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V191 : Known true K191 := extend_ok (m:=191) V127 low191 (by decide +kernel)
def g223Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x4a3f875d4009000000,0xff000000ff00ff00ff])),(BitVec.ofNat 152 (word80 [0x4810831d0009050505,0x5050505050505050505]))),((BitVec.ofNat 152 (word80 [0x40c006aaefcb000000,0xff000000ff000000ff00])),(BitVec.ofNat 152 (word80 [0x40c00628cd41131313,0x13131313131313131313]))),((BitVec.ofNat 152 (word80 [0x7002858ec200000ff,0xff0000ff0000ff])),(BitVec.ofNat 152 (word80 [0x3000040ec200a0a0a,0xa0a0a0a0a0a0a0a0a0a]))),((BitVec.ofNat 152 (word80 [0x4f789000a0be00ff00,0xff00])),(BitVec.ofNat 152 (word80 [0xf38900020be6c6c6c,0x6c6c6c6c6c6c6c6c6c6c]))),((BitVec.ofNat 152 (word80 [0xa022fe2403b0000000,0xff000000ffff0000])),(BitVec.ofNat 152 (word80 [0xa0222c200390b0b0b0,0xb0b0b0b0b0b0b0b0b0b0]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xbc0950031552ff0000,0xffffffff00000000])),(BitVec.ofNat 152 (word80 [0x140950020002404040,0x40404040404040404040]))),((BitVec.ofNat 152 (word80 [0x919621a01a05ffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x800620801200808080,0x80808080808080808080]))),(0x0,0x0)]
def g223C : List ColumnInfo := [(1,0,222,0,10),(2,0,221,0,10),(8,0,215,0,10),(16,0,207,0,10),(64,0,159,0,10),(128,0,95,0,10)]
def g223A : List (List Nat) := [[],[32]]
def g223D11 (j : Nat) := if j=0 then 0x8cd437f else 0
def g223L : Nat → Packing
  | 11 => (1,0,3,0,0,0,0,g223D11)
  | _ => emptyPacking
def g223I (_ _ : Nat) : Option (Nat × Nat) := none
def g223 : Forest := ⟨223,11,fun i => g223Y[i]?.getD (0,0),g223C,g223A,g223L,g223I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P11_0 : block g223 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B11 : block g223 11 0 1=true := g223P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223T : checkedTables g223 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g223 0 0 0 = true)
  · exact (rfl : block g223 1 0 0 = true)
  · exact (rfl : block g223 2 0 0 = true)
  · exact (rfl : block g223 3 0 0 = true)
  · exact (rfl : block g223 4 0 0 = true)
  · exact (rfl : block g223 5 0 0 = true)
  · exact (rfl : block g223 6 0 0 = true)
  · exact (rfl : block g223 7 0 0 = true)
  · exact (rfl : block g223 8 0 0 = true)
  · exact (rfl : block g223 9 0 0 = true)
  · exact (rfl : block g223 10 0 0 = true)
  · exact g223B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223G : graphValid g223 (boundsBefore K191) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low223 : Lower true (varsX 223) (graphGoal 223) 12 := lower_forest (g:=g223) (i:=0) (hints:=4146) (before_sound K191 V191) g223G g223T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K223 := extendKnown K191 12 [(223,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V223 : Known true K223 := extend_ok (m:=223) V191 low223 (by decide +kernel)
def g239Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x9d2420845264000000,0x3f8001fc00001fc07f])),(BitVec.ofNat 152 (word80 [0x112020045044142850,0xa142850a142850a14285]))),((BitVec.ofNat 152 (word80 [0x402836d521d0000000,0x1fc000fe00000fe03f80])),(BitVec.ofNat 152 (word80 [0x4020249520100c1830,0x60c183060c183060c183]))),((BitVec.ofNat 152 (word80 [0x61d785d01a0200000f,0xe0007f000007f000007f])),(BitVec.ofNat 152 (word80 [0x401685d00a022850a1,0x42850a142850a142850a]))),((BitVec.ofNat 152 (word80 [0x133d8c68a8e80007f0,0x3f800003f80])),(BitVec.ofNat 152 (word80 [0x131d804888e870e1c3,0x870e1c3870e1c3870e1c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x5cc0cb23810c03f800,0x3ffffffc000])),(BitVec.ofNat 152 (word80 [0xcc04a220100810204,0x8102040810204081020]))),((BitVec.ofNat 152 (word80 [0xaa4930220d2bfc0000,0x7ffffc0000000000])),(BitVec.ofNat 152 (word80 [0xaa4910220528c18306,0xc183060c183060c1830]))),((BitVec.ofNat 152 (word80 [0x212401e4411ffffff,0xffff8000000000000000])),(BitVec.ofNat 152 (word80 [0x1020408,0x10204081020408102040]))),(0x0,0x0)]
def g239C : List ColumnInfo := [(64,0,175,0,11)]
def g239A : List (List Nat) := [[],[32]]
def g239D11 (j : Nat) := if j=0 then 0xff else 0
def g239L : Nat → Packing
  | 11 => (1,0,1,0,0,0,0,g239D11)
  | _ => emptyPacking
def g239I (_ _ : Nat) : Option (Nat × Nat) := none
def g239 : Forest := ⟨239,11,fun i => g239Y[i]?.getD (0,0),g239C,g239A,g239L,g239I⟩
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
  · exact (rfl : block g239 7 0 0 = true)
  · exact (rfl : block g239 8 0 0 = true)
  · exact (rfl : block g239 9 0 0 = true)
  · exact (rfl : block g239 10 0 0 = true)
  · exact g239B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239G : graphValid g239 (boundsBefore K223) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low239 : Lower true (varsX 239) (graphGoal 239) 12 := lower_forest (g:=g239) (i:=0) (hints:=4146) (before_sound K223 V223) g239G g239T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K239 := extendKnown K223 12 [(239,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V239 : Known true K239 := extend_ok (m:=239) V223 low239 (by decide +kernel)
def g247Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xd99084188c1d064400,0x3f00003f000fc0fff])),(BitVec.ofNat 152 (word80 [0x118004180005004410,0x41041041041041041041]))),((BitVec.ofNat 152 (word80 [0x3aa0ca4d0c18de000,0xfc0000fc003f000000])),(BitVec.ofNat 152 (word80 [0x83a804a4d04105c071,0xc71c71c71c71c71c71c7]))),((BitVec.ofNat 152 (word80 [0xc12d3041f30c411000,0x3f00003f000fc003f03f])),(BitVec.ofNat 152 (word80 [0x282001b008011020,0x82082082082082082082]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x284226ec55207e0800,0xfc000000003ffc0])),(BitVec.ofNat 152 (word80 [0x284200e445207e02cb,0x2cb2cb2cb2cb2cb2cb2c]))),((BitVec.ofNat 152 (word80 [0x208bd3050ce250240f,0xc0000000000ffffc0000])),(BitVec.ofNat 152 (word80 [0x2003d2000ca2402186,0x18618618618618618618]))),((BitVec.ofNat 152 (word80 [0x167502820823a03bf0,0xffffff000000000])),(BitVec.ofNat 152 (word80 [0x41502000802802904,0x10410410410410410410]))),((BitVec.ofNat 152 (word80 [0x2c004932231239c3ff,0xfffff000000000000000])),(BitVec.ofNat 152 (word80 [0x80009020310380208,0x20820820820820820820]))),(0x0,0x0)]
def g247C : List ColumnInfo := [(2,0,245,0,10),(32,0,215,0,10),(64,0,183,0,10),(1,0,246,0,9),(4,0,243,0,9),(16,0,231,0,9),(128,0,119,0,9),(18,0,229,0,8),(130,0,117,0,8),(0,2,21,224,7),(0,16,162,69,7),(3,0,244,0,7),(5,0,242,0,7),(6,0,241,0,7),(1,16,162,68,6),(4,16,162,65,6),(17,0,230,0,6),(20,0,227,0,6),(128,2,21,96,6),(129,0,118,0,6),(132,0,115,0,6),(144,0,103,0,6),(5,16,162,64,5),(21,0,226,0,5),(131,0,116,0,5)]
def g247A : List (List Nat) := [[],[32]]
def g247D7 := limbs80 #[#[0xb92c0887385c96258110,0x21cd163dc9604439a2c6,0xdb804c910f68b1b04b02,0xf886812acf03c006fc5,0x2564f0f886c1f942c12f,0x44b97c36485f88572e0c,0x693833519427c0f0d93c,0x80]]
def g247D8 := limbs80 #[#[0x5c91058910581104c910,0x58d20581204c120dc910,0xdc9605c96058d6058d30,0xedfb6ed7b4df375cdefc,0x51631ff7fcfebf2ef3ba,0x256313dc84d7219588,0x258d0a633258cd56320e,0x67658da1626a4c94a634,0x13216e024563b1dda057,0x81d63ab58971831c6087,0x8e1c0520d02204000d5d,0x715312b430f8390c32b4,0x6692625815ed73dae651,0x41265e0138b16e1e29f6,0x7c0310b14c30e66a4e56,0x64b2647a6490fa50c2a1,0x43114c158c06038dcbe,0x1e018600820074883091,0x4c0462f3f0098fb2c027,0x3013b6780d7ef300984f,0xf80463b4063b4063fe3,0xe1ffd81028dcf40023ec,0x440118fbd0255e462008,0x401367c04bbfc0022afc,0x2cde04f3cf00008efbfd,0x37c1e8aff2018]]
def g247H8 := limbs80 #[#[0x640000000,0x230000000,0x80000000,0xd32000000000021]]
def g247D9 := limbs80 #[#[0xfb7bfdf5635813048110,0xcb00ffffbfbfcfbfd77,0x96369318458c06e40172,0xe61d630eb9075883a640,0xcaac661603098175d83a,0x1dc92a64857622b99598,0xb9335898eec85764ab1a,0x8ab841dc20ee6cd6363,0xd0012b9b95c9cac4977,0x7c1b461140408ce27872,0xf83a8dab26bbaae9aa30,0x5f53b404d72cc8f15c1a,0x716efad68b9360d765b5,0xba4243c9a5cb0d316c18,0x861a8ca0c1d90acb802c,0x60820c07cc1480a98241,0x7b4067fa72812ed56044,0xfca00284ed3024ed1025,0x360506708157648f8141,0x471f940229f2c9014538,0xfa80217e4801184ecc40,0x229ff88027bc7a200a9f,0x4dfbc0263ff5004ceb00,0xfa015c8067201a7c8011,0x4d7f9300277fb4804b,0xe4008c67e412ab00d7fa,0xd6010de806b99f904cbe,0x2fdcc009cff]]
def g247H9 := limbs80 #[#[0x34001530100a9808200f,0x1e0000c82d891b380003,0x480000402000b505d63c,0x974484000000594c0155,0xc082800015e980024,0x250]]
def g247D10 := limbs80 #[#[0x30ff483de63f758ff510,0x2c661b003fd63ff583fd,0x5cd2c81c31113e84331,0x2c314038b24634304438,0x12b0734b04311844918c,0xd0c111080930a7870c11,0x24628d0c112c4272c818,0x1]]
def g247H10 := limbs80 #[#[0x2640000305705,0xe31bb470022400000000,0x53400000000087c4cf,0xb2008086c0000,0x1130000000000000000,0x4caab18,0x908d0000000000,0x20000000000000000000,0x2000000000000000019,0x11c24c2c0000000000,0x28006d80000000000,0x2f001220000000000000,0x544f0000000000000000,0x10f8b00000050000001,0xce8000003c2638,0x25c0000000,0xdce2a1c00000,0x1040,0xc68000115040013,0x1860500]]
def g247D11 (j : Nat) := if j=0 then 0x3148308803ff else 0
def g247H11 := limbs80 #[#[0x29400008ec10d040004,0xe300260]]
def g247L : Nat → Packing
  | 7 => (5,4,5,0,0,9,0,g247D7)
  | 8 => (24,3,5,917516,68,10,1066,g247D8)
  | 9 => (33,2,5,655365,67,10,1060,g247D9)
  | 10 => (7,1,5,0,0,9,0,g247D10)
  | 11 => (1,0,5,0,0,0,0,g247D11)
  | _ => emptyPacking
def g247I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupShort 1 53 0 6 3 1 g247H8
  | 9 => lookupShort 7 47 6 8 5 1 g247H9
  | 10 => lookupShort 12 179 2 9 6 1 g247H10
  | 11 => lookupShort 2 17 3 6 3 1 g247H11
  | _ => fun _ => none
def g247 : Forest := ⟨247,11,fun i => g247Y[i]?.getD (0,0),g247C,g247A,g247L,g247I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P7_0 : block g247 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P7_3 : block g247 7 3 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P7_4 : block g247 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B7 : block g247 7 0 5=true := (@block_merge g247 7 0 3 2 g247P7_0 (@block_merge g247 7 3 1 1 g247P7_3 g247P7_4))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_0 : block g247 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_1 : block g247 8 1 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_18 : block g247 8 18 5=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_23 : block g247 8 23 1=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B8 : block g247 8 0 24=true := (@block_merge g247 8 0 18 6 (@block_merge g247 8 0 1 17 g247P8_0 g247P8_1) (@block_merge g247 8 18 5 1 g247P8_18 g247P8_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P9_0 : block g247 9 0 6=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P9_6 : block g247 9 6 24=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P9_30 : block g247 9 30 3=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B9 : block g247 9 0 33=true := (@block_merge g247 9 0 6 27 g247P9_0 (@block_merge g247 9 6 24 3 g247P9_6 g247P9_30))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P10_0 : block g247 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P10_3 : block g247 10 3 4=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B10 : block g247 10 0 7=true := (@block_merge g247 10 0 3 4 g247P10_0 g247P10_3)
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
  · exact g247B7
  · exact g247B8
  · exact g247B9
  · exact g247B10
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
def g251Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x4644810f480d000000,0xff0000ff0000ffff00])),(BitVec.ofNat 152 (word80 [0x4040010e4801030303,0x3030303030303030303]))),((BitVec.ofNat 152 (word80 [0x60b906dae049000000,0xff0000ff0000ff0000ff])),(BitVec.ofNat 152 (word80 [0x40a9021a8009050505,0x5050505050505050505]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3024858f9a20000ff,0xff000000ff])),(BitVec.ofNat 152 (word80 [0x300484078822a2a2a,0x2a2a2a2a2a2a2a2a2a2a]))),((BitVec.ofNat 152 (word80 [0x4b7ab000a4be000000,0xff0000000000ff00])),(BitVec.ofNat 152 (word80 [0x33aa000a4be9c9c9c,0x9c9c9c9c9c9c9c9c9c9c]))),((BitVec.ofNat 152 (word80 [0xa420fe2403b000ff00,0xffffff0000])),(BitVec.ofNat 152 (word80 [0xa400b4200130505050,0x50505050505050505050]))),((BitVec.ofNat 152 (word80 [0xbc0950031552ff0000,0xffffff0000000000])),(BitVec.ofNat 152 (word80 [0xac0050011140606060,0x60606060606060606060]))),((BitVec.ofNat 152 (word80 [0x919621a01a05ffffff,0xffff0000000000000000])),(BitVec.ofNat 152 (word80 [0x101600800204808080,0x80808080808080808080]))),(0x0,0x0)]
def g251C : List ColumnInfo := [(1,0,250,0,10),(2,0,249,0,10),(16,0,235,0,10),(32,0,219,0,10),(64,0,187,0,10),(0,16,170,65,9),(8,0,243,0,9),(128,0,123,0,9),(0,8,81,162,7)]
def g251A : List (List Nat) := [[],[96,81]]
def g251D9 := limbs80 #[#[0x61aa02efb92c777dd932,0x5d33c709c6174cf1c2]]
def g251D10 := limbs80 #[#[0x3484803fd62f758fdd32,0x6449cb38d20318b49c60,0x10539a909c]]
def g251H10 (j : Nat) := if j=0 then 0x1a else 0
def g251D11 (j : Nat) := if j=0 then 0xec862043ff else 0
def g251H11 (j : Nat) := if j=0 then 0x524 else 0
def g251L : Nat → Packing
  | 9 => (2,2,4,0,0,6,0,g251D9)
  | 10 => (3,1,4,0,0,7,0,g251D10)
  | 11 => (1,0,4,0,0,0,0,g251D11)
  | _ => emptyPacking
def g251I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupShort 1 2 0 3 1 0 g251H10
  | 11 => lookupShort 1 3 0 4 2 0 g251H11
  | _ => fun _ => none
def g251 : Forest := ⟨251,11,fun i => g251Y[i]?.getD (0,0),g251C,g251A,g251L,g251I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P9_0 : block g251 9 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B9 : block g251 9 0 2=true := g251P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P10_0 : block g251 10 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P10_2 : block g251 10 2 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B10 : block g251 10 0 3=true := (@block_merge g251 10 0 2 1 g251P10_0 g251P10_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251P11_0 : block g251 11 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g251B11 : block g251 11 0 1=true := g251P11_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251T : checkedTables g251 11 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g251 0 0 0 = true)
  · exact (rfl : block g251 1 0 0 = true)
  · exact (rfl : block g251 2 0 0 = true)
  · exact (rfl : block g251 3 0 0 = true)
  · exact (rfl : block g251 4 0 0 = true)
  · exact (rfl : block g251 5 0 0 = true)
  · exact (rfl : block g251 6 0 0 = true)
  · exact (rfl : block g251 7 0 0 = true)
  · exact (rfl : block g251 8 0 0 = true)
  · exact g251B9
  · exact g251B10
  · exact g251B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251G : graphValid g251 (boundsBefore K247) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low251 : Lower true (varsX 251) (graphGoal 251) 12 := lower_forest (g:=g251) (i:=0) (hints:=4148) (before_sound K247 V247) g251G g251T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K251 := extendKnown K247 12 [(251,[]),(254,[32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V251 : Known true K251 := extend_ok (m:=251) V247 low251 (by decide +kernel)
def g253Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc2c0b0306aa2100000,0x3f8001fc000fe03fff])),(BitVec.ofNat 152 (word80 [0xc030000a20000810,0x20408102040810204081]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x34304943281d100000,0x1fc000fe0007f01fc07f])),(BitVec.ofNat 152 (word80 [0x301000412018101020,0x40810204081020408102]))),((BitVec.ofNat 152 (word80 [0x38cb87c401f034000f,0xe000000003f800000000])),(BitVec.ofNat 152 (word80 [0x38c3874001b030b972,0xe5cb972e5cb972e5cb97]))),((BitVec.ofNat 152 (word80 [0x4892df5094464c0000,0x7f000000001fff80])),(BitVec.ofNat 152 (word80 [0x4802cd1094460664c9,0x93264c993264c993264c]))),((BitVec.ofNat 152 (word80 [0x2f49083f86400807f0,0x3ffffe00000])),(BitVec.ofNat 152 (word80 [0x608083e8040094285,0xa142850a142850a1428]))),((BitVec.ofNat 152 (word80 [0x940f022890a1ebf800,0x7ffffc0000000000])),(BitVec.ofNat 152 (word80 [0x840902280081e98306,0xc183060c183060c1830]))),((BitVec.ofNat 152 (word80 [0x412464885518a7ffff,0xffff8000000000000000])),(BitVec.ofNat 152 (word80 [0x412440805400060408,0x10204081020408102040]))),(0x0,0x0)]
def g253C : List ColumnInfo := [(1,0,252,0,10),(4,0,249,0,10),(8,0,245,0,10),(16,0,237,0,10),(32,0,221,0,10),(128,0,125,0,10)]
def g253A : List (List Nat) := [[],[32]]
def g253D11 (j : Nat) := if j=0 then 0x46a9037f else 0
def g253L : Nat → Packing
  | 11 => (1,0,3,0,0,0,0,g253D11)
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
theorem g253G : graphValid g253 (boundsBefore K251) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low253 : Lower true (varsX 253) (graphGoal 253) 12 := lower_forest (g:=g253) (i:=0) (hints:=20482) (before_sound K251 V251) g253G g253T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K253 := extendKnown K251 12 [(253,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V253 : Known true K253 := extend_ok (m:=253) V251 low253 (by decide +kernel)
def g255Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7fe00000007fe007f,0xe007fe00528014a199fa])),(BitVec.ofNat 152 (word80 [0x280a0280a0280a0280,0xa0280a001200048088ea]))),((BitVec.ofNat 152 (word80 [0xf80000001ff8000000,0x1ff80001870061c67e79])),(BitVec.ofNat 152 (word80 [0x982609826098260982,0x60982600860021827a39]))),((BitVec.ofNat 152 (word80 [0x7fe00001ff80,0x7fe0224048918679c])),(BitVec.ofNat 152 (word80 [0x501405014050140501,0x40501400240409082710]))),((BitVec.ofNat 152 (word80 [0x1ff800000000000,0x1ff8000c38030e1f87e2])),(BitVec.ofNat 152 (word80 [0x615856158561585615,0x8561580438010c1d85c2]))),((BitVec.ofNat 152 (word80 [0x1ffff,0xe00000cfc07bf01ff800])),(BitVec.ofNat 152 (word80 [0x84e1384e1384e1384e,0x1384e0cfc02bf0175000]))),((BitVec.ofNat 152 (word80 [0x1fffffffffe0000,0xf00063ffe00000])),(BitVec.ofNat 152 (word80 [0x280a0280a0280a028,0xa0280500062d2600000]))),((BitVec.ofNat 152 (word80 [0xfffe00000000000000,0x100007c00000007])),(BitVec.ofNat 152 (word80 [0x300c0300c0300c030,0xc030000005000000004]))),(0x1ffff8000000000,(BitVec.ofNat 152 (word80 [0x40100401004010040,0x100401ab418000000000]))),(0x0,0x0)]
def g255C : List ColumnInfo := [(64,0,191,0,13),(1,0,254,0,12),(2,0,253,0,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(32,0,223,0,12),(128,0,127,0,12),(0,8,85,162,10),(0,16,170,69,10),(3,0,252,0,10),(5,0,250,0,10),(6,0,249,0,10),(10,0,245,0,10),(17,0,238,0,10),(18,0,237,0,10),(20,0,235,0,10),(33,0,222,0,10),(34,0,221,0,10),(36,0,219,0,10),(40,0,215,0,10),(48,0,207,0,10),(130,0,125,0,10),(160,0,95,0,10),(1,16,170,68,9),(2,8,85,160,9),(4,16,170,65,9),(9,0,246,0,9),(12,0,243,0,9),(24,0,231,0,9),(32,8,85,130,9),(128,8,85,34,9),(129,0,126,0,9),(132,0,123,0,9),(136,0,119,0,9),(144,0,111,0,9),(0,2,21,232,8),(5,16,170,64,8),(21,0,234,0,8),(26,0,229,0,8),(34,8,85,128,8),(50,0,205,0,8),(56,0,199,0,8),(130,8,85,32,8),(138,0,117,0,8),(160,8,85,2,8),(168,0,87,0,8),(2,16,168,69,7),(7,0,248,0,7),(8,16,162,69,7),(11,0,244,0,7),(13,0,242,0,7),(14,0,241,0,7),(19,0,236,0,7),(32,2,21,200,7),(32,16,138,69,7),(35,0,220,0,7),(37,0,218,0,7),(38,0,217,0,7),(41,0,214,0,7),(44,0,211,0,7),(49,0,206,0,7),(58,0,197,0,7),(128,2,21,104,7),(131,0,124,0,7),(133,0,122,0,7),(134,0,121,0,7),(146,0,109,0,7),(161,0,94,0,7),(162,0,85,0,7),(162,8,85,0,7),(164,0,91,0,7),(170,0,85,0,7),(176,0,79,0,7),(145,0,110,0,6),(160,2,21,72,6),(39,0,216,0,4),(163,0,84,0,4),(165,0,90,0,4)]
def g255A : List (List Nat) := [[],[32]]
def g255D8 := limbs80 #[#[0x54950441745c92154110,0x441b15c952541105d172,0x6097254110695745c950,0x549105d1a15c95044174,0x5d19254970441a85d172,0x4c540481b9615745c910,0x4817354d425012050971,0x5c5515012069d4254540,0x5412061d745495048142,0x6c5875d1504817468572,0x54570481b961d7454520,0x9ad92549915c1506a574,0x3ae4eb92ec6eaf8ab6a9,0xbe4af563d4aed33b4ae9,0xb57416b6a0fd83f48fd0,0xeda52434a5b6e034cb8,0x9a43c24278a69654ecd4,0xe0b717551786bd5d59cb,0x7e0407c28af8af7695d6,0x2ec931b8470880095d24,0x831e56e1965b543448e7,0x85f80c42eab169c9a630,0x8811ef0ae110d081040,0x12760abc21e27e04040e,0xfc25861c51a0ac12d0a3,0xac0b60bdc2fc07633385,0xc608be15851c0ae05f61,0x5e22d42570570a104000,0x40b14584402f80b51412,0x88da3c993022782a12e8,0x101843a0f146309649d,0xa6793249974c6b67b70c],#[0x3a05bc3ec0fc0299f4cc,0x4ae15f08ca81cbf22673,0x66a88206e0953dc135c,0x858627b04f03bc11627e,0xb0bd84989a483b0be865,0x2145667422785c8f3625,0xb90aafe006c0545ff40,0xf7c40a4bffc8805017f0,0xc801243ff00f810a80bf,0x12000fff02ff056009fa,0xca00dfc71847037e0746,0x660009fe37c240078760,0x258017d383280067970,0xea17500490001fff3810,0xbca0850000cff83305ff,0xffea82580067fe0ca004,0x9ff]]
set_option maxRecDepth 16000 in
def g255D9 := limbs80 #[#[0x54921541106157548510,0x5d521541105c92154110,0x5c952541105d54254110,0x69d52541106095254110,0x54971541105097154110,0x5d172541106097154110,0x60972541105d57254110,0x69572541106857254110,0x691975411061d7554110,0x5d172545105d54254510,0x61d75545105d57254510,0x5d572549105d17254910,0x6a172549106857254910,0x5c9215c1106a19754910,0x5d5215c1105d1215c110,0x509515c1105d5425c110,0x609515c1105c9515c110,0x651515c110649515c110,0x5d1525c1105c9525c110,0x649525c1105d5525c110,0x609725c11069d525c110,0x615745c110685725c110,0x615755c110e95745c110,0x5d1925c1105d1825c110,0x5d5945c1105d5925c110,0x5d5525c5105d5425c510,0x615745c910615755c510,0x661745c910655745c910,0x6a5855c910661755c910,0x5d1915c910ea5855c910,0x5cd714c5205d5915c910,0x5c531501205093150120],#[0x5cd425012054d4250120,0x5c551501205095150120,0x69d51501205c95150120,0x5cd53501205cd5250120,0x54971501205097150120,0x5d1525412054d7250120,0x65d525412061d5254120,0x65d72541205d17254120,0x61d74541206857254120,0x685875412061d7554120,0x61171545206859754120,0x61d755452061d7454520,0x6a5875452065d8454520,0x5c9515c1206117354d20,0x645515c1205d1515c120,0x615725c1206a5515c120,0x615755c120615745c120,0x5c9915c120685855c120,0x5d5915c1205d1915c120,0x615755c520e89935c120,0x685875d1206a5855c520,0x695875d12068d875d120,0x685875d520685855d520,0x509714c540685985d520,0x65d42545405cd5350940,0xe8572549405097154540,0x649525c1506858754950,0x685725c15069d525c150,0x549915c150e85745c150,0x651915c150649915c150,0x54b915c150e85945c150,0x687925c15068b915c150],#[0x685875c950661745c950,0x645905c9505d1905c950,0x683915c9505d1915c950,0x66174545706617254570,0x5d18154570e817454570,0x61181545706098154570,0x68782545705d18254570,0x5d58460570e817460570,0x4fda5f727fe557561170,0xf4fea7dd3de9bf47f9fd,0xed7eabcf5deabdd5beab,0xf767ab37d9bacbf65eb2,0xaf5d3adbd6dbb6d59fac,0x4bda5dced657afd576cb,0xdadeb7b4f5a6fd37697f,0x36f5b6edb66dab6bdb5c,0xae37f1777d5bdcded6df,0xb7abdd5aea7f53b9b5c7,0xdaeec75f3af5d78eb775,0x977cb9e5bf2d795fc95d,0xe6ef36f9b3cd7e6af2f7,0x7b63d95e7cf3d79e3ceb,0x1f56fa77d37e95f47f6d,0x4fda3ecbf5cfad7d67eb,0x95fc8fbc7dd3ed9f6afb,0x60b0e97fe8ff17f63f,0x2e03498701c93a00e45d,0x19702b2ba815e5d009fb,0xa4c104a869c0e2b0e06f,0x2b865c16aae80b15750a,0xc1a8ce80d4574062edc0,0xea1b21740d2fdb833565],#[0x3b21042d4063465c361a,0x94c28e3ce546e730a364,0x28694762b0a3aada51c,0x922aea432974219cc11,0x2a5285a82646d412a56a,0xbb22b47d29714ed4a5a7,0x64cb8010ec8b4e362584,0xa206a0cc7f642a81a814,0x54aab4a9c5fb14c1fd91,0x62c0a9746629d8af90ec,0xda27d25d83510ec58497,0x3cbabfd55d1d4f2eafc7,0x69e5d615b32b0469b578,0xc12e2ea1199b50240bac,0x620f4db805ccd882c761,0x1a50eb8ba87615d03983,0xaed285d369435f32e1cc,0x8a66a03e3b501931a80b,0x47f0b2a398d951b19da8,0xea458574225cdd105c5d,0xdb1248ec28f5c5d48ee2,0xb6ba93e05d09edb2a498,0x42c6a496bb2a4b019527,0x4a5734a5541852a5cd89,0x2a5f31852f98ca974f65,0x7a5318ec298c7614c1db,0x74d489cb6a04e330e24a,0xc5f5d062330a6519a814,0x46623502f25a816b4ba8,0x6e3417b51a0fd90d18ed,0x9853c74ca9dcb614ec27,0x66cc1b13ee4d49b726b1],#[0xc81ec8e48f6a704fb537,0xcff42847e01b73a01db9,0x8486c5a73eceb99f625c,0x5a742cabaa15c5d50f42,0xc0b9a402ecd16daea88c,0x675cd02daea93817548,0x504ef628275b740cabaa,0xea956d75463bdaa0e05d,0x1b14da6d8a6585d51eda,0x5ed2a85b5d54302e8a10,0x94c6c545eb629ef59750,0x9747764a867b5538ed8a,0x52b771755dc2ba2ee35c,0xd856307d92f2c6a5716b,0x76cab24c61591eb2ac73,0xcc6c5827b62bf1d8565,0x5566b087a5bb7628ed8b,0x66b0cdb95696d8ab465d,0x3b75911d82cc66c55c37,0xbdab408ec1a23362ce1,0x593ed5a5234ad309755a,0x1b88f6ada47b76c27d8b,0xe6de13b76e0bdab708ec,0x175701bd9b8d65d5caea,0x80c93cdb5c9e53aeae75,0xd3b5d1e8db6ef35d7479,0x5d8676af6e5757b72bab,0x64e8a5757c52d2bba96c,0xd958472bac1bb5d20cc7,0x2bd94093ec6019b3108d,0x5e1ec22632eb152d748a,0x2219b31182fb2868cbac],#[0x4b1f31858e15d943bb66,0x40300070000096c64117,0xb7828408701cc059011,0x4b84ea12604000df832e,0xf87441bf067617d05861,0x9b224f88d822408201e,0xc662fe8b762c28a90288,0x523ba0e7837b0d503340,0x645310d04150ffc3e88f,0x50313ae4c812b048d91c,0x8515b2555151252e1464,0xe983e5f017445b496685,0x9b3c6af9a3266e992a62,0xe0e7621d147271c526ee,0x4083a20848019f6a7b19,0xa8fca3768b6a23e875a1,0x9c6a69e986259c94b248,0x802968a3f2874a01a78a,0xeac9aafe2b84ac42a78a,0xafc6bd2aeeab992dd6b4,0x29cc89b1a0c4d309ac0a,0x84d43b4b2d0fb3dcccdb,0xedfe3792dc5b67cd82b5,0xea63a1ce65b910e2fb85,0x3ebc7cf033bb2ed3baf2,0x8bef0fa7be54f763d66f,0xc12f036c0810093fc6fd,0x3670bac29f08c41d7060,0x7517b456f133c44f0f5c,0x322ac8511f947711c246,0x2d84aeb29fc9f525fc91,0xa34e0335e4d0d3234bed],#[0x65105421cfd73d8cef73,0xd44f4ebd32f4a9521946,0x72b5b1d63b561d51f52b,0xd565dd8ff61f57f35e4d,0x77075b896c25aad692d9,0x7e85f117a15de57515cc,0xb2623b86c611781b5ff7,0x4e55793564618f5636b8,0xe8779f5e7419afe66197,0xfc27c06a51a79696fa3b,0x21308820612820c12fc2,0x624b8185c22940226050,0xc4bd08e08f80d05512c8,0x14023c49dc16c2605d05,0x299478101fdc2d0c7056,0x912a895142106c181b6c,0xd4450b1291014bbc39c2,0x2730c0cbb946c32921,0x708908c14012f07705c2,0xc29050d0989a5401ce94,0x409d01c249b1441860c3,0xc1020bf438d430559449,0x145c3f4144b74368ccc2,0xb61011c3c351020521c7,0x28f22201030bec1055a4,0x85a4941c0634cce44acf,0x60c9c05214056e09a92d,0x6c8288e92f41a12d43e8,0x5b43ec3c92d11825114,0x1954554064090ad4544b,0x21ca15c15e89094422f8,0x1d02420b289f12912218],#[0x2c0b5073c202588b0230,0x9ccacb2cbcc9341a5098,0x23c21144d92c902ccac2,0xa9d2864067c15870122,0x91cb92a842123c1811f0,0x8430f60cdc8049c12188,0x2ac24c49c4a2070c90b3,0x8c2ac9d8cb11cc9dc182,0x85649e8c451e07189111,0x288485098238898458c5,0xad6d02ac90cf8c94d430,0x81b4360d1d11cb9ca0d6,0xa4fa4f24cd84e43826b,0x34f220bc1290a90684c9,0x4914b28c60b910d4cd88,0x8c05a8b149e8b142990e,0xa16c89e0b008a87ac3a0,0x648b086484010916a8a,0x92c4950c1084b86380b8,0x54338f38cb8941199210,0x85382251b8c509342709,0x319c5c309c68529c2853,0x2c68c6cc6cd688408298,0xe285f0cc8cf4d5ccb2d6,0xf1d76029d5f02ad5d0d2,0xd4f19d118389b5468194,0x42b49193584582011384,0x2e4c854043a85944244a,0x246c5441d4209cf542b4,0xbd89c8f4c4049787708,0x148c688a11cc24c668f1,0x1241232c1992f8312206],#[0x4934c942549224491a23,0xdd9f080044021c8bd0b1,0x8a0833e43a8a0833db80,0xa00097bcad67808e1c3a,0xd095e35c00ce371f310,0xf3f32a0054dfe9e4c000,0x91bcf011e791bcf011cf,0x45815ffe52c596002267,0x23dbfc12fa840520000,0xc019cafe700281fc295e,0x2ffce405e002213fe2c2,0x2245f77f0f202f00112,0x95d808e4fffc54050000,0x125dff8b0243f001113a,0x1f427000252fffc0b800,0x4a7002521389e023afff,0x1bfea47fb40012d7ebd9,0xf10034c7fd762a000069,0xf2e18b84004480700fe3,0x1aab2fc7cf40006800b,0xa0000886faf861fbd900,0x8a1a78cba002201ec1ed,0x3687fcba0002080035,0x400d69fd3e520d0db280,0xeec00267702fc93b42be,0xfc636280003480b5f7b,0xfb218800861ff0b00047,0x81100110c801a78010d4,0x22a61240004483e4fe9e,0x222e061a4c92001504f9,0xb800022414e2ff89e102,0x9c5ff13c20442367db61],#[0xf9e4166fab3700004502,0xfb6c400cd9e6dc32c019,0xf800033efd7097808edf,0xe310010dc6786084ef98,0x810c1e4bf150006857f9,0x2d8bdc6580034ab92f2d,0x20011005fcba8680006a,0xc329200035021f07f67c,0x7f5fe0c8c200222be1df,0x8a73f8ec002000a75,0x1e080a817cdf97154880,0x9eda2600006b8bfb4719,0x33178ba2260227bfebf,0x8b0009e6e2561341120,0xa00b97fc9d1db2880000,0x15fe5fa68840d2bf7de,0x3587a7f15d70dc0d2,0x4410239bf7e1fa5012,0x4102301ff17c66508023,0x8b57f171748114204,0x2002211f07f0181e4600,0x2ce201010e067ffcb54c,0x110365df0e70401673d,0x1300021c3fcfffac806a,0xa9800118000022fdc5fb,0xf3cfa272200106d27fff,0x1be8bb1391802243be3,0xcd780937e18be440408b,0x7af31b8b1f20b6220c08,0x80820d53fc4635c10e09,0xd1cc4cb7044d7e9f7f75,0x74f96e90c0202251f113],#[0x898ffcb0a0000069c,0x65300801a40cff853109,0xfe15e225401001149ff9,0x2003653ff140c10010e8,0xa21034837febff56409d,0x371488820458057f97e9,0xf9fa2e2ca825cbfdb825,0x4657f8e618c0000d43f,0x8c17ffeea00a80669c0,0x8bb7c39f80d29a58058,0x22c14ffc301b8095100,0x4a01152ffa662c090054,0xe48b400870025ff4c964,0x994e01bab514640a8543,0x2c19f80a773dae3c8a02,0x1e965096300008bbb2b4,0x449be0403b2dc10e8ffd,0x22018f053ff1a4ce0,0x9e1e1118116afdbf5108,0x200040002335e210b9b,0x9f5e71e20930ffff8439,0x4857062aecf8282200,0x5f3fcb34001a42ffcfb6,0x706be1e1f8b94501135f,0xb00011767f814204380a,0xdd0802a35fdb263be224,0x5fadd06000a6830aabda,0x9d801a22faa999900536,0x5044eaf3e8341223d9b2,0x3c00022814ffd7e26c70,0x7b03cf08112cfc1dec0f,0x40a5024ecfee052b3f07],#[0x9beed34a90298afd8817,0x87afb814ec7f47ba80a5,0x2cc0fbc01a6815005981,0xea029c00b7c6dfaa0870,0xda591d54054012781d29,0x7ea8216b8517e0cb6625,0xa6c30368087d4053ea0a,0x2ed9ac029b0f8f63aa80,0xdd8052817687f6014bd7,0xc02972f670b00a5c3f2b,0x821b2f670b00a5c3d9c2,0x807fe8c5904393d1462c,0x22000006be6031b82148,0xb8ef05fd8201a6bf1fa8,0xa01acabff921925b81aa,0x18024022d13f0ffb9180,0xb920a01acdfddff98ce2,0x5b0ca3004015249f97f3,0xf227dd2d2211811577f4,0x80444ffd482920025d3f,0x928518014f8fb9df9a9a,0xd4087d7d1776a04315e6,0xe2f565b9408777aeec9c,0x81155d3f53fea9a81a61,0x9b5821ed62bc90794d32,0xdbb09d272106a97f82a1,0x71fd3af4b8a26b503647,0x46feef1532009d40b011,0xe30959f5a605cbb6d40d,0xe13900000456838af39c,0xc1bb62c42000a987f934,0x21f05affc64c0094061],#[0xfc513880a787d1378cd4,0x7bf6db1e6d02340032,0xeb71d0208602a00097c0,0x1c667f5c2499048155a7,0x35f591de80105c40540,0x1521fc13e9fc11100,0xa4c002a3adcf0581458,0xac85e800022fac0337b,0x139e47fc0019ddff82ef,0x19a02991845b31e00022,0x8ee460c5130234cff747,0x32c986000a90019ff815,0x6c3e52918002994fa991,0xcfac00a6026fe883c00a,0xfb61a30e2c80008ada05,0x22014c3461c59000114c,0x669603159e037ebc5d00,0x67001afcf8fe81111200,0x70466018b4788e64880a,0x58000de0636fe00545af,0x1190ffe4e90943508a04,0xa19fff9f23aaa1a84118,0x608117b7f5d41601a602,0x430156efe1ffca9d18cc,0x21609fa7f2d151ca4510,0xedb46036ccbafbafc176,0x5b70730043617d08b333,0x811841ffcff251081a5,0x2abdfffe1e926270c04,0x9045012795f082422184,0x86180a977d1d6dcc4d28,0x8498c6045a5c04be17a1],#[0xf508500a6a7e0d7f57dc,0xf958931da5830152f7dd,0x411357d00fc9a10053a1,0x36230221df46dd181818,0xa60c9508c08a01bbb8bf,0x22ad6c44628062bb47e0,0x5360556104b3742537b0,0xd265022d8eb25ec25d60,0x718a029c1aff8ae737f1,0xfd84b98fe02a00018ff2,0x4db70a6f2718a029c043,0x6af3c0530097f51a6381,0xdff]]
def g255H9 := limbs80 #[#[0x601220c0000001800318,0x200dece00000000021e2,0x5440000000000940001c,0x11600006,0x0,0x48e00000000000000000,0xb9001860066400000012,0xa0000000000000008009,0x4000000000000c,0x1a1120000008a00000,0xc60000000,0x60001c00000]]
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x485105d5214417448510,0x442744851061d2144185,0x6154244175509105cd42,0x54110485504418750910,0x44152541105095044141,0x5c950441715411055150,0x54110609504417554110,0x441425451065d5044187,0x6095144175545105c951,0x549105c9524418754510,0x44187549105d55244174,0x9d152441985491065d52,0x5c11050570441215c110,0x441525c1105457044142,0x5d570441745c1105c970,0x5c11061570441825c110,0x441425c5106517044192,0x60971441755c51054971,0x5c9105d172441855c510,0x441915c9106157244175,0xe5572441985c91065572,0x5d510e5574441855d110,0x441985d51061d7544185,0x9d18244174609105cd82,0x61110e5d824439560910,0x4419761510e5d8444395,0x651874439761510e4985,0x61d10e49874419561d10,0x481514c5206167444395,0x5d131481734c5205c531,0x501204c540481844c520,0x48152501205454048142],#[0x5c940481715012054d40,0x541204c5504817350120,0x48172541205c55048152,0x5d55048174541205cd50,0x5452065d504818754120,0x48175545205d15148171,0x65d51481875452061151,0x54d205d1534817354d20,0x481315c1206115348175,0x5c970481535c12054570,0x5c1205d570481745c120,0x481935c1206457048185,0x61171481755c5205cd71,0x5cd205d573481855c520,0x481855d120e457348184,0x61d75481855d52061d74,0x6152064585481985d520,0x4839761520e458548197,0x655874819361d2064587,0x9d120e55874839161d20,0x4c3825c130649704c185,0x50931502985c9305d172,0x5094054d42501714c540,0x50171545405095150173,0x65d5150187545405c951,0x549405cd525017254940,0x501425c5405cd5350197,0xe4572501535c94054971,0x61540e4585503955c940,0x5439561d40e458750397,0x54970541415c15061d52,0x5c1505d170541725c150],#[0x541945c1506497054191,0x5d172543925c150e4570,0x5c95064172541875c950,0x543915c9506617254191,0x649875419161d50e4574,0x61d50e45875419461d50,0x5c1744c5706417454792,0x5c9515c3824c57060931,0x54570605515c17454570,0x5c19854570611515c182,0x5d1535c38454570e0951,0x5d17060d725c18454d70,0x5c3955d170e45745c390,0x609815c174605705c981,0x6097054d825c18460570,0x5c17460d7060d825c174,0xe45845c17561170e4983,0xe097064b815c39561170,0x5d39160174647825c153,0x643855d190e0574e5580,0xff9fe9fd9f79ef9df8ff,0xeaffafeafdaefadfa7f9,0xbdebcfb7fb7eb7bb6fb5,0xfebfdbfcbfbbfabefbed,0xecffcfecfdcefcdfc7fb,0xd7fd7ed7ad6fd6ed5fd5,0xfedfddfcdefddfddedda,0xde7ae6fe6ee5fe5ee5dd,0xedfedeeddedae7fe7ee7,0xfcefbefaef7eefeeeeed,0xbf5af57f4ff4eefeefde,0xf6bf6af5ff5ef5df5cf5],#[0x7af78f75f6ff6ef6df6c,0x5fcffcefcaf7ef7df7cf,0xfe7fdefddfdcfdafd8fd,0xfaff9ff8ff6fedfecfea,0x252ea1d795209ffeffcf,0x4155722060c388386083,0x22594ba91d05d08e82e8,0xc293b26149992e850d18,0xa5d1697b0a5cbd871660,0x1432eb4e1875ab53a2d5,0xbc95975c90baae4e5d17,0x56f68c2b7b061d7d930e,0xba4630615c5930ae0979,0x55d29e42e54e8575ad64,0x50aeb5c8d74ae1ad3d3c,0x13967409caba04e85c82,0x70958cb84c261c2702ea,0xa9072c65c2b02ea1461a,0xf5c83302a81d09820ec0,0x1d30e196e740cb6ba065,0x1f01820f26d3862965c3,0x80f4ccb87cc5d43e92e8,0xba88bd9d045eae8222da,0xa61c345f4e227d971174,0x2130a415d752017d1093,0x435d752130d2902ce548,0x42384c111d75c88d672a,0xba92525d092b2e4495d7,0x7684945b504841a72498,0x874a4a9b95256cc292d,0x542fa5283fca94365d4a,0x52621d293366149a92e8],#[0xd11498e84ae974a4d499,0x961405e30a08f1850017,0x8f32e0429a8016ac380b,0x2b45741515d2818ae9c0,0x41772a98b8a6a0565aea,0xcb8bb95d45de4e82ef17,0xb5d4b45744302ba7173c,0xdaaea5ed5732f14d416c,0x333d741915d1180ae94b,0x71b3acc0f9d6606a4aea,0xd38f006a470e33036c58,0x3660c59b0a6345743401,0xc23426e6d983262c2993,0x7c2ba13d01d29b006a0d,0x54100d3a01de54fcef2a,0xd11c006a0e423427201a,0x9e892c4b507251a13913,0xc47447401a54300d3a10,0x8c01a74501d11e07e88e,0x24a15d0a380695240344,0xa12b645094f2284a201a,0x45d54b22e6a5915352c8,0xeb2eaae59a754bebaaa6,0xb77d525bbea92c96e955,0x55dbed2ae5f5cd6a62ea,0xba36565c9b05f42c1317,0xc5d5b692e8db59726da4,0xeb2a6df497473acb939c,0xdd49746eaccab7d664db,0x570a4ba3a16e89d262ea,0xb9a6dd54d305f42e5499,0x361d8e5aeac4cd874fa8],#[0x18b0aec0fa36762c3b23,0xf2c5876a66c3b4c75d5a,0x37d66d0be89e85f18b0a,0xd0bf09e86299b4afacda,0x69e0c0743001fa17f11,0x45f410c01a58800d0c20,0x1cce988da4ba45806862,0x99696baca545ce403b4f,0xbacdc95d6601f472e03a,0x6968c03434401a7a18e,0xa92e9553175a600d0d20,0x5a15a2ad52a956cc5d6a,0x4ab98d2d45f64a9d4aa9,0xd0d485686ba62eb57497,0x25d2c49f4b593175aca5,0x2b4168a595b198bad8d,0x5e01a8b402d2da225d6d,0x8b502d2dab3662be332b,0xd15c896a2d4934b6a01a,0x35d2f8474b7001a1ba00,0x65aeb834574c1a5d05e3,0x8ac575c566ba628a6871,0x1c648cc6052e83000353,0xd067335d33c03538c29a,0xfe8b24daebb2cd85cea5,0x8daebb6cd85d266ba698,0xab4ba0c762baed335d36,0x5cba4c2e552e835122e9,0xd45da2e575873439839a,0xde17700743be03a5de13,0xc174bbc09a1dd04d2ee1,0x1789750bd6a10702e877],#[0x50fd6d087ae65c2e230e,0xd209ae6884e23501f89a,0xb5088f5b2a43ad95205c,0xacaea45ad9423d6c911e,0x49a992245dca91446148,0x525b2ca929a6a493132a,0xc295595d4aa232a5165a,0x95d4aecb2a4cb9952a88,0xd74a56b9952b88c295d,0x2ab5971486c38a615d45,0x52cb0b9962d6a4561b50,0xc28319e84161b0a59617,0xce9c1c63500cdd870676,0x60b5033a5a11919d2840,0x6961753440d40ead6847,0x832a6ca98ad654d21b0a,0xcc1a8cea4cc635266dd9,0xe90f107447833a53640,0x75ae2a233a24819d1222,0xa669a751ceb9a8ea5c94,0x753c4baa9ea5c94f5ae2,0xbaab595cd5b52a4ac69a,0xa54d5f5342afa97354b2,0x73ae6aba9a557d4d1abe,0xb06ba15834d3aae25d55,0x160d4d0ae1ae9562caea,0xd4b6eb645b57342c311a,0xe655ce230ae765757334,0x1fb089d0d844d88d0b92,0xcaed756586c2312065d4,0x47540d4b34368599032e,0xd4bc43685e1baeaeedd8],#[0x65daddaead6fd846840,0x1072af4dd757a40c23da,0xfeeda17e7cd0c53e685f,0x78141d0c02068601bb42,0xcac28ce8608674f02819,0x650a4067430e33a58540,0xf328528ad978fc6b9c7e,0x3935759556cbc9dc5d64,0x3919abaced35d6729ae7,0xd0c91569e46e2eb238d7,0x7e8660af4b254d75922b,0xd3aeb3e1ba19a9abacc9,0x5419a1a09abacf066967,0x4aa5cc955595caab12a5,0xd0d42e652aacae955895,0xe646c5db434a6ba1acb2,0x9532b653575b2a6ba592,0x66dda1b040cc593761ec,0x4b619d15b2064ad86743,0xba5e8ce86e067436e819,0x85d3061b05836172c1a6,0xa9ae9849d98bf86c260d,0x869d98c040cc614d5d70,0x5cd0dd162206630e6aeb,0xd2e73761739baeb9edd8,0xce9741baeba14fa5ce23,0xe6aeb913575d1a6ba688,0xae8185d74ebaebd36172,0xd8ca910668760334b,0x409480ed015401c401a8,0x28093410981d20322057,0x3ce07300d9c19182d605],#[0x426e04a808ec11342058,0x3a17702d105800a6a140,0x7360dfe1b18347864e0c,0x441007f40f901e4c3ae8,0x96244047208ae10f2214,0xa64146827f84e5898912,0x5bb0b48161c2b4054a0,0x4a31b861e8c0e17bc2ec,0xda21aee34e06860cd919,0x75d0e931c8838506e98,0x143f447ce0f681e503bc,0x13b21e8431883e904020,0x890711ec237e46288af1,0xae4cac97892b924fe48d,0x464286c4ff49e0939426,0x8ab3953b2a265370a549,0xb65a44b2a961d2bba569,0x7ec2f685df0ba017142d,0xc8a18df314e61ecc181,0x166940d0f19d7332c655,0xbbb36d86cd0d751abe35,0xe601c9638c870c0df69,0xb476b8ebe9d5b3a6073e,0xec73d2c7994f189e043b,0xfd79f843ea47c8cf7c1,0x788221027a01c3ffa7f6,0x2064398860d09d210441,0x519da2ee45748a21127a,0x2912520d23f1474e8db,0x5934ad094a927a24b049,0xd33e26504c6097ad2dc2,0x389da139da7134dc49a8],#[0x8db5134a17940327d44f,0x5504a9c8532ca55d48aa,0x9eac6d573aab154f2a91,0xc4e5834af715d32b7b56,0x1699ad1359c6b2c16402,0xe8b8fd7072dd35b24b58,0xf655e68bc2d76d2ea85c,0x5845b0606044bf6d7cca,0x8ac6418aeb1346200c31,0x2df6544c9c191f31fe63,0x19e533a666e2cd1998a3,0xdad2e1a4334516860cfd,0x5fb6b94d671ab8b52f69,0xdb79b6c96d2ed9a9b143,0x8ee075bf137ad6ec6dca,0x949722ae341c50b87970,0x1d1dba0f73c8e6e5cc03,0xe8ece5d83bad57542e9c,0xc82788ef04ddf33bb476,0x9ec7bd5f7a44f3bde5f3,0x3efb89f58be6e7c4cf75,0x4b801aff35fc9bf607e,0x20b7413d81f902ee045c,0x7d0a4e12c421583ed06a,0x3f3874b0daa1a3c2ff85,0x628344d2892b11ae21ac,0x95188a2f7c5c58b39152,0x7638e5b1bf235e46818c,0xe446c85790351f7e3d44,0x7127e64d4c95d924f238,0xb55964f2bca55cca7a94,0x6629cc2597e72efa5c8c],#[0x4335d269accfa998f321,0xebb9cf7392a7034dd39b,0xe7d44f839ead3cbe7804,0xa9428282fd02c9feb3f2,0x204a38145f689e5116a1,0xa98352c0a511495e9155,0xd9509a9efd3bca6f34cf,0x55caa695402a6d54aea8,0xab3ad62eabd756a2ac05,0x455fd2bda573aae195ac,0x976b277642ec6ed88fb0,0xed445a53b42b678acd15,0x676e06daadb1eb5d36ac,0xca7b8f570eae04dbdeb7,0xeecd5d69ba77742ae6e5,0xfb7aeaf4a5e52bbf9775,0x5fc03f7f52fc45f4dbd,0xf0f0e19cc2678387052e,0xfd8d2718562cac4fb885,0x48ec8c390e31f863b1c6,0xb2efe5b2cabb946726b6,0xc19cef374e6a0cca7986,0x880d09fa05b3f1e79cce,0xb4d8696cd273a3c745de,0x2584be17c2780d42fa75,0x44a0938084144010108e,0xb844220ad04ae1f0540a,0x5c9478265025f43d84a4,0x1842870d080d4582b0ea,0x20aa51615c2820c1c8ac,0x5b0702c1f8ab70982c1b,0x5a0e050b82056e0d9292],#[0x6825e28856aa2c32284,0x2150cd0da0f81921823,0xb847e1c1390ba3801048,0x392266b49c590524c44c,0x1500b618004a16422498,0x482e0c78305043383a96,0x44824a132624ccce1a92,0x5468212c2fa4bb0a8194,0xd12f0c6af0c518256136,0x2a1d4262004a92d8491c,0x89a101788822342b0b31,0x61189c13022c98266904,0xb8599601da1442289508,0x34460754649184685aa7,0x93a2d05811f0222d0e06,0x46085b06423c404e8052,0x7a4b46992b1a8381b9a2,0x1063a2162fc190c13961,0x22521a4cab46419433cc,0x212146a2287d13449442,0x281d226cb21006a08785,0x35c124c892e0b6501159,0x500c2b1e3432148b92d2,0x61610c1291d55a1a090,0xa10924906e10816224c6,0x128f041042044750914,0x4462ba4a69413e235ca6,0x290184390d0210d80849,0xb4d718d890a841f319c3,0x62926a092ad5648d93d2,0x51e88490620930533481,0x78252112314164311646],#[0x12ce11648700f64e4a98,0x4d09bad020e5dd45ab1,0x44f4191322094fb03436,0x1c2210b222c7887029c9,0x3dc3c06948d811348894,0x185121f14608a916518,0x8508e29ac0620148310a,0x3a1d447872a8a512ae23,0xc631531146984a8d620c,0x6950a4f982f1151984c,0xc984000113819ff4c400,0xf3eb0c00e2000d5ce087,0xd5dfc3eb862f58001a,0xde91400d01c3e4de9100,0x1131ff50e0d400d09f86,0xc4001b19fecf24908000,0xd29a450035074fae8c4c,0xefd3c176164400d95e3c,0x2d3e5f0c1611b0006b0f,0x4533a327eeee978c0002,0x438317821e8534000,0x1e0c111600088c7f3003,0x35c7ff3f802a8001ab,0x882a00ce11ffebc02480,0x4b5ebe96680012bbe,0x977ee0e70285ebdc89a,0x244000116a7fb4a3140,0x1a4ff73002747fc08ea7,0x5010006b6d3ffd701580,0xdfecf88f010d9f847f45,0x3533fd9474348000227,0x9c1ca002231b2c70f400],#[0x1f3239e1b0000354bfa5,0x7cfdcf4000953f6b1701,0x2d848aff5402280034ad,0x689fc76b2d848dffb50,0x6a35f4d00909cbf5c220,0xb82002237fcf10a40009,0x888ffaec24067f7ea86,0x85200034a3ff35021080,0xfe185702000d40dfe9ff,0x1a4df4f70148043907f,0x38600d0068cfce180240,0x40004cacbc160d0068af,0xf280500006a5f5f1abe4,0x92f1ce50940001aabf8f,0x102580029f7ca8e0e004,0x12863f1ea000491bfa5,0x9f550e4081a079cfda80,0x7e53012a397d009200d1,0x5b9f65794000963fab8e,0x2c902067d5feb8a40009,0x385fec3b0182000a88ff,0x1fae3800125bfbe43103,0x680fffae74c58000350f,0xa10000008c8f1f518a00,0xc7eb8e40239bc0efe751,0x680006902bff25062021,0x9396d2800008a8ff0af0,0x698ffa876050068c72,0x7045140014e5fd7b2a80,0x6baffa06980001a74ff,0x600001149f3a861a6000,0x3dfc400122dff5fc84a3],#[0x77dc394170b200006d5f,0xe7e57a800126f7998014,0x7ce80154fcc4ae380012,0x7a19011e66f00047bfae,0xbff97e85c14420022a7e,0x1110ffd8e138c00441,0x6384e3001102ffe28d21,0x4483f49b9c04343ff,0xee3dbe804807f3505940,0x1100ffde130d280113b,0x4bde1001a25978ace998,0xe4ff7f70a01038008a4e,0x898000a7f7762d580010,0x434ebaf1802389c9ea,0x2716455000044b3c84ec,0x81139fdadf043801a71f,0x6c9200d28f1f351f8c90,0x2c8bf46c9200d592c3f5,0x93fcde59631920001179,0xe000860eff3d7dd08034,0xcfe10ac30c0006a77c04,0xe006927ba1f0a000088,0x9bca36484089eff2e621,0xd470318c900008b57fcd,0x34c3d916a004313fc,0xf858af40043e7df8075f,0x89013fd62c9000008937,0x500224de2e0f606e8800,0x5e91000361bc5c1ecad2,0xfc71ce1001a13fcf31c2,0x250fc27fc7814004b4,0xb1c5772002182afff80a],#[0x6957fe69a506a9a20022,0xb20006d2ff893f24200,0xfbc2003467fe6d9e636d,0x7ff970f4d48001129fc2,0x14004a11eff9814004aa,0x8717f83c902167fea98,0xfec352087023edfe6748,0xc013af59eb40048023d1,0x19ddff4d461010f74ff,0x862516f2a02183ab7a71,0x7241e29010e8fd8d5480,0xb0021a1928e714410f86,0x6c7f9332a004363fd02a,0xc5d1d0004367ec5e7006,0x760048958dfcc4801299,0xc0047a8ac380033acefc,0x36dc2069cc8c60cbbf87,0x7d751765782904407187,0xafa4008ad7517667d208,0xdff7f74087a7c1aeb0a2,0x9304bfea2581d0228983,0x2dfa747fc632004533,0x80022e3f84674a730069,0xd798034fbfe0145ea525,0xd7ade7a67c049eff112e,0x1460022c9ffb21441021,0x550c0043fbf4fd88f2b2,0x507edc34acd280d32fcd,0xcc2ffff555d41000004,0xf1f750e4081a03f6cb30,0x833010c8f27fec880810,0xbf5771a8800008a27fec],#[0x224dffda8328008753,0x3fe2c004857f9aa81040,0xe840080a6887c400330e,0x7c9ff8814e0020448077,0x2be046300a539730028d,0xfad22020442de8789048,0x23a3ff71a8a02195faff,0x6ecfcb8000338fae0740,0x6afe0087036f3247400a,0x341f2d5ef7c087278e05,0x5b93e7570fe180002,0x1aadfabc6b5cc00224,0xdd8b004477fe3d643fa8,0xb3c0bc3ea000d5ae09b8,0x982e105b7cec2005477f,0x2153440898be53c32d02,0xf6edc2f988110afc7eae,0x400d34f245f229010ecf,0xf831ac1010e5f87cde48,0x1043a9ffcc8d1402563f,0x6189ff80330b8648be5,0xfd0c48012eb4fa778033,0xabe51f560820006bc879,0x6050012b25ff1e050012,0x4aaffb68682068dfe26,0xf2052380532eeff98140,0xf22fc11033b3f6404279,0xd100227ecc8d480c0a68,0x33b04100441347e6fa54,0x34b71fc55e9c19f9fc1,0x52f480c0a64f10c72ac8,0x41a2bf1df60e0068ea4],#[0x681ffb31a02386d09e18,0x7b5040014c1861bd2010,0x9bffe284988400112f7f,0x225bff0ce3d298200035,0xe46004977cfc44348000,0xd347f98140510053ce6a,0x20000696ff6f3c394000,0x953f6b264048ab7fd4,0xfd4179020685f3f7bc40,0x1ab9ff93104d001111f,0xe460021ea5ff2d3ecc88,0x1a93f4da1cc0068651ee,0xc00003417f2d36f60000,0x9ebf2fc34a2067cfe3cf,0xf1e61e800950d874ec01,0x7fc801994ff90011f63,0x464ff917f8182006969,0x981f1822e29010fbe5e8,0x20f1480876bf144a8402,0x3fe546500c0001140f69,0x10daf82eca2801820452,0x81f2f8cf608647b39f00,0x373c0033ade467ebd029,0xcd37f40a4f3000089ef9,0xf8cd0b043d63f9084019,0x3128255267abe00cf6fd,0x207e94e6004408fdbf7e,0x4ffe18a3d848a8a04503,0xe0802225ff58dd04010e,0x3a752e5000cf2fe804d0,0xe7a98808eafba92d0004,0x10080a977f8e560010db],#[0xf9fe85010e00dfd66689,0x8837fe4e0810010fea3,0x3b8c6014a8fc07851900,0xd47a05295d8f3300a5f3,0x861bf991109805311c7,0xe427a10010e4fb7e9636,0x5365c8f9040014c0f,0x3a337f890011137b1e41,0x67022f3ad70a6000a803,0x6c1ff1019e34d3f3f200,0x790440057d7fb0005340,0xcf991b82235fd80cf9e,0x43f7d63cfc8019c5fb7,0x7fd84ab0223dfa459c40,0x4507dd78f3003453c52,0x60022c00f7fc176a998c,0x22f1ff9d5822f0284,0x8000022adc1f0e3caf00,0xfe75a8000944feb17070,0x546a1c2c7df94901344,0x520004a33fc052304900,0x6fff08108400444fff44,0x80d74fc7c7c600758113,0x9f03603547f0e507c081,0x875fe8d5003457f1fea5,0x8917bfe0bbd27c8044,0x651800d0aa3f041c5528,0xc6fafff3140001a7bf95,0xa2bfff4cb1eab6882006,0xb2c0424000011574cc00,0x248faffe4c520004b37f,0xd176264901b07b471140],#[0x79bfa264204004577dcb,0xe894801a675cb4023bb1,0xdfd9309c1101175ff872,0x5f8fdb34840044abff3d,0x8043671fffb89a00d0ec,0xfea36ed46e81106ddd71,0x2280f4ea8d7b0299d,0x554000119effeada058c,0xbb4f0085b7e4e3b33f49,0xe8738341bd6ec6010d2f,0x8220997c5082162dfdd,0x912b62bc110ea346cc6f,0x4bd5c8360c0a8d774,0x7540014e49b970e00087,0xb1e62880000054d5c956,0x446f89f8fd40004af3f,0xb0e210224dfcd9ba1c42,0x1fcb0f59000346becc4b,0xf87b3919223a22000119,0x397d7f85c308e9103583,0x42000115e17fe0244004,0x502000119effff14b088,0x2620001118ff938920ad,0x9f75a6d62206a47ff36a,0xf11e5bf5e4c8001aebff,0x652029a9fd3f66060810,0xd4b0be3dd00248117d4e,0x304814bdff8058e18000,0x5303e3fdcd96821eaf9d,0xf67952814ac766074340,0x5681156eb6f62b1043d1,0x1362b1043fa5f37c2e3c],#[0x13c7ca8112609029f5f4,0x56208627de9f91c0e341,0x43ea6d04d84c10f0fc0c,0x10e1bc02a55ffea2b9a0,0x79eebca09029b6feef9e,0x4571f8d99e10e12054,0xc474086f7fc028bd4a32,0x90296193613042b3f4e,0x4706597c0a90428dfd26,0xf280d42ff62b1042a7e5,0xc7f3ad40004a0f14d4a4,0x87f69dbd906d0460454,0xda1a08c08aa43f88d88c,0x806b5b6abac123df96db,0x941181145927ffc01e0a,0x8db8b00006b068f4e614,0x40297eee69c0a48f1fd7,0x7b3ddc6ea00530007b9f,0xd06008a37fdf25a27e08,0xe882f2029c00ffbf3d33,0x3ab1fcd766b001322c0d,0xe08417c9eabf0ce08811,0xc9fb8ba598300457240f,0x2f3d432bc750c001b01a,0x2959e9bc9386704408a,0xa60a47f202906a9b9f4,0x29d86080c403a3f8dd40,0x95988f900c423fec80a4,0x44fbfa47cddc288008,0x50c001b3dfd1a0f3771a,0xd524c000d65b72f2b927,0xa4fc35c00c10237bc3e4],#[0x3b41e1e0006800bcdf37,0x322f6c173c007a9a981d,0x1a6520006a4ff487dbfe,0x1cfb45fa2000682fb4ff,0xdf959b6e73c052714998,0xcdcb880e8800045c7f9e,0xe052d79a744000d0277f,0xec01cc0b405380d6125f,0x85002a14d6d9e70294af,0x7f68fb2821dce4f49a82,0x53599fe2f1a20c01106e,0x890b940a573fc6a88bc0,0x7810fc9b9c98be504389,0x9f266e88021f9fd01475,0xc28014cd742944814acd,0x296ea1e57005295eb89,0x2ca5c8cc8014d67a52b8,0xa82196fafa4c2004d02a,0x47e10544e0043fbc3c8e,0x57416821c3d61e917067,0xc410f778795540536385,0xffc44290001ab1c2299d,0xc209408d9ea62c824773,0x18002a35fd1e5d008384,0x63ef1cec280bff21800a,0x8117afe8f2e265885022,0x1122ffff2fd2c311c00,0xb4108408a965fa518827,0x55ae20808a97ffabb7a4,0x39dc882805443fffe999,0xe0d06da8880004579dc3,0x118cff889d1e108110af],#[0x480bfee8341ba2704108,0xe4f61531089805908c60,0xf560f80f4108408ab7f3,0xc2838937f95a64000d2c,0x90f66ff2ced05dfdb41b,0x21f260fde80923000117,0x224efc2f16fe31202a,0x342a8010e6ff821d3020,0x1100f96a833d821cdff0,0x889408a77fff60053308,0xf26e7a06677ff7700295,0xa861022fbcb41ed40cfd,0xcd0300227976ae5c368,0x82a06c10001132fedfaa,0x3e34f05922a281198fff,0x44cba7c545021a5f8f8,0x4250a029e52638709809,0x3d0380d4c00045b9f2b4,0xc104bd35a18408b71bfe,0x60406979b5612811aae5,0x106a089df3d4d4237347,0x756a48c6a08b8136f328,0xa75fecd030a043d3c097,0xfccc04374447e32a7c41,0xe2647dbf2084088951ee,0x83101173795532e48053,0x55ca2014c2ecfbb5d01d,0x7dbfc1174a9880890be8,0x6f4a200227b807200663,0x2b061e2542939bd7f]]
def g255H10 := limbs80 #[#[0x43000202040002003043,0x8208308604014a0821,0x4110a0800000d04c680,0x30ca0011c6298050115,0x213a00308f10e7020010,0x1412ca10604018308108,0xdc004dc81e0004102252,0x3400053b1e4005d7840d,0x248000004cf001218,0x6001b7a5944600000000,0x9a003190d90019b00011,0xb0dca26300a000007a78,0x15214718d88006cc52a,0x3000a920023541c14600,0x18a409cac2ac9edc0031,0xdc4c210c8005a12322c9,0xd91395000086000004b4,0xc51b00095e001472cae0,0x10da80003238000014,0xae09e02e14e23001de0,0x2d3fc98cf64b4c400000,0xfe4e888007a40000024,0x6be8e800000334000105,0x26b800022003b0ebcb73,0xaadb55607c0000000082,0xa40000006900024fb,0x4590f7919cb47f350000,0xdac0000e008bb58d7542,0x59a02f01f9b02845,0x270010e4004a25240,0x44a0000000000031c,0xc23e00309b6d00034705],#[0x120023801a5be0000015,0xa9419ee476d2e616800d,0x801800000348006b8000,0x53ca28001612aa049f5,0x5cb9288982b5a0000000,0x2379840036a8ef760006,0x8000000006eccdc0059d,0x288990001d1caca6ca,0xe4000b94dacccac0cdc0,0x1f47980b1875aa4,0xf0018fa0f2b3cab5601c,0x44adae6000000000b835,0x56c00435b5ab54408006,0x6e5cfa0004bcad093,0x756000000484842d000,0x480011e96e8000002840,0x60fa294d0800008560c4,0x1b6a4461d82c00070800,0x931586f617d0fab80000,0x9ae8398c67c000e3419a,0x678000003acbd5880002,0x80ea44d27551d5169000,0x562b33e4c8a13d4b10a5,0x9d8000000018dc00000b,0xe3fd6f4b6a14a20b7c13,0x7694dbc735ec0114094,0x16624c000062affb,0x1071190015b1e08,0x184bc4873000a9e4f6d8,0x90000944bc0000000000,0xa853906800362000d6a1,0xc650015e800000078001],#[0xcad17e9f8008e281b06,0xa78ec0068b0000035d80,0x281a1b000001306671,0x35d99795c00466000,0x780000196a3f24a22a00,0xc18ba9edd08000004d31,0x6a54e2be575621412,0x2a34000000000014b000,0xc28259b098cf52800030,0x141000001af74f0048,0xace18aa4402000e18c68,0x44191e26d35]]
set_option maxRecDepth 16000 in
def g255D11 := limbs80 #[#[0x505104c9104c11048510,0x545105411050d1050910,0x5c5105c1105511054910,0x5d5105d1105cd105c910,0x615106111060d1060910,0x501204c5209d11061d10,0x5c12054d205452054120,0x5d5205d1205cd205c520,0x9d12061d206152061120,0x5c9305c1305413050930,0xe053061d30615305cd30,0x5c53154531e1130e0930,0x54540509404c5405d131,0x5c9405c54054d4054940,0x61d40615405d1405cd40,0x4c5505d14361d415d141,0x5c5505c1505495050550,0x61d505d1505cd505c950,0x5cd5361d515d1515c551,0x4c57061d545d1545d153,0x54d705457050d7050570,0x60970605705d1705c970,0xe0970e05706117060d70,0xe0173e1570e1170e0d70,0xe0574615746057460174,0xdf5fe7fcf7e1574e0d74,0xb7f3fe6fbff7fafedf7b,0xbaef57dffbfb7eef7ddf,0xf77def5dd7b7f6eebfd7,0xdffbdf77ed7d5f9fdffb,0xff7febfbfeffddfb7f57,0x8ba8ba0afffffbfeffc],#[0x28ba1b5d7236eaa46215,0xac2517484a2e898861cf,0x71535ca7215485d2da4b,0x77c07272915d642cb9af,0x42820684840a0bacb238,0x41a85c4350a086a1210d,0x35d033eaa0639820cfaa,0xc31cc3867d750d1ce81a,0xa88aa14115424228665,0x8a65741473042995c855,0x97400372a28e614532ba,0xe6b0e00d6140453a008,0x4e81e25d03bca9873582,0x2c565c39ac38779750f1,0x6145b0ba8b6173166b04,0x62aba0c0598102f2208d,0xca902e74205ae8401660,0x117911a2f22141e5c803,0x95245b0a54b614703c91,0xe4b0e3ca614783cb9207,0x24501e5c983c91305981,0x265c8bcca9170795280f,0xd4c473a188d743132e46,0xb2ba9b199730730e61f5,0x2a32d853c372a6ce614d,0x5983e4b0e7ca614f96c,0x5440f22881e5d083c8a1,0xfaa894ee092bea925079,0x89d95d131dc12665724c,0xc5cd618a9ac059158aae,0xd602caac2e74585ae8b0,0x2caad05915a2724a0165],#[0xb90792540f24a4165d68,0x791760f2ee81e45d07ca,0x84faa5086e46103cabb0,0xae909f55210dc9426572,0x5b9d20b6ba414d7586c,0x61e226bac4557488530f,0x783c94707918e9aeb149,0xba564d75a4aae94955d2,0x40595b44aeb68164ad2a,0x75b60b236d55d2b93c2d,0x9aeb4d55d2982cadb25,0x23542e56a82c95c5574b,0x55e56aaac2d55793aaaf,0x4af02c8de0595ba0b237,0x82c95f07957a1f2af016,0xae30590c60f23383e466,0x591ca0b21941643202c,0x5c21f2b80be17007c8e0,0x5b0b8c3643187cae12f8,0x1943e47106c8640d95c6,0xa508354a1010d91ca1b2,0x8554a10aa9740d52e41a,0x4ca0aa9541553242aa54,0x80a573014aa602a65455,0x5420f4aea0e95cc1d2ba,0x174a842e95d03d2b907a,0xb0a10f60c252aa0ba552,0x2245d044eb9083d87087,0x65c41ec38881751124e8,0x61ec28c6975194b22307,0xb9903d53207b30307e54,0x3d95207aea40f64c81e],#[0x851c7b0e24f61069ecb9,0x67aea4a4e5470fca8e3d,0x2450f65c99eca133d922,0xea4c4b9eca943d94287b,0xccbd4a997a9712f52a25,0x54b898a9313152ea5ea5,0x89ba9513752626ea5ccc,0xa9953753266ea54cdd4c,0x32d2aa65a95c4b52a896,0x7b085a49d0b48ba16957,0xe58f61cb0eca963d852c,0x45d0cc0a999a571323b2,0xccc0ba993d843324e866,0xec21c6973383b2e64f61,0x1a9573347b0a71a5d4e1,0x175347b086a49d0d48ba,0x3a3f2274765cd1ec39a8,0xf2a74f614eb4ba9d3d84,0x84f64d09ec8a13d75403,0x65511ec9a23d91447b2e,0x354c926a9424d528494f,0xb9a49553487a84aea651,0x43d87487f0a90f61524a,0x42634ae2c4fa6139fc3a,0x27b0ec645d18cab9b191,0xe8ce45099d2b8b31d976,0x8765d99ec3b381756722,0xd5b48aa3669736d2284d,0x48b9b29153647b0ad9a5,0xbb48175693ae4d245d59,0x69756e3f26dc7e45b8ec,0x56b22e8d655cda8fcab7],#[0x3f22e0765da9ec3b5817,0xae1a5d5c48aa381f9270,0xa646154a0c21f95707b0,0x6040a93fa9948553250a,0xaa438152867b0f0205d,0xc41f918953211205ce0c,0xf918d02a914f662240ca,0x8e7b251cf6463c9c8c61,0x2e93cfe0a7b4b94f3d94,0x48fe16834bad03f849ed,0x5d291fc1526972a54b03,0xb34b9561d98a47f0949a,0xbad63d84acd2e958f60a,0x46953a87aa968f616b34,0x75ae7b075da616a34c1d,0x63f3144f54ed9ec2d769,0xe9607e4ac1fc2536974a,0x47e46cb4c2d53d84b0d2,0x4180fcad93d85b2d2eb6,0x8fc8499390612320c07e,0x84c1f909927212646424,0xad75095ae6124e42648c,0x26d5ae4ceb5c98d6ca8c,0x5aa6deb645bd6b9b4ad5,0x53eb646256cab7ad936f,0xb60a956c2d0ad849f5b0,0x29d6a9d7ad54ad5b094a,0x780520065004c0002b61,0x392063c0b48138021403,0x2ab04d208d410381e50,0x101c8036606760c20172,0x9a21270230843207f00f],#[0x5a70af4150c28c84f60,0xac36606890cb8187c2f1,0xf921e7c3ba87570e281b,0x8cd113421e041b07fb0,0x484f1099f12dc24d447e,0x6442be45548a7f148c28,0x8c5318462fc45d68b6c1,0xb869e8d00197e3248634,0xcee39187000dcb1b3a35,0xf6c1e6c3c1c76b8ea61,0xbc820100e1fcc3f0c7d3,0x2de44b887890cd212c41,0x128a24be48b88f491b12,0x109a79330260c4b7095d,0x8c450d0a0493e027684e,0x953d2a2a53aca6114992,0x74af795c22b4c5624ab6,0xe465b94b5416772c9058,0x98112fa45eacbbf974a2,0xdcc8318c8312c6190c18,0x44a67f4ce699a132e264,0x1b0635ac6ad8d401a503,0x6cdf59bbb37106d9cd9b,0xa187378e549c73388e70,0x1de23b787620ead9d323,0xacf5f9e8c3cc278c0f05,0xfd67ef4fc21f503e387b,0x20e2416481dd02520113,0x450f1a1b542f88539090,0x5c08add1452251444888,0x23ea475c8de919ba30d4,0x6526c24ad4900912920a],#[0xc2c977d2dca57e4aa094,0x270c4dc09abd33c26494,0x2940e27eb4f749e193a2,0x2f8a4cd47fa8c45118a1,0xaaa554b8a8894f929a95,0x215e22b8a56c4ac99572,0xa46b37d6512c66586eb0,0xae575c5cb7896d3ad6e5,0x2d7ac2f1d5dc2baed73e,0x12cc1b18142fef5f9abe,0xb17d629ac48d87b30c46,0x1592bb22b6404c7758d6,0x6e0cd0598732e1655eca,0xb45e6848cfc99e5b39c6,0xe9ac235496a34d385a5b,0xd26d98db17b6086bbed6,0x37806e9cdc81b72b6bd6,0xe5c5d3873705edf89bd4,0x400e73dcd3397e726ee3,0x3ae3756eea2dd2eba347,0x95dd8bb8676a8ecc9d83,0x970f225e30bc3c7822ef,0xbd9d7adaf505e89bce67,0x2df4f3e637c68f801eed,0xfb8fe71fb9bf437e10fb,0xc0bf811f01a2020c0177,0x960be41588265043a070,0x4f108f610cc1f1838f06,0xc35486530bee162c2a28,0x2225442587e70f021c4,0xb03154228fc502897712,0xc6b28cf11912306c5c78],#[0x523cec76e8e751c2a372,0x1c122da438483e90031f,0xc9b8930b253e497c9049,0xde5604a8794cb289e4f7,0x7bb2ee65c5cb59964b2b,0xccd7994f31d26254c1e9,0x2a6eccda79af53512686,0xe213b8a75d4e7e9c8338,0x500e9fd33ea67bacf3d9,0x2a889d0eda15f41fa820,0x4c348b68fe51caa30d45,0x1380a6a74c7a97452a7a,0xb5870ad25e082589785e,0x8a861783828200b7012,0xae118af864a186a1c28a,0x2d11068441070e8b4402,0x281828520880978a0238,0xe11a4ac1160f0b609840,0xe68642b030fc3086a830,0x920c8612da4b0aa37050,0x850ea4284259182fa0e0,0x881b4850b44c3624f020,0x24a20181f605172484a0,0x1f0407a9642597642940,0x7899297072141911c840,0xa168483e05c0e02d942,0x3016e0787224ae28e851,0x3e214988d467110f4354,0xdc2f4e03a119124791fa,0x31160b81313a93656130,0x4c431268183d1b2521b0,0x1e10442092b1ad114336],#[0x4923c53122389ac35013,0x15144e6302710f867060,0x89f635a86584b488888,0x34020408c3084d412ab2,0x46150b1151209509c080,0xa6950d0324b1065021e2,0x3226aa01431725649ab0,0x110563c87218c60f03b1,0x83240a5410162229caa8,0x543c10023e0980089be7,0x8001abb4b43f0f810003,0xefe5c0400678e29f9700,0xd019181a37ff2b910048,0x48000d579e4b0814d7f4,0x88023de7081367fa2e41,0xc2043ebd21efe810db5c,0x736ff66800356bd010fe,0x91d27c6ce8b081101f81,0x6baa93f61021f4f43c02,0xfe6946066f7b3421810d,0x40021fbfe1d548001a03,0xff0ed334001a49fe0ab4,0x900035476f01200068cf,0xff6a2040021e3fda692d,0xcc68640473e7c748142b,0x34b5940096b97e130024,0xd47cefe16c02a9fea,0x962100089effb651a84,0x3ff8217190000d44ff37,0x4c90003659fe786600a9,0x8052fd3db021bfc12d50,0x6486e9434001b2dff819],#[0xffc4480239f1ff0119ff,0xf538002507e501400cf3,0xb6fb73ca6c0000d427d1,0x60210bc3e314d4760006,0x33f7ff28008006807ea,0xc53028000223bff94050,0x87aff796d040003523f,0x52586c000d7e24df0504,0x68afff6c0920670f2f8c,0x6acd0006a6ffeb0a8000,0x37abfa3a3010b9fef0,0x8023c7e6182010543e00,0xbe87e4c390004f1f1f3c,0xbfa2a1820c4002297f34,0x3457ffd3554e1460035e,0x19f00000d11fce018000,0x670f8f6690334e60889f,0x9924ba400d616f7f6620,0x69fca34944401aa34fe4,0x73c0067845f20120043c,0x94b45afdb002527f7f,0xa9b35b881ac7e7af6844,0x1df62c7600068efedfef,0xd03600068efac754000d,0xe410f9fe029a000d05f4,0xbc53c35460069a6b2013,0x290266f9fe41008001a9,0xcdf5000483cfb0e04e7f,0x21800ac7e3b8204004b5,0x4004b27fe6c00527e6ff,0x449fdcd80146f98d7af0,0x318008a17f8f12300800],#[0x54e808000d78e6c18f12,0x8ffc8f9040025f7f8d2,0x685ff85be1631040027,0xdffc4400091df54f1000,0xf3f600286fd5ab000068,0xe3acc60678edf308819c,0xe1e0c8440d3bf99c1153,0x91819e7f8ff1a2412336,0x1033e75fd9181983fd01,0x88b7e95a8b821abf74b0,0xf9886042e3d1cb0b2dc0,0xf9c040ce4ff319808567,0xf4f2833c7fb30103357e,0x51e42c228fb242287156,0xcf5af5f662067de2484,0xf7f939ec024437fc2cc4,0xd608c00cf2abdb9c0021,0x567fe27a4408401a9bff,0x2c00919fa7e900833003,0x553f8d7ea84004a9f25,0x895f37a8009167fbe590,0x4b08143bff015ca01000,0x40021fbe3cb40800341e,0x85fe06230008717fc10c,0x400676fffd4d1080001a,0xf4e47440000d51ffb7a0,0xac20431f3d7f970015a7,0x2457e21c68003473fd1,0x1287c7d6194244f07c40,0xfed038001a67f4fc2010,0x549600068a75c30282f1,0x6808ff288000682ff],#[0x1a4f3ee004e9fe204d,0x1e91e60000d116fe1701,0x3f4000915b6bc20000d1,0x9040d0dfe708140cfbde,0xd39fa0305034d7e7ff6c,0xffd840a0a23ff6620676,0xe621810cbe6e79004831,0x40a1bff28688801a39cb,0x66efec07006631ffd8,0x2407d72934001a338076,0xe3f51286821e7e87c400,0xd1f8810c5e1291600cf8,0x21d5d76fa89c821c1d8e,0x48445001a45ff0908500,0x810aaff0604004357fdf,0xcfcbd7958200348914f9,0x5d0c600d3efbbc080086,0x6aa7fda4d40086a9787f,0x499c19e29edb79d39600,0x1a6bf86a19006708d3f,0xa7e933833d7fdf484450,0x9e9a122bfc1810010c11,0xd795820034d7fa1ce401,0x620cdefbbc080086cfcb,0x24a7f094b4019d3f869,0x3f80906200114b9cc720,0x694fd2a094d0069e75a,0x923400496ffffa541200,0x69afffe9505001a375,0xde79c2f00a8bfe94c0e4,0xd0a2101a8be9fd320335,0xfbff512e402527ffeebe],#[0x8a6406927fa1082021b7,0xd24b2cf804287f2feb2,0x2800800682ffef000c00,0x2223ce3e568033f7ff,0x966e862810f0f5f430c0,0x696c01a40ee4773821a9,0xb9ce87b4c002283cff76,0x87438fe9fe4004a37f,0xdf09ac60010fef869310,0x7300006bcf65e40001a3,0xc681dc0001a9bbfc61a0,0x95dcbf87e580001a7bc,0xa4ba0000da3ae707fc00,0x8faf03c00122bf964801,0x67ed3fe3fe688d800035,0xa2e90040882f865e5020,0xe1f1510b0a01022f1fea,0x5efb9815f8958002680d,0xc006b2ff4b023708a803,0xf8f4250668feec1689c,0x4801b3de1f049e880088,0x78750019cb0fcb592497,0x1006acff3c3a800cf9fe,0x4ab618006aae5e6c5c0a,0x811f460364001151ff60,0xffd3b990dcd54000dcaf,0xd31fde689c18006ac,0x80ac80006eaf5f8fd983,0xc19e287e067cffd3b8d6,0xf1d2a220044864b0fc0c,0x2ce044864b0fc0cd893f,0x283c70c00449bff1c086],#[0x1146feeca1c8021d9c3,0xdee6413cbfe507014a10,0x22adfea33aa0081107,0x33fc00a75ff99ca92800,0x4581263fdbab02067b9c,0xcc7e6ff36002a13ffeae,0x3d342c10043e7ccbc020,0x9797033811fd91720434,0x818472fe025033479fa,0x320902e5f620410d3cfd,0x9347b02a4052af9fcfb,0x7e7a17204309e3e3fb32,0x79204355354c34100693,0x1277fce02101215fd92,0x69172fb2410a3e7ac409,0x7b70b001303d79ba0e00,0x768f921a0c0006f03e7c,0x4426a45e8a0ce01fc3fc,0x9ce34049a706067a3c00,0xa07ef1fce2660025cd7d,0xff96a0654fe79d4bcb81,0xe5f648216be9960a0cc1,0x6c40d16ffe9d4e4810e2,0x8335b5e85c810c90ef8a,0xf16ce9188104457ab7a2,0xa5620684b6bcdd141a1d,0x222bd5bd1419b3f2bf,0x538000008c9717bbbf86,0x58a0081144ffb1d045,0xd38360840000d80f7f7f,0x47f0d5011300006b2f97,0xd85ebff86eed01035],#[0x393b0662f97d38052c40,0x3c440d109fc5b30664fe,0x9b9e0f9a8e3021d3f2d9,0xad0aeee7043661eda0c1,0x77533410d55ff67fc0cd,0xffb3fe066e00fc60ca85,0x698c01021f8339f065aa,0x881043c3f25260086c7f,0x43224f29ae04303828a3,0x52a73e0041995dde5d00,0xab92e81c80344d9396c0,0x8e7d0e06883051464029,0x812024472f9b9c00d041,0x44cbfc31f5a0430f3f3,0xdab7a0cd483c088ba3c0,0x9d0126b2adba06041a72,0xf5f6e8141c00d53afd83,0x15b381122f76e5dc0868,0xfd33afe5801a5515bec8,0x7c00cfbff64f130092dd,0xbffeda94c11801abbcf2,0xb410d2ffdc6a11d00222,0x601237367ec024011e1a,0xca975a2e5b014db9ecf,0x85c7c5712104377b30e,0xf0216c2f2da08596cf24,0x4e832c3379b682145cb6,0x4a28336b8aeb7810ddc7,0x70800440b96de04287c7,0x292fe27af00aa5fff041,0x1fe1c46f20034c6f9c80,0xbeb84043169f350c40d0],#[0x103547ebe891c801a319,0xd7d42a281a43cafa8543,0xe40148bfaa4800810f9d,0x1a43ff62cb00006831fc,0x640000d89f4ff8e88000,0xce38da8452f97c39015,0xbfeb0d0019c3dff58680,0x9d9f0ff4f1acd6903587,0x4417cbedc814608000d,0x23ea36412adc7c8880c0,0x8747ffa65254502237af,0x4c65c283333f96232140,0x53608087c7af93080087,0x2597f2dc80006897a7c,0x33c3f001257ef33f1060,0x688fffafa03040034ef,0xd9366b481ac3f18da210,0xa67f278c0048cffa9c7,0x4ebf8d681012090cfd0,0x57623da510000d4439e6,0x34125021c47fe185b002,0x55f7f14e8c040d2afabf,0x70014379fcf5e0cc040d,0x128bff3018c2040d25ff,0x8df400093398ff1f2800,0x604333ddc92164043ef7,0xbbe9ee02810c0b7ffb16,0xba5300c2044cb8712042,0xa0662ff4060a06717d1f,0x19ff12878801a133fd83,0xe02400d33ff0f6be009,0xa59fffb08840043f75b7],#[0xd39d20862edb7ae41001,0x9043801afa73a410f6e2,0xd99497332088b717a9ce,0x890039f2e630a004493,0x175b00a527b091497332,0xaec821840e7ebb2086fb,0x4dbf7105470e0447b8bd,0x2580003547c912e09803,0x84a9ef9e8c2357ff98d3,0x755486041a863ac9cdc6,0x112dfc7e6dee0674ffdd,0xc921042825ff6a108880,0x6947d1c344f40110ce,0x45000008aafffb6a5366,0x4f1f9ae79049003d9f51,0xd8900347bf8f6545021c,0x8acd0c0980004547ebf5,0x2bff2a734b07000d4cff,0x57020684e9ff8d32001a,0xd78a0e0a810d5a7f2b]]
set_option maxRecDepth 16000 in
def g255H11 := limbs80 #[#[0x20030a2a04080020c586,0x869b040098c0e141000,0x40110010a030e0008526,0x1dd120408b12004050e1,0x81140828220000000604,0x1020c1001200080120c0,0x1c042aa381ce86041c18,0x40c380160008c0224f81,0x184800008300200c40a0,0x397421060c041c10500,0x6841a7c2870028684020,0x83264430a140050a5814,0xc0254e01001988682244,0x6000b60015285141801,0x8042011e8c08a0001f80,0xd03317b15a64000a5d6d,0x19c02bdb0baba078000,0x94000107a0002839900,0x9a19fa19388a00000000,0x1ab2000c1aab8000001,0x100c814bc8d19a780,0xc99db2bcd986b13aa000,0xd3ca902685d14d1082d3,0x6de0004841e31dc26c1,0x12a200028000164800,0xd835c000cfe000001182,0xe4fc94e74e0220ac8909,0x189204,0xa4000000c6143e31da40,0xb24001accb849f6001e,0x8594a54b82e5f69367b1,0xc3a1c000000000c5c000],#[0x384121b8d496dd660016,0x12ae000000a3,0x38000000001eb6000000,0x19fd0a2000070a,0x47a0006dc00000085000,0x902000e72001,0xa3c0000000,0xd4507c000170001ae200,0xb46e80009d50e65de001,0x43219b480035eed998a,0xa4d0bc2d000187fcc2f8,0x9122080015b5762,0x5a29569310a79960,0xb8600025a00000000000,0xe5830200000000136d,0x7b60000001a949b78720,0xca301b9502a9b0,0x58000000ad6000dac000,0x328d49e00149515c2c0c,0x3a16932f74ebed,0x23b906000b63af03a2,0x85ed9808f4001a2155a0,0x8472ffab0a508dec4c4f,0xebb7a06581cadc8c91c5,0xe1d7668c3dec9bc52466,0xde4cc828448e179084ec,0xa536566647023037f3ae,0x58afb3b327b6fc23ad49,0xa708c69f1cbbaa791ac2,0xc588712a0000fa2e71f3,0x4000dcc00002aa0039c8,0x11697f1481e906cc29d1],#[0xf09b0000001c72ada374,0x604c001776000000ba75,0x82e00000193c0006eea1,0x386e057320c695227c86,0x90eba0a0018e512da670,0x8573ac00030fd51a73c7,0xad5c6ec5a9600033d338,0x20000000000008d79dbe,0x5f2001b690c042b804c1,0x7893a00000115e001ef0,0x82c6aaa000001019c46b,0x29ca8b29e5693be16b95,0x740018ec663671aca001,0x4000000001910a540000,0xee5c4f3569a8001c92e8,0x8d9bdf7d8010e289eb5b,0xe97693e00000103bd4f0,0x9b5b30125fcea4a22cdc,0xbe4c1028c0a900000001,0x8000001a58b7785e90b4,0x48f6001e91c00092,0x220016fa8b60000000e0,0x60004500000002b60012,0xa9b1740000016e289481,0xde0009643b5ea29ae9eb,0xd8f9e4a000053867a571,0x2c400000194bed19890f,0xf8b708d92a489900e8cf,0x12e22809ba68001b44a,0xa19358001f82468b415e,0xb60004743cf1aa062000,0x8aad6aa0019e52438215],#[0xa2a0000012881e708,0x137d4bc0000ee001010,0x6d632a0000000000000,0x8b00018433b793444400,0x1e33e46,0xb280000000000000,0x1a9000000000,0x1b803765c001f6a27a,0x20000004480000011180,0x316d5ee69ca9626b,0xd00000b506e3b2000000,0xe000000000825af30a99,0x10da000001009a6bb8,0x1d4ad5e0000018cc000,0xa000c18434bbaa8e0013,0x8c310c000d57b960004f,0x11ce060b8853e205d13,0x8be0000015420000,0x1e8809c35ee4cb3200,0x44b52000000ade0010dc,0xb2e698937876a,0x3a49442359468a400,0x1e000001af4001b23496,0x6000001ea000155c0003,0x1f80009be02d69ab993c,0x10d00000000fe0b31f4,0xa001ec7b8c6900016fe0,0x8cb6ca51b23699f1ece6,0x80000ccabaa93822fc82,0x400000046763130ca7c3,0x184a0235190ee8c88027,0xb472989b3df5832123],#[0x7a062928b980318c77e0,0xddc000120000000000c2,0x7a0b080007859e0001,0xa001b0584a00168e0000,0xad95ae320b909ffc773c,0xfa9679420a0000160001,0x18f332d39a9ba6972,0x98a00134c86a95a00000,0x55f5ece80000006b06ae,0x8000764068c632c3b9f1,0x12e0000c5600024,0x2c9c223e0017481c8000,0x3d19c000211deb98e4,0x11e0013c1c4a0000008f,0x12620000000009a7,0xe00000037368656a34a0,0x5400000000188,0x2e800003fafc000000,0x3bc3b6aa771ccbb0b540,0x25e0458d33a9aecc9c95,0xe948c000001a0fa1475d,0x1aee00196e17c5,0x393de600127e00000,0x1a601ee0000018f7c5e,0x1b3708200000091434e0,0x1126000a1200000,0x979ac287b1a105972000,0x798a24a5300724e8,0xba8e800166c001bbc00,0x1b48000013d04000b35,0x4000ace5e20000014f00,0xac8c31132000000000e6],#[0x8aa6e49a000001f86abf,0x60003426da001bb93956,0xecd8aa000b8ab3f9699c,0xdcea717a000d65994b82,0x800000121e9a20000014,0x15ee000767ca731,0xea6a800000105a000000,0xa000000d525402]]
set_option maxRecDepth 16000 in
def g255D12 := limbs80 #[#[0x54143505404c53048110,0xbfd745cd715c15454d51,0xffffeff7f7fbfdfdff6f,0x1075c01d50074c00574b,0x182065c4195106504192,0x40184049d011740060c0,0x5c05d501750041870061,0x106105274145d0418317,0x81275c09d502061c4185,0x95532550c8382254c883,0x108184249d09174255cc,0xe1c818720e14818520e,0x74061511744455111424,0x17473551cd52775c1c18,0xac381b061dcd75749d1d,0xe12c974b0e0ec382b25c,0x365c4d95130e16c975b0,0x84349d0d174355ccd553,0x51545450d418730614c1,0x4e19718061d4185545d1,0x61e0d75849d21174835,0x460e058380625d70973c,0x18760e158185645d1915,0x65274945d2557390e1d8,0xe134381d0e034187935d,0xe061e9174a0e174975d0,0x80e0e178383e0e078380,0x9183e4e079181e4e0391,0x8213204e179185e4e0f,0x854c2143085c82152085,0x1185d421740855021730,0x1731854c617118544613],#[0x8a15228508a141285d46,0x5452131485d0a154285c,0x4854d217248549217148,0x7178505e131785d52173,0xe174785cde143785c9e1,0xae181b8546e141b84c6,0x8552e183b854ee143b86,0x5585cd617438616e184b,0x154d85d26154c85d2217,0x6082480de04d0160002,0x836c1950b884e82220e4,0xf1600a504d42310fc875,0xc7923911b20cf46422e,0xdf25d12548e445021210,0x698b1c5722a694a8a164,0x68333098c0c1e5eb2e59,0x1dc0e9e71f37e1b40d50,0xa86841e2078fca7ba3cb,0xa253925a90146f22c111,0xcaa4650e27c938e9a14b,0xa02c595dcac855129fd4,0x8a4c245fa2efd734b6c5,0x69cb44d9e0cd26523201,0x5bfedd96dab661af4d5d,0x67713af5d2ee76725b89,0xb9fa2fac7bc3d45e58f0,0xcd85842120ad02b806bf,0x6ae2ff14e898441a1c70,0x2a793fc96646920e8ecc,0xcf22729360996cbe2591,0xd4e7a5e523a8ad4329ff,0x8d70eb3b56baa5549aa0],#[0x36cdb51d9eac93611af,0xfedf3af4177ababdcdae,0x24d8f6c66629b0df83ab,0xd22e8333bb9b0cbce543,0x2e0f0b84c06b8356fa7c,0xa0c21e0228c3608562d1,0xc821f07c4009c3a17021,0xc22840542810860c88c3,0x42e1d258886e04838241,0x82a042e1510c0c1c1617,0x221509c160f03a96402c,0x3b128680808010925d2a,0xad2ca856a3528a149c50,0x6910284109814800c47a,0x1c898703087a4921060,0x316514b657280e118521,0xa03fe4904ebfe0a12009,0x245e7310029af9ec00,0x923fddbc1187ffef72,0x251fdfec400a77fde8a0,0xf98e720a363ffd2f7200,0xe145fa630145bd3440a6,0xf7ffea62540012af748d,0x10a0240ff8eb03500012,0x80095bfaa3880093b5fc,0x37fae2a2958499fe2608,0xcf7fed22c0a5fc9b02,0xbfff2c7100128bfe1c14,0x88279fad7ecc11001336,0x208e3fafb0820911ffd,0xff80a0a4f8d95e142fb9,0xf01c020678f24cb03357],#[0x1cfb9d0a145781c8282f,0xccf03c6cde134c78e021,0x295fe410463871ce414a,0x400d03f841046bc761c8,0x40478bfa0e1193f0e1c1,0x16052be0748b0903fa81,0x68be7b400537fe7f1,0x820533af6f0462fea142,0x9d00149ffdb50141fded,0x48fffec2e480012eff7f,0x527cff7830054cff580,0x2009278ce720a0f7bc30,0x800a8cfcc58140d7fc91,0x920331cbe800a6fffdc6,0x501993e9c24040ce5fa0,0x5023d7fe4e020674f842,0xc232ff3c0d408ebfcf03,0x4ff6610460cf90977146,0x3eefe26808fc5f040833,0x21ff82700336ff802202,0x9f8c800092b8f8110809,0x42084804b4fd7220334f,0x92bffc41090092bff5,0xe1f1f4481033afbf8e40,0x19fff3240055b9c54208,0x10660fe84c0ca09fb032,0x65f09b3c282019a93e08,0x819a3c0f84c5f8303207,0x44066deeb98411c338e5,0x4020676fc3910199bf0e,0xfae1047dd73082337f7e,0xc7e86c2327e28081994c],#[0x13f14040ccabf1508238,0xf3fc0cb0093bf8196012,0x347f4409f7e712008e3f,0x214049aff0409e3affa1,0x8093dfbc82200340cf6a,0x3e78163fa204ebebd190,0xf7f77c3a814cf9f03046,0x7cff45a11103457f8204,0xff391400484ff8cc9006,0x130330fe6bbc490012c7,0x7a8411d3f72b40cd9e5a,0xf4d10299fe5e30047de9,0x2c6a097bfa1e48000956,0x552f28eb8001a46fea63,0x8ac6a09427fade694009,0xadd7ad832c6a09833fa9,0x7fa130328fbd6e782004,0x4824002423feb460352,0x453e2ffe850543fc7e3,0x100f023ef1818236ffc3,0xf1f86280495f00f0230f,0xfa814048ae5b2441986f,0x7b65d812b6b87811a7f1,0x338e3e3eaf201267f3fc,0x2bbe2b8400676f990cc0,0xfe410012d7fe71cc8001,0xdea1047cfb030328ff62,0xd304040d07f7b60814e9,0x8001317f3e7d28024471,0xeb5ca000250ffcf1d560,0x330ff8fc2c44004a5ff,0x8256fdffd0208fdf6803],#[0x3b3f7d080242facd5420,0xfb51480012a7e0b12009,0x8041a071f3c0d40903ff,0x7fdd77b22080979f55c9,0xbb0096befd5082120130,0x1beff1b20479ffce1c6f,0x4e9913e309]]
set_option maxRecDepth 16000 in
def g255H12 := limbs80 #[#[0x31b02180021e10203,0x2850428009260c0060,0x41880e4410c2c1802f0e,0x61f0608412022020d202,0x830440c000e448010c00,0x108007810254a8b18001,0x5c18100101050c0000,0x20802802180010e00008,0x3c081081411130000031,0x40832a3808d526400a02,0x69e10085990e24097141,0x9c0463e34084840080,0xc0e0410e0e183906c002,0x8938000350100000008,0x145322218a5285801,0x94f93ee7c003cb7e1c00,0xac0000000030743ea26e,0x345b4980021f63fd38c3,0x33c0005f400000000236,0x6a5b7e5085a0804576a7,0x9b4d47ed4948fb6722e2,0x3bb0675cb647d1949312,0x566d94250049c474494,0x2240000a191000015,0x2dc0b7369478399d2000,0xd7ab42d55265d9250003,0x400388443a5945765648,0xbb80002118b42c80025c,0xb9e4b32c000000000002,0x3d0000003b9906b9,0xd44000540000339bd800,0x2a20cdcbe2d34ec001],#[0x63941e6700000012f80,0x3a8b5c00000358400,0x9b0f1a13e7b8cfd9b1a0,0xe0bb14c0022e92ef3946,0x54c000e47af38b932a37,0x3168000549d4e470000,0x4654418b940023241780,0x20df375cf0001bce4b,0xe55aa39fd9f13c283320,0xd093b523862f5c0e6fa,0xbb551f3340028c02b800,0x61124003b275bcac5383,0x32f7a280280004430,0x5469050e40010f400000,0x58000000000002510003,0xfa740000012e02e5140a,0xe9400218766400195752,0xc000130e3f558c16dd38,0x531f1923069821180014,0x2f134424ecb11165a148,0xd0000b2ae845fa3f93dd,0x31c800090a509c,0xe926803540021cc00,0xd803637000342564b618,0x325400000198c000316c,0xa40d5f2b0001dd4e7400,0x1b14001b351a82acb8d,0x24a800000334845c9e80,0x13880000000032b400,0xf400000000042faf5298,0x317143cd78000a2521fc,0x9454280000013cc00000],#[0xe3538001c9c0036b7951,0x31768f80000023d90f83,0xe663f32a40d31ad53000,0xe1687ad08468e000106c,0x325f09a4610143a18d1d,0x60cb1dd300021d561c0b,0xfcce12d83918b20be3ee,0x6bd62c440394821bd1e5,0xd5158a2880000000023c,0xbb8bc001d55b939ec002,0x3cdc00003800255edbb1,0x34d0001c9a1bc00,0x28792962c0000000000,0x91e268a50c00191c0000,0x608a654f519e2794f140,0xb300000030fd0aa3b2,0x99fcbc562a4040033300,0x51751944926009059359,0x800022908fecacb6a600,0x65f311a9e1555f3614e,0x17c4c71580005a684e12,0x45ccb88a4e2d2c00901b,0x8001626e620240000011,0x236c01f59c00130,0x6815c00344c001b38a6c,0xc37bb3c003d94000b2ca,0x5ef11c57c55355785c1d,0x5800091700e31a4dace8,0x14df2fda2cd833a40006,0xd3c003b180014a400000,0x3e0a569518000314856f,0xcb400006af4440011ea6],#[0x31b224bc00320800327,0xfc0000000031961fabe4,0xc99b00581018fe04000c,0x1e6b46b563d4aa71ef34,0x63201214228003560275,0x3690000003ad80016b21,0x15157928525800000342,0xd80c935de5d4331362a8,0x918000000002a0ad880,0x24400000120e0434c800,0x7729f1300000000023c0,0x46a84eb12e198000b4bd,0x4c3c92040034b0bc3cd,0xf8002d5a46a07062164e,0x2bc9dc1e580000030474,0x46d53f28c00000307864,0x34359d00030c210c002,0x44b80001f00032be6680,0x240e00000367fb525d,0x535cf1c40d4000b58000,0x5e88002b63b8a04aa0d0,0x38400008909da164fd22,0x640000000af05f230359,0x33640000000001b21d94,0x6612722ce07cb8603c00,0x3d400c45580034e6,0xa300000002d340008d80,0x313952000363400367,0x734814d40965dd8c6058,0x25ac00169f0a00555,0x8c0005d25e441400000,0x840011fda54000002e4c],#[0x9650002e034a256a1a50,0xd8de734ae2375b923d5e,0xb3d2b1d3bd25e2d90613,0x33e40efe55e8dda20205,0x20e80033bde6800,0xa548a8a8003632d05110,0x3d00001d26105bbc8,0x604aaa02c53526601,0xe193268f1c06a2166410,0x44cc000000000cec0030,0x1b467400124800000293,0x1343bdc]]
def g255D13 := limbs80 #[#[0x814c2905104e85d3ffef,0x50eb8d51a834c6b8550a,0xe05c00aeb5d2aa573aa7,0x8418e430ca521c681282,0x875f6745ad6296e5292,0x60187860782818584838,0xa033e2d2b28050425020,0x416120f0d20110e1b0b0,0xf84043f0808172315221,0x8d40c7fb14826f94009d,0x14dfcc004e7f22013bc5,0x4170a6e596202abfc100,0xfce9000a4fcf40028b86,0x40557e33880a5006f830,0x200a8fc308b8537fa2c,0x3fce6000527fe3]]
set_option maxRecDepth 16000 in
def g255H13 := limbs80 #[#[0x40001000048403000048,0x41410000010a400400,0x48000000000000060c20,0x5884e40021,0x0,0x5800000000,0x0,0x47ca7000000000000000,0xb16003,0x232d9800028800,0x10f0000002680,0x3036830,0xc0000000000000000000,0x196c0000000188,0x480000000000002580,0x3c3800000000000,0x14380000000000000,0x0,0xc4800000000004790000,0x2304cc00287000000003,0x0,0x28002bb0002400000000,0x59d840000000003,0xc0000000000000000000,0x54b8940000000065,0x0,0x3078,0x0,0x4d5087b0000000000000,0x2,0xe53446260000fc000,0x14280000000000],#[0x14b00000,0x16000000000000,0x31b80000000000000000,0x33a0000022118f00000,0xce000005664c80000,0x505a48000000,0x0,0x48a7328980019100,0x4e0000c6000000000000,0x24500000000000000002,0x13c0000000000000,0x2c9975e560000000,0x0,0xcf800000,0x0,0x6a0018ec000000000000,0x8bc000006,0x0,0x10a0000000000000000,0xcaf78000000000000000,0x4e15dd,0x59000000000,0x0,0x494000000000000,0x0,0x4980000000000000000,0x7000000000000005d00,0x6,0x8dc80000000000088000,0x620680000000000000d0,0x14d0000d71,0x1434],#[0x14311a00000000000,0x0,0x78a000001518000,0x60c00000000000,0x0,0x0,0x0,0x60000000005b84e4e800,0x24880000025c0000066,0xc800000000000000000,0x6d58a0bce49704001,0x68200000000,0x0,0x95000000000000000000,0x40036b00000000000001,0x66d001e1,0x2d1722a0000000,0x19a000012000000000,0x0,0x26c0000000,0x8e8000000000,0x1a54000000015ec,0x0,0x4800,0x229a180000014c8000,0x1c8000019cc46000000,0x0,0x0,0x18800000000000000,0x3c200000000000000,0x3230000000000009f00,0x3d000000000000000000],#[0x8000008f000461000001,0x197,0x0,0xa4000000000000,0x80000086600000000000,0x102,0x29c000001aa00,0x0,0x4dc00000000,0x9400000000000,0x4860,0x1cc8000000008ac,0x40000038000000000295,0x42,0x13aa2200097fc30000,0x14300000000000000000,0x0,0xc0000000,0x0,0xf9800000060e00000000,0x73c946c000000000002b,0x8,0xc4b2e7c7400000000000,0x8740000000000245,0x0,0x1820000000,0x41100000000469000,0x11100000000000,0x113800ca11bc0,0x48000000000,0x0,0x0],#[0x0,0x0,0x18bc0000000016400,0x12b0000000000000,0x0,0x80000000000000000000,0x24c0000000000103,0x19740,0xcec00000000000000000,0x3f931a1704140000,0x8f80000020400,0xce94274f0000000,0xcb400000000000000,0x46400000,0x3e0000011f80,0x0,0x21a0008f400000000,0xae00,0x91ba380,0x11000000000000000000,0x11f00000000000,0x10f41fca40000071e00,0xa48000000000,0xef5548000000010e0,0x300181400000000e5a27,0x20,0xf079f4000000,0x2178aa,0x6000000000000000000,0x30837144000000000000,0x428005,0x40000000000000000000],#[0x89,0x0,0x0,0x28900000000,0xb8000000004e2001ce00,0xd400000000001c60000,0x83c00000000000441001,0x202000000002a6cef48,0x0,0x80200104800000000000,0x10200000000,0x4150000021880000,0x3210000001b00088e0,0x621f1a63800000000000]]
def g255D14 (j : Nat) := if j=0 then 0x3860a1018202008ff else 0
def g255H14 := limbs80 #[#[0x24a0000d026c7001c600,0x3a74bd18100c80f00c4a,0x90d0065004264cc8e050,0xc64]]
def g255L : Nat → Packing
  | 8 => (20,6,7,983059,69,10,1123,g255D8)
  | 9 => (230,5,7,6881425,120,14,1396,g255D9)
  | 10 => (488,4,7,7143648,120,15,1384,g255D10)
  | 11 => (430,3,7,2883686,103,15,1255,g255D11)
  | 12 => (169,2,7,589839,68,13,1126,g255D12)
  | 13 => (18,1,7,131073,16,10,1059,g255D13)
  | 14 => (1,0,7,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupShort 7 113 3 8 5 1 g255H9
  | 10 => lookupShort 85 509 6 11 8 1 g255H10
  | 11 => lookupShort 171 1019 7 12 9 1 g255H11
  | 12 => lookupShort 154 839 7 12 9 1 g255H12
  | 13 => lookupShort 60 1249 3 11 8 1 g255H13
  | 14 => lookupShort 5 29 4 8 5 1 g255H14
  | _ => fun _ => none
def g255 : Forest := ⟨255,14,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_0 : block g255 8 0 20=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B8 : block g255 8 0 20=true := g255P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_0 : block g255 9 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_1 : block g255 9 1 62=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_63 : block g255 9 63 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_159 : block g255 9 159 71=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B9 : block g255 9 0 230=true := (@block_merge g255 9 0 63 167 (@block_merge g255 9 0 1 62 g255P9_0 g255P9_1) (@block_merge g255 9 63 96 71 g255P9_63 g255P9_159))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_0 : block g255 10 0 34=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_34 : block g255 10 34 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_130 : block g255 10 130 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_226 : block g255 10 226 65=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_291 : block g255 10 291 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_387 : block g255 10 387 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_483 : block g255 10 483 4=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_487 : block g255 10 487 1=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B10 : block g255 10 0 488=true := (@block_merge g255 10 0 291 197 (@block_merge g255 10 0 130 161 (@block_merge g255 10 0 34 96 g255P10_0 g255P10_34) (@block_merge g255 10 130 96 65 g255P10_130 g255P10_226)) (@block_merge g255 10 291 192 5 (@block_merge g255 10 291 96 96 g255P10_291 g255P10_387) (@block_merge g255 10 483 4 1 g255P10_483 g255P10_487)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_0 : block g255 11 0 17=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_17 : block g255 11 17 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_113 : block g255 11 113 71=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_184 : block g255 11 184 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_280 : block g255 11 280 96=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_376 : block g255 11 376 34=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_410 : block g255 11 410 20=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B11 : block g255 11 0 430=true := (@block_merge g255 11 0 184 246 (@block_merge g255 11 0 17 167 g255P11_0 (@block_merge g255 11 17 96 71 g255P11_17 g255P11_113)) (@block_merge g255 11 184 192 54 (@block_merge g255 11 184 96 96 g255P11_184 g255P11_280) (@block_merge g255 11 376 34 20 g255P11_376 g255P11_410)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_1 : block g255 12 1 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_97 : block g255 12 97 17=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_114 : block g255 12 114 55=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 169=true := (@block_merge g255 12 0 97 72 (@block_merge g255 12 0 1 96 g255P12_0 g255P12_1) (@block_merge g255 12 97 17 55 g255P12_97 g255P12_114))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_0 : block g255 13 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_2 : block g255 13 2 16=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B13 : block g255 13 0 18=true := (@block_merge g255 13 0 2 16 g255P13_0 g255P13_2)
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
theorem g255G : graphValid g255 (boundsBefore K253) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 14 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=14) (i:=0) (before_sound K253 V253) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_59405

open PEqualNP.Outside.L_meta_59405 in
theorem PEqualNP.Outside.L_meta_59405 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
