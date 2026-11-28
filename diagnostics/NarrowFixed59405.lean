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


abbrev Bits := BitVec 85
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 85 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 85 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 85 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 85 → Row) (x : Decor) := x.2 = pairSig r s x.1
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

def asRow (cols : Nat → Bits) (i : Fin 85) : Row :=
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
theorem asRow_bit (cols : Nat → Bits) (i : Fin 85) (j : Fin 9) :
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
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 85) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 85) :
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
    if (rs ||| column d z.2) != BitVec.allOnes 85 then true else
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
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 85) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 85 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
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
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 85) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 85) (hq : chartSamples m q = 0) :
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
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 85) &&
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
def lanePlace (v : Nat) (upper : Nat) := 2^86*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^86 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<86 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<86 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<86 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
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
def fullMarks (r packed : Nat) := ((packed+r) >>> 85) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (86*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^86)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 86*(i+1)-86=86*i := by omega
      have ge : ¬86*(i+1)<86 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 85 = (a==BitVec.allOnes 85) := by
  by_cases h : a=BitVec.allOnes 85
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^85-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^85 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (86*i) =
      (f xs[i]==BitVec.allOnes 85) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^86*u+x+(2^86*v+1)=2^86*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^86 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬86*(i+1)+85<86 := by omega
      have di : 86*(i+1)+85-86=86*i+85 := by omega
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
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 86) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (86*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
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
      apply ih (mask:=mask >>> 86) (i:=i) (by simpa using hi) _ ok.2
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
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 85 then true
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
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 85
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
def g21Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x17,0x5d75d75d75d75d75d75d])),(BitVec.ofNat 85 (word80 [0x14,0x51451451451451451451]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x19,0xe79e79e79e79e79e79e7])),(BitVec.ofNat 85 (word80 [0x9,0x24924924924924924924]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xe,0xbaebaebaebaebaebaeba])),(BitVec.ofNat 85 (word80 [0x2,0x8a28a28a28a28a28a28a]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K21 := extendKnown K5 4 [(21,[]),(37,[84]),(42,[16,50,84]),(69,[100,84]),(81,[66,50,99,83]),(84,[32,16,65,49,99,83]),(133,[116,84,101]),(138,[16,50,116,84,101]),(162,[16,82,50,116,100]),(164,[32,16,81,49,116,100]),(168,[48,16,82,116,100]),(193,[98,50,116,83,84]),(194,[16,98,50,116,83,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) V5 low21 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x5,0xcb972e5cb972e5cb972e])),(BitVec.ofNat 85 (word80 [0x4,0x48912244891224489122]))),((BitVec.ofNat 85 (word80 [0xd,0x5ab56ad5ab56ad5ab56a])),(BitVec.ofNat 85 (word80 [0x5,0x4a952a54a952a54a952a]))),((BitVec.ofNat 85 (word80 [0x17,0x2e5cb972e5cb972e5cb9])),(BitVec.ofNat 85 (word80 [0x11,0x22448912244891224489]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1a,0xf5ebd7af5ebd7af5ebd7])),(BitVec.ofNat 85 (word80 [0xa,0x952a54a952a54a952a54]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K39 := extendKnown K21 5 [(39,[]),(43,[16,50]),(45,[49]),(46,[16,32,48]),(83,[66,50,101]),(86,[32,64,48,101]),(106,[48,97,82,66,65]),(113,[64,81,98,49,32,48]),(116,[64,81,98,48,49,50]),(139,[16,50,117,101]),(141,[49,117,101]),(142,[16,32,48,117,101]),(180,[80,65,114,48,50,99]),(201,[49,98,66,117]),(204,[32,49,96,16,65,117]),(210,[16,64,114,48,50,101,83]),(232,[48,97,82,65,114,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V21 low39 (by decide +kernel)
def g51Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0xf,0x77bbddeef77bbddeef77])),(BitVec.ofNat 85 (word80 [0xd,0x46a351a8d46a351a8d46]))),((BitVec.ofNat 85 (word80 [0x1c,0x8e472391c8e472391c8e])),(BitVec.ofNat 85 (word80 [0xc,0xe673399cce673399cce6]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xb,0x2592c964b2592c964b25])),(BitVec.ofNat 85 (word80 [0x2,0xa150a8542a150a8542a1]))),((BitVec.ofNat 85 (word80 [0x14,0xda6d369b4da6d369b4da])),(BitVec.ofNat 85 (word80 [0x10,0x180c06030180c0603018]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def g53Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1d,0x3d3d3d3d3d3d3d3d3d3d])),(BitVec.ofNat 85 (word80 [0x11,0x31313131313131313131]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x7,0xc7c7c7c7c7c7c7c7c7c7])),(BitVec.ofNat 85 (word80 [0x4,0xc4c4c4c4c4c4c4c4c4c4]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1a,0x5a5a5a5a5a5a5a5a5a5a])),(BitVec.ofNat 85 (word80 [0xa,0xa0a0a0a0a0a0a0a0a0a]))),((BitVec.ofNat 85 (word80 [0xa,0xaaaaaaaaaaaaaaaaaaaa])),(BitVec.ofNat 85 (word80 [0xa,0xa0a0a0a0a0a0a0a0a0a]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def g85Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x12,0xab2ab2ab2ab2ab2ab2ab])),0xa20a20a20a20a20a20a2),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x15,0x53553553553553553553])),(BitVec.ofNat 85 (word80 [0x11,0x11111111111111111111]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x9,0x6c96c96c96c96c96c96c])),0x4c04c04c04c04c04c04c),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xe,0x94e94e94e94e94e94e94])),(BitVec.ofNat 85 (word80 [0xe,0xe00e00e00e00e00e00]))),(0x0,0x0),(0x0,0x0)]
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
theorem g85G : graphValid g85 (boundsBefore K53) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low85 : Lower true (varsX 85) (graphGoal 85) 7 := lower_forest (g:=g85) (i:=0) (hints:=2) (before_sound K53 V53) g85G g85T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K85 := extendKnown K53 7 [(85,[]),(165,[84,118]),(170,[16,50,84,118]),(197,[100,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V85 : Known true K85 := extend_ok (m:=85) V53 low85 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1d,0x88ec47623b11d88ec476])),(BitVec.ofNat 85 (word80 [0x5,0x882c41620b105882c416]))),((BitVec.ofNat 85 (word80 [0x11,0xdf8efc77e3bf1df8efc7])),(BitVec.ofNat 85 (word80 [0x11,0x958cac65632b1958cac6]))),((BitVec.ofNat 85 (word80 [0x16,0x27b13d89ec4f627b13d8])),(BitVec.ofNat 85 (word80 [0x12,0x3901c80e407203901c8]))),((BitVec.ofNat 85 (word80 [0xa,0xfb57dabed5f6afb57dab])),(BitVec.ofNat 85 (word80 [0xa,0x6a53529a94d4a6a53529]))),((BitVec.ofNat 85 (word80 [0xb,0x745ba2dd16e8b745ba2d])),(BitVec.ofNat 85 (word80 [0x8,0x7443a21d10e887443a21]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def g47Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x11,0x6a7e62d4fcc5a9f98b53])),(BitVec.ofNat 85 (word80 [0x19,0xa4f32149e64293cc852]))),((BitVec.ofNat 85 (word80 [0x1b,0xda4361b486c3690d86d])),(BitVec.ofNat 85 (word80 [0x19,0x524f20a49e41493c829]))),((BitVec.ofNat 85 (word80 [0x5,0xa7a8cb4f51969ea32d3d])),0xa5a0c14b41829683052d),((BitVec.ofNat 85 (word80 [0x10,0xb98b21731642e62c85cc])),0xa88b01511602a22c0544),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xe,0xd4579da8af3b515e76a2])),(BitVec.ofNat 85 (word80 [0x6,0x50000ca0001940003280]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g47C : List ColumnInfo := [(1,0,46,0,5),(2,0,45,0,5),(4,0,43,0,5),(8,0,39,0,5),(5,0,42,0,4),(10,0,37,0,4)]
def g47A : List (List Nat) := [[],[49],[16,50],[16,32,48],[32],[32,49],[48,16,33],[48,33]]
def g47D4 := limbs80 #[#[0x9bd89544426d6215110,0x31825f635474]]
def g47D5 := limbs80 #[#[0x7c54443f280885bd4940,0xfea8885f95110beaa221,0xbd4940bfa8a81fb40502,0xcc8d018160c02faa3a07,0x882188201141080d176b,0xc110204810001]]
def g47H5 := limbs80 #[#[0x690000800100000200,0x2800]]
def g47D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x3140cc503]]
def g47H6 := limbs80 #[#[0x84000000000fc7000002,0x2505003140000030800f,0x2935,0x3c67440000281164000,0x2000000c000000c5c000,0x3844]]
def g47D7 (j : Nat) := if j=0 then 0x1605f else 0
def g47H7 := limbs80 #[#[0xba374f00000000e4d30f,0x87b4c4f50030599003c]]
def g47L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g47D4)
  | 5 => (10,2,3,0,0,7,0,g47D5)
  | 6 => (3,1,3,0,0,6,0,g47D6)
  | 7 => (1,0,3,0,0,0,0,g47D7)
  | _ => emptyPacking
def g47I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 13 0 8 2 2 g47H5
  | 6 => lookupWord 4 41 1 10 4 2 g47H6
  | 7 => lookupWord 3 17 2 9 2 3 g47H7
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
def g55Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0xc,0xc3b30ecc3b30ecc3b30e])),(BitVec.ofNat 85 (word80 [0x4,0xc093024c093024c09302]))),((BitVec.ofNat 85 (word80 [0x16,0x2d58b562d58b562d58b5])),(BitVec.ofNat 85 (word80 [0x14,0xa952a54a952a54a952a5]))),((BitVec.ofNat 85 (word80 [0x9,0xb9a6e69b9a6e69b9a6e6])),(BitVec.ofNat 85 (word80 [0x8,0x19206481920648192064]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x10,0x6e41b906e41b906e41b9])),(BitVec.ofNat 85 (word80 [0x10,0x26409902640990264099]))),((BitVec.ofNat 85 (word80 [0x17,0x165c597165c597165c59])),(BitVec.ofNat 85 (word80 [0x3,0x60c183060c183060c18]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := [(0,2,21,32,5),(2,0,53,0,5),(16,0,39,0,5),(1,0,54,0,4),(4,0,51,0,4),(32,2,21,0,4)]
def g55A : List (List Nat) := [[],[32]]
def g55D4 (j : Nat) := if j=0 then 0x57d4d20 else 0
def g55D5 (j : Nat) := if j=0 then 0xc8404fd20 else 0
def g55H5 (j : Nat) := if j=0 then 0x7 else 0
def g55D6 (j : Nat) := if j=0 then 0x232a8bf else 0
def g55H6 (j : Nat) := if j=0 then 0x1 else 0
def g55L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g55D4)
  | 5 => (1,1,3,0,0,0,0,g55D5)
  | 6 => (1,0,3,0,0,0,0,g55D6)
  | _ => emptyPacking
def g55I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g55H5
  | 6 => lookupWord 1 2 0 4 0 0 g55H6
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
def g59Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0xe,0x373dc6e7b8dcf71b9ee3])),(BitVec.ofNat 85 (word80 [0x6,0x2538c4a71894e3129c62]))),((BitVec.ofNat 85 (word80 [0x9,0xe8d93d1b27a364f46c9e])),(BitVec.ofNat 85 (word80 [0x9,0x60692c0d2581a4b03496]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x16,0xc21ad8435b086b610d6c])),(BitVec.ofNat 85 (word80 [0x6,0x8210d0421a0843410868]))),((BitVec.ofNat 85 (word80 [0x1d,0xb383b67076ce0ed9c1db])),(BitVec.ofNat 85 (word80 [0x19,0x92833250664a0cc94199]))),((BitVec.ofNat 85 (word80 [0x13,0xce6619ccc3399867330])),(BitVec.ofNat 85 (word80 [0x10,0x860010c00218004300]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(0,16,42,1,5),(16,0,43,0,5),(1,16,42,0,4),(2,0,57,0,4),(8,0,51,0,4)]
def g59A : List (List Nat) := [[],[49]]
def g59D4 (j : Nat) := if j=0 then 0x5bd4941 else 0
def g59D5 := limbs80 #[#[0x260d140ff41fd41fd21,0x2012]]
def g59H5 (j : Nat) := if j=0 then 0x2 else 0
def g59D6 (j : Nat) := if j=0 then 0x18d09f else 0
def g59H6 := limbs80 #[#[0x200000000,0x1f00000000004000000,0x0,0xd40000000000520]]
def g59L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g59D4)
  | 5 => (3,1,3,0,0,5,0,g59D5)
  | 6 => (1,0,3,0,0,0,0,g59D6)
  | _ => emptyPacking
def g59I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g59H5
  | 6 => lookupWord 1 43 0 7 2 1 g59H6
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
def g87Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1a,0x64d3269934c9a64d3269])),(BitVec.ofNat 85 (word80 [0x12,0x4902481240920490248]))),((BitVec.ofNat 85 (word80 [0x1e,0x1af0d786bc35e1af0d78])),(BitVec.ofNat 85 (word80 [0x1e,0x18f0c7863c31e18f0c78]))),((BitVec.ofNat 85 (word80 [0xc,0x9c64e3271938c9c64e32])),(BitVec.ofNat 85 (word80 [0x8,0x1840c206103081840c20]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x15,0x31a98d4c6a63531a98d4])),(BitVec.ofNat 85 (word80 [0x4,0x21210908484242121090]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x3,0xcb1e58f2c7963cb1e58f])),(BitVec.ofNat 85 (word80 [0x1,0xc20e107083841c20e107]))),(0x0,0x0),(0x0,0x0)]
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
def g103Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x10,0xe1870c3861c30e1870c3])),(BitVec.ofNat 85 (word80 [0x10,0x21810c086043021810c0]))),((BitVec.ofNat 85 (word80 [0xb,0xb95dcaee5772bb95dcae])),(BitVec.ofNat 85 (word80 [0x3,0xa11d08e847423a11d08e]))),((BitVec.ofNat 85 (word80 [0x5,0x872c3961cb0e5872c396])),(BitVec.ofNat 85 (word80 [0x1,0x820c106083041820c106]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1d,0x48ea47523a91d48ea475])),(BitVec.ofNat 85 (word80 [0xc,0x486243121890c4862431]))),((BitVec.ofNat 85 (word80 [0xa,0x7653b29d94eca7653b29])),(BitVec.ofNat 85 (word80 [0x8,0x5442a21510a885442a21]))),(0x0,0x0),(0x0,0x0)]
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
def g107Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1e,0x32f1978cbc65e32f1978])),(BitVec.ofNat 85 (word80 [0x1c,0x10e087043821c10e0870]))),((BitVec.ofNat 85 (word80 [0x14,0xd9a6cd3669b34d9a6cd3])),(BitVec.ofNat 85 (word80 [0x4,0x5122891448a245122891]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x19,0x17c8be45f22f917c8be4])),(BitVec.ofNat 85 (word80 [0x19,0x2c81640b205902c8164]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x7,0xac3d61eb0f587ac3d61e])),(BitVec.ofNat 85 (word80 [0x2,0xac1560ab05582ac1560a]))),((BitVec.ofNat 85 (word80 [0xb,0x4e5a72d3969cb4e5a72d])),(BitVec.ofNat 85 (word80 [0x3,0xe1870c3861c30e1870c]))),(0x0,0x0),(0x0,0x0)]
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
def g117Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x18,0x47e11f847e11f847e11f])),(BitVec.ofNat 85 (word80 [0x10,0x43410d043410d043410d]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x17,0x90de43790de43790de43])),(BitVec.ofNat 85 (word80 [0x3,0x808e023808e023808e02]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x9,0x3924e493924e493924e4])),(BitVec.ofNat 85 (word80 [0x8,0x3020c083020c083020c0]))),((BitVec.ofNat 85 (word80 [0xe,0x7c39f0e7c39f0e7c39f0])),(BitVec.ofNat 85 (word80 [0xc,0x3c30f0c3c30f0c3c30f0]))),((BitVec.ofNat 85 (word80 [0x4,0xae12b84ae12b84ae12b8])),(BitVec.ofNat 85 (word80 [0x4,0xc103040c103040c1030]))),(0x0,0x0),(0x0,0x0)]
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
def g203Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x7,0x54754754754754754754])),(BitVec.ofNat 85 (word80 [0x6,0x44644644644644644644]))),((BitVec.ofNat 85 (word80 [0x1e,0x85e85e85e85e85e85e85])),(BitVec.ofNat 85 (word80 [0xa,0x4a04a04a04a04a04a04]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x7,0xe87e87e87e87e87e87e8])),(BitVec.ofNat 85 (word80 [0x5,0xc85c85c85c85c85c85c8]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x9,0xca9ca9ca9ca9ca9ca9ca])),(BitVec.ofNat 85 (word80 [0x1,0x88188188188188188188]))),((BitVec.ofNat 85 (word80 [0x10,0x3f03f03f03f03f03f03f])),(BitVec.ofNat 85 (word80 [0x10,0x33033033033033033033]))),(0x0,0x0)]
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
def g213Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1,0xf883f107e20fc41f883f])),0xe801d003a007400e801d),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1c,0x197832f065e0cbc19783])),(BitVec.ofNat 85 (word80 [0x18,0x107020e041c083810702]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xf,0x221e443c887910f221e4])),(BitVec.ofNat 85 (word80 [0x7,0xe001c0038007000e0]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x12,0x47a48f491e923d247a48])),0x7800f001e003c007800),((BitVec.ofNat 85 (word80 [0x7,0x844f089e113c227844f0])),(BitVec.ofNat 85 (word80 [0x7,0xe001c0038007000e0]))),(0x0,0x0)]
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
def g227Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x18,0x2f05e0bc1782f05e0bc1])),(BitVec.ofNat 85 (word80 [0x10,0xe01c0380700e01c0380]))),((BitVec.ofNat 85 (word80 [0x14,0x4e89d13a2744e89d13a2])),(BitVec.ofNat 85 (word80 [0x10,0xe01c0380700e01c0380]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xc,0x9592b2564ac9592b2564])),(BitVec.ofNat 85 (word80 [0xc,0x1182304608c118230460]))),((BitVec.ofNat 85 (word80 [0x1f,0x3e07c0f81f03e07c0f8])),(BitVec.ofNat 85 (word80 [0xe,0x1c0380700e01c038070]))),((BitVec.ofNat 85 (word80 [0x3,0xf87f0fe1fc3f87f0fe1f])),(BitVec.ofNat 85 (word80 [0x1,0xe03c0780f01e03c0780f]))),(0x0,0x0)]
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
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x9,0xf929d388d3f253a711a7])),(BitVec.ofNat 85 (word80 [0x1,0x88204108c31040821186]))),((BitVec.ofNat 85 (word80 [0x1b,0x8881247677110248ecee])),(BitVec.ofNat 85 (word80 [0xa,0x8829207255105240e4aa]))),((BitVec.ofNat 85 (word80 [0xc,0x3f1ee067987e3dc0cf30])),(BitVec.ofNat 85 (word80 [0x8,0x30ca027100619404e20]))),((BitVec.ofNat 85 (word80 [0x3,0x1420dadc602841b5b8c])),(BitVec.ofNat 85 (word80 [0x1,0x142058d8202840b1b04]))),((BitVec.ofNat 85 (word80 [0x16,0x401714da2c802e29b459])),(BitVec.ofNat 85 (word80 [0x16,0x405314d02c80a629a059]))),((BitVec.ofNat 85 (word80 [0x14,0xc6e02b11298dc0562253])),(BitVec.ofNat 85 (word80 [0x14,0x64901a0028c920340051]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(16,0,47,0,8),(1,0,62,0,7),(2,0,61,0,7),(4,0,59,0,7),(8,0,55,0,7),(0,2,21,40,6),(0,8,21,34,6),(0,16,42,5,6),(32,0,31,0,6),(1,16,42,4,5),(2,8,21,32,5),(4,16,42,1,5),(10,0,53,0,5),(32,2,21,8,5),(32,8,21,2,5),(5,0,42,0,4),(5,16,42,0,4),(34,0,21,0,4),(34,8,21,0,4)]
def g63A : List (List Nat) := [[],[49],[32],[32,49]]
def g63D5 := limbs80 #[#[0xd935148327d937354520,0x308bd87]]
def g63D6 := limbs80 #[#[0x25ebaec8907695254120,0xfd6e4a8241fa5495048,0x82efb9aa2906bf644c52,0x20bf2e1a8a41afd91514,0x4827ebb6a2906bf64d45,0x950bf6e0a92a1bedc165,0xb0027fb92c1a8f7b7054,0xc632c144943f1c0c4441,0xb142207803c687401e4d,0xa8811004238040307071,0x81e8820306901c1c00,0x201100780402070]]
def g63H6 (j : Nat) := if j=0 then 0x317 else 0
def g63D7 := limbs80 #[#[0xf55350cf55150afd9120,0x59351b7d8d51af59350c,0x9520fe54120bfd8910af,0x950dfd4950df54950bf5,0x51bf58b50ef55150bfd8,0xff54520ff4c520bf583,0xff58950ff54950ffd452,0x881198520a400ffd8950,0xdec6f1855712c40cda2a,0x711bf6e2aae829662281,0xc83b10d202e4c50c3c11,0x843601a2c11a2c31a402,0x8234595931c210246c7,0xb0101a345c02080a1b26,0x1a38e1b811c114305080,0x60a101101878e1307023,0x42071c34806386900f00,0x450600c0a2a107925608,0x141808078e920c022145,0x82012020160104031215]]
def g63H7 := limbs80 #[#[0xc00000000a400163d0b1,0x706f5f14b6700830186,0x54120008b8b316808000,0x588004040049a0004e7]]
def g63D8 := limbs80 #[#[0xf50fea87f483fa21bd54,0x685400ffa8ff547fa63f,0x2238d4069c439c8c0481,0x489020308a90180d1e40,0x92388e04d80720614182,0xa30a180c3460ce060345,0x12a48022071238458121,0x8e]]
def g63H8 := limbs80 #[#[0x3120,0x0,0x1848000000000000000,0xc3800d2200000188d040,0x485420000,0xb160000000000000189,0x1080000,0x1424ce000000000000,0x60700050000158983000,0x38000000000000000100,0x1904005300000036,0x50c836a5513001030000,0x19300000000000000000,0x8a000000002c7c8a00]]
def g63D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g63H9 := limbs80 #[#[0x4bac600003,0x0,0xd400000000000000000,0x10200000000,0x1e900000008f0000,0xa20000598000000,0xd98000000,0x144000008e450000000,0x2200000018000000,0x0,0x0,0x0,0x0,0xf2000000000000000]]
def g63L : Nat → Packing
  | 5 => (2,4,5,0,0,3,0,g63D5)
  | 6 => (14,3,5,0,0,9,0,g63D6)
  | 7 => (21,2,5,0,0,10,0,g63D7)
  | 8 => (8,1,5,0,0,9,0,g63D8)
  | 9 => (1,0,5,0,0,0,0,g63D9)
  | _ => emptyPacking
def g63I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 5 1 0 g63H6
  | 7 => lookupWord 5 31 3 10 4 2 g63H7
  | 8 => lookupWord 7 107 2 11 5 2 g63H8
  | 9 => lookupWord 3 127 1 9 3 2 g63H9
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
def g95Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1c,0xd43ce003dcd43ce003dc])),(BitVec.ofNat 85 (word80 [0x8,0x10a46001c810a46001c8]))),((BitVec.ofNat 85 (word80 [0x3,0x7e666faa307e666faa3])),(BitVec.ofNat 85 (word80 [0x1,0x7e624ea8107e624ea81]))),((BitVec.ofNat 85 (word80 [0xc,0xf450387c0cf450387c0c])),(BitVec.ofNat 85 (word80 [0x4,0x5101078040510107804]))),((BitVec.ofNat 85 (word80 [0x13,0x1811de55d31811de55d3])),(BitVec.ofNat 85 (word80 [0x12,0x1811da15521811da1552]))),(0x8458fa24008458fa240,0x438e820000438e8200),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x10,0x2bab118d302bab118d30])),(BitVec.ofNat 85 (word80 [0x10,0xa808010430a808010430]))),(0x0,0x0),(0x0,0x0)]
def g95C : List ColumnInfo := [(0,8,85,2,8),(8,0,87,0,8),(1,0,94,0,7),(2,8,85,0,7),(4,0,91,0,7),(16,0,79,0,7),(64,0,31,0,6),(5,0,90,0,4),(17,0,78,0,4),(20,0,75,0,4)]
def g95A : List (List Nat) := [[],[66],[32],[32,64],[64,32],[64]]
def g95D4 (j : Nat) := if j=0 then 0x1a2b6460b5454120 else 0
def g95D5 := limbs80 #[#[0x50940483aa5954250120,0x483ca5515250120eab65,0x5915254120d697554940,0x54120e6b64549504839a,0xb6982d51504835add152,0x5d9544838ed935454120,0x4832ed9170d51208fb80,0x1d37059520a3d85d9354,0x8d01d345ca0d141c032e,0x8080002836294c]]
def g95H5 (j : Nat) := if j=0 then 0xe16 else 0
def g95D6 := limbs80 #[#[0x3b4a92a0907a94250120,0xfd2a4a02412fdd16548,0x837db2a80906f9655012,0x20fd6e4a8241fa549504,0x483bdaa2a09077954541,0x120df6c8a8241be59150,0x44833eb2aa8905fb7454,0x51209feecaa2413f5d95,0x544835fb26a8905f970d,0x591209faedaa2419f597,0x1654827ebaec8904ff75,0x59520b7ee8b2a417edc,0xd1654835e3a2ca906fb7,0x70995209fee8b2a41afd,0x5d3654827ebb4ca905f9,0xb7054950bf6e0a92a13f,0xfd93525433fb22a4a877,0xbf7458950afae9a92a19,0x3fdd162d427eba6c4a85,0x78a8431e4d85f258a401,0x5610fb7aba1b6d564309,0x75a2b74ea0cee5d288dc,0xee46ef5da1cde3b037bb,0x8178f049085f3f6ba9c,0x82141100f1e010649ce1,0x810000808205c7806102,0x80101c4080141c80801,0x400e0e2043820700400a,0x8604002005041020050,0x35040000a8]]
def g95H6 := limbs80 #[#[0x6200032492902e13f0,0x20c9094c0000,0x542000727d1784c00000,0x8bc022c00185fd330921,0xd8800a2800000405d672,0x3827220000000065461d,0x20f83000746e0654]]
def g95D7 := limbs80 #[#[0xf59120fe54120fe50120,0xd9520bf59520bfd9120b,0x8950dfd4950df54950bf,0x120ff55120bf58b50bfd,0x20ff59520ff59120ffd5,0xff58950ff54950ff995,0x90ba2585a0c000ffd895,0xc9ce691865a144481023,0xb1c159079aa528ba107,0x648b3242c461f3906207,0x3186c55cc7149207c465,0x522105c731c4c4792217,0x54d62cc51e2cd41851b3,0x51c6185887105506cc4c,0x88710920789516245019,0xf1c065221624501c4195,0x60940c75540]]
def g95H7 := limbs80 #[#[0xa008,0x0,0x0,0x0,0x345000000,0x50821f00,0x0,0x1c8b00041140000000,0x0,0x0,0x30000000000000000000,0x73151130054c,0x0,0x0,0x68200000000000,0xe1a0000000000,0x0,0x1246000000000000,0x0,0x4b1204400000000000,0xd0200000000000,0x1c480000000000,0xc0000004418000000000,0x588,0xc38000000000000000,0x5b4000000000000,0x7604200076998198860,0x4,0x4500000000,0x0,0x0,0x0],#[0x66d25800000000028440,0xb,0x0,0x0,0x2110000000000,0x0,0x0,0x28400000000039480000,0x1,0x0,0xa100000000000000000,0x0,0x0,0x1900000000,0x1c9a0000,0x0,0x184c0000000000000000,0x0,0x28c2000000000000000,0x11000,0x0,0x850000,0x0,0x70b0001824000000,0x0,0x2c8000000000000000,0x0,0xb01d8940000000,0x0,0x0,0x767827c000000000000,0xf000000000],#[0x0,0x349200000000000000,0x0,0x0,0x6014001b0a000,0x0,0x120f0000000001e1500,0x0,0x4900009048000001a170,0x6980000003,0x1a4c,0x0,0xd48000000000,0x106c00000000000,0x2c0200000000000000,0x70500000000000000,0x0,0x60e0000000000000000,0x0,0x40b00,0x0,0x0,0x14000000000000,0x0,0x5030000000000000,0x0,0x180e00000000,0x282600000000000000,0x60a0,0x0,0x9068001112000000,0x0],#[0x69c000000003000000]]
def g95D8 := limbs80 #[#[0xc79aa407fd43faa1fd20,0x98d13568298d131ea414,0x1ad046]]
def g95H8 := limbs80 #[#[0x3000f40000050a002e62,0x90854120968700020,0x470bb6bc31000a28b11,0x7006a2fd2900cf10000d,0x60a805c6a000f4,0x50110220f000827f21,0x6030107e24000b0d0000,0x60e000b0072]]
def g95D9 (j : Nat) := if j=0 then 0x1542317f else 0
def g95H9 := limbs80 #[#[0x92000000000000040000,0x54000000352,0x82000000098880,0x6003c400000000000000,0x7]]
def g95L : Nat → Packing
  | 4 => (1,5,4,0,0,0,0,g95D4)
  | 5 => (13,4,4,0,0,7,0,g95D5)
  | 6 => (39,3,4,0,0,9,0,g95D6)
  | 7 => (18,2,4,0,0,10,0,g95D7)
  | 8 => (3,1,4,0,0,7,0,g95D8)
  | 9 => (1,0,4,0,0,0,0,g95D9)
  | _ => emptyPacking
def g95I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 6 0 2 g95H5
  | 6 => lookupWord 7 47 4 11 4 3 g95H6
  | 7 => lookupWord 18 599 1 13 6 3 g95H7
  | 8 => lookupWord 8 47 5 12 5 3 g95H8
  | 9 => lookupWord 2 37 0 9 2 3 g95H9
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
def g111Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1c,0xc42f310bcc42f310bcc4])),(BitVec.ofNat 85 (word80 [0x14,0x402d100b4402d100b440]))),((BitVec.ofNat 85 (word80 [0x17,0xc24df0937c24df0937c2])),(BitVec.ofNat 85 (word80 [0x16,0xc045b0116c045b0116c0]))),((BitVec.ofNat 85 (word80 [0x6,0x8b51a2d468b51a2d468b])),(BitVec.ofNat 85 (word80 [0x2,0x8a40a29028a40a29028a]))),((BitVec.ofNat 85 (word80 [0x10,0x3fcc0ff303fcc0ff303f])),0x1f0807c201f0807c201f),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xb,0x30b2cc2cb30b2cc2cb30])),(BitVec.ofNat 85 (word80 [0x9,0x20924824920924824920]))),((BitVec.ofNat 85 (word80 [0x9,0x5d82576095d82576095d])),(BitVec.ofNat 85 (word80 [0x9,0x15824560915824560915]))),(0x0,0x0),(0x0,0x0)]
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
def g119Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1,0x8bc862f218bc862f218b])),(BitVec.ofNat 85 (word80 [0x1,0x38040e01038040e0103]))),((BitVec.ofNat 85 (word80 [0x1d,0x300f4c03d300f4c03d30])),(BitVec.ofNat 85 (word80 [0x15,0x100d44035100d4403510]))),((BitVec.ofNat 85 (word80 [0x12,0x1934864d21934864d219])),0x1830060c01830060c018),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1c,0xd48f3523cd48f3523cd4])),(BitVec.ofNat 85 (word80 [0x1c,0x840f2103c840f2103c84]))),((BitVec.ofNat 85 (word80 [0xe,0xc663b198ec663b198ec6])),(BitVec.ofNat 85 (word80 [0xa,0xc442b110ac442b110ac4]))),((BitVec.ofNat 85 (word80 [0x3,0x6450d91436450d914364])),(BitVec.ofNat 85 (word80 [0x2,0x60409810260409810260]))),(0x0,0x0),(0x0,0x0)]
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
def g123Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x8,0xa2d48a2d48a2d48a2d48])),0xa2500a2500a2500a2500),((BitVec.ofNat 85 (word80 [0x12,0xac9b2ac9b2ac9b2ac9b2])),(BitVec.ofNat 85 (word80 [0x10,0x8c9308c9308c9308c930]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x16,0xa5656a5656a5656a5656])),(BitVec.ofNat 85 (word80 [0x6,0x20646206462064620646]))),((BitVec.ofNat 85 (word80 [0xb,0x54b2b54b2b54b2b54b2b])),(BitVec.ofNat 85 (word80 [0xb,0x1482b1482b1482b1482b]))),((BitVec.ofNat 85 (word80 [0xc,0x530ac530ac530ac530ac])),(BitVec.ofNat 85 (word80 [0x8,0x51088510885108851088]))),((BitVec.ofNat 85 (word80 [0x5,0x596c5596c5596c5596c5])),(BitVec.ofNat 85 (word80 [0x4,0x412c4412c4412c4412c4]))),(0x0,0x0),(0x0,0x0)]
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
def g125Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x5,0x92f8909872c97c484c39])),0x80480088304024004418),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x2,0x4d5164656126a8b232b0])),0x481040414024082020a0),((BitVec.ofNat 85 (word80 [0x18,0x28664e9e5c1433274f2e])),(BitVec.ofNat 85 (word80 [0x10,0x28664c9c581433264e2c]))),((BitVec.ofNat 85 (word80 [0x7,0x2a2e234493951711a249])),(BitVec.ofNat 85 (word80 [0x4,0x23a423040211d2118201]))),((BitVec.ofNat 85 (word80 [0x18,0x3781bba38c1bc0ddd1c6])),(BitVec.ofNat 85 (word80 [0x8,0x1781b322840bc0d99142]))),(0xc0065d3a8060032e9d40,0x39c32800001ce1940),(0x0,0x0),(0x0,0x0)]
def g125C : List ColumnInfo := [(0,8,85,32,8),(8,0,117,0,8),(1,0,124,0,7),(4,0,121,0,7),(16,0,109,0,7),(32,8,85,0,7),(64,0,61,0,7),(80,0,45,0,5),(17,0,108,0,4),(20,0,105,0,4),(65,0,60,0,4),(68,0,57,0,4)]
def g125A : List (List Nat) := [[],[100],[32],[32,100]]
def g125D5 := limbs80 #[#[0x4c530443b4595314c110,0x443745d5314c110ed365,0x54d514c110dd3754c530,0x54d10e596554d30443d4,0xc5f731d56344237e0d76,0x4c5504c3d45453154130,0xc039654f6154130b5985,0x800549d2213c5c80d0c0,0x20210080060]]
def g125D6 := limbs80 #[#[0x23fbaac6887d1314c110,0xfe2a298221d654d504c,0x43edb1a60887d9534c11,0x10df6ca98221be595304,0x442fdbaa60885f9754c1,0xd109faeca9a21b758d53,0x34436fb1ac6884fe7654,0x8d10cf8eab1a215fdd56,0x634427fbaac68867f755,0x54130fb262a82613f5d7,0x5314c36eb2a62986fb61,0x358530ebaa6a8a61b7d9,0x4f614c2bfbaac2985df7,0x71595309faebb0a61b75,0xe3d148027eb8eca984ff,0x980b353265187f391b0b,0xcd65f228e43e12ee70b1,0xcae230575b7d8aab489d,0xd4389c7805c4223eb085,0x8350108082040100f105,0xc003500800c00c0e3041,0x800360400c0818b8f00,0x100302000044034c106,0x1983c]]
def g125H6 := limbs80 #[#[0x392769d0800e04003380,0x62d6c75564518c007128,0x2003d20024046a880010,0x14ad59a]]
def g125D7 := limbs80 #[#[0xfd8d10bf58d10fe4c110,0xd8530f74c530fe54130b,0x9530bf59530f754d30bf,0xd10ff58d10ff54d10bfd,0x30ff58530ff54530ffd8,0x378b42105a0a800ff595,0x811f27399e5d150480fc,0x68e2d472310b55231a22,0x5a41d4c768a3d4624850,0x42481354e218a2310b5,0x11f51c8c758871464f52,0x887196c73d4814a2220f,0x852485a2c70507503860,0x324859310b2020d4c708,0x2881c]]
def g125H7 := limbs80 #[#[0x40008e8e4aa340846140,0x5000719b146030d60725,0xe99b3b8a40744b1d000c,0x800437f9122000000436,0xc8ccc2005834b2d39e4b,0x2a89a0c00f00021953c0,0x341b85f6b670020004,0x3c8001c3ad2091404,0xd5820b59c9d9200000]]
def g125D8 := limbs80 #[#[0x469a9007f54ffa61fd10,0x38d145a6415478da8315,0x49c655]]
def g125H8 := limbs80 #[#[0x9d805c46d2c5b4100a2c,0x72209504049408700186,0x5380000966a0c00d69ca,0xc6c304820d0332790000,0x12c00]]
def g125D9 (j : Nat) := if j=0 then 0x1643251bf else 0
def g125H9 := limbs80 #[#[0x72000000d07900850091,0xd]]
def g125L : Nat → Packing
  | 5 => (11,4,4,0,0,7,0,g125D5)
  | 6 => (30,3,4,0,0,9,0,g125D6)
  | 7 => (15,2,4,0,0,10,0,g125D7)
  | 8 => (3,1,4,0,0,7,0,g125D8)
  | 9 => (1,0,4,0,0,0,0,g125D9)
  | _ => emptyPacking
def g125I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 4 29 4 10 4 2 g125H6
  | 7 => lookupWord 11 59 6 11 5 2 g125H7
  | 8 => lookupWord 6 31 5 10 4 2 g125H8
  | 9 => lookupWord 1 11 0 8 2 2 g125H9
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
def g175Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x8,0xf1e46078dc23c79181e3])),(BitVec.ofNat 85 (word80 [0x9,0x355440584424d5510161]))),((BitVec.ofNat 85 (word80 [0x11,0x160a127c6ec4582849f1])),(BitVec.ofNat 85 (word80 [0x19,0x358a006c4264d62801b1]))),((BitVec.ofNat 85 (word80 [0x12,0x608d3d280f498234f4a0])),(BitVec.ofNat 85 (word80 [0x16,0x40883c200b590220f080]))),((BitVec.ofNat 85 (word80 [0x14,0x1854fc9400d06153f250])),(BitVec.ofNat 85 (word80 [0x6,0x48547c1000992151f040]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x7,0x83194883f01e0c65220f])),0x201008280000804020a),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x8,0xc6287430320318a1d0c])),0x80208301000200820c04),(0x0,0x0)]
def g175C : List ColumnInfo := [(1,0,174,0,8),(2,0,173,0,8),(4,0,171,0,8),(8,0,167,0,8),(32,0,143,0,8),(128,0,47,0,8),(5,0,170,0,7),(10,0,165,0,7),(3,0,172,0,5),(6,0,169,0,5),(33,0,142,0,5),(34,0,141,0,5),(129,0,46,0,5),(130,0,45,0,5)]
def g175A : List (List Nat) := [[],[117],[49],[49,117],[16,50],[16,50,117],[16,32,48],[16,32,48,117],[32],[32,117],[32,49],[32,49,117],[48,16,33],[48,16,33,117],[48,33],[48,33,117]]
def g175D4 := limbs80 #[#[0x10b88688965515150110,0x110aa86888660554501,0x2058c0aa468c86605545,0xb983b98]]
def g175D5 := limbs80 #[#[0xa0221e30965515150110,0x8155140443c672caa2a2,0x54c910caa280886ac219,0xa221699932195450110b,0x65c1544429d3243b2e0a,0xd4c0ecb82a88853664c7,0x22187b85e01765511087,0x5d95444319f07c12ecaa,0xc930f3b2a88860fe1784,0x818f1816037655110877,0xc154502e3726c0aa8a82,0x9b03b82caa04e6e4d81d,0x12db9360770595408edc,0x96550319f07b92e2b2a8,0xee4b0ac0aa533e4d81dc,0x53627211b0c0600c67c1,0x3847e7869635d57514b4,0x56408005cc10009f999,0x81000c202000000001b2,0x69]]
def g175H5 := limbs80 #[#[0x38400fa9c64234bb7cb8,0xc000]]
def g175D6 := limbs80 #[#[0x55140443cc5515150110,0x5023be097655110e3965,0xe0d71d8154e3954d8550,0x50110fb1815514044237,0xeb88655140443ce59554,0x59540443aee195450110,0x443aee116550110bbb84,0xe097550110bf3815d540,0x50110afb865d540442fa,0xdeb825d5404437ce0575,0x5c1544433ee197550110,0x4433e1d97055110df171,0xe156455110e3d6559154,0x55110aed821d9544438f,0xaef825d9544423fa1c76,0x5d954442afe117655110,0x4427be0976551109fb80,0xe097655110cfb805d954,0x55110cbf845d9544433b,0x8fd879d954442af61276,0xdd9544427e6037655110,0x442afe116559110cf980,0xe097559110afb805d564,0x54140f395458550502bb,0xf398155150502dee1561,0x5c151503cee055454140,0x503cee015454540f3954,0xe097654540af7815d951,0x54540adf835d951502bb,0xaf5819d9515029fe1576,0x551615029f6167654540,0x502bbe096558540d3f75],#[0x6077055140c7f7559561,0x55140bbb805c554502ee,0xdeb72dc165502e7e0d71,0xdc9655027e6077059540,0x502be6077059540deb80,0xe017159540eeb72dc165,0x59540cef725c565502be,0xadf835c565502bbe0971,0xdc9655033bdcb7159540,0x5033b6077259540eeb80,0xdc96158154cef81dc965,0xd8154cef72d85605533b,0x9df835c760552be60361,0x5c760552b7e0d71d8154,0x70900d419017000cdf83,0x28244450871001d43305,0x374690bf1682a45109b1,0x48f117220424830f71d0,0xd1532985049d13325048,0xa3328614bf16b2d0584a,0x3a0724e11bf3786d4d71,0x804fd1f33d8794f11d7,0x35212374608850d20b41,0x3f27b4e89c5352574a89,0xd0a08a7c61697528a25,0x2adc4003430231b9e506,0xc2dcd003e5f2d00f1834,0x80400404110020c14080,0x84b842c604041e10400,0x2b22009cec884804c601,0x353878030b0a050c5450,0x2099810000104075010],#[0x8112040c0820404001e7,0x42c2054284000010005c,0x427185840dcc342c3080,0x100040000010404303,0xc10b04001002c1420004,0x60532c8c8302281c5042,0x10826cc2660631ca283a,0x305312ac8c840398102b,0x3934020a32080b30407,0xc1]]
def g175H6 := limbs80 #[#[0x44300200000000000010,0x406800000000,0x5c27c40000000000000,0x0,0x0,0x0,0x0,0x451000000000,0x0,0x0,0x182800000000000,0x880000,0x28780000,0x0,0x60000000000000007800,0x741000003f0,0x791c03000000000000,0x407000000697501a520,0x18580014580000000000,0x1000000000000788800,0x40000000006098000001,0x48480000028518950,0x680800000]]
def g175D7 := limbs80 #[#[0x277b92caa07395454140,0xf72a8a0221fc5454044,0x437db2a80886f9655011,0x10bf6eaa02217e5d5404,0x4427ebb2a8886bd64551,0x1109feeab22213fdd954,0x15037db0aa0a04fd75d9,0x8540d7aa9b0a81cf5515,0x65503ddb82a8a04fd75d,0x59540bdee4b2a817edc1,0x9655027fb8acaa06fb70,0x2581549fae3b2a81bbdc,0x95404427eb8ec0aa5ef7,0x7055110ff2eaa0221fe5,0x1d954443deb22a8887f9,0xd7655110dfaecaa221bf,0xfdd9544437f3b2a8885f,0xfd6559110bfeecaa221b,0xbf5d564442ffbaac8886,0x7f96154140dfeeab2221,0x1bf5d951503fcb82a2a0,0x7bd5458540dfceca8a8,0x817fdd5615037eb2ac2a,0xa07bf7155140f7ae2aa2,0xa817fdc565503fdb82ca,0xaa06fd7159540fdee4b2,0x2a9fed81605537fb8ac,0xc0aa6ff6158154dfac2b,0xb02a9fbdc960552ffb8a,0xec0aa5fd71d8154dfec3,0x52001bfdc7605537eb8,0xd62842241c4156104096],#[0xa48a4383f43be37a3362,0x6586225d05a857253c4e,0x9685280e7ca74e71869c,0x4a129f89d098c92c8e88,0xb8cb48b04acea98a70a6,0xf8cb4c7ec48c04bf8bc2,0xe3ce14dded9ad72d3cc,0x18fb8f90f3eefaec4e8,0x93be01050c49de30b041,0x6ce28d1421ad44f187ab,0xd1821ae78d5071029ac,0xd6a46ce30a6b9e354103,0x7cd54610d63671428c14,0xf35512ad4cf984162056,0xb533e610254cf983a99,0xaa41a2abe618646aadc5,0x60c566ae18dccd6b8a14,0xe673e35650a293055452,0x32c0455c999b88305260,0x908ccdc50757273e3325,0x995bd61264a65cf8e5a1,0x4518c85611068c28204c,0xa830b1422a8832a32158,0x90422a234422344170e0,0xa040080b8705416a024c,0x86a23364d431629a8654,0xc6081a18b10545082c50,0x48862c41514200291a20,0x882d9a01a20b10d43645,0x102b1086261418440c62,0x26662133ccc439928955,0x2201b3a4448083325214],#[0x25642540519905311045,0x84345e426c680c448053,0x1882cd8]]
def g175H7 := limbs80 #[#[0xf0c40860101c5543003,0x460001840410469011,0x682800001900018c01,0x3801b037000000000,0xeb06400014096a360438,0x17612a00002000000203,0x6815820280590,0xd614aa1088058000a04a,0xa2d928e03b0a2b886b83,0x3cc840000103ea4d30,0xf027040c650400002286,0x303c3022a0a7555702,0x622000000000000a2180,0x656da0e000068478302,0x8010000000,0x344c3020450c00000,0xbf060e0b00004806306c,0x12aa7d02c82,0x20fc0001034c08308800,0xc13d0288000581ad433,0x40800010280000000000,0x2510c01c4,0xd03ce2cc0006819048c,0x150000706a0000000000,0x8033008323c713a00038,0x400a0000c0488483081,0xba80100000000000000,0x843e01080000000a8480,0x10000d8da14280000000,0xa23000000024d2828,0x4884000602d0001e0900,0x9246a00020a200000001],#[0x9e8000700500e4411f04,0xe10c0000000a28008698,0xc9076000000038b40000,0x3127942b886d044d01,0x2009c142140e00000,0x904c602800000002264,0x8600000000a038019800,0x340c1d8871221e1140,0x5f08c0000000601b0089,0x5a80002106000150b812,0x64ead,0x3d0100000f5b1a893030,0x4448000001d610,0x4a1c5220000000000000,0x1022b1016210e04f,0x811000]]
def g175D8 := limbs80 #[#[0xfd9110bf59110fe50110,0x55140bfd8540fe54140b,0x8154bfd9540bf59540ef,0x540ff59110ff55110bfd,0x54ff59540ff58540ff54,0x85a0a800ffd8154ff581,0x17454132450ea318a81f,0x355069c694a227e1ce69,0x798814b288d549e61ca2,0x99728430add590618552,0xa564de61842b7566145,0x7985925dd6115de62843,0x98650bd4a9e620721552,0x862c8d665ca18d295917,0xc2b3c659161e4cf13262,0x33c6591614]]
def g175H8 := limbs80 #[#[0xd654180b146017102001,0x9338d1480451404c32,0xe880630cc000081d8000,0xd3a2821c2de82a50,0x52a00005510c11c11,0x82c203012c98450000,0x8a03341c35bd506b0780,0xe06bc019334000f0d3d3,0x22102892d0c5d000281b,0x75c39a0630150cc10055,0x7023b011400d5a5c8770,0x81400000007265032413,0x1dbf8bdf0098200001,0x840228170470000d20c0,0xd2b0000704c8bc0002cb,0x2104367043d45000002f,0xc292f7ce2c43450d419b,0x796b42d640ab0e3831e5,0xc0b0c8ac0f5c25d22,0x3ea2fa0070000c090000,0x60218000000381f01200,0x403ad6ae28803c000242,0x9176ae00e0af4089c0d,0x385a4cbc000402c0003,0xc0adb272c2b223682700,0x9554c3c51a05a09f30d,0xcdc0812c31183b826e,0xf70d746810a549762ec0,0x32e488ea23f02e756bc0,0xb40fc2d]]
def g175D9 := limbs80 #[#[0x30bf3e07f553fa81fd10,0x5bd8822aa4b98545687]]
def g175H9 := limbs80 #[#[0x85000004810085900e25,0x390555050b5c5d8f000f,0xee2c10184851a56930,0x88b04000fa9000346000,0x255b0d711000000d0fb,0x21000c2bfced0964510,0x15f0c000310f2400098e,0xd06f0a9d50000000c87,0xa4f00000000000000000,0x40b0269500000054ea08,0x60000072cfcc60000005,0xb29e12f2000068]]
def g175D10 (j : Nat) := if j=0 then 0x547613f else 0
def g175H10 := limbs80 #[#[0x35f60000000000000,0x194000000060400,0x7200000000003b100000,0x840051402,0x7541100000,0xf0000000000000000000,0x2e8]]
def g175L : Nat → Packing
  | 4 => (3,6,4,0,0,5,0,g175D4)
  | 5 => (20,5,4,0,0,8,0,g175D5)
  | 6 => (74,4,4,0,0,11,0,g175D6)
  | 7 => (63,3,4,0,0,12,0,g175D7)
  | 8 => (16,2,4,0,0,10,0,g175D8)
  | 9 => (3,1,4,0,0,6,0,g175D9)
  | 10 => (1,0,4,0,0,0,0,g175D10)
  | _ => emptyPacking
def g175I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 11 3 9 2 3 g175H5
  | 6 => lookupWord 7 149 1 12 5 3 g175H6
  | 7 => lookupWord 36 239 6 15 7 4 g175H7
  | 8 => lookupWord 32 157 6 14 6 4 g175H8
  | 9 => lookupWord 12 73 5 12 4 4 g175H9
  | 10 => lookupWord 3 53 0 10 2 4 g175H10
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
def g183Y : Array (Bits × Bits) := #[(0xfec03ad007f601d6803f,0xea80080007540040003a),((BitVec.ofNat 85 (word80 [0x15,0x91800dacac8c006d6564])),(BitVec.ofNat 85 (word80 [0x10,0x91800dac848c006d6424]))),((BitVec.ofNat 85 (word80 [0x12,0x182ec86e90c176437486])),(BitVec.ofNat 85 (word80 [0x10,0x100c0064808060032404]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1e,0x244af589f12257ac4f89])),(BitVec.ofNat 85 (word80 [0xe,0x442f589702217ac4b81]))),((BitVec.ofNat 85 (word80 [0xc,0x449703076224b8183b11])),(BitVec.ofNat 85 (word80 [0xc,0x4125202602092901301]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xb,0x837104315c1b88218ae0])),(BitVec.ofNat 85 (word80 [0x3,0x61a01118030d0088c0]))),(0x0,0x0)]
def g183C : List ColumnInfo := [(2,0,181,0,8),(16,0,167,0,8),(1,0,182,0,7),(4,0,179,0,7),(32,0,151,0,7),(128,0,55,0,7),(0,2,21,160,6),(0,16,162,5,6),(1,16,162,4,5),(3,0,180,0,5),(32,2,21,128,5),(128,2,21,32,5),(5,0,162,0,4),(5,16,162,0,4),(33,0,150,0,4),(36,0,147,0,4),(129,0,54,0,4),(132,0,51,0,4),(160,0,21,0,4),(160,2,21,0,4)]
def g183A : List (List Nat) := [[],[117],[32],[32,117],[80,65,114],[80,65,114,32],[112,65,82,32],[112,65,82]]
def g183D4 (j : Nat) := if j=0 then 0x10d597e0554d8d20 else 0
def g183D5 := limbs80 #[#[0x50940483aa5954250120,0x4836add54250120da975,0xe0554d8d20f295454940,0xd8d20c9d7455363482b5,0x8df855d3634823761d54,0xdb271e03ca5494254140,0x818500c20683bf4e3bb5,0x7229101c2]]
def g183H5 (j : Nat) := if j=0 then 0x9 else 0
def g183D6 := limbs80 #[#[0x3d8a1280887914350110,0xf5284a0241bcd894044,0x83f8b9280884dd74d8d2,0x20f72a8a0241fa549404,0x482fcbaa80906f965501,0x120dbaa9b1a417edd540,0x5027fbaac8904fd7655,0x8940df6c4a8281ee5095,0x89e381486816004fd75d,0xb096ea44aa28fe743496,0x4c30e0d130c4c342d466,0xf0993805e10a0d0c2434,0x8083a28343610d081f0,0xe280c28a0308103420a,0x701081c1804004076460,0x180020d044c3420]]
def g183H6 := limbs80 #[#[0x80,0x408000000000,0x80000000000000000000,0x41,0x2838000000000000,0x25400000000000000000,0x0,0x0,0x445a14000000000000,0x1c0000000644000,0x30800000000,0x1908000000000000000,0x0,0xb8400000000000000,0x1020000000000000000,0x0,0x980000000000,0x600082000000000,0xd840000000000]]
def g183D7 := limbs80 #[#[0xdd8910bd58910fc50110,0x50910b7d8d20f550d10b,0x4140bf59120fe50120fd,0x940ff55120bfd8940fe5,0x3692c5200ff58940ff54,0xece55faab25773156281,0x4470858a10702c78498b,0x61f0421898d0b0931234,0x8ec22920d146930b2e48,0xb0931878e48170e01a3,0x218505c38070d1480ec0,0x131a20a1092141430101,0xf1c84688447]]
def g183H7 := limbs80 #[#[0x3e0ea54700a102003,0xcbcc2800000000372400,0x211de19c90000001c07,0x399c30582ec340000000,0x48ac17e0543989c02400,0x1823a2a8b840043d031,0x713a62c0080025240000,0x1819ca33a122,0x3da2c1e81040c000,0x440a200000]]
def g183D8 := limbs80 #[#[0xc6a8a807f503fa41f510,0x70a592180d1890230a14,0x3a58c40a180]]
def g183H8 := limbs80 #[#[0x2000003a3286e990be68,0x6cc1c050000002940008,0x44800000015c21960,0xde400052780000000000,0x16592140c45d0c42bc5,0xc0802002a38000000000,0x2d3000001925840]]
def g183D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g183H9 := limbs80 #[#[0xe30000000000000000,0x1c4,0x0,0x1d0d1000000000000,0x880003dc000000000ca0,0x785a07]]
def g183L : Nat → Packing
  | 4 => (1,5,5,0,0,0,0,g183D4)
  | 5 => (9,4,5,0,0,7,0,g183D5)
  | 6 => (17,3,5,0,0,9,0,g183D6)
  | 7 => (13,2,5,0,0,9,0,g183D7)
  | 8 => (3,1,5,0,0,7,0,g183D8)
  | 9 => (1,0,5,0,0,0,0,g183D9)
  | _ => emptyPacking
def g183I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g183H5
  | 6 => lookupWord 4 137 2 11 4 3 g183H6
  | 7 => lookupWord 9 59 6 12 5 3 g183H7
  | 8 => lookupWord 7 47 3 11 4 3 g183H8
  | 9 => lookupWord 2 53 0 9 2 3 g183H9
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
def g207Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0xa,0x6638e50331c728198e3])),(BitVec.ofNat 85 (word80 [0x8,0x846286442314322118a1]))),((BitVec.ofNat 85 (word80 [0x15,0xd07d26ae83e935741f49])),(BitVec.ofNat 85 (word80 [0x15,0xc03906ae01c835700e41]))),((BitVec.ofNat 85 (word80 [0x8,0x4a9d934254ec9a12a764])),(BitVec.ofNat 85 (word80 [0x1,0x421d100a10e880508744]))),((BitVec.ofNat 85 (word80 [0x1a,0x36ee50d1b772868dbb94])),(BitVec.ofNat 85 (word80 [0xa,0x36c61051b630828db184]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x6,0x319201318c90098c6480])),(BitVec.ofNat 85 (word80 [0x2,0x308001118400088c2000]))),((BitVec.ofNat 85 (word80 [0x1,0xed007c0f6803e07b401f])),0x900680048034002401a),(0x0,0x0)]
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
theorem g207G : graphValid g207 (boundsBefore K183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low207 : Lower true (varsX 207) (graphGoal 207) 10 := lower_forest (g:=g207) (i:=0) (hints:=4146) (before_sound K183 V183) g207G g207T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K207 := extendKnown K183 10 [(207,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V207 : Known true K207 := extend_ok (m:=207) V183 low207 (by decide +kernel)
def g215Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x14,0x34e223434e223434e223])),(BitVec.ofNat 85 (word80 [0x4,0x44c022444c022444c022]))),((BitVec.ofNat 85 (word80 [0x18,0xcc659b8cc659b8cc659b])),(BitVec.ofNat 85 (word80 [0x18,0xcc64938cc64938cc6493]))),((BitVec.ofNat 85 (word80 [0x1a,0x258cc5a258cc5a258cc5])),(BitVec.ofNat 85 (word80 [0x18,0xa00c418a00c418a00c41]))),(0x0,0x0),(0x1b35a001b35a001b35a0,0x19318001931800193180),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xd,0xc2124edc2124edc2124e])),(BitVec.ofNat 85 (word80 [0x1,0x2020c102020c102020c]))),((BitVec.ofNat 85 (word80 [0x3,0x19591031959103195910])),(BitVec.ofNat 85 (word80 [0x2,0x11110021111002111100]))),(0x0,0x0)]
def g215C : List ColumnInfo := [(2,0,213,0,8),(16,0,199,0,8),(128,0,87,0,8),(1,0,214,0,7),(4,0,211,0,7),(64,0,151,0,7),(0,2,21,192,6),(3,0,212,0,5),(5,0,210,0,5),(64,2,21,128,5),(65,0,150,0,4),(68,0,147,0,4)]
def g215A : List (List Nat) := [[],[32]]
def g215D5 (j : Nat) := if j=0 then 0x2f4e0d7250110 else 0
def g215D6 := limbs80 #[#[0x379b1280887b14250110,0x9bee6b2241ea5094048,0x36fb9ac8907f1725011,0x471eda96520177dcd625,0x2d03f211a0ae22790b61,0x2c98f970104f1e4204e,0x41622]]
def g215H6 (j : Nat) := if j=0 then 0x60 else 0
def g215D7 := limbs80 #[#[0xdd8910bd58910fc50110,0x59120fe50120fd50910b,0x8940bfd8940ef50940bf,0xa379688a331205400ff5,0x479122141e98e448d388,0x3298c79122e2a64388a,0x41656046588c52a4e391,0x618e450a5942e18e4a46,0x16522408a]]
def g215H7 := limbs80 #[#[0xa08c02140003400001,0x310025800000000,0x344000000000001c8]]
def g215D8 := limbs80 #[#[0x88a4b807f503fa41f510,0x1ca3846481807356838c,0x2a851c612]]
def g215H8 := limbs80 #[#[0x7080134000000087,0xcc00f200001810069400,0xa0000071cccc00000003,0x6]]
def g215D9 (j : Nat) := if j=0 then 0x5431201bf else 0
def g215H9 := limbs80 #[#[0x1f800009680006000000,0x240000]]
def g215L : Nat → Packing
  | 5 => (1,4,4,0,0,0,0,g215D5)
  | 6 => (7,3,4,0,0,8,0,g215D6)
  | 7 => (9,2,4,0,0,9,0,g215D7)
  | 8 => (3,1,4,0,0,7,0,g215D8)
  | 9 => (1,0,4,0,0,0,0,g215D9)
  | _ => emptyPacking
def g215I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g215H6
  | 7 => lookupWord 2 31 1 8 3 1 g215H7
  | 8 => lookupWord 2 29 0 9 4 1 g215H8
  | 9 => lookupWord 1 19 0 7 2 1 g215H9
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
def g219Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x8,0x473c518ec02211cf1463])),(BitVec.ofNat 85 (word80 [0x18,0x341c018440660d070061]))),((BitVec.ofNat 85 (word80 [0x16,0x309d9c464f8d8c276711])),(BitVec.ofNat 85 (word80 [0x12,0x108d18064aec84234601]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x7,0x3d12cdb36201cf44b36c])),(BitVec.ofNat 85 (word80 [0xc,0xad12c59120032b44b164]))),(0xb87b2a9061002e1ecaa,(BitVec.ofNat 85 (word80 [0x2,0x4b839228061892e0e48a]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x18,0x8869671111de221a59c4])),(BitVec.ofNat 85 (word80 [0x4,0x80206411110120081904]))),((BitVec.ofNat 85 (word80 [0x1,0xc4c2027cbc607130809f])),(BitVec.ofNat 85 (word80 [0x1,0x4240026884105090009a]))),(0x0,0x0)]
def g219C : List ColumnInfo := [(1,0,218,0,7),(2,0,217,0,7),(8,0,211,0,7),(16,0,203,0,7),(64,0,155,0,7),(128,0,91,0,7),(0,8,81,130,6),(0,16,138,65,6),(1,16,138,64,5),(2,8,81,128,5),(9,0,210,0,5),(17,0,202,0,5),(24,0,195,0,5),(64,16,138,1,5),(80,0,139,0,5),(128,8,81,2,5),(136,0,83,0,5),(3,0,216,0,4),(25,0,194,0,4),(65,0,138,0,4),(65,16,138,0,4),(66,0,153,0,4),(81,0,138,0,4),(129,0,90,0,4),(130,0,81,0,4),(130,8,81,0,4),(138,0,81,0,4)]
def g219A : List (List Nat) := [[],[16,67,118]]
def g219D5 := limbs80 #[#[0x55140443cc5515150110,0x443cc5514154110e3965,0x5537154140e396455150,0x50950ccf63dc9515034e,0x40b6785b54603cae0154,0x40]]
def g219D6 := limbs80 #[#[0x3aca9aa08870d5454d42,0x9baebb1a81ce5515050,0x43f8a8a808872d545095,0x10df2caa0221ee551404,0x442fcbaa80886fb65501,0x110ef2a8a8221fc50550,0x4437db22a0886f96454,0x5110d7ac8aa2217edd15,0x644427fbb2a8884fd765,0x545309faebb22213fdd5,0x951502fdb8aa0a05ef72,0x354940e7aa8a8a817bdc,0xc165503ddb82a8a06df6,0x54505509fee2b2a81bed,0x55361543aea9ac2a873d,0xb70551509fae9b0aa19f,0xf5c764542fdb82c8a877,0xaf7055142f5ae0aa2853,0x5a0f0160027eb8ec0aa7,0x123f0de340c22b0961c0,0xaa6518e5a15251136481,0x127d1e6781da731c6701,0x929f266962529121e862,0x1b885c50419140ab6aa2,0x7c019101f102c605140f,0x40410114110a8d88204c,0x508641191408508c0430,0x30210501421404501140,0x18082070308007060,0x1716140c501000c304,0x2050401904603e8a8440,0x214058c5020602085c50],#[0x1808]]
def g219H6 := limbs80 #[#[0x8625e2c10000f400e0bb,0xc9e300]]
def g219D7 := limbs80 #[#[0x354d42d754d50b7d8d40,0x94e42eb55142f394d42f,0x910fe54110fe50110f3,0x110bf59110fb90910fb5,0x40ef55140fe54140bfd9,0xfb50950bfd8550bf595,0xbfd9150df55150fb9095,0xfd8154fbd8142bfd8142,0x54530ff59110ff55110b,0x550ff54940ff54540ff,0xd52ff59150ff58550ff5,0xffd8154ff58154ff50,0x1ea2f8518810da164180,0x7e0ee9bb3165349c925,0xc984ad9560a013625845,0x103fe7c6f05d33766b6c,0xc3003c41a50c868d7142,0x11928117c388794172e2,0x74b109078318d3221632,0x51883231622991e28250,0x1628414341143211a2e4,0x305045088c548c10c141,0x41a325281978c94a0858,0x7080cc9718b860404b1,0x4e3e02418d1408c9408d,0x4c21e3060404b9414bc7,0x250546a04c41e2870710,0x88469063250887143020,0xd11826222161c32a4c8,0x12118c97285448640307,0xc1c3065d1940cc17223d,0x528117465031]]
def g219H7 := limbs80 #[#[0x15638062e000000461,0x80000025ec980048d648,0xf0012064294700000190,0x41580816829c854,0xd50c4b8f000d07c38000,0x724000f3c47400706540,0x20834a85400318f4444,0xf0603586599d3e0680,0x12966c00384c46290000,0x30e4c9001a580000e,0x6980000000000,0x2cb0000]]
def g219D8 := limbs80 #[#[0xd30fe907f443dc85ed42,0xa5fd42fe997f543fa81f,0xd25a240a82a007f553fa,0xd8e01191b558cae4fa04,0x22224024d8c280468608,0x521088c928f151065923,0x81495860e58a15079613,0x1cc3492045c09238623c,0x891240910d8e008424f,0x218223e33451]]
def g219H8 := limbs80 #[#[0x1800000c70021ca2e0,0x214a6b44000382e0a0d8,0xe26000744f192820a000,0x4ca1c6148fe5fa42d2e3,0x416c16980e3306eb26,0x24d63c00008a0db02a00,0xa800c25e3f8e,0x1dd2c0070743ae27e480,0x4840000099db58c2e04e,0x403001c67255d8520]]
def g219D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g219H9 := limbs80 #[#[0xe70000000000000000e1,0x44003200000000000001,0x59d00028800000000000,0x180000000000000001,0x212000,0xbe50000001f800000660,0x120008a3a80000d05652,0x246000000]]
def g219L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g219D5)
  | 6 => (38,3,5,0,0,10,0,g219D6)
  | 7 => (34,2,5,0,0,11,0,g219D7)
  | 8 => (11,1,5,0,0,9,0,g219D8)
  | 9 => (1,0,5,0,0,0,0,g219D9)
  | _ => emptyPacking
def g219I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 13 0 8 3 1 g219H6
  | 7 => lookupWord 12 79 5 11 6 1 g219H7
  | 8 => lookupWord 12 67 6 11 6 1 g219H8
  | 9 => lookupWord 4 71 0 9 4 1 g219H9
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
def g221Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x16,0x3309d63309d63309d633])),(BitVec.ofNat 85 (word80 [0x6,0x22090622090622090622]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x9,0x39c49039c49039c4903])),0x1944001944001944001),((BitVec.ofNat 85 (word80 [0xa,0x3cce6a3cce6a3cce6a3c])),(BitVec.ofNat 85 (word80 [0xa,0x388e6a388e6a388e6a38]))),((BitVec.ofNat 85 (word80 [0x13,0xc84433c84433c84433c8])),(BitVec.ofNat 85 (word80 [0x11,0x88403188403188403188]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x8,0xf033a8f033a8f033a8f0])),(BitVec.ofNat 85 (word80 [0x8,0x50028850028850028850]))),((BitVec.ofNat 85 (word80 [0x15,0x8ce2158ce2158ce2158c])),(BitVec.ofNat 85 (word80 [0x11,0x84601184601184601184]))),(0x0,0x0)]
def g221C : List ColumnInfo := [(0,8,85,128,8),(8,0,213,0,8),(16,0,205,0,8),(1,0,220,0,7),(4,0,217,0,7),(64,0,157,0,7),(128,8,85,0,7),(5,0,216,0,4),(65,0,156,0,4),(68,0,153,0,4)]
def g221A : List (List Nat) := [[],[98],[32],[32,96],[96,32],[96]]
def g221D6 := limbs80 #[#[0x26fb9ac8887b14150110,0xdbee6b222177dcd6444,0x820bc527287d86bf1180,0x171e01e3e3c03e3d]]
def g221D7 := limbs80 #[#[0xfd9110bf59110fe50110,0x690884603600ff59110b,0x2481f1cb61881c3c7257,0x78d2571c08571cb61c5,0x92]]
def g221H7 (j : Nat) := if j=0 then 0x28000006267 else 0
def g221D8 (j : Nat) := if j=0 then 0xf1a9072b0ffd10 else 0
def g221H8 (j : Nat) := if j=0 then 0x38510050c3e2 else 0
def g221D9 (j : Nat) := if j=0 then 0x5413261bf else 0
def g221H9 (j : Nat) := if j=0 then 0x34000840007 else 0
def g221L : Nat → Packing
  | 6 => (4,3,4,0,0,7,0,g221D6)
  | 7 => (4,2,4,0,0,8,0,g221D7)
  | 8 => (1,1,4,0,0,0,0,g221D8)
  | 9 => (1,0,4,0,0,0,0,g221D9)
  | _ => emptyPacking
def g221I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 7 0 6 2 0 g221H7
  | 8 => lookupWord 1 11 0 8 2 2 g221H8
  | 9 => lookupWord 1 11 0 6 0 2 g221H9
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
def g231Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x19,0x541caa0e55072a839541])),(BitVec.ofNat 85 (word80 [0x19,0x40c8206410320819040]))),((BitVec.ofNat 85 (word80 [0x13,0xb489da44ed2276913b48])),(BitVec.ofNat 85 (word80 [0x13,0x9409ca04e50272813940]))),((BitVec.ofNat 85 (word80 [0x7,0x9823cc11e608f3047982])),(BitVec.ofNat 85 (word80 [0x6,0x90034801a400d2006900]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0xa,0x694534a29a514d28a694])),0x684034201a100d080684),((BitVec.ofNat 85 (word80 [0x10,0xea4875243a921d490ea4])),0x684034201a100d080684),((BitVec.ofNat 85 (word80 [0x4,0x7f203f901fc80fe407f])),0x3b001d800ec0076003b),(0x0,0x0)]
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
def g235Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x9,0x954e84c2a484aa74261])),(BitVec.ofNat 85 (word80 [0x9,0xac4c80c0a4856264060]))),((BitVec.ofNat 85 (word80 [0x8,0xf025040fdc478128207e])),(BitVec.ofNat 85 (word80 [0x9,0x44000ac84802200056]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1c,0x3a8198f611e1d40cc7b0])),(BitVec.ofNat 85 (word80 [0x10,0x9b8988740184dc4c43a0]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x4,0x4cf24690692267923483])),(BitVec.ofNat 85 (word80 [0x6,0x4300680203021803401]))),((BitVec.ofNat 85 (word80 [0x2,0x812983f82614094c1fc1])),(BitVec.ofNat 85 (word80 [0x2,0x912902f0241489481781]))),((BitVec.ofNat 85 (word80 [0x13,0x60e3b2180983071d90c])),0x60023101000300118808),(0x0,0x0)]
def g235C : List ColumnInfo := [(1,0,234,0,8),(64,0,171,0,8),(2,0,233,0,7),(32,0,203,0,7),(65,0,170,0,7),(8,0,227,0,6),(128,0,107,0,6),(3,0,232,0,5),(9,0,226,0,5),(10,0,225,0,5),(33,0,202,0,5),(34,0,201,0,5),(40,0,195,0,5),(66,0,169,0,5),(96,0,139,0,5),(129,0,106,0,5),(192,0,43,0,5),(42,0,193,0,4),(67,0,168,0,4),(97,0,138,0,4),(130,0,105,0,4),(160,0,75,0,4)]
def g235A : List (List Nat) := [[],[96,81]]
def g235D4 := limbs80 #[#[0x98a2139398595434c510,0x7550d31442b232f32a86,0x89caac6a1aa288760e49,0x8a2171193a154354510b,0x750d51442b2726c3a86a,0x81c6564cb0c056464e8,0x5282000014a094a]]
def g235D5 := limbs80 #[#[0x50d51443645d5434c510,0x442f8e0965c8510f1153,0x60a65c8510bb38459721,0x4c5109f18799721442f8,0xf926550d31443e459543,0x54d31443d4595534c510,0x442f4e0d654c510f5265,0x60e654c510bb38459531,0x4c5109f18799531442f4,0xf61625495144378e0975,0x50d51442dce156254510,0x443e458d4354510f9153,0x6154354510f917350d51,0x54510f328550d51443cc,0xdb28750d514436c61d43,0x58d51443d458d5354510,0x442f8e097354510b7385,0xe0d76549109f3815d952,0x549109bb845d95244276,0x9bb845db524427c60776,0x5c5434436c5d57150d10,0x4426ee1d6550d10bb385,0x60e6550d10bb18199543,0x54d10e596558d53442e6,0x9f3815d953442dc60665,0x5d9534427ae097654d10,0x4427c6077654d109bb84,0x60f74595109bb845db53,0x782d138843615078026e,0xc5328a3d9d4de6931950,0xcca5914873d9bcc65ba,0x9bd5d2dd5facd4e9b47a],#[0x1b9d9eb74fa1cde571f8,0x10b8100000000220f3b9,0x822504000000460a1c46,0x40a43858204013408212,0x295001003043840b448,0x82000000400000001302,0x94100000000000006]]
def g235H5 := limbs80 #[#[0x98c032c0000014440020,0x30147803b44810011]]
def g235D6 := limbs80 #[#[0x3f0a964288791434c510,0xfa2a698a217c5d72144,0x43b8a92a2885f1754c51,0x10f6286a8a21dcd49514,0x443b9a9aa28877153545,0x910be6e2a92217cdcd51,0x3443d8b8a86885f171d4,0x9510b76e8b2a217c5c75,0x514c7b2a92a290df1719,0xc85109dee4b2a63d554d,0x531443f932e42887f165,0x254510fe4ca98a21fc59,0xc951443f8b12a2887f15,0x6354510fe2a6a8a21fc5,0xdc552443f8b9aa2887f1,0x97654910fd2c4a9221fc,0xe5db52442fdbb2a4885f,0xfb7558910df2cab12217,0xee99543443dcb2a86885,0x7f17154d10f72eca1a21,0x1de59553443ecb1aa688,0x85f97654d10ef4caa9a2,0x21de59753442fdbb2a68,0x886f96558d10bf2eda9a,0xa217edc965442fdbaac6,0xa887bb7459510bf6e6b2,0x8a437e5ce65442fcb94c,0xca90fe77154921fcaa4a,0xb2a63f554d514c77bb8a,0xaa4a8df77154951ddee4,0x260017bdc963547bbb8,0xe2303e86a0ae1101a826],#[0x80888fe1ce350628b213,0xca9822ee590ac9462664,0x9ea3b6730e09ba356680,0x246e8b10ea1241e810fa,0x1ea1140a764d697126a4,0xb4160ab6556a914ca925,0x182afe5eebc174ae25b6,0xb04442e8711131a626c3,0xf8444307e12c0c501f84,0x501f844441400e111101,0x111861c44307e1261110,0x11101f84984441407e11,0x1001110038444307e114,0x1110b8351e1044526e,0x507e114123f0308326e1,0x6e1e01113801b844442,0x1c9420725610f130f082,0x625081c8c20f07612310,0x60e0850209041c982032,0x83254208502c2430a072,0x830f21080232108209a0,0x23093cb8208020b09849,0x982142c0b0c4e1048347,0xf04025210800f230828,0xf02082808223043c842,0x2040818f21083c08843,0x414106042410504181,0x1810]]
def g235H6 := limbs80 #[#[0x541000240,0x81c000000000014440,0x9adc50003a60068ac000,0x1c8c0000081a00000000,0x7a2380064a0000000000,0x190001e,0x80000000000000dc0000,0x8a600000000f180018f,0x1d2080154aa40000,0x28e000000000000000,0x1b080019c00000000000,0x9380000000,0x104000002950000000,0xf0800000000000000000,0xe0000000000000000000,0xd3a0000071b9a,0x81000003058000000,0xb3325800000000000,0x1a8400,0xc40000000000000,0x517001750000000,0x41200283000000,0x720001aa28565500000,0x2c2d87c580000,0xe3c0000022611a4d0,0x20c000,0x48000000000000000000,0x1e,0x1488,0x74800]]
def g235D7 := limbs80 #[#[0xc54510fc4c510fcc8510,0x58452be58052ee50d10f,0x4910fe54910dbd4a52bd,0xd10fe54d10fe58910fed,0x10fe59510fe58d10fed4,0x1fb54921fd54521fe995,0xbf59721fb54b21bf5952,0xf54951bf59531fd54531,0x54d51bfd8951dfd4951d,0x4b51bfd8d51dfd4d51df,0x552bf58f51bf58b51df5,0x51bf58752bf59652bfd8,0x1ff54d51ff58951ff549,0xffd8552ff58552ff58d5,0xc330550880be0d80d800,0x50f21bb3245a4a01171d,0x882ee598a8d40a5f47a8,0x41a7f0f59d33846c4ce5,0xca1139a6249b90117a1e,0x22187c2b03adb5669bd1,0x747222c0281c8e1143e1,0x1860913086182444301,0xc00e9b0911700618244c,0x21307c24450f030a6222,0x78185311160074d8488a,0x518fc21c614983e12228,0x2984888951e10e985809,0x294c1848898036122260,0x1130e08430429830c218,0x488a54a61c0445298309,0x28444c18431110a06c18,0x31110a940d870111b0e0],#[0x1b091130e028444c380,0x430d8701110361c0444c,0xc04440d8700c122e1c04,0x503282420c1611410361,0x1065048454a09162422a,0xc15]]
def g235H7 := limbs80 #[#[0x67000c50400a00,0x6a200066c00000,0x7170012beda00000,0x0,0x80000000000000000001,0x57100000000000000086,0x3d00000080010a32,0x4c3000000006e80,0x35700000000000166000,0x0,0x85a840004390000000,0x0,0xd231cfc1500149bc1800,0xf80000000000000000e1,0x2,0x80000000000000000000,0x8e985,0x0,0x1557cd0018d8000000,0x7acb7800000000000,0x20900000000,0xb8e000000000000000,0xe04000,0xe8c0000000000000000,0x0,0x520000000002dc279560,0x80007000000086000000,0x294,0xe500000000,0x92000000000002cf1b30,0x1b1000000000,0x0],#[0x0,0x0,0xa6400000001e7400000,0x0,0x1e0,0x9347a000,0x43000000000,0x5b50000000000,0x765000000000000,0x39b800c76,0x0,0x930000000000000000,0x70e000000,0x16840000000000000000,0x3640000011100,0x92c000007090000,0xd0a000,0xc080031c03400385,0xd620000000]]
def g235D8 := limbs80 #[#[0xd51fe98ffc87fa43f910,0xa5fe52fea97f14bfea3f,0x4d257210cc4212003fe,0x8214440070a1445a2482,0x461a18111060a180c146,0x91c28214461540868214,0x2451a181110308632084,0x218111841a180c]]
def g235H8 := limbs80 #[#[0x803ca040601144002301,0x440f1313c1149152e70,0x1404eb000926e240000,0xc5400000200002289100,0x88b0008cd09800000001,0x69190c3772c47df001e1,0x8432600018f0008898,0xa070151211e036e8f060,0x4000ebf5231600123c1c,0x510ed12000650002e2a3,0x682fce0026861fd4af,0x39400000117000e38,0xa0ec100000000000000,0xd16850000000000000,0xd062d0000]]
def g235D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g235H9 := limbs80 #[#[0x25027c6cc000028ec3c0,0x85f00000000000004800,0xa42800038006a0000722,0x1c000003]]
def g235L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g235D4)
  | 5 => (45,4,5,0,0,9,0,g235D5)
  | 6 => (63,3,5,0,0,11,0,g235D6)
  | 7 => (40,2,5,0,0,11,0,g235D7)
  | 8 => (10,1,5,0,0,9,0,g235D8)
  | 9 => (1,0,5,0,0,0,0,g235D9)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 2 19 3 8 3 1 g235H5
  | 6 => lookupWord 14 211 3 11 6 1 g235H6
  | 7 => lookupWord 18 373 2 11 6 1 g235H7
  | 8 => lookupWord 15 97 6 11 6 1 g235H8
  | 9 => lookupWord 3 29 3 9 4 1 g235H9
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
def g243Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x12,0x88ad288ad288ad288ad2])),(BitVec.ofNat 85 (word80 [0x10,0x808d0808d0808d0808d0]))),((BitVec.ofNat 85 (word80 [0x1,0xb99c1b99c1b99c1b99c1])),0xb88c0b88c0b88c0b88c0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x1e,0xae51eae51eae51eae51e])),(BitVec.ofNat 85 (word80 [0xe,0x3e10e3e10e3e10e3e10e]))),((BitVec.ofNat 85 (word80 [0x4,0x67764677646776467764])),0x47720477204772047720),((BitVec.ofNat 85 (word80 [0x8,0x45688456884568845688])),0x41600416004160041600),((BitVec.ofNat 85 (word80 [0xf,0x5282f5282f5282f5282f])),(BitVec.ofNat 85 (word80 [0xf,0xf0000f0000f0000f]))),(0x0,0x0)]
def g243C : List ColumnInfo := [(1,0,242,0,7),(2,0,241,0,7),(32,0,211,0,7),(64,0,179,0,7),(0,16,162,65,6),(16,0,227,0,6)]
def g243A : List (List Nat) := [[],[96,81]]
def g243D7 := limbs80 #[#[0x8156a6e05d03dca5ed52,0x4a9b]]
def g243D8 (j : Nat) := if j=0 then 0x2c4581bf else 0
def g243H8 (j : Nat) := if j=0 then 0x364 else 0
def g243L : Nat → Packing
  | 7 => (2,1,3,0,0,5,0,g243D7)
  | 8 => (1,0,3,0,0,0,0,g243D8)
  | _ => emptyPacking
def g243I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 1 3 0 5 1 0 g243H8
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
def g245Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1,0xd86183b0c30761860ec3])),(BitVec.ofNat 85 (word80 [0x1,0x582002b0400560800ac1]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x16,0x206a6c40d4d881a9b103])),(BitVec.ofNat 85 (word80 [0x16,0x406c0080d80101b002]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x11,0xa798234f30469e608d3c])),0xa688014d10029a200534),(0xae90415d2082ba410574,0xa610014c200298400530),((BitVec.ofNat 85 (word80 [0xa,0x1517142a2e28545c50a8])),0x11700022e00045c0008),((BitVec.ofNat 85 (word80 [0xc,0x428c988519310a326214])),(BitVec.ofNat 85 (word80 [0x8,0x889001112002224004]))),(0x0,0x0)]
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
  | 9 => lookupWord 1 2 0 4 0 0 g245H9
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
def g127Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x4,0xb552a18a25aa950c512d])),0xa550040a052a80205029),((BitVec.ofNat 85 (word80 [0x15,0x40441d0eaa0220e87550])),(BitVec.ofNat 85 (word80 [0x4,0x40441506220220a83110]))),((BitVec.ofNat 85 (word80 [0x12,0x5ab1412392d58a091c96])),(BitVec.ofNat 85 (word80 [0x12,0x50800101928400080c94]))),((BitVec.ofNat 85 (word80 [0x1a,0xf1a80cf8d78d4067c6bc])),(BitVec.ofNat 85 (word80 [0x12,0xb1aa08b8958d5045c4ac]))),((BitVec.ofNat 85 (word80 [0x7,0xd6842c4386b421621c3])),(BitVec.ofNat 85 (word80 [0x5,0x829c0c428414e062142]))),((BitVec.ofNat 85 (word80 [0x9,0x220de25149106f128a48])),(BitVec.ofNat 85 (word80 [0x9,0x201e24048100f120240]))),((BitVec.ofNat 85 (word80 [0x8,0x82821a34441410d1a220])),(BitVec.ofNat 85 (word80 [0x8,0x2020a30401010518200]))),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(2,0,125,0,10),(32,0,95,0,10),(64,0,63,0,10),(0,8,85,34,9),(1,0,126,0,9),(4,0,123,0,9),(8,0,119,0,9),(16,0,111,0,9),(0,16,42,69,7),(5,0,122,0,7),(4,16,42,65,6)]
def g127A : List (List Nat) := [[],[32]]
def g127D8 := limbs80 #[#[0x96270e3c88fa94250120,0xbf6e6]]
def g127D9 := limbs80 #[#[0xd424c2feba241fe50120,0x9281ef50940fba85987d,0xc4a1bc3024180a802ffb,0xc60e5930c72208cf0c89,0x6931c321d7563932c311,0xca4226c15c729081d756,0x236cd5c31]]
def g127H9 (j : Nat) := if j=0 then 0x1 else 0
def g127D10 := limbs80 #[#[0xff503fd20f7cc3dd30,0x190f7a90728447805229,0x49392d384a2922f53121,0x14f69aa0494]]
def g127H10 := limbs80 #[#[0x9000007504000038,0xf3320000000051]]
def g127D11 (j : Nat) := if j=0 then 0xea8c602447f else 0
def g127H11 := limbs80 #[#[0xe006a000000000027d3,0x1440000]]
def g127L : Nat → Packing
  | 8 => (1,3,4,0,0,0,0,g127D8)
  | 9 => (6,2,4,0,0,8,0,g127D9)
  | 10 => (4,1,4,0,0,8,0,g127D10)
  | 11 => (1,0,4,0,0,0,0,g127D11)
  | _ => emptyPacking
def g127I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupWord 1 2 0 4 0 0 g127H9
  | 10 => lookupWord 1 29 0 8 3 1 g127H10
  | 11 => lookupWord 1 19 0 7 2 1 g127H11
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
def g191Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x4,0x703c52d30c0bb710e447])),0x5019d09018290500e405),(0x70438120f1e80b69aa07,0x3080803159e8cb48a203),((BitVec.ofNat 85 (word80 [0x11,0x21806cc5069858431712])),(BitVec.ofNat 85 (word80 [0x10,0x20822829079050411302]))),((BitVec.ofNat 85 (word80 [0x18,0x4803a508804414c57584])),(BitVec.ofNat 85 (word80 [0x10,0x481b640a820414815504]))),((BitVec.ofNat 85 (word80 [0x17,0x800406024044aaba8978])),(BitVec.ofNat 85 (word80 [0x7,0x876406066046aaba0878]))),((BitVec.ofNat 85 (word80 [0xf,0x9608080c3b87442810f9])),(BitVec.ofNat 85 (word80 [0xd,0x820000042002202000d8]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x2,0x8ff03030403001964a28])),(BitVec.ofNat 85 (word80 [0x2,0x5640000000000160820]))),(0x0,0x0)]
def g191C : List ColumnInfo := [(16,0,175,0,11),(1,0,190,0,10),(2,0,189,0,10),(4,0,187,0,10),(8,0,183,0,10),(32,0,159,0,10),(128,0,63,0,10),(0,16,170,5,9),(1,16,170,4,8),(10,0,181,0,8),(17,0,174,0,8),(18,0,173,0,8),(24,0,167,0,8),(48,0,143,0,8),(144,0,47,0,8),(0,2,21,168,7),(0,8,21,162,7),(3,0,188,0,7),(5,0,170,0,7),(5,16,170,0,7),(6,0,185,0,7),(9,0,182,0,7),(12,0,179,0,7),(21,0,170,0,7),(26,0,165,0,7),(33,0,158,0,7),(34,0,157,0,7),(36,0,155,0,7),(40,0,151,0,7),(129,0,62,0,7),(130,0,61,0,7),(132,0,59,0,7),(136,0,55,0,7),(2,8,21,160,6),(2,16,168,5,6),(8,2,21,160,6),(32,2,21,136,6),(32,8,21,130,6),(32,16,138,5,6),(128,2,21,40,6),(128,8,21,34,6),(128,16,42,5,6),(160,0,31,0,6),(11,0,180,0,5),(19,0,172,0,5),(34,8,21,128,5),(40,2,21,128,5),(42,0,149,0,5),(50,0,141,0,5),(52,0,139,0,5),(130,8,21,32,5),(132,16,42,1,5),(136,2,21,32,5),(138,0,53,0,5),(145,0,46,0,5),(160,2,21,8,5),(160,8,21,2,5),(7,16,168,0,4),(23,0,168,0,4),(27,0,164,0,4),(35,0,156,0,4),(37,0,138,0,4),(37,16,138,0,4),(38,0,153,0,4),(53,0,138,0,4),(58,0,133,0,4),(131,0,60,0,4),(133,0,42,0,4),(133,16,42,0,4),(134,0,57,0,4),(149,0,42,0,4),(154,0,37,0,4),(162,0,21,0,4),(162,8,21,0,4),(168,2,21,0,4),(170,0,21,0,4),(38,8,17,128,2),(164,8,17,2,2)]
def g191A : List (List Nat) := [[],[117],[49],[49,117],[32],[32,117],[32,49],[32,49,117]]
def g191D6 := limbs80 #[#[0x41986653a36456558150,0x1483f20b1aa4b0a62a82,0x804c06e61a2681655855,0xc042c87a60ac021b84c1,0xc429]]
set_option maxRecDepth 16000 in
def g191D7 := limbs80 #[#[0x50443c7165dc96154110,0x895254110d9c59792585,0xe65965dc950443a69865,0x442c7ba25d96554110d1,0x8254510d1d65965dc951,0x897354d5144387576597,0x2c77a25d96554510b55e,0x54520f45dd1535453148,0x65dd151483c3565dd161,0x9fa361b7454520d0f659,0x15086f6a391597744829,0xdc56054363b965517158,0x6564b7158150d3a64962,0xb9ae899654960543479,0x56054366ba2659525815,0x6456558150b96e8d9159,0x8e653915956054363994,0x1543e155458d614c550d,0xd5458550c9e59590e096,0x5958258b71542b1fa361,0x4731d84e4d8159550e1b,0x558551e1d59582587705,0xd90e0576547635946416,0xe69865895254110c7520,0x4110f9a5958258950443,0x6dc950443ae986609625,0x152585315412097eea58,0x20fb458d614c550483f6,0x8550483e696558931541,0x25956154120f9a58d525,0xddae4d5260550483e69a,0x50482f6ba16195254120],#[0x956254120f9a68565589,0xa68b9159550483e6ba15,0x483e556558d514c520bd,0x6154520f9558d5358551,0x499059551483e71a0595,0x3e69625493158150dda6,0x58150f1e68565dc96054,0x9159560543c7ba159772,0x5563549614c550b9e68b,0x550b9ee819259561543e,0x5956154677ba064b8159,0xa26416558551d9d64990,0x782d0228120078002e77,0x6d86005584e04683f03,0xb40ac8a509a89008287b,0x8f90f18e70d68cc0c18,0x13392f12491710f90810,0x7716995914e94413f938,0x29c51b79a71969891819,0x20b9fe1f39ec1e19da1d,0x4a0a40238a2e226a1c,0xf0204a14066e0c1243f8,0xc0f304c128301d019813,0xa0812b44c2019f8004a0,0x4a713080ec1242f0104,0x82685b1212215c4a2243,0x50aa140a7a094484486c,0xfe1361b616e084b86e8,0xb6080c80f8304903ca13,0x304913e000f8203604a0,0xfe03828120301f01b41,0x684584c1245b84049613],#[0x12428897130490e21a41,0xa44c1282049d130a44c,0x9304912a4c1242048713,0x906e060a9460381d8193,0xf04c1a24813080f8141,0x643c60b84c390f601984,0x8044219608d82424d891,0x824d826130d48d48560a,0xf380782c13128054402,0x314120892065e1304c53,0xf84224819782780c1,0x9ac0ff018181184ee0be,0xc5c38857130bc07c0020,0x1304c3d82d890b09f218,0xc5782780c1350f10115e,0x18240c0a984d07ee0906,0x313f800cc4ca3c2482b0,0x9381d8190f014e04201b,0x3]]
def g191H7 (j : Nat) := if j=0 then 0x3824003a000 else 0
set_option maxRecDepth 16000 in
def g191D8 := limbs80 #[#[0xa8a60887f04c9214c110,0x21f615248550443ea2a6,0x956154110f98aa2c2a82,0x443ad2e4a92a08879c5,0xcaa6e6a8221d39545cd5,0x2a08874e5d95454110e9,0x73b9655150443a76ecaa,0x5354510e3cbb2caa8221,0x438eaecb2aa2887555cd,0xb2a4a82411df9361d654,0x906da6195254120eb4b,0x965589504836d70ca92a,0xdd120e3cbb2caa8241e6,0x37b30b2ee89064f61565,0xe2b02a11bf9661774482,0x871e5977158150e5cb26,0x654960543cd2c4a92c0a,0x150e3cb2ee4b02a16799,0x328b2ac0a859ee496558,0xb2aa173b905d954543c7,0xc55915354531d9cc2700,0x4d514c7aaaeca9aa298f,0x1dabc32a6a8a63b55865,0xcb2aa298f95595635453,0xa6353f955d9544c78eae,0x59561dc1518fbc8b0eb2,0x61547caac6a9ac2a8f1d,0x3ab2ee6b0aa36759654d,0x2ac2a8d9de4d6558551e,0xb9d483e0576547c6b28b,0x3835c5658efc9b03b82c,0x443ee2a4b0aa0886675d],#[0xc92c2a8221df37258550,0xa0887da5493254110bf9,0x696254950443ee322a92,0x254110ebcb9aa4a8221f,0x3af2eca92a08875edcd5,0x2a4a8221d7b765495044,0x886dee195254110dbcc3,0x9654950442ef32ca92a0,0x4110f3cb2ac4a822177b,0xf30db92a08875e597725,0x4a82219fb86dc9504433,0x57ee497354110afccb6e,0x55150443e72a8c1aa088,0x10afdc92eca8221f3986,0xcab12a2887d554d32545,0x8a21d7553dc951443cea,0xd61b7254510ebab2ee4a,0x9514433ef0db92a28867,0xdbab2f04a8a215f596dc,0xc12a28867d5db8254510,0x213f596e09514433eeed,0x497654510afbc92e6a8a,0x24427ef24c32a28857de,0xebb2caa9221e6d655895,0xaa48847fe617654910e3,0x57d95a1d52442bdf24c3,0x65dc910afbc8aa7b9221,0x423fb30b2ee48865f615,0x9702a9a211ff96617724,0x68847fe498754d109fac,0xf925d5654423fb2bc12e,0x595108ffc930eb2a2157],#[0x3fb2dc12ea8847f64b87,0x62a82411ff9261b75442,0x7da5496154120fb4a92,0x260550483cf2cab0aa09,0x120bf5c9302a8241f695,0x32ab12a0907da6195254,0xa8241f699259550483ed,0xfae498654120bf5c930c,0x4531483eaaa6a8a62906,0xcdec2ee898a41db7745,0x8b0aa29056f657744c52,0xa41e756558551483b6ee,0xdd38354520e9fba2a6a8,0x51483a7acbba2a29066f,0xdfc36e8a8a419bd86dd1,0x2aa29056f65b7454520c,0x13df93619514838faecb,0x165dd120adfc8acbba24,0x48337b22c2ee89066f66,0xc1300b2a419bd9661774,0xca904fe6438159520df4,0xfb9061d654823fb2fc0a,0x65d520afdc8302baa419,0x3e72a898ac0a857ee418,0x2e2b02a1e79654c56054,0xa87ae5917158150f9caa,0x965c560543cf2cab8ac0,0x8150e7cb16e2b02a16fb,0xd304a92c0a857e64b715,0x4b02a1e799654960543e,0x79e6456558150f3cb2ae,0x59560543cf722b2ac0a8],#[0x50f3dc92cab02a1e7992,0xa8b0a62a87b558d614c5,0x8aa1e756558531543e6a,0xfe59544c550d9ec32a89,0x53154367b0eaa262a85c,0xf9aaa2e2b0aa1a7d8659,0xb92c2a879d5957158550,0xa13f990e09615438facb,0x5f8258550d3eb2f04b0a,0x1543c7aa8b1ac2a847f6,0xeb2f06b0aa1b3d54e0d6,0x2c2a86cf61d5458550d3,0xe77915956154367f0eaa,0x8758550f1eca2cab0aa1,0x426ff2ac3ac2a84f7e4d,0x12a4b8aa137d95e1d615,0x2a874f551735c550db7c,0xd765517154367aa9c1ae,0x5c550d9fc32a8b8aa1d3,0x4ff0cb2ae2a85cfe5954,0xc5b8aa18ff865d971543,0x871f59562dc550cf6c12,0x858b715431fb0cb16e2a,0x950cbeb2b05b8aa11fd9,0xf24bb2a4a85dee417654,0xa92a1d7b905d952542ed,0x9e5958058950eb7c92ec,0x95625436f30ac02c4a87,0xbb7c930ab12a1e7b905,0x543ac4a857be49875895,0x2a14fd96a1d62542bdb2,0xe4176551508fecc50eb1],#[0x65542e7f22bb2a8a87ce,0xbcc9700b2aa1b7982e01,0xacaa85d7e4d8159550b,0x1b3d84e056554367b08c,0xb805d950bbdc8304b2aa,0x542bf325c02eca84fe64,0xc9702bb2a15df9360576,0xeca857ee41825d9508fe,0xfd90e1d654c63ff24c0e,0x1dc1518fec9700baa631,0x72facac16e0a8e7d6096,0x2cab0aa31ff9660b7054,0xa8c7fe4980dcd51f3ac8,0x90e056554767b08c02ca,0xd9519fac8702bb2a3775,0xeb21c0aeca8c7f64b805,0x2b82cb1ff9260376546b,0xe6f5d180dc565aefc9ae,0x6037159737b08c06e2b2,0x10ff8c12c2a82211ff92,0xca92a0887de60d52541,0x8221fe98258950443ef3,0xe61b7254110f7cc32c4a,0x950443bf2e6c12a08877,0xdfcc3304a8221f796560,0x98aa0905fee498654110,0x41fe9624c550483fe2c2,0x8d6154120fbcb2a62a82,0x482ff726c0aa0907be5,0xdc8acaa8241f79915955,0xa62905fee458654120fb,0xf756554531483faac6a8],#[0x6354520fbaa9ac2a8a41,0x83ef320b2aa29079f595,0x8702b2a417f791619514,0x2a87de5493158150bfcc,0xd6558931543eeaa4b0a6,0x58550f3eb1aa4b0aa1e7,0xcfb24b2ac2a879f59572,0xeca92a1b7f8354971543,0x879f6456558950bbfc8a,0x159772543cff22b2ac4a,0x550ebfc8acbb92a1d7d9,0xb04c02caa8ddf64b8159,0xb8acb77f92601655476f,0xa804e009c0009ffc9301,0x814304700ea030c09101,0x259089c20006e018605a,0x6c0fe038f0d1c2e909d4,0x4161c55514b84fc12a44,0x1c586ef1a7065f18045c,0x1088051f4c7a11d9073d,0xe494724548e322c488a2,0xa7e2988a3027a09b625,0xb7e2d5cb252bf8ad72ac,0xc0320cc5c307cbed2ec0,0x63664d5c34a8d0e3370c,0x3b14e933984e2437c8dd,0xf14f9e3ddcf453ca4ef7,0xd067412d02f4020fe13,0x514644510d742ed09f42,0x22547cd1cc46c118945b,0xee4b492ab4a112684931,0x14ff93ab4d613314c292],#[0x581959d55294e1529145,0xdfd7375b916b259a9638,0x918d1625186260957c75,0x5aa26995a07667995664,0xc687055bcd6de9b326bd,0xd67665d5c747dce27295,0xb7c75ef67b11e877879d,0x846a0b1817a0217ee1f7,0x86a1e8870619a85ce141,0x9e3408bb62b089fa24c8,0xa440903a3e78ed638e8d,0x56194ea508935a4a491c,0x8d996e61e97de5c5964e,0x79d6e7349c626e69ad26,0xa0be7fd9f2e7af9e4e77,0x64a960a4e6912a35686c,0x76a76a93ea28a7829c4a,0x6badad96b33ac06acfaa,0xcd9b2cac5fb10ebfbaf2,0xe4b672d75b53ad32b45a,0x9bacae96b9bee3db802d,0xbf22f80bd92f48bc02ed,0x37b0acc1eb05ec0b2fef,0x2b1cdc69b169c4df110c,0x331acb77295c9e7247c8,0x451d0533d7ce9737ecd3,0x9ed5b352fd4234d6d20f,0x6dae767cd92b62ed7c75,0xe09f7dfdee3770dccf6f,0x81181809218180421283,0x25080650984a0c1f04a0,0x118003e0941f83433e00],#[0x194261243e0403509849,0xa10250390802c1309418,0x419f001286e0404c2004,0x42009e26124300be0f81,0xf15c4c248401780f1709,0x2490a04fc278270c1181,0xf784f04e1a0991e00128,0x3c138607c303806e8741,0xe088fa19826483806fe1,0x3284ca070067c0037f09,0x1412824f01e13c10448,0xe09bc2782b0c848503a,0x405209bc2782b0d61509,0x741a03e0fc278270c0f4,0x4607c2f8343be0025080,0xf784f0504c5a0be13c10,0x22784f0406609901101,0xe0025049426282804fe0,0x9e0a8284a09284c7a0b,0x898490c0ca13092188ef,0xf001245030e4c2487064,0x83f030602489e0c25f81,0x60248be0fc0c1809227,0x97e07c0049180d783f03,0x2488093499350c02f830,0x7006970922783f03e00,0x180922783f03e002489a,0x1c23f03060248be0fc0c,0x261246f07e07c004913c,0x1f00120480ae03010377,0x35c984813498480bc1f8,0x130941a19426128361cc],#[0xb824880650984a0c08a,0x4a100d03e0941f02080,0x814198261245027c0820,0x942c1905d04c248806f,0x190940e43037c0a0cc13,0x128203a067814130942c,0x3e084df02826128407c,0x61285e048660984a1025,0xe0504c250be010cc1182,0x20984a101f04a090ea19,0xaf8101942612450840f,0x413094210b05c84c2488,0x2204203284c250806781,0x50944c250503d08d1309,0xe08d170941910b060ec2,0x250744c2504a128984a0,0x94140fa2e124302344c,0x92151309217010941701,0x42b130921313094103b0,0xc26128403e06f8141309,0x909840bb098420f8101b,0x3c26128250a1001c8612,0x81e04ac26203cc2e128,0x42626124209584c1e061,0x7094182ba26124362612,0xd89849098984a081e31,0x7f000b821060f025513,0x3824b0d6082021942766,0xc16d8407a092c1586426,0xb4c378006e866c16131,0x161ac202d0236081f0e,0x1f1284c08f800780f85f],#[0x784a07e081b81d712e18,0xc278206f04c1f0441c1c,0x13c103e06f6190b920e3,0x7076c303e101c01f427e,0xc7131bc041d83284c442,0xac2c891207f011381244,0xbd433855134487934c4,0xda0889385d12329c534,0xe93520ac3312d0a3026d,0x78090508c24a85e26449,0x4e49a90ac4a448bc0443,0x70d4485b09e198949a12,0x86d0aa12890ea6942e82,0x2386a24a68453ca6b413,0x414e84d04e1b42912194,0x83e42f800860b7413132,0x1a0ac3685e26411f23a,0x4b0d617090a08c08701e,0x784f0561ac2a121dc178,0xc102270ce241e8a0a413,0x1dc3784f040a5c483d19,0xc0e02203e06fa1b42917,0x98fe101c686d0b609898,0xc5021a1b42f84f016098,0xfc1f0a1342203e22645,0x27e02c303e1426213f00,0x543360ac4a13092284d4,0x4c250b60ac4a08b30124,0x8742503e188d4860328,0xf000670b84a268d41141,0x4a07828114116088d086,0xe8460680f8443a047c00],#[0xa0f822100741a03e0d0,0x407c283806e04fc2782a,0x41750c0f89f09e0b0084,0x248a0e01b819811e13c1,0x47c00491dc278006f85c,0x4125099221882b824268,0xe02f84f05e002203e09,0x1e262602489e0109849,0xc064c0490e44b130921f,0x113082124409744c2487,0x124405e262898491341,0x344658984a138084bf0,0x6898e06bc1f802321285,0x124381ea1bc0049d0446,0xd130c0cd130921842226,0x41c8205cc4c248810824,0xe020ba4c0491012b1309,0x2898491142049a261284,0xa1043701f00124410009,0xf80a321244833a098984,0x1c042489e00170420fc1,0x489e001683c07c2087f0,0x6c23130921819130c4c2,0xa078201950da0a8984a1,0x284834100250606a8984,0xbe001e04a100d7800781,0x101fa2e12830680f8223,0x40094103e094103407c,0x80941bd8607c204907c1,0xbc19426281d03284c248,0x3c178060a1109f000e01,0x86c220a0e01b81d233e1],#[0x6065098490c1c037826,0x8810f08c84c442612422,0x50c0f8222043f4303e10,0x43d0c040078460300f86,0x90dc1613094181942612,0x78007c44c24880f88b84,0x8c4c248986780f800902,0x98d446433130922037b0,0xc2484093437808700f88,0x92341d83244c248844,0xb13094161dc33c07c1f8,0x269252488750cf802263,0x7e00248be001a03c0c,0xd4984908c984b0b81381,0x609324c1f860fe4b8490,0x28280ae05c9f8006e124,0x90670303732612453261,0xf800921a19703e00248,0x6e07c00490cc984909c,0x40e83f001206f000d01e,0x32612423261242c3b867,0xc3d04043c2706e0a64c6,0xe000a83905c2b8007a84,0x83e080e837228064405a,0x7c08403a0de09a191009,0x21fc098c413110ea1982,0xac041307c240882e0f83,0x30c0e81121fc09098ac0,0x219b05601098a43cc261,0x62024411608226171612,0x98c443098448c90982c2,0x3098a1201209a709e030],#[0x601c16131012085705e0,0xc980c4d40fe02060421e,0xa282181fc042389c0413,0x90cc4c5135c078003405,0x9a01fc03808909c0cf80,0x501d032c4f42d8262e38,0x49210342760ac4837101,0x4232c234168906e2b010,0x93411191d4150105c0b4,0x28441b8a2788dd08b000,0x10241280825080fb1383,0x709b8406e124530184dc,0x8160cb8270184c150b06,0xf80832291ac26e13c004,0xc058243ec4c641ee0b09,0x83a303732e110305406f,0x9432e381921e40bc0193,0xe819327c17410]]
def g191H8 := limbs80 #[#[0x66440b0204c821e0c0a0,0x1801f3a0c0270dd86800,0x91c41435d40001249500,0x128a12a411413e169402,0x2000cef99140010efe0a,0x8655cd50000e0440b946,0x6157600012abc4d02970,0x91c7b42fc3700035690,0x26d835b03986fcade1c2,0xe4a00016c6a2ae100816,0xac2c000d224c18082000,0x60005855c1a00000002c,0x9865719eb09c0b4ec1a4,0x1938e800241742300072,0x559c9641a000002b012e,0x6b50004780001a2f0004,0x800381f643b01c2a58a3,0x22c00059c6009072431,0xc30ac000000000703109,0x3a82400049bc00151110,0x97103a800f5f71b246ac,0xe2400070f0818000ccb4,0x510aac48644348c115ad,0xb471a25111187e081202,0x3c665024578d9]]
set_option maxRecDepth 16000 in
def g191D9 := limbs80 #[#[0xf695254120f395454110,0xf3954581509bd85dd120,0xb3f8655150e796558150,0xe756558551f555354531,0xff1214c1109df835d951,0xfb9544c110ff1514c110,0xdfb754c110df9754c110,0xff16154110ff12154110,0xdf97254110f795254110,0xdf97354110dfb7254110,0xbfb8354110dfb7354110,0xf796554110fb96454110,0xdfb7654110df97654110,0xbfb8654110bf98654110,0xdf77548510df57548510,0xdf77254510df57254510,0xf755354510bf78254510,0xdf77354510df57354510,0xf756554510fb56454510,0xdf77654510df57654510,0xbf78654510bf58654510,0x9fd874c910bf7814c910,0x9ff835c9109fd8754910,0x9fd83dc9109ff855c910,0xbf78154d109fd85dc910,0x9ff825cd109fd8754d10,0x9ff855cd10dbd545cd10,0xdbd54dcd109fd82dcd10,0xdbd76551109fd85dcd10,0xbbf8655110dbf7655110,0x9fd8759510d7d7559510,0x9ff825d5109ff8759510],#[0x9ff865d5109ff835d510,0x9fd83dd5109fd82dd510,0xfe962541209fd86dd510,0xdf97654120f796554120,0xbfb8654120bf98654120,0xdbf7454520dbf744c520,0xd7d7559520dbd65dd120,0x9ff87595209fd8759520,0x9ff865d5209ff815d520,0xf795258150dfb7158150,0xf3d544c550dfb7258150,0xe7d6558550f3d5458550,0x9fd82dc550f3d545c550,0xdbd64dc5509fd83dc550,0x9fd86dc550d7d65dc550,0xd7f7654950d7d7654950,0x9fd81dc950e7d6558950,0x9fd86dc950d7d65dc950,0xf7b8059550f3d7655150,0xf3d8459550b7f8259550,0xdfb805d950bfb805d950,0x9ff825d9509ff815d950,0x9fd82dd9509fd81dd950,0xfb56454531fd56354531,0xdf57654531f756554531,0xbf78654531bf58654531,0xbbd8655131dbd7655131,0xd7d7559531bbf8655131,0x9ff87595319fd8759531,0x9ff865d5319ff805d531,0x9fd82dc151df561dc151,0xdbd64dc1519fd83dc151],#[0x9fd86dc151d7d65dc151,0xdf77358551f755358551,0xd7d7654d51f3d6454d51,0xe7d6558d51d7f7654d51,0xdbd64dcd519fd80dcd51,0x9fd86dcd51d7d65dcd51,0xb7f8359551f778159551,0xbf7815d951f3d8459551,0x9ff805d951bdf835d951,0xddc835d951df7815d951,0x9ff835d951ddf835d951,0x9fd83dd9519fd80dd951,0xdbd74dc165dbd745c165,0x9fd81dc165bbd84dc165,0xdbd84dc1659fd82dc165,0xdbd745c565bdf835c565,0xbbd84dc565dbd74dc565,0x9fd83dc5659fd80dc565,0xff9524c110dbd84dc565,0xff96254110ff93254110,0xff98354110ff98254110,0xff53254510ff98654110,0xdfd754c910ff56254510,0xff58154910dff754c910,0xdfd7354910fed6254910,0xbff8354910dff7354910,0xdfd7654910f7d6554910,0xbfd8654910dff7654910,0xdfd8754910bff8654910,0xdfd53dc910dfe8754910,0xbff825d510dfd65dc910,0xff93154120dff825d510],#[0xff98154120ff96154120,0xff5514c520ff98654120,0xbfd854c520dfd754c520,0xf7d5354520ff56154520,0xf7d6554520bff8354520,0xbfd8654520dfd7654520,0xff98059520bff8654520,0xdfd8759520bff8159520,0xdfd865d520dfd815d520,0xff97158150ff93158150,0xff5614c550ff97258150,0xdff724c550f7d524c550,0xf7d654c550fbd644c550,0xdff764c550dfd764c550,0xbfd874c550bfd864c550,0xf7d5258550ff57158550,0xbff8258550dff7258550,0xbff8358550efd6358550,0xbff8758550bfd8758550,0xdfd725c550f7d525c550,0xdfd735c550bff825c550,0xfbd645c550bff835c550,0xdfd765c550f7d655c550,0xdfd62dc550bff865c550,0xff98058950f7d7654950,0xdfd8758950f7d8558950,0xf7d655c950dfe8758950,0xf7d8159550dfd765c950,0xf7d8259550f7f8159550,0xffb805d950f7f8259550,0xbff825d950bff815d950,0xdff815d950dfd815d950],#[0xdff825d950dfd825d950,0xf7d8059551bff825c151,0xdff715c165dfd715c165,0xdff725c165dfd725c165,0xfbd745c165bff825c165,0xdfd82dc165bfd82dc165,0xdfd80dc565bfd80dc565,0xffd6354520ffd654c520,0xffd8654520ffd8354520,0xfff8159520ffd8159520,0xffd724c550ffd624c550,0x21001c0000ffd7258550,0x3d806a80b40108018c0,0x9030405c00af01470242,0x881ff03a806f40d5819,0xa74145827904b008f01,0x506700c7017d82df057c,0xde83a607140d901a9034,0x108420503f307cc0f501,0xc091411cc233044f0866,0x8a04fd09ae1300254849,0x16082b8055e0a8e14c02,0x30ba417002d985a60b28,0x3f86630ca218ac30785f,0x1c6837786ba0d461a443,0x30fce1f183d507840ea8,0x5b888c10fe21b441c080,0x25984a0091f11e823384,0x313f827944e989bc132c,0x548a9c14d829545178a1,0x2d245968b1615f42b505,0x17d22f0c5d38b8b16e8],#[0x488c7018b2311c6158c0,0x34246768cdb197e32a06,0x11b3435f86b38d461a54,0x198e171bf637a46e90db,0x3afc7518e871ce0393c7,0x71e963ca87848ef21dc0,0xfe8fe11f8a3ea47c40f6,0x423883b905b207440787,0x62234440c87390d02154,0xde91a1230a45908a4113,0x494c91b921b241247a08,0xa25e64b7095d929524de,0xc3936b269e4ccc990930,0x4fe89f693d6276a4e789,0x328ee516ca22142d2836,0x99950329b052b4a50149,0x5878af495b92b1255a0a,0xe2e265b64b4f966a2c88,0x1217f92fa65e78bb9973,0x63b0c6318af30f46128c,0xc334065fccaa19293224,0x331a54345c680ccf119b,0x6c40d729ac4353c6a08d,0x437886ea0dc61b6b368a,0x569c7d38ae7100e0d1bf,0x7624eac9d243a067338e,0x93c707870f029dd53b5e,0x9f9f0a3dbe7ad0f421e5,0x7fb8fe41f9d3ee47d30f,0x8413a822d0352044401e,0xbba1514260843d06fa0c,0x98b111a1fd43b886c50],#[0x9c107c098fc203381094,0x9c130a090dc000bc370,0xf09c103343026304dc37,0xc90dc2705c020b0b930e,0xc2704c301a098c0403a0,0x2f07c085c248303433,0xdc1f030120b11f00249,0x707c0d0d82847c009038,0xc04624860a830098942,0x90985a2509420262486,0x203209894185c1d89218,0x41f09409910cc27c0094,0xa098941833c270108e0,0xf09c0433428940882640,0x248d0ce0509a30248a12,0x17092185d0c83309a30,0x33c00943604098941a3,0x100b09f00250c0470781,0x43433c1823c00942c338,0x7c250a0e833c1e05c009,0x9894142625040ce05800,0xa08894898e02a2625070,0xd094898bc005b4250,0x989226020c626250816f,0x6250411e262486028318,0xe2e2509c06038b894222,0x8989428238b894180b80,0x40d41789894210980603,0x50781001098922426250,0x1b87424262484004262,0x4263e040042624880380,0x989427001e0220830a25],#[0x3e0200626248b806038,0x48989226041ba261d88,0x226250615876248606e,0x411e262487008701c860,0x68262506250721426250,0x42e05c000d80e2e250c4,0x1898922e05808198989,0x780850a25226380f808,0x898942847898921e05c0,0x921800898941e0400603,0x994000238989420561d8,0xb833c27048fc32c350a0,0xc0709c1032c342640701,0x9c1088c350a09961c06f,0xb09920ef00128490cf0,0xe1c03a0c86fc2704c35,0xc0a1c06fc2007c130c1f,0x44d0a890d4170dc2a244,0x9c130cc2c242d354170d,0x4fc007dc270543226570,0x7054350a89940d832140,0x989218881f02007f01c2,0x9c130c1f110989410008,0x27c009420200780e0070,0xf09c143a1f50c098f0ec,0x3f09c143b4303209900c,0x82d048cf0d44a2630501,0x20cd094109343094898e,0xc0cf01416021762e249,0x35435120c894898e8c9,0x8989218208b8681f0941,0x2e25080700e1a07c2047],#[0x80f80801898942f000ce,0x240a8e87dc2704c34263,0x44fa330993c2704c307c,0x2625040c90c82f01c270,0x6fc0709c130c0cc2644,0x801fc2704c3033098e14,0x2489c2704c3033098a0,0x14309424a262f060cf0,0xf09c101a2550c24a2647,0xc009228328408024890c,0xf8080189894283a0cf07,0x2007f09c150d82a26380,0x150c1f10c10618989420,0xc09228200780e00709c,0x922030c98921835c1f02,0x897c0f00248dc1f030c0,0x2489c1f030c092200bc1,0xb40049498962f07c0c30,0x926468962e0449896180,0x370625f028c09236041b,0x248dc1f0207f00258a0,0xc9896200f81707c0f0,0x489c1f0213f00258ac08,0xc20342492635030052e2,0x92185e8c52624881ff01,0x80d40f014b892281c498,0xc092280f40801498922,0x611f020c092370611f02,0x9228301a32624894370,0xa7030c0922f0611f030c,0xd707c08690c09237061,0x1a3262488183262506],#[0x48dc1868c37030c09233,0xc00922b0dc1f0211c302,0x41a703c0092300bc1f03,0xd8101a1bb26248dc1e0,0x902835c1f03c00922c,0xc0800c98922f07c081fc,0xa0f035c1f03c0092300e,0xf00240dc1f0207f00240,0x8468c0922809c1f0207,0x258a00034c98942707c,0x9582892498fc1f020870,0x8158292624890ec33830,0x4b892201d8281a498922,0x782e0c25092498a0201f,0xf07c0f00240a00126248,0x2a1c86d081bb26248d82,0xa498922a1c86916c9892,0xd4c504c9892401d8281,0xf0211930248dc230382e,0x168942b00c98921b09c1,0x38105c098922a3781026,0x7c38220ce0409894283,0xc0923c2224f09c002781,0xc89430320a8110985c8,0xc11a2624880ef0781700,0xc2625080d02289894212,0x2507c285c1c892182c16,0xe4de0409894283509828,0x89420578106309892293,0x305817426248812a021c,0x6250883605c013709894,0xc26250c1c89410378142],#[0x20221f094193e4de0408,0xa250801c888007309894,0x8942b08085061d894284,0x2504898941210c2c230b,0xcc13010cd0acc4264226,0x490cb0542b0d09901230,0x30816c26c107c485ac20,0x9b12c307c5079c0022c3,0x4c0c1c033c27040e86f0,0xa89d304e024d04ec2e26,0x264a368cd0d4108013b0,0x384d6021790c13b0a4c6,0xe004109211b0d42e2651,0xd13824e264c0e4f13580,0x80f0c4c135898f808464,0x24d0954130d8b9411821,0x542a265e2642e038009,0x3e8e8874270016846c35,0x92420474130d42e265a,0xa30c4d626413c4d60380,0x4350a8b941690980e001,0x640700e83289f09c106f,0x580b05c0093c250b4362,0x4a12227c27054350a8b9,0xc27c3700c487c38881f0,0x2427c0312c307c43041c,0xc131300b30248fc27042,0x5c190dc003225130ec32,0x409d0c1f150e822c123,0x9220701bc3a0cb01c27,0x2368cd12898f80e264c,0x4004e89a334c0f43505c],#[0x92450544a26248943505,0x908ca104350544e034c0,0x23a8cd0580d1281d3024,0x248a81d0544a334c0923,0x68c930248f80e27c0096,0x23c0232250c1785643f0,0x2368cd05432264035c18,0x1d05432268c8e2484942,0x248a0ca262487420641,0x27c004a250b80e261713,0x50424f07c0232250f80e,0x410e127068cf00248c42,0x1e7000d50d420234107c,0x224a274370144d041f14,0x94898921e07c38790d42,0x6038985c4c0923023c00,0x1f0a1743389930248a84,0x7c003225130d21108894,0x250e0d022845044370,0x78250e8e90c0ce27417,0x98681f080d7060890dc0,0xc103a0cb12c307c3c001,0xa8cf09c1027828884f09,0x9c14260d88830701b83,0x501387c8c60a22148cf,0x27044f87c3427c2705c0,0xc27050bb0c1f141404fc,0x2c307c48701b8360cc11,0x9238701ba3b4042744b1,0x9238350cb0980f001b8,0x4a2e490c89b050ce03c0,0x2227c27044f87c2550c2],#[0x60cf00248b0ca268b892,0xfc1b05c0432250c0ef0,0x7050ea26170934307c41,0xcb0980f06c17002513c2,0x80f06c1700251024c3b0,0x5c00881f226443b0ca11,0x930ec3289941c06fc270,0x894150d8286fc1701c20,0xcc0cc1b0224f00250e49,0xcb0940d07c006e24900,0x24412340d27c0092443b,0x7d8360a250924b8f0ec3,0x43b0c9118292e248c220,0xec3249f09c160d8292e5,0xcc3a86926248e128490,0x782a3e8d92e248c8760b,0xb03c0092470049892192,0x9f00248982d048ea33c1,0x80e00c286f44e2e4b02c,0x501341a05a321043505,0x384d6024c01e578d80e0,0xb0980e002413c4d01e39,0x9d0ac2603803041be2e5,0xc105542e2e40904f1358,0x289d121b8c4360380626,0x1223344a263a3f4123,0xb00125041ea264237413,0x4f2368c]]
set_option maxRecDepth 16000 in
def g191H9 := limbs80 #[#[0x2805210ca020047000a1,0x8067088c0080c121460,0x2401710650013039cc0,0x216bb20001000203b824,0x462582ed3002001802,0xa063200070ce613a40e,0x200822088259061003fb,0x1b4842c8290902004020,0x160e7c1160000100ce5,0x1b287275348caf461a00,0x160c54127b10ca0dce1,0x1302222140000000000,0x0,0xee000000004ce4000000,0x280000358450ac000145,0xe4fa0000000084,0x8992213e000000,0x47c02f41400000000000,0x9a0000a1bec1c20001e8,0xfbce1a00000477403231,0x4d60fa4831208ff02149,0xfab4935dd7c14e0094a1,0x638971e5ba8105417f6c,0x1c968000160e4000181,0x8e40000e10000,0x8380240001a51f000c00,0xc300180000000029dc80,0x1018841b1011f31bf51,0x1a20f74810f0a1e0fe00,0xfc6dbab19e8a026817ea,0x51c600000001e14800,0x6d207d6063e1e880de00],#[0x1c598000041,0x6c000000000000202a00,0xa6000044b1620e604d64,0x98c20a000000a40000a1,0x887732000001f5,0x1a21c0000859c000000,0x1b8ae00000000000000,0x9de07b054da1cbe45600,0xa8018f00db60d32596b5,0xba81ff00b80000000060,0x1354d01aae0614a0a89,0x643e210301c0000000,0x1c42e0001e8d2000000,0x7ee43000000000000000,0x18a1216d1a44d231cb80,0xf60001187a000000004d,0x16157d09e0001c09b25,0x1e06aa932000081e000,0x1c109a0f220a2000000,0x60c4aa0093582000000,0x79e0b200800000000180,0xbaa0ecf1b7c934e5e801,0x944124e8d400018192d1,0x1e95780c8e1df71,0x1990dd81900000000000,0x1a10b31e6000041a8d6,0x6c0001e54bc16aa16600,0xd5840845560001447f30,0xec804784e87557941a81,0x4a000000000000000031,0x93c1c9e5bc0000000015,0x159ad1e0001a512c0],#[0x1a492000141f760be00,0x42000101e281fa000000,0xf9e049805b41c6000081,0xf8e57c0000c020c059e4,0x14096000190626c,0x44a0000060f87dd400,0x10942c055b0aa000000,0xa20001b4da000051c800,0x203c00018164a1,0x15e0001e0280000e6,0x1221a41eed8be00,0x13570e1d1e5e2000000,0x0,0x74a8feb5800000618a00,0x6d0111c91701ace91b60,0x3341860000a10c000165,0xd546a8f44085e84ee5,0xd00000e070b5ee000000,0xbd1035b47ed60a61dc40,0x31c19f412b1533811920,0xf0813be05155444878ec,0x1341b8b0ae0000000149,0x2e00000001009fe1b682,0xc07600000001c1bbcc,0xc194c8d0820800,0xc4360000202cc19800,0x6c41ea0000e5e7848800,0x48e00000000000060,0x55621f819c0001a1d600,0x10a08000010500001a1,0xb1ac618400,0xd6e0e261460000000000],#[0x12244c400a0000000135,0x8a0000d1fa0000000180,0xae000021976217e4a700,0x64a821d80000000141,0x1000e8554d87d45f400,0x3ed01a00000000a1cc00,0x3800000000c814000160,0xd3e5ec000064e6d0d5c1,0xb5540001202629,0x700000000170d8000000,0xb19921b3415000005d,0x180001005c0001719c00,0x1842724160000000090,0x94500000000000,0x54000058ac0000000000,0x20e1817bc8,0x80f4000060a0000000,0xf664ae00000000000000,0x51ffa0c3b4d20001a9,0x30000180cce206000000,0x3880e82219841a000100,0xc6a12e000000000001b1,0x417169e2016fe0,0x1259aa1828022000000,0xee000000000000000000,0x7a00000000252655e909,0x89d000019108e15cf0,0x1a169559b09eda48600,0x8192180000a0ac000000,0xf00000000001e4000041,0x488c000041,0x900001c1bc0000890200],#[0x1612c00019073e03860,0xba657ec4440000000000,0x9c01f800000001e00100,0x1c4e4209831a804,0x0,0x6000000014152092a00,0x7c0001205fd59e000024,0x77f8d4a1f20001014ba1,0x12e0ce0000454fe053e1,0x51bdc0b409294a,0x14a10c13600,0xd9a072754e710ea0ea00,0x51896580aa807960b660,0x5155e3a200611c30a444,0x9c55d4003ba087006589,0x42e0456462106aa03449,0x9a0000c130a88be13da0,0x5661c5a61ce1da208849,0x1a1a4000180,0x4e0001e1e6000180ca00,0x1e0000000002022a17e0,0x171efe18c0000000000,0xfc2a15e4642e1c000000,0x104c3adf40000000041,0x1b06eb1360000000000,0xf0000000000000000000,0xe1eca040b124c47b60,0xf3386c000101064ca600,0xc0d4004a00000001a4,0x87203600004844b54800,0x9c61d30015452255e735,0x10e017c5249595e160e0],#[0xd6b4ddc531c112e115c0,0x7e0000480a00000000e0,0xa60000220408a62cf328,0x3d21f4401c0000000160,0x3dc9f429e10145f53045,0x155ec75,0x101220000e1a000,0x21334174e480000000,0xe4a0fa4664a1de12800,0x122100001a15a000041,0xde0001e4214134000000,0xaf844b61ce000140c089,0x2285fb41b40001420de0,0xefe17260680000000131,0x7d449600000001e4b840,0x48f20000201a0000b0,0xb025340000f427406600,0x16005e51a219ac06e00,0x7d0dfb2c16c519bc7e00,0x808c0003f11071]]
set_option maxRecDepth 16000 in
def g191D10 := limbs80 #[#[0xd765539eaa2a16fdd120,0x8221fe4c110b7eecaa5b,0x10feaa2887f521443fca,0x5fd73442ffb92217f5c9,0xebaa21ef55110bfee688,0xd520ff2a0905ff75442f,0xa85ff71543fcb02a17f5,0x3deb22a17fdc950efaa4,0xfdd950bfaeca877d6554,0xea98fbd544c7faa8a637,0x547fab0aa37fdc151bfa,0x3ef59151bfee6a8f7d53,0xfeeca8dfd76547beb2aa,0x74596ffb8acb7fdc165b,0x221ff54910ffa64887bd,0xffae6887fd53443feb9,0xfd31483febaa21ff5951,0x98aa1ff59520ffaa2907,0x950ffae2a87fd61543fe,0x8ffd76543feb92a1ff58,0xfeb1aa3ff5c151ffaca9,0x5c165ffaeca8ffd73547,0x2b2ffd71597ffb82cbff,0xd505101bc066000ffee,0x8a384a41fb0d685c4246,0x246220e8f846f033c17b,0xd9890bd05ac2aa941c97,0x687e63c31d28e1c6d233,0x1626e92c691547122510,0x86cbcd5bb2c7d590a715,0x6e135f5a82cea65731a5,0x6016fb47aa3b89d16e2b],#[0x98d945b62510ec84f416,0x84c104859874aba4e520,0x8143386c260826361b0b,0x4d0c0d17098243414262,0x2118ac26490c1184c10,0x86700858104c94405423,0x1408e00124a098d8408,0x4e003411808610b13251,0x2811030160584c012826,0xe182f0186c2e10221318,0x42207810ac0c0580c4c6,0x60301403831c04430385,0x89928b8361204852504c,0x1a0c8470006812160318,0x5098e2042e0f004a088c,0x90a13270186c2608328,0x8082901b0c8fb0186c26,0xa603240743384c104d0d,0x43e0992070320b003489,0xc84c60d8670005c36130,0x5054304c6c061b09820,0xc260a03804345c98ce13,0xa0380434162648200a19,0x3c121b0019183a19c260,0x1b07810d2146e181b098,0x496182a048dc32152618,0xa20381a0383c0c85c1e0,0x24a03819038024c61261,0xf06b0602c088d0d05c01,0x381a02e0f022e2486080,0x493249183c0e18341814,0x360092489d1c1882a1a0],#[0x49303405c1e0469024,0x6809830b40b02868288f,0x2dc260f0286c006870f0,0x92a0a0940e020c932492,0xb84c1a0b0306c0124903,0x11281b0682a4c92481e0,0x2c11251242618241d84c,0x4da16044a09961688c09,0x264a143711c041b0811,0x408c043113250e1408a0,0x242a0808860764a18388,0x8034090a1180e022e4a,0x8898e1a418670011250c,0x250b132d05014061b0a9,0x50b4340f80e013482c32,0x3001bc4f0982432162e,0x44c66038689c153048e2,0x60a4943262264a303282,0x25064a0f46700194140,0x4c91e06822864260d058,0x407c329f8ce130486828,0x8e1b0ce030c13c26087c,0x4b203b84c1e090d800c,0xb9286034086e85c1e063,0x34340c12470c847001a4,0xc1e041e18258f8310604,0x30686c0e001e4924381a,0x6256020a9724961e0d21,0x52e49183a19c2609030,0x82c08df0049280d05c02,0x60700491c3c1a82a1306,0x1a0b8341]]
set_option maxRecDepth 16000 in
def g191H10 := limbs80 #[#[0x60000040830001c6000,0x20010050c11800530420,0x48100008600200004b14,0x456070402c0242009002,0xb1804c43890c704424c5,0x7c019004038219118d2c,0x370310620e004205000,0x21c148104820204a0870,0x10e0089cb08908018404,0x645c79800470804806c3,0xc7e440c22000817050,0xa22e206de0960ae3000,0x40000b2c5d0bf00e7000,0xc00710b89809d4e,0x7415c0f900007030000,0x3b470f68d7af490df000,0x29461e4c1001312b5a51,0x3072ea4712d80000711,0x543d90fb0087a0ed000,0xe23000004af9e0b5aac,0x86af1000020846cb3000,0xa110cccae20184867e07,0x594c310690000000030a,0x8a0a7000000000000900,0xc42b12a66b81d000090a,0xe08a000060a1b01a70e,0xa0000b83c00000000000,0x2400800000000d033b8f,0x29829a49b0000e0d5b42,0xc54d0640d481c9047223,0x60505000050b442aef03,0x82256d0152075520de0d],#[0x349f00000000d104c0c,0x7ca6121fb26fd27c000,0x6f11110630000e065000,0x5237c4e08265e8b1e4e,0xa20b00000000a2a6000,0x70000204cb8558017000,0xd0000709494570000221,0xb08f621400000000221,0x60cd000000006202000,0x8832b418a2d5e116000,0x5b83452bb580ed4c0000,0xf1080000d4f8d83d403,0xea0f7aa1c00000000000,0x70000565242f762ca820,0x600208b,0x10000000000000000000,0xb7486d07356719670409,0xb0280000a09d0c21a04,0x6d0dc2811c4100000000,0xe0ae1a575af298f8eea,0x10000f00de10ec8cd000,0xaeef0000585e521,0xbf09b002f210934ce000,0x258207aef507c402000c,0xeb880000000000000f51,0xd8b40099d44b0000d25,0x103700003ead0000000,0xe600b70eb00b6f003000,0x980d3501bf896a0a2ca0,0xfa074ba3920122115e07,0xf000068f990efe08980f,0xdf239c2274822d08dd4d],#[0x8d0d1021800002482c01,0xb0000840962a73114505,0x371003019a0c4087a583,0x7b0e332243c2ae8bfe0f,0x9a1140daa4e,0xa06000000000000,0x4d085b6b500000000000,0x3486644edf092d28e550,0xf70c2321300008016d2d,0x38990ad80000223412b,0xd810000,0xc0000000000000000000,0x803140dd0000705,0xf048000000fd0000600,0x99eab000040950000000,0x10000b0b92006806b10d,0xac03210a3f00aa0b0307,0x4a84102a8b8e0aba60,0x714a7e9040000b062e0a,0xea0cc5abfa4aa000024f,0x942d41cb710ca0000f08,0x9076943c241af093b2d,0x5a02372dcb10b0000000,0x14ec382,0x60000000058480000000,0xfb098cc3100000000c04,0xe70fe0000490d5029b87,0x885f248,0x6e8b008b510c60000000,0x4000070f09ad542e2151,0x84cb127152700000e03,0xe1a5666d30039624610d],#[0xaf05e901e0000aae150b,0xf12b6b056510fecb496c,0x124b589100003af7a0c,0xf417506800005097000,0x800003cb998887086000,0x7b4ff0000e0db1283d0e,0x53909000000000000806,0x26c3bb25324850000b28,0xc000020bc2267aa46d04,0x37ce60000c0010000b42,0x204f8080eeae503fa11,0x5107000000002aa7000,0x8052000000000000707,0xe082f303e821705b000,0x20f4204380e50000000,0x206c3000000008061000,0x410d890490000000060e,0xdccad20d2000050c3104,0x2809aa05000000000360,0x8941124d314eb504a262,0x4000058da702220fa823,0x4805c054ec10900,0xf9026000000000000000,0x107ea6189639427770a,0x5103b52120105bcb8000,0x3a02ef4586826560cf05,0x40000b02d84fec41b110,0x705ab0eaf07a068e382,0xc52ab24210000d0bb000,0xcf08b000010ac9036106,0x56009620a12230000c0f,0xe46c30f60000d22],#[0xd0e1000000e93040000,0x111000000000000,0xc0000406a00b34503000,0x96adc0000baf3fcb0490,0xf64ef72f8d0f822c9aad,0x2e30000b472905,0xb45030c1000,0x0,0x30f1000090a9304e000,0x743e00003252000,0x70000000010450000000,0xf416505100f5000058f,0x8f025000000000000000,0xf807f021ec898d400403,0xec28288f07254140c706,0x9000000000000000030c,0xd0add05340c,0x2e00c3907f0b20000000,0xcf23a0219c84640a53ae,0xa0000b83e464b64a9445,0x7000030de128c4077103,0xc2c400000000804d3ea,0xd0b7f8e638af7a26000,0x3910a0000e4560000000,0x9a08360a650a420c5920,0xc30e6b0660000607b74c,0xc8cb5b2260000721612a,0x320c1a6714d50000b01,0x4a23c00000000010d000,0xe122c3a7c0000b0e4201,0x2000000000000c2c3403,0x185380e00000fa1df0f],#[0x400f000000000000000,0x28afa400e048d308c000,0xba021b2a5303d62b2e22,0x4e431e66ff8b90000602,0xa1cab00000000901f22b,0x3000090c022ad4010240,0xef4fc702c00005057270,0xd4a0000000000000a09,0xa027d8a2021cf0c7000,0xf23500000000f059000,0x1746a124d00000000000,0x70000000019050000101,0x8c8d9a09f00002903125,0xe82,0x20ff024000,0x0,0x802af08800000000000,0xca07d0000843b0000000,0x20ba905de1060000787,0x40000000000000000000,0x7806470bd50ee52c010d,0x9aac0000c0d70000924,0x4000000005452445b000,0x1d041408100000000427,0x9c0b10000706e209cb10,0x6af82090000056c]]
def g191D11 := limbs80 #[#[0x31ff543fd20ff443bd54,0x948c1f003fd65ff547fd,0x6c3424102898f9cab461,0x2202050d0a30264800,0x6480c04342c241098f09,0xc0f00330c020b09041a2,0xa3040104c342c1c08,0x408302c00e350d060503,0x4241c1]]
def g191H11 := limbs80 #[#[0x962a2c03082004000c1,0x24680001018,0x3c66000f8781be826,0x400b0000000000,0x2cf00000000005af800,0x3018c0000000000000c3,0x246e91c0000003c,0xec03e0000,0xe008000,0x2406c210000000001e2b,0x10000a48c9c000d1e800,0xb0000000000000000046,0x193d0005a,0xd54001631000453c0000,0x60a00040ab0135aa0003,0x5917800000017c406c08,0x907c294001499a09,0xe0e00060a000,0x6b02200029b400000000,0xaf09f6ac0000000001c,0x4b2e59f078000b315,0x70e80000000000000,0xdc8000000,0xd00068b8000e38006000,0x124,0x483800242e00000000,0x868000000000000ad100,0xa6800000000000000004,0x8000000000d9c408c000,0xb16,0xfa3bc001f0a10e800000,0xb46000200dd7155],#[0x1f609400000000000000,0xe060dd954c0a0005,0x1d2c0000000,0xd03800072df834000000,0x1e50000291,0x0,0x61e000000000000000,0x161a000e2c89599c20,0xa265180003f58aaa0000,0x50e790a1280000003441,0x1a160000000000000539,0x6a88000000000704400,0xb0003c5c00061400,0x1b0000d4200000000000,0x47e0000000930001a328,0x38d40000000ea2,0x8000a070000000000000,0x1f1203640000000003c5,0xbc00000000000028b447,0x240000001c200000006a,0x23400000000058a7833d,0x9e0000007,0x7430000]]
def g191D12 (j : Nat) := if j=0 then 0x305080c101003ff else 0
def g191H12 := limbs80 #[#[0x2c000000002a151783,0x513810014de8c0092c00,0x1821afb10549100000,0x1c81195d]]
def g191L : Nat → Packing
  | 6 => (3,6,7,0,0,7,0,g191D6)
  | 7 => (57,5,7,0,0,12,0,g191D7)
  | 8 => (272,4,7,0,0,14,0,g191D8)
  | 9 => (279,3,7,0,0,15,0,g191D9)
  | 10 => (64,2,7,0,0,13,0,g191D10)
  | 11 => (7,1,7,0,0,9,0,g191D11)
  | 12 => (1,0,7,0,0,0,0,g191D12)
  | _ => emptyPacking
def g191I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 11 0 6 2 0 g191H7
  | 8 => lookupWord 27 137 7 13 6 3 g191H8
  | 9 => lookupWord 133 857 5 16 9 3 g191H9
  | 10 => lookupWord 146 877 6 16 9 3 g191H10
  | 11 => lookupWord 32 331 3 13 6 3 g191H11
  | 12 => lookupWord 4 29 0 10 3 3 g191H12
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
def g223Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x12,0x28137228137228137228])),(BitVec.ofNat 85 (word80 [0x10,0x20135020135020135020]))),((BitVec.ofNat 85 (word80 [0x1d,0x6c0f5d6c0f5d6c0f5d6c])),(BitVec.ofNat 85 (word80 [0x1c,0x68055c68055c68055c68]))),((BitVec.ofNat 85 (word80 [0x4,0xea4c04ea4c04ea4c04ea])),(BitVec.ofNat 85 (word80 [0x4,0x4a0c044a0c044a0c044a]))),((BitVec.ofNat 85 (word80 [0x1,0x536a61536a61536a6153])),(BitVec.ofNat 85 (word80 [0x1,0x136a21136a21136a2113]))),((BitVec.ofNat 85 (word80 [0x1a,0x87201a87201a87201a87])),(BitVec.ofNat 85 (word80 [0xa,0x85000a85000a85000a85]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x5,0x1f0a501f0a501f0a501])),(BitVec.ofNat 85 (word80 [0x1,0xe02100e02100e02100]))),((BitVec.ofNat 85 (word80 [0xa,0x94858a94858a94858a94])),(BitVec.ofNat 85 (word80 [0x2,0x84008284008284008284]))),(0x0,0x0)]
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
def g239Y : Array (Bits × Bits) := #[(0x7e19101f864407e19101,0x1e110007844001e11000),((BitVec.ofNat 85 (word80 [0xc,0x1aa88b06aa22c1aa88b0])),(BitVec.ofNat 85 (word80 [0x4,0x182881060a2041828810]))),((BitVec.ofNat 85 (word80 [0x8,0x8069e2201a7888069e22])),(BitVec.ofNat 85 (word80 [0x8,0x28e2000a3880028e20]))),((BitVec.ofNat 85 (word80 [0xb,0x122572c4895cb122572c])),(BitVec.ofNat 85 (word80 [0xa,0x2017280805ca0201728]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x2,0x2156888855a222156888])),0x20460808118202046080),((BitVec.ofNat 85 (word80 [0x12,0x8463c82118f208463c8])),(BitVec.ofNat 85 (word80 [0x2,0x461880118620046188]))),((BitVec.ofNat 85 (word80 [0x15,0xc582457160915c582457])),(BitVec.ofNat 85 (word80 [0x11,0xc180047060011c180047]))),(0x0,0x0)]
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
def g247Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x2,0x929053a16820929053a])),(BitVec.ofNat 85 (word80 [0x3,0x1000432140301000432]))),((BitVec.ofNat 85 (word80 [0x1,0x13c1560bb90113c1560b])),(BitVec.ofNat 85 (word80 [0x19,0x13c1540a195913c1540a]))),((BitVec.ofNat 85 (word80 [0x1e,0xe244f40c40fee244f40c])),(BitVec.ofNat 85 (word80 [0x8,0x4200f00800c84200f008]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x18,0xa6c329959a18a6c32995])),(BitVec.ofNat 85 (word80 [0x10,0xb8c309858a30b8c30985]))),(0x2cb68aa0c3202cb68aa0,0x2c360280c2202c360280),(0x5321240400005321240,0x4300200400004300200),((BitVec.ofNat 85 (word80 [0x5,0x501849c72c45501849c7])),(BitVec.ofNat 85 (word80 [0x4,0x80080945200480080945]))),(0x0,0x0)]
def g247C : List ColumnInfo := [(2,0,245,0,10),(32,0,215,0,10),(64,0,183,0,10),(1,0,246,0,9),(4,0,243,0,9),(16,0,231,0,9),(128,0,119,0,9),(18,0,229,0,8),(130,0,117,0,8),(0,2,21,224,7),(0,16,162,69,7),(3,0,244,0,7),(5,0,242,0,7),(6,0,241,0,7),(1,16,162,68,6),(4,16,162,65,6),(17,0,230,0,6),(20,0,227,0,6),(128,2,21,96,6),(129,0,118,0,6),(132,0,115,0,6),(144,0,103,0,6),(5,16,162,64,5),(21,0,226,0,5),(131,0,116,0,5)]
def g247A : List (List Nat) := [[],[32]]
def g247D7 := limbs80 #[#[0xb92c0887385c96258110,0x21cd163dc9604439a2c6,0xdb804c910f68b1b04b02,0xf886812acf03c006fc5,0x2564f0f886c1f942c12f,0x44b97c36485f88572e0c,0x693833519427c0f0d93c,0x80]]
def g247D8 := limbs80 #[#[0xef16258110ed16358110,0xdf37258110df17258110,0xbf3804c910ef16358110,0xdd5635c910ed56358910,0xdd563dc910dd6635c910,0xfc9324c120dd663dc910,0xed96358120ee96258120,0xcdf7658d30cdd7658d20,0xedb8058d60cdd63dc960,0xff18258110ff13258110,0xfe9624c120ff18358110,0xff5764c910edd635c960,0x4590970f81742101f000,0xd1772b04f4911071d033,0x5f480865011eb3a06e4c,0x44c4a2c5b87887a653f2,0x613e516128be164e2219,0xa6e1e21f945993878848,0xc991f8788586e516640b,0x88586e60e4be1e231182,0xa4c3e1e2121b032c4b87,0xb1a362f0d959b8788765,0x93878a2c66665e1a4e28,0x7032ae0e1e21719959a,0x1e28c201b945b8387883,0x838789307150e6513e0e,0xc6e1e0c3e20f14504e97,0xe1e2161447838693884,0xe213262f8788385c543e,0x84c5878b496564c016e1,0x5e10ce20f1c41262f878,0x14504f8387885866614a],#[0x312a488309]]
def g247H8 := limbs80 #[#[0x590000000000,0xe30000000000000000,0x0,0xe000,0xb4f20000000000000021]]
def g247D9 := limbs80 #[#[0x772442fab9221fc58110,0x1ac1f598d10faac6885f,0x10feac4887f5324436eb,0x7f573443fab1a21fd5c9,0xcb0241fe4c120feaec88,0xcd20fbcc6907dd63483f,0x987dd324c2febb2417f5,0x2febb261f758d30bfee4,0xfdc960dfac4b05ff764c,0xe0b1dff735837eb1ac17,0x4c3efb82c7f75c163bfe,0x1ff5cd60ffae4b07fd62,0xe4bd93d1f02cc4183e00,0xa7b115c2aa940a4340a6,0xcc99331c2203fb7a4e6d,0x7c4f7fae759eacf48a7c,0x905e1c4988debadf43e5,0x795243258711624992cb,0x622c496ca930e21630d1,0x2a6c38894b0c94b81853,0x61e1c188b104a5c0c90d,0x2c1c0cc3b0e22e4130c9,0x1012269796192c388b15,0xe22c40e1a95261c42c91,0x3e1c448b0a2c4c04a9b0,0x388b8c232e413871181c,0xca5b026c3886103c260c,0x51e9618e4d830e298513,0x7117161a64b830e29839,0x4d3652d830e21848ac18,0x21e405062b061c45c628,0x878d81361878878d8706],#[0x27026c388b8a9b061878,0x22639449949c3c187116,0x25c1871161829649830e,0x88a96152e1c10f10f183,0x52c346c1851e21e323c1,0x26c18710f2e305478311,0x4cb0e53296c0330e2264,0x2a43061c4]]
def g247H9 := limbs80 #[#[0x4144c4100a9808200f,0x3282d6211ace00000f34,0xcb5415d78f41d80003,0x53000559480000210c20,0x9097d1c840000000c59,0x38090a0000055ea6003,0x294000]]
def g247D10 := limbs80 #[#[0x30ff483de63f758ff510,0x2c661b003fd63ff583fd,0x5cd2c81c31113e84331,0x2c314038b24634304438,0x12b0734b04311844918c,0xd0c111080930a7870c11,0x24628d0c112c4272c818,0x1]]
def g247H10 := limbs80 #[#[0x26400000305705,0x7000a240000000000000,0x2219c473f6336ed4,0x6c00000001534000000,0x32c800a03,0x7130000000000000000,0x44ceaab180,0x63400000000000000000,0x490,0x1920000000000000,0x20000000000000000,0x71c49242c00000000000,0x9b60000000000000000,0x10a00,0x4bc000488000,0x15413c00000000000,0x30fe2c0000020500000,0xb3a000004033096380,0x25c00000000000000,0xaa1c0000000000000000,0x241000000000000dcf8,0x4c000000000000000000,0x600f1a00000515810003,0x18681400000]]
def g247D11 (j : Nat) := if j=0 then 0x3148308803ff else 0
def g247H11 := limbs80 #[#[0x8db010360400004,0xe0c003980209940]]
def g247L : Nat → Packing
  | 7 => (5,4,5,0,0,9,0,g247D7)
  | 8 => (24,3,5,0,0,11,0,g247D8)
  | 9 => (33,2,5,0,0,11,0,g247D9)
  | 10 => (7,1,5,0,0,9,0,g247D10)
  | 11 => (1,0,5,0,0,0,0,g247D11)
  | _ => emptyPacking
def g247I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupWord 1 53 0 8 3 1 g247H8
  | 9 => lookupWord 7 47 6 10 5 1 g247H9
  | 10 => lookupWord 12 179 2 11 6 1 g247H10
  | 11 => lookupWord 2 17 3 8 3 1 g247H11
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
def g251Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x13,0xcc4308c9e6218464f310])),(BitVec.ofNat 85 (word80 [0x13,0xc4010889e2008444f100]))),((BitVec.ofNat 85 (word80 [0xb,0xc4108175e20840baf104])),(BitVec.ofNat 85 (word80 [0xb,0xc0000165e00000b2f000]))),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x4,0x5626c3822b1361c11589])),(BitVec.ofNat 85 (word80 [0x10,0x1606cc880b0366440581]))),((BitVec.ofNat 85 (word80 [0x18,0x9166a44c48b352262459])),(BitVec.ofNat 85 (word80 [0x8,0x1066b364083359b20419]))),((BitVec.ofNat 85 (word80 [0xc,0x2b0932161584990b0ac2])),(BitVec.ofNat 85 (word80 [0x4,0x29003212148019090a40]))),((BitVec.ofNat 85 (word80 [0x6,0x3b8064131dc032098ee0])),(BitVec.ofNat 85 (word80 [0x4,0x2b004412158022090ac0]))),((BitVec.ofNat 85 (word80 [0x1,0x20fc58a0907e2c50483f])),0xf80000007c0000003e),(0x0,0x0)]
def g251C : List ColumnInfo := [(1,0,250,0,10),(2,0,249,0,10),(16,0,235,0,10),(32,0,219,0,10),(64,0,187,0,10),(0,16,170,65,9),(8,0,243,0,9),(128,0,123,0,9),(0,8,81,162,7)]
def g251A : List (List Nat) := [[],[96,81]]
def g251D9 := limbs80 #[#[0x61aa02efb92c777dd932,0x5d33c709c6174cf1c2]]
def g251D10 := limbs80 #[#[0x3484803fd62f758fdd32,0x6449cb38d20318b49c60,0x10539a909c]]
def g251H10 (j : Nat) := if j=0 then 0x172 else 0
def g251D11 (j : Nat) := if j=0 then 0xec862043ff else 0
def g251H11 (j : Nat) := if j=0 then 0x5c84 else 0
def g251L : Nat → Packing
  | 9 => (2,2,4,0,0,6,0,g251D9)
  | 10 => (3,1,4,0,0,7,0,g251D10)
  | 11 => (1,0,4,0,0,0,0,g251D11)
  | _ => emptyPacking
def g251I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupWord 1 2 0 5 1 0 g251H10
  | 11 => lookupWord 1 3 0 6 2 0 g251H11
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
def g253Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x8,0x719c0438ce021c67010e])),0x61900030c8001864000c),(0x0,0x0),((BitVec.ofNat 85 (word80 [0x10,0x9651284b289425944a12])),(BitVec.ofNat 85 (word80 [0x10,0x1441080a208405104202]))),((BitVec.ofNat 85 (word80 [0x13,0xb408c9da0464ed023276])),(BitVec.ofNat 85 (word80 [0x11,0xb40848da04246d021236]))),((BitVec.ofNat 85 (word80 [0x1f,0x8aa20fc55107e2a883f1])),(BitVec.ofNat 85 (word80 [0xf,0x822207c11103e08881f0]))),((BitVec.ofNat 85 (word80 [0x8,0x4862f424317a1218bd09])),(BitVec.ofNat 85 (word80 [0x8,0x820b404105a02082d01]))),((BitVec.ofNat 85 (word80 [0x4,0x2c28f21614790b0a3c85])),0x808f004047802023c01),((BitVec.ofNat 85 (word80 [0x7,0x30713818389c0c1c4e0])),(BitVec.ofNat 85 (word80 [0x6,0x20603010301808180c0]))),(0x0,0x0)]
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
def g255Y : Array (Bits × Bits) := #[((BitVec.ofNat 85 (word80 [0x1,0x78c1518450cc102085fb])),0x840510814a0100084f2),((BitVec.ofNat 85 (word80 [0x2,0x704864a8c952745247a])),(BitVec.ofNat 85 (word80 [0x6,0x1140968a80852641045a]))),((BitVec.ofNat 85 (word80 [0xc,0x80c06d900201aa355248])),(BitVec.ofNat 85 (word80 [0x6,0x38020800201a2254208]))),((BitVec.ofNat 85 (word80 [0x10,0x70ac002167252b6c6a0])),(BitVec.ofNat 85 (word80 [0x10,0x2e886100567050b4c2a0]))),(0xf8048c24a1567c9a3b15,(BitVec.ofNat 85 (word80 [0x19,0xf4048e2689564c923905]))),((BitVec.ofNat 85 (word80 [0x1f,0x173209992349084906])),(BitVec.ofNat 85 (word80 [0x9,0x40070801090209080104]))),(0x200030610080488000,0x10600000080000),(0x380041028804833885,0x80300044000800023801),(0x0,0x0)]
def g255C : List ColumnInfo := [(64,0,191,0,13),(1,0,254,0,12),(2,0,253,0,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(32,0,223,0,12),(128,0,127,0,12),(80,0,175,0,11),(0,8,85,162,10),(0,16,170,69,10),(3,0,252,0,10),(5,0,250,0,10),(6,0,249,0,10),(10,0,245,0,10),(17,0,238,0,10),(18,0,237,0,10),(20,0,235,0,10),(33,0,222,0,10),(34,0,221,0,10),(36,0,219,0,10),(40,0,215,0,10),(48,0,207,0,10),(130,0,125,0,10),(160,0,95,0,10),(1,16,170,68,9),(2,8,85,160,9),(4,16,170,65,9),(9,0,246,0,9),(12,0,243,0,9),(24,0,231,0,9),(32,8,85,130,9),(128,8,85,34,9),(129,0,126,0,9),(132,0,123,0,9),(136,0,119,0,9),(144,0,111,0,9),(0,2,21,232,8),(5,16,170,64,8),(21,0,234,0,8),(26,0,229,0,8),(34,8,85,128,8),(50,0,205,0,8),(56,0,199,0,8),(68,16,170,1,8),(130,8,85,32,8),(138,0,117,0,8),(160,8,85,2,8),(168,0,87,0,8),(208,0,47,0,8),(2,16,168,69,7),(7,0,248,0,7),(8,2,21,224,7),(11,0,244,0,7),(13,0,242,0,7),(14,0,241,0,7),(19,0,236,0,7),(32,2,21,200,7),(32,16,138,69,7),(35,0,220,0,7),(37,0,218,0,7),(38,0,217,0,7),(41,0,214,0,7),(44,0,211,0,7),(49,0,206,0,7),(52,0,203,0,7),(58,0,197,0,7),(69,16,170,0,7),(85,0,170,0,7),(90,0,165,0,7),(128,2,21,104,7),(131,0,124,0,7),(133,0,122,0,7),(134,0,121,0,7),(146,0,109,0,7),(161,0,94,0,7),(162,0,85,0,7),(162,8,85,0,7),(164,0,91,0,7),(170,0,85,0,7),(176,0,79,0,7),(3,16,168,68,6),(33,16,138,68,6),(48,8,69,130,6),(72,2,21,160,6),(136,2,21,96,6),(145,0,110,0,6),(160,2,21,72,6),(7,16,168,64,5),(13,16,162,64,5),(23,0,232,0,5),(29,0,226,0,5),(37,16,138,64,5),(45,0,210,0,5),(51,0,204,0,5),(67,16,168,4,5),(70,16,168,1,5),(73,16,162,4,5),(97,16,138,4,5),(100,16,138,1,5),(104,2,21,128,5),(131,8,84,32,5),(133,16,42,64,5),(142,0,113,0,5),(146,8,69,32,5),(149,0,106,0,5),(161,8,84,2,5),(164,8,81,2,5),(168,2,21,64,5),(169,0,86,0,5),(172,0,83,0,5),(176,8,69,2,5),(193,16,42,4,5),(196,16,42,1,5),(200,2,21,32,5),(209,0,46,0,5),(224,2,21,8,5),(39,0,216,0,4),(147,0,108,0,4),(163,0,84,0,4),(165,0,90,0,4),(177,0,78,0,4)]
def g255A : List (List Nat) := [[],[32]]
def g255D8 := limbs80 #[#[0x43f486d5745c92154110,0x110fd21746c572549504,0x50443d5865db15c95254,0x254110f929b85d172549,0x5c950443b4c695746857,0xd17254110f929a55d182,0x19254970443a4e6a1a55,0xa85d17254910f529955d,0x26e5855d172442e4bf15,0x5cd425c5315012099afc,0x21755097154540483f60,0xbe2f0da75095150120fd,0xfd09755cd5350940482,0x483e4a705875d1525412,0x4120ed29a55d1a15c950,0x570482e4ef15b161d745,0x7454520adabc26a57454,0x264570542c6ef01b961d,0xaa23823800f529746495,0x94518a11394640ab10f1,0x9ed3a06ccc7d72ab84fc,0x5c240ce81301d0584efe,0x853c127c285240e82b0a,0x9429c13212c29207416,0x980e82de1434504d03a,0x3604c07411453a0b7095,0x704d04da4a01d0470911,0x18404b4ca012089b0431,0x9f0628784d6218484dc2,0x3b00a61d39b64312c18d,0xe3cde2189a01acc690c,0x2247024410c19a2f0047],#[0xc470901ac2934431029,0xeb26a4308d5304782461,0x3a1344862a487d0c9430,0x9131422]]
set_option maxRecDepth 16000 in
def g255D9 := limbs80 #[#[0xa0887929875d15254120,0x248550443f90ba2a490a,0x30ea9242a8221fc89d15,0x87761975492154110f6c,0x550443ed0ba2e490aa08,0xb9242a8221f585d57248,0x71875d52154110ebc32e,0x4436b8d3aea90aa08879,0xe2a8221ed8609525c550,0x45c95254110f2e2eac12,0xab4cbae4a92a0887d297,0x82216da6e17254950443,0x95254110f652e8c12a4a,0xcbb04a92a0887b2a7460,0x16daedd82549504439b4,0x54110f352e8c12e4a822,0x4b92a08879697560972,0xe6a1755c9504438f4cbb,0x10b2f764c3aeaa8221a5,0xae08879e1855c9215c1,0x57448570443af1caae49,0xb634aba242b8221e6c61,0x887971855d5215c110d,0x545704436b8d2aea90ae,0xe8c12a2b8221e7860972,0x797175609515c110f362,0x704434f4d42e4a92e088,0xaaa4b8221a6e6a174549,0xb95609725c110d2f350b,0x42cf5dab04b92e08871e,0x8b8221a6ee9574609704,0xe95745c110b37764c2ae],#[0xbdd930abaae0885db1b1,0xa21c5d65d855d521442c,0x7554510d2eb50baae4a8,0x42eaa92e2885977b261d,0x65dec9855d5714434bad,0x4120b6d762c3aa4a8241,0xebaaa0907d29a55d1725,0xec5855c970482cbdd8b0,0xdb52e9d1326b824167a,0xae09059bbb1615745c12,0xa361d74482cbdd8b0aba,0xd344a9722b82a166eec1,0xa865797568b915c150ce,0x4970543e94ba324a92e0,0xbd0ae8b82a195e5d5a1e,0x539955d1905c950ba736,0x15c32bcbab41c8ae4a87,0x242a8221a5d5d5a1e095,0x755097154110fec36ab9,0x3cbcc3aeaa12a0887d71,0xa8221fd86c5725495044,0x9d5254110f6d370b92a4,0x8ba342b92a0886f71b16,0x21f5c5d5a15c950443ed,0x254110dee34ad0ae4a82,0xb04b92a08875f1976857,0x4e695745c950443db4d2,0x110f37350ba2e4a8221f,0xb92a0887979a85d57254,0xd5a465d504435bcd434a,0xfbc32ab9242b82215dee,0xe0887db1955d1215c110],#[0x254570443eb8baa84a8a,0x2e8c92a2b8221b7c6e97,0x87d7175649515c110fb6,0x970443eb8bab28a8ae08,0xb92a4b8221e5e6157550,0x69955c9525c110fbc362,0x443ed4ba324a92e0887d,0xa4b8221f5a5d59254970,0x55d1525c110eed32ac92,0x6dcd4ae8a92e0887d399,0x8221b7c6c5a754970443,0x5725c110f3e30ad0ae4b,0xcab04b92e0886df1a568,0x1e6e6557460970443cf4,0x5c110f3730aba324b822,0xeac92e08875b9955d192,0xe6157565170443cbcc2a,0x10daf74abab28b8221e5,0x92a2887975875d542545,0x5745c951443cdad42e8b,0x2eb50baae4a8a21d6d6a,0x4887975855d5425c510f,0x5c952443ed2ba342b92a,0x50ba2e4a9221f595d5a1,0x796da85d57254910f35b,0x52442db7dab50b92a488,0x432ea92214fbec9a865d,0xfb76a19754910a6ff6ad,0x43cdac2ae8c8ae48851f,0x2b9221d6d65574645724,0x615745c910f2eb0abab2,0xdfdcb0aba2e48859bdb9],#[0x221c6f661955d172442c,0x755c910b37f6acc2e8b9,0x9352c2ae488597fb5661,0x27fedda9615724425f7d,0x12093fb6fd4b0ab9221,0x298a80907fa1425c5315,0x5cd424c540483ee8b9ae,0xdf534ea1262a0241fe2,0xa80907fa1425c5515012,0x4254540483eb8baae2a8,0x534ea12a2a0241fca5d5,0x907d69755c95150120df,0xc5404827edd9b4ea8a80,0xaa12e2a0241f6a5cd425,0xd69755497150120fb52e,0x483fc4b9aa6a1280907,0xa84a0241fca5d5535094,0xb15cd4250120bf536ea9,0x3ed4baae6a1280905fab,0xa02417eaed5735094048,0x4d7250120fad2eab9aa4,0xcbaae6a9a80907d69755,0x41eda6c58754950483ea,0x254120eed362cbaa4a82,0xb42b92a0907da9746857,0xda695a15c950483eb4ba,0x120ebd32ed0ae4a8241b,0xba2a09075e9b165d7254,0xc5875d550483cdcd8b0e,0xb6f76ad0b0ea8241e5e6,0xe09057ebb26859754120,0x154570483ef0b9322a8a],#[0x2eac8aa2b8241f6c5d19,0x6de9a95c9515c120fae,0x5704836dcd4ae8a8ae09,0xb9322b82413faec9a954,0xe9955c9915c120f3d30a,0x483cdcc2ae8c8ae09075,0x22b8241d6e6557464570,0x1615725c120f2f30abab,0xcdcd8b0aba2e09079e9b,0x8241e5e6c5855d570483,0xd714c520b3f76ed0b0ab,0xbab08b8aa29079d5845c,0x1e6d6c5875d151483cba,0x54520e37b72c3ae8a8a4,0xebaaa29053dfb365d84,0xeec1a961d51483cbad8b,0x20a3ff6ed4b0ea8a414f,0x2ae2907975b1615755c5,0x5a9615714829fdd8352c,0x2baeac22e6a9a414dfed,0x89069bda5685875d120f,0x61d74482cdfdab42c3ae,0x6ed0b0abaa4166fec5a5,0x597fb5685875d520b2ff,0x754829fdd8342cc2ea90,0xb30baa414dfed5a1661,0x573509714c540a3ff6ed,0x3e9abaa84b8aa2a07d9,0x6a12815e7ecd97509515,0xe857254940fa3aeab9aa,0xb4b92a4c8ae0a86d6d75,0x2a1dda6495264570543e],#[0x915c150fa72e8a9322b8,0xa324c8ae0a85d79b7549,0xd5e5d59264570543adcb,0xc150eaf2eaca322b82a1,0xea92e0a8577bb5651915,0x695a15c9705436bcd8b4,0xdaf2ebd0b28b82a1b5e,0x2e4a85b6fb2685875495,0x9164172543adcba322c8,0x7b2aba322b92a1d5e5d5,0xa871bd985d1915c950ea,0x1d72542cdfd8b30ba2e4,0x8c1302a8ae167bec9a16,0x975756098154570f36ae,0x15c3ed9d82e8c0aa2b87,0x2e4a8ae1e5d5d5846055,0x985d18254570abdf64cc,0x3adccc740ba2a2b871bd,0xc0ae156fec9985d1515c,0xd58460570f3730bd02e8,0xed8f2abab08b8697fa55,0x3900ae021004e0002ab,0x9f024608401b605d013e,0xc03ba0e1032a0ba02b20,0x516135049e11a041a0f,0x672192061e177059a159,0xda1e6076e1cb06ea1aa0,0xa24008be225085220707,0x2940a2627c0996258092,0xe80b6a2cd0afe2af0a92,0x60c9631b0c2a3000be22,0xdfe36f0d863570d0e33],#[0xf8a3cc0eee3ae0e5e38d,0x8244a10ce420103e3f90,0xe4c212ba498121e47711,0x51c143a4fe13c24e3133,0x8b15f6564154254014be,0x617d65df17225b8167a5,0x196e64e18f6630187260,0xae26ae1a766901a16672,0x9270e1bf66ea1b666cc1,0x27771da67591d2273b1c,0x7cb1ef67b01e967951e1,0x25205e80d1ff27ec1f6e,0x32196858212a83d20be8,0x22b68a3225688b220287,0x3e28ee23828d623228bb,0x8695424de91e24429032,0x69cc26ee99f262e97525,0xa322886a1728269f9279,0xa72a66a8329bea62293a,0x52c46af82b92acb2ad2a,0x2d8ab5b2d2ab3a2cbeb2,0xf5ebc72edab9d2e32b7c,0xdec27305ac0c2feebe22,0x2ca23252c8731b6c5130,0xd0533d2cde3312cba32b,0x77356ad4d34f2d29346e,0x93762dc236c6d9e3642d,0x38eee28386ae0737f2de,0xa7ae943a02e6a395ae46,0x14c120cd0431badaeac3,0xe141341701d04f84048c,0x4a2501d0483c0420740d],#[0x1224b8428940741e10a8,0x13409b8481d048298262,0xd07f8582661204d07414,0x88584a4370a609b1081,0x301904a12298c0c0641,0x294a1284d07410a6284b,0x4d0431584ae0d1341d04,0x253e001347894c12e0b0,0x84d07413e1609812f82e,0xde151341701d04894c12,0x2511341d0680c4420740,0xc1244d0741104a09be16,0x74178480991341d04894,0x1341d06f8582661244d0,0xc0c0641108584a09a645,0x811d253e021345898a12,0x35298265428480741704,0x4d8260740d5081201d0,0xc072140860996501c84,0x92f0301c85c26f85298c,0xf8524884d0741709be14,0x4d0741489a6501c83226,0x1230481c85a26f85b834,0x78265940721209be16,0x740f09be162630301c85,0xe161211341d0544d0480,0x3510c424d0580740e09b,0x12826055062108ef0861,0xe0d1200ede47e0213472,0x503012198e0c25411899,0x8004774384d162634311,0x384d162634311503783f],#[0x483341d04783f8003b74,0x46120cd04e843130530,0x80cd074168992a812019,0x740c90c1b42826f8584,0xbe1612c0f01c850cd826,0xe02134504844306e0e89,0x48f8044d13807e1419b,0x304a45113410c1206612,0x9817c4d8304b0640fe1,0x51204824d8431482c136,0x540cc4be00121134404e,0x998483381d07618d0c8,0xb9144da43110a425110a,0xc88482f64493710c543b,0x944203d826c121490741,0x1609b04a1343381d0742,0x1c2604f0ce0741c0cfe,0x984b45241d0503df856,0xf8561204d1490741b849,0x433984b0985241d07c26,0x544b12d1490741c8a7e1,0x991343381d07c26421f8,0xce04d84314253e1584a0,0x9a1345241d05612e0b0,0xc26f8584d1490741c11e,0x709a8483381d06047a12,0x605604b44d24313e168a,0x114a609892d5081201d0,0x513690c404d24b826074,0x5a2604f2480741511ee4,0x2481b02c92090d1344f8,0xa90c5b85047a26f8044d],#[0x124dc431411926011c50,0xa41201241d0621220bd9,0x4b194f802472209b6154,0x10d1344f8504882604d0,0x194f8004844d1a650120,0x209be001211348b85826,0xd2478431412ee150ec65,0x2033a10e134704b59404,0x4f0ce0741c1e012c1181,0x1201d05049f85601c260,0x490ce0741f09be160b6,0x512c1d06c21619329e0f,0xd8260741108609a64513,0x4982e10c936120522124,0x6120704b04884324d118,0x31884b61411f09be0093,0xcc321220b8a4d8524dc4,0x9124724dd43110989341,0x20c11e49a1345201d05d,0x17c043381c8604f92607,0x9123b24dd431011f49be,0x4181250981341201d05d,0xd0500df85c2604d04807,0x480741c51c28a1360981,0x1d07033147f85c2684d0,0x100cd8a525309be16120,0xb8301d052530ce077074,0x2e42075074158a525190,0x128981361201c84e294a,0x61201c850ce529a26074,0x484dc260721789be1413,0x741011a13710c34a230],#[0xe2881b310c40a284dc26,0x5047f855298480741411,0x7415898425a441dc1d0,0x3e011345d2910ad42248,0x460c9af0c50fe1442b83,0x5af0c50f80d67f898314,0xcd128056b973e90c4a0c,0x43473790c46019876439,0xc4a01587a435cd1061a,0xf1cda43116128057369,0xd0c50e66383f90c3122e,0xd61b02e90d7344a0c5c,0x4e1f10cf3443141cda43,0x10c4c01387c433cd1300,0xc013cdc430f004ec0f37,0xcdc430ce1184b10cf344,0xdc431145073710c3c013,0x1145073790c4e0f2ab1c,0x47f85826048f800cd206,0x12f053e0033490331492,0x1491033c11c0ede17098,0xbe003345246e120cd443,0x6f806121491ee1584b09,0x3345246b8504e0cdc2,0x3f800cd241a584b09be,0x50cf04778523bc2604bd,0xcd2011c52412210c334,0x47033149f85a26048f80,0x11e0cc33709be0212060,0x34404703b626f8007716,0x476430cd0d89be0011c3,0xd2789811fe0092033450],#[0xcf58503ba26f802480c,0xd6101dc33690c604b047,0x603b626f800771012c11,0x1f6148f0898123e00334,0x8504b047a26f800480cd,0x30cd1145012c90c3344d,0x98123e00334704b047a4,0x3cf800cd20c508485058,0x170603313d23bf858260,0xcd20cf48ec8cfe00334,0x3b03313df85a2603cf80,0xec0ccab709be001d460,0x1ed11334388e7448cd0c,0xc50490471489430cd152,0x7d43081e033c52033650,0x1412411fe005203348d2,0x85148f808cd140cec9be,0xa2be10523e001d45526f,0xf8503d03bf8013c0cd20,0xbe144f3e023345033b26,0x3f8528a13cf800cd1549,0x48c430cd2121ed0d334,0x710c507844e44b849847,0xdc430780e12212611c33,0x140f40ecab7e001d450c,0x7e0088498470cdf80848,0x1e11210f009512fe1633,0x43c025d0cf850cdf8024,0x7430337e00807844e44b,0x2b43101e113912d12009,0x521d336d0c4b0148704,0xc73790c4d01a98d430ec],#[0x11c8f0f2420710f80461,0x4b614898134120c53e01,0x14d90048f8084d4471c8,0x84ac5013490d11c52263,0xf85a2604df803144471e,0x4d1811c12090d1344222,0x90c5d90a26047f800484,0x226073100e412c11c50a,0x413be0013582c9c0b142,0x20c92013c3244f709be1,0xc21066f8504e04df8061,0x80077180e60989341cc4,0x93510c503b62669184df,0xf800c924d1f448120324,0xc32690c5b85c26512048,0x8078a4384d18139c488b,0x1b0981e01c8304e24b04,0x4404762669184df80077,0x14844d1852011cd0d13,0x1cd0e1343b19b85047f8,0xc6825b0f0470c2b43141,0x31d499489646137e001d,0x4b04792268407724d94,0xc12c11d13e49113650c6,0x11e50d134407784d5430,0x701c8452624d0730c12c,0x12a4601]]
def g255H9 := limbs80 #[#[0x48e0c000000021800318,0x80c1e09800,0x29400001f080137ece,0x995440000000000,0x716,0x0,0x0,0x90000000014928e00000,0x200026d900038600266,0x32800006000000000001,0x204000000000000000,0x48a0000000000,0x318000000000001e8512,0x1,0x2600001c]]
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x7154110fd85492154110,0xeda6095254110f5c5d5,0x9215c110e5e61d755411,0x10f6c5d1215c110f785c,0xd5515c110f6c5d1515c1,0x110e7a609725c110f5c5,0x615745c110e6e5d1825c,0x4510e5e615755c110e6e,0xd615755c510e5d61d755,0x54120fca5d15254120e5,0xda61d5254120fca9d152,0x254120dda65d5254120e,0xf5a5d57254120f6a5d17,0x7454120d7a65d7254120,0xe5e61d7554120e6e61d,0x5725c120e7a615725c12,0x20e6e615745c120d7ae5,0xd3825c130e5e615755c1,0x150d5e5d7915c150e6e5,0x5d1525c150f5a5c9525c,0xc150b5e69d525c150f4e,0xe5d7925c150d6e5d3925,0x54110ff85c92154110d5,0xec9d12154110fec5d121,0x154110fdc5d52154110f,0xdfc65d2154110efc61d2,0x4154110bfc69d2154110,0xdfc65d4154110fdc5d5,0x97154110fdc549715411,0x10fdc5517154110efc60,0xd15254110fda5c952541,0x110fce9d15254110fce5],#[0x65d5254110ede61d5254,0x4110bde69d5254110dde,0xe5d17254110efa609725,0x54110f5e5d57254110f6,0xfe6a17254110d7e65d72,0x254110eee5d18254110a,0xede5d58254110eee9d18,0x8254110cfe65d8254110,0xede61d5454110afee9d,0x5215c110afee89875411,0x10efc615215c110f7c5d,0x95215c110dfce55215c1,0x110f7c5d5415c110bfc6,0x5c9515c110dfce55415c,0xc110efc609515c110f7c,0xa5c9525c110f7c5d1515,0x5c110f6e5d1525c110f7,0x7e69d525c110f5e5d552,0x25c110afe6a1525c110b,0xe7e615725c110f7c6857,0x725c110d7ee55725c110,0xe7e5d5825c110b7ee95,0x5825c110cfee55825c11,0x10f6e5d1925c110afee9,0x95745c110e7e615745c1,0x110f6e655745c110b7ee,0xe85945c110f6ee95745c,0x8510afee89855c110bfc,0xd6167448510eed615744,0x48510edd6157548510ee,0xfd6a17548510e7d61d75,0x548510cfd65d8548510a],#[0xafde958748510afde9d8,0x7254510f6d5d17254510,0xafd6a17254510f5d5d5,0x18254510edd54d825451,0x10eed9d18254510eed5d,0x5d8254510edd5d582545,0x510afde9d8254510cfd6,0x5d5525c510afde898754,0xc510afd6a1525c510f5d,0xd5d5825c510e7d5cd825,0x5c510afde95825c510e7,0x6b5d17254910afde8985,0x454910f5b5d57254910f,0xcef6627454910cef6617,0x7554910e5f61d7554910,0x8ff6a58754910cdf661,0x1915c9108ffe9d985491,0x10e6f615745c910f6d5d,0x15755c910e6f661745c9,0x910c7f661755c910e5f6,0x6a3955c9109fd687955c,0x9108ffe95985c9108ff,0xfe557460910afde85736,0x60910cefe567460910ce,0xff69797609108ff69f95,0x55d1109fd687955d1108,0xaefe89855d1108ff6a39,0x955d110bed687955d110,0xaefe89859d110aef6a3,0x797611108ff69f956111,0x10adfe89855d5108ff69,0x89985d510a7fe89875d5],#[0x5108ff69f92615108ffe,0x6979261d108ff68b9761,0x1d10afde859461d108ff,0xa50931501208ff68b956,0x50120fea5095150120fe,0xea54d4250120fea50971,0x250120fea5cd4250120f,0xfda5d55250120fea5d54,0x7250120bfa69d5250120,0xbfae957250120f7a5d5,0x97154120fda549315412,0x20f5e5d57154120fda54,0x957254120fda5cd52541,0x120f5e5d57354120fda6,0x5c9315c120afee858754,0xc120f6e5d1315c120f7a,0xe5d1515c120f7a5c9515,0x5c120f5e5d5515c120f6,0x6e5d1915c120f7a5c991,0x25c120f7a54d725c120f,0xf7a655725c120f7a64d7,0x535c120f6e5d1535c120,0xbfae89935c120f5e5d5,0x5745c120f6e5d1935c12,0x20afee85855c120f6e65,0xcd714c520fd554d514c5,0x520e6f61d744c520f755,0x61d7454520f5d5d57154,0x4520e5f61d7554520e6f,0xf615755c5209f7e8d975,0x54d20f575d57354d20e5,0x5f61d7554d20e6f61d74],#[0x55d120e5f615755cd20e,0xe6f685875d120aefe858,0x875d120e6f68d875d120,0xaefe85859d120e6f695,0x5875d520adfe85855d52,0x208ffe85985d520a7fe8,0x8797615208ff69f91615,0xd208ff6979161d208ff6,0x6879561d20afee819361,0xc930f6e5d1925c1308ff,0xf69e985c930e6fa61745,0x54540f755cd714c540a7,0xffea58754540f5d5d571,0x2549409f7e8d97545408,0xf575d57354d40f5b5d57,0x97615408ff69f9161540,0x8ff6979161d408ff687,0x5415c1508ff6879561d4,0x50f6e5d1915c150f5e5d,0x4b915c150f5e5d5915c1,0x1509fe68b915c150dde5,0x649525c150dde553915c,0xc150f5e695725c150fda,0xe5d5925c150f6e5d1925,0x5c1509fe687925c150f5,0x5e5d5945c150f6ee8574,0x5c950bdee95945c150f,0xf5e5d5905c950f6e5d19,0x915c950dde655905c950,0xd5f5d7915c9509fe683,0x3915c9509df697915c95,0x50f4f655745c9508ff6a],#[0x97915d150e6f661745c9,0x1508ff6a3915d1509df6,0x6a3915d150bcf697915d,0x1d508ff68b9161d50aef,0xfe959461d508ff687926,0x4c570e6f5d3824c570ad,0x6d5d18154570f6ee8174,0x254570f5d5d58154570f,0xe6f5d38254570afd6878,0x8254570e5f5d78254570,0xf6ee8174545708ff6a7,0x78454570d6f661745457,0x708ff6a78454570afd68,0x817460570e6f5d182605,0x570e6f6157460570f6ee,0xe89835c970c7f5d592e0,0x970e6f5d18360970b7b,0xf5d591e0970e6f615746,0xe0970e6f5d153e0970c7,0x6ee817454d70e5f5d553,0x460d70d6f5d39260d70f,0xf6e617905d170f6ee817,0x955d170b6f697915d170,0x1d5fe557561170b6f687,0x590e0574aefea1905d15,0x748ffe8590e15748ffe9,0x979160174cefe1791601,0x5749ef68795601749ef6,0xe8590e15749efe9590e0,0x4110ffc50971541109ef,0xe61d4254110fde5d5425,0x54110dfe65d4254110ef],#[0xde6957254110ffc68572,0x754110efe6a17254110f,0xdfe6919754110dfe6899,0x415c110ffc655215c110,0xffc509515c110ffc655,0x1515c110ffc649515c11,0x10f7e5d5425c110ffc65,0x55425c110efe615425c1,0x110ffa649525c110dfee,0x6a5525c110fde655525c,0xc110f7e655725c110bfe,0xe655825c110f7e695725,0x5c110f7e5d5925c110ef,0xfe655925c110efe61592,0x45c110f7e655745c110d,0xefe615945c110f7e5d59,0x945c110dfe655945c110,0xfdd5d54254510bfee95,0xd4254510efd61d425451,0x10efd6a17254510dfd65,0xcd425c510dfd6a572545,0x510f7d5d5425c510f7d5,0xe857350910efd615425c,0x910edf6157550910bfd,0xf6a17550910e7f61d755,0x50910affe9d8550910af,0xf96857254910affe9587,0x754910efb6a17254910f,0xcff6a19754910dfd6859,0x915c910f7d5d5915c910,0xdfd655915c910efd615,0x1755c910f6f655745c91],#[0x10aff6a5855c910e7f66,0x61955c910affea5855c9,0x510affe95985c910cff6,0xe91985d510cffe89985d,0x1d10affe899761510cff,0xc5c53150120affe89956,0x50120ffa5c93150120ff,0xfe69d3150120ff65cd31,0x150120ffc5c55150120b,0xfde5d55150120ffa5c95,0x7150120bfe69d5150120,0xf7e5cd7150120ffa549,0xd5250120f7e5d5715012,0x20ffa6857250120ffa5c,0x8d7250120ffa54d72501,0x120ffa6957250120ffa6,0x5d55350120ff65cd5350,0x120bfe69d5350120fde,0xe5d57350120bfee85735,0x54120bfee957350120f7,0xfe6858754120ffa68572,0x15c120dfe6859754120e,0xbfe6a5515c120ffc6455,0x915c120f7e5d5915c120,0xdfe655915c120efe615,0x1714c520efe685855c12,0x20ef7611734c520efd61,0x117154520cff65d844c5,0x520edf5d58454520efd6,0x6858754520cff65d8454,0xc520cff6a58754520efd,0xf5d5845c520e7f611735],#[0x5c520efd685855c520e7,0xf76117354d20cff6a585,0x454d20edf5d58454d20e,0xcff613915cd20cff65d8,0x845cd20e7f5d5845cd20,0xeef685855d120cffe55,0x5855d520eef685859d12,0x20e7f685875d520edf68,0x85985d520cff685985d5,0x520cff65d9161520cffe,0xe859761520affe9d9161,0x1d20cff6559161d20aff,0xfe859561d20affe95916,0x4c540fed509714c540af,0xef65d424c540fe75cd42,0x254540fed5097154540d,0xdef65d4254540fcf5d54,0x425c540f5f5d57254540,0xf6f5d5425c540f6f5cd,0xd5350940f5f5d5525c54,0x40fcf5d55350940fe75c,0x857350940bef69d53509,0x940f6f5d57350940befe,0xe857254940befe957350,0x4940f5f5d57354940bfb,0xf5d7915c9409ffe85975,0x5c9409ff697915c940d7,0xff687955c940f5f5d553,0x15c150fde549915c1509,0xdfe649915c150f7e5c99,0x915c150fde551915c150,0xdfe651915c150f7e5d1],#[0x5945c150f7e685725c15,0x50edf6858754950bfee8,0xd1915c950dfe645905c9,0x950f5f5d5915c950f6f5,0x61d915c950ddf655915c,0xc950cff661915c950e7f,0xfe85985c950e7f685875,0x61d50cff6499161d50af,0xff6519161d50affe8991,0x461d50affe859261d50c,0xf6f5d1824c570affe859,0x8154570f7d5c98154570,0xf7d5d18154570efd609,0x17254570efd611815457,0x70f6f5d18254570d7f66,0x618254570f5f5d582545,0x570d7f6617454570cff6,0x6618454570f5f5d58454,0x5709ffe899854570cff,0xf5d58260570e7f615726,0x60570e7f6157460570e7,0x6fe957460570b7fe9574,0x460570e7f5d58460570f,0xf6f5d15360970affe958,0x8454d70f5f5d55360970,0xf6f617915d170f5f5d5,0x79161170d7f5d7916117,0x709ff6979161170cff61,0x55425c1109ff68795611,0xe026002f003a0000ffe6,0xa182da052409280fb818,0x135c247844707e80e2c1],#[0xf0d0219102e805670a3e,0x4f88570ff21e403a406d,0x28484da0977128a239c4,0x116de2cc85750ac314b4,0x6e8ca0189a30405e98ba,0x38386ee0d9f1a98343c6,0x1f443d1076d8e9e1cc2,0xae9120218441bc81e900,0x49e091d91e8235646108,0x627524ddc9a292fd256a,0x7b14cf292450fca0c13e,0x59d0b1b95d92b0c5524a,0x6307e5fdcbcc97512dba,0xd6995a323a6380c51986,0x6b20d509a7a344e67d4c,0x837426de8da99b1635de,0x5b9c9038bc70dcdf79bc,0x766ceaf1d373a0a7378e,0x23d2a79b8f239e0a3bb0,0xc9fb03f127d88f879ed,0x855508120ba40fa81010,0x4454e89a9121a21c4350,0xd9238046868c9d185a2e,0x91d5227242748008f651,0x14ab2947127524c34938,0x63a68a4cc6986d2ef25a,0xa0653e327894e989c3d3,0x952eca4e5478a89350c2,0xa92b155558a965513a9c,0xb20d62e2c1457aeae3d5,0xe5bd6b6616a82d1e5996,0xb7af325e00bb0d7382e3],#[0xc35d847b0475fe8beb17,0xd64c0c8358d7b1726228,0xfd33d36700cd6597db29,0xd429a66b4a668fed1619,0x26c76d7f9ae0b5846a8e,0xb3b7406e06db45b44b66,0xe185c22b8296fc2de65b,0xf72f8e479c65b8a470fa,0x963aef7522e8cdd0639c,0xf225e263c047778edfdd,0x47bf8f729ec6bd3a79a2,0xafbf387e22faf9f463e4,0x166013bfea7f5afe19f,0xa82a704b2077c0b28101,0x5b428f843707a60d6417,0xf1a1cfc35786350b761,0x88997129223ec4408833,0xc45e68b5315b229d450,0x1bc636546a38cf9192a3,0x18f691e363b3473f8e31,0xb7c911917d21da41747f,0x2c6656e4a89949927364,0x798c130625edcb9e96ad,0x344e159b6f34e266d4c8,0x3f6e7d4cf569df13ac27,0x9a219436a8545076a047,0x42d253a42d473a8bdd14,0x4eda9b1d326a5d34b0a9,0xcaa53532ea36d41aa7d1,0x725691acbf5832ae2557,0x618ac12d7d2af155cdeb,0x4b2e564d6c81d8c6b129],#[0x4f5a6cb4756822ceb59a,0x6ee6db35b34b6056b42d,0x1b9bf72b6e3ddc28b7d7,0x215de4bb2375aae9c5d1,0x8036fdd5f72bdfd7adaf,0xc293845f07860c9c0c1,0x4b626fc43986fb0cbe17,0x8f4b1d5e384c64d8af71,0xec96d91bb223e420c7f3,0x9be697cc9f97172b3e4f,0xa4634686872cfbb9e573,0x4d425a7834d7697cd295,0x9f6b0cd5b5aaa353b6a4,0xb08b5fdebc9d745adc35,0x8da0db37f65c6c7bd893,0x506e63dc37b6f76afed3,0xc04f7cfef62de1fbb4b7,0x6e339c4fb875f098e0cd,0x1473d5e6efcb5f94d722,0xd5bfa93f4dfe92fd197a,0xbedafda13b23f5d3eb43,0x5f7860f01bdf17bc4774,0xe7bfcd97975f271e41bc,0x8f66debe7d5e7a5ef443,0x24190af813ef33dd2fb6,0x43605f8509a0cfc00944,0xbe0d0940bf00134604c,0x304c253c044d824190af,0xc12f001348f0be138103,0xc006c2410f85f060e423,0x90d8160b413785066123,0x5d8405b4342386c0863],#[0x19c2a21817e012184d1a,0x6c27c2f8344302fc004d,0xe05e1616826066123c00,0x8445b4342386c0863784,0x323b04811fc044309a4f,0xfc2f83f0013474256142,0xc3f8678009a30460960e,0x77c3f8678009a322508f,0x4825e11c38cd08632250,0xc14825e11c38cd088341,0x2478582809a0978019a4,0x17c041419b10caf08e1c,0x410c502412e0678470fe,0x4243362191e10910cdc2,0xcd8864922819e13c2f80,0x9612206785f0884bc00,0x49043e10240cdc2410c6,0x2048e07e17c041248633,0x413212091e006690087c,0xe5866f800903784079e1,0x29e10258cd086338684c,0x4f0a453c024319a423c6,0x821838134218812c1e78,0x5e008f0be0fc004b09a2,0x1813785f081208a04d82,0x43260978409745026843,0x91e108a785f00136094,0x22184b192684b086184e,0x8482687417c2d8349be0,0x9434268260e8278504d,0x26d0d0e82d0d8181083a,0x9b0940c09a1d05432848],#[0x284a1378509b4343a0f0,0xa0960f0942609a1d0544,0xa134420e82a1284c1083,0x8981df80528134744284,0x4d8490644d0e82c0bf0a,0xc004d1dc283b09a90c44,0x34218a09bc289482582f,0x582c26844164a412c161,0x84d83fc049409a4c9482,0x80928134808e0e51083b,0x184d2009426f0a12f05f,0x509d0484a785f0182e2,0x1342189e141361289a1d,0x2582e0678009a3e12c16,0xbc17033c004d23c2c264,0xe129281d0504309bc284,0x41d0349a0983a0709a26,0x4329350950d0e82c0c48,0x2142509bc2a4da1a1d07,0x10c584d90b090330e82a,0x29e02268c88505c9609b,0x109b4343a0c89b090475,0x78584c6503909e161322,0xc650390b434268480e82,0x443098a10741010f8584,0x205a4309a39420cc1d03,0x832268741510b83f0be0,0x4d1c239424861f8544c,0x218be141360b090653c0,0xca04d1d10e0bb28134,0x710c2691e1613221c17e,0xe8284e090653c2f80c1],#[0x6cf001249f0b09a0644d,0x694e110582df0b098240,0x4647728bc2d83f0110c2,0x2e0bf00120268c848238,0x705866f00134249109bc,0x88526d0d0e83012315e1,0x87415268480e81f8584c,0x58430902b2984cd0819,0x481d84728510c5f08937,0x4d1c05c2114810ca10a8,0x88d092c2e0bf0110c258,0x43a090850960b04c1345,0xed1378089a3e010aa1a,0x6e1a130720c10f85706,0x81998c181c8370d09c39,0x209c064a07214cc60c0c,0xc1d8720f41d120e4190a,0xb09a50c3d0611c3207a0,0xd26f0b60fc060b09a360,0x502d210721226d0c0e81,0x11270e81a4d24c1d0343,0x9b4303a08936860740d2,0xa1c4d15268330e81a844,0xca60b09a2b8308fe01,0x641403d83a241c84f0be,0x6d0c0e8182350886a860,0xd0e268a934198740d2,0x2929c2c2684315c183bf,0x78584c253c070b09a38a,0xd09c3907a1a130720c11,0xc4dc0787f809281349d0,0x85931830390611c1c921],#[0x848390a0280f44dc181c,0x5a1b024a431805005d07,0xb08d28826c431ec250b0,0xf84093136218eced8930,0x51780c18134a09015c23,0x903c4c0888978508c4ee,0x741424d120e41c98c181,0x6e0c0e8280a00a0d3060,0xe8111ac181d03015e152,0xa160c0e8285a0e810580,0xc053960661c84014026,0xc3e0313431860042e072,0x30c8085c0e4193b89a90,0x8c389a9102f07c062686,0x4d1380a420e21f0129a1,0x476871345707e001dc,0x586785f00d0e268ce0fc,0x4168605ef0150d268a09,0x54349a300a0139098607,0x169260e81847f0b433c0,0x18a300a0135098607415,0xc24862d8744f02c61226,0x58c2b2e90c542361d078,0xe08b8781e30a218a89e0,0x4607b84184e1de6c431,0x88045c340f184e62218d,0x6119888640c222866221,0x62218c5389111435f83e,0x509c388a6bf429225846,0x425e01218cf1c4511458,0x12f0090c669160bc289f,0x60c19a2585b048310a2],#[0x6090b0f0110c668e84bc,0x139090cdf001209709e1,0x1830668a053c278584c,0x3c250986687416c2212f,0xf85816283c024319e370,0x6334644360ac724319a2,0x19a90c3091e150678048,0x26f0a887c060c19a3221,0x278544c337c004808e3e,0x863346b0833423a4312c,0x903347f0b805caf808,0x48096382370a0721378,0x218cd13c278584c337c0,0x1110f80c183347443655,0x82b7c02430da2e26f0b6,0x5c43141182119a90c403,0xe130cd0e82b867083342,0x2c61780e1833c6f0bc0,0xa21205f80e1833c7413,0x2243a0b470cd2863209e,0xf05e0221fc070c19a312,0x83348090488908cd2862,0x1593122243e14a478061,0xc19a4705e03e03860cc,0x68ec988a112f0a4f3c03,0xc5047c1780895f01c306,0xc30669048890e9519a50,0x9a4122242c9bc2c95f00,0x45089326f0a2c3c030c1,0x4819b10c719b0983a06,0x2444319a1b8209211fc2,0x3825b86f0812066c4320],#[0x3c0e418c284e1d030f01,0x430390b260240640e4c0,0x1330b060741405005527,0x50140141a60c0e8280a0,0x370a028049c2c181d0,0xa0d30607415130ad091e,0x68590c2404349a180a00,0xbc282de03e00358de002,0xf19a2f03e1e114668842,0x11b4841cc3e0621fc070,0x8336218dc0fc070f1982,0xf01c3c668c28bc270f12,0x838841b030042c381895,0x3e0233431861b0300490,0x12184709a3a8728510c,0x7e002384d2112385c25e,0x9a1207832867c2f8309,0x4889a2a19f0a8498a780,0x42262841c0344d84bc00,0x3c282622904a26f80090,0xe142721209be002411e1,0x8934258430902f8484d,0x4f0b09926f800961207f,0xc46b0784a1324d0e82f8,0x710c68438490582609a2,0x4c1cc501f6101224d09,0x4da2410c240c03d26a12,0x411249be002712087c22,0x7c00481c10f8484de142,0x122268be161304e22493,0x25e002404d1113312f00,0x6073e171378009a12066],#[0xc4073e1424780c87134,0x813a26c431d8904d09d1,0x84c1342f861e02404bf0,0xe1304d0be1f0189a1803,0xbf00d0e268bc06268600,0xa03c9368607417c284,0x450c3506934259260e62,0x384d142568e2861bc4d0,0xfc004709a2b8564de002,0xd2861a4da181d03f0be0,0xc85b07e0090a4d1090a4,0x3134a1880280f24da181,0xb0a11fc054309a502424,0x260e4184b08c21542077,0x11ca18ba18930720f431,0x4913423943174204849a,0x5f0012c23d4309a36842,0xb7c006d1fc004849a1d8,0x90ca686898119850900,0x206e102414d09710c509,0xca2d8648619436318303,0x52861a04813a0fc01300,0xbc50460b4a186d1144e9,0xa12e218b2174242d2861,0xa10982685f121238449,0x8a6873102542609a1884,0x20e6189b49a1cc304889,0x343987099210730e1324,0x4d0c61e810d818030365,0x9343987099268730f409,0x8b04a05b9189a90c584c,0x26c43190960bb2293621],#[0x4526c431923a21417645,0x4134a48741d25a214256,0xf0182c6710437c2c26c2,0x490e84094f0b0990904d,0x69611c19e12f0b09a269,0x3c70a3391304b419e022,0xb84b89a90c50f015c240,0x525c2609a1203a0e1002,0x2c1dc262841c05425e1,0x44d1a10c0b723135218b,0x2194215c284744de0124,0x2ec8a4d886284641e11d,0x684905d9149b10c64438,0x4889a3d912841c0347,0xca2472305b8532809bc,0x134b025e161304d097e0,0xb0583c30a33a13048f01,0x137c050d096407809611,0x182c670f82fc2c26090,0xd0901d0609109bc284df,0x7800909346425e161324,0x1378049b1208b0a11e13,0x2424d1d1da12b0a11e,0x710ca10982ec284b84de,0xaea6023c43284340b09,0x1241729207a4d886380f,0x1cc40ae12ca1443111da,0x2382d26d43121c026284,0xa18964505a4749b50c5b,0x16269480e83a84b22936,0xc13ca40741823833a4de,0x50982d26d44141ef85a4],#[0x6a18b64705a4da862591,0xa44a6e430ec8a0b47693,0xe431489691276537218b,0x4894dc863921d2251ca6,0x44a6e4310a594727710b,0x741ca3e1929b9104277a,0xa101241ef8584c134240,0x470672521378589a1203,0xee26f0a33827b0b0e840,0xbc2b0b89a3383a0e1241,0xe171304d0901d0660989,0x1b89bc284d8901c86093,0x9f0b8986704d0901d078,0x203a0fc2c26c4319c204,0x1c8708e0cf1378589a1,0x89a383b20989bc2c4d49,0x741823626f0a4efc0248,0x40741e94e26a84c2c670,0xc390a11c19e26f0a9362,0xe443b864118cb857061d,0x87414c51858761c8464c,0x61af18a218a3231343b,0x12c160f44c6be628b83f,0x339f90c4c0789cd78c5,0x90c430f450e6e4310d76,0xf434e6e43109160f39a,0xe6a4310c260339b90c43,0x13019cdc4c3144b04c50,0x1439b10c430d434e6e43,0x260f39b098a48711dc25,0xe22e0f5567362188435c,0x629c1c4723b83e131cd0],#[0x1cdc86211435fa156142,0x62603156737218861e8a,0xc0673721866c3019cdc8,0xce6e430cc231439b90c4,0xe1466c26f01848a48f80,0x93e1613780090334821a,0x6097e03060cd28238332,0xcd183b8cf08e0edc2e2,0x240cd2805e2608fe0124,0x84b19e11c1d985c4de01,0xc2e2608fe00240cd183b,0x151e03b44de00240cd1e,0xa12f13047f00120668f6,0x27be16137800783349b0,0xc391cd1266861d41d833,0x25572cfa88248e68933,0xa87a88b34390ed126686,0xde00a40cd202dacda861,0xf003347f0a12423833a4,0x4499a187819fe1693148,0x4f06692a4ea22cd0e473,0x3af8507a0ec19d26f00,0x1d467f85a4c4f3c00cd2,0xd4459a1c8768933430f0,0x4d126686ac166d430d43,0x554459a1a95a88b34301,0x89e93b267e006685c180,0xd249e93b2664f2220cd1,0x7a0ec19f85a4de001e0c,0x3f0b49bc004819a40750,0x50cf0be0066981242383,0xe8971221e0250f033e93],#[0x25a4de17c00cd0f0344,0x19825b218981e78019a7,0x780ea93925a4887b0ee,0x1d833f0b89bc007519a4,0x9713785f003343c0c0f4,0x6096c8626091e00669a0,0x203c24e49712623a3c86,0x311e19e26f0b123c00cd,0x4b89bc2f8019a1e0689,0xd66d441180caf64c1144,0x31280aae59f50c450f82,0xa8759b50c460321e66b4,0xb50c450940566d431280,0x50982d66d43105170f19,0xc66d43114360b59b50c4,0x3130098739b90c4329c3,0x9b039b90c4c0261ce6e4,0x47372189804e6e430f00,0x78710f009cdc86198462,0x882f0f528337220890b8,0xf2841c4319dc3f0d8cdc,0x3c66e4310a170f0e21f0,0x1488e4142e1e1c4332bc,0x3910841df8544c137c03,0x48f0b8491304df00c502,0x2e0f44c11fc004889a30,0x8650844240ed131420e0,0x9c2411e26a4315090474,0xf8584c137c0612192383,0xa5039c24098a10731610,0xeca3e26f0a12fc004d51,0xc123c00c949a387709e0],#[0xe24135218c911c2d1284,0xa2c4de17c004d6243247,0x284ec4c137c031219238,0x7c2e2609be01890c923c,0x64033312f01134c49688,0x83c04e4968f31302591b,0x4ef13785097e0026a8d2,0xa93624074143b84f08e,0x764d6418678089a7626f,0x9111d1e43b04b6103c07,0x6f0b137c018d0ee424e4,0x82589a509a18e11c1db2,0xc287849a1d0509711e1d,0xd4344b24c5083a0949b,0x4d290368224488347143,0x14889a378564c11fc00,0xc23b43184238564c11fc,0xd290502508f135a18805,0x9613c2383bf0b49bc004,0x7244484a414349a28770,0x122a4c487c2f80290934,0x1da4fb2349bc014849a5,0x1c268c2a86287709611d,0xc1589212149b50c50961,0xb8e12c23a3b49a30aa18,0xc8077e1593383f011343,0x178509749826f8032811,0x34852608fe002424d1a9,0x22861d8509611ea18c21,0x12409a50c3b0a0ee0b8c,0x62039a1e11c615431429,0xb2a90c328b82c9324d0e],#[0x20491e00980652111120,0xaa2da861a8544589bc29,0x28c2409b10c3c8a4914,0x629a1cc5114308348741,0x8851841603a0615d8942,0x3065258a1281c0c20d21,0x110a12b2]]
set_option maxRecDepth 16000 in
def g255H10 := limbs80 #[#[0x43000202040002003043,0x8208308604014a0821,0x4110a0800000d04c680,0x30ca0011c6298050115,0x213a00308f10e7020010,0x1412ca10604018308108,0xcdc60780004102252,0x94eb1e40015d7a104ddc,0x1ccf00072180d0000,0x60000000000000c92000,0xb00011160007b7a96444,0xa72268002c640d900079,0xb0d729a6340280000017,0x2141c62d88001ecc54ac,0x80028d441cc518001054,0xa2c93b70000c4c000ea4,0x872318b291829069c8b0,0x4b47716c2043200096,0x831911e5400042180000,0x46c000a57800051dacab,0x6a00001c8e00000054c6,0xc853e230005de000110d,0xbd3100000010aec27c02,0x124274fdc9a33c64,0x10943de4da22000de900,0x6bea3a00000063340000,0xc088003ec2ebcedc9,0x807c00000000008209ae,0x869000424feebadb555,0xff350000000429000000,0x5d54211670f5e469cbd1,0x175ac00000e08229b583],#[0x1d9a00bd01ce6c8281,0x10e40004a2d490000,0x31c001027,0xd0004347c14000512800,0x115c88f8001c2736,0x34480008e101a96f80,0xa96066ee45db32e785a0,0x6348000eb80002,0x1585aaa4125f5a006,0xb35a0000000001d3ce8a,0xbd760001e5cee4a88860,0x1d9d08df984001b6ae3,0x2a00000000005bb2cdc0,0xa209900041d372b4a6b,0xae52dac332ac07370001,0x4e610b161d5aa6390000,0x332a95600700000005f4,0x12e035f00038f883d2b,0xd916adab9800000000,0x56c0004356d6cb571020,0xee5f3e800312fcad024f,0x121c844b40000000,0xa0000002284001f56000,0x6856831c4800031ea5b,0xc2000183fa2953508000,0x7b6891161d20b00031,0xc5706fd85dd0eeae0000,0xe63667c0008e39063a90,0x3eb23d52200002a6b683,0x1f541690000678000000,0x49c4225843aa44e49d55,0xad582b3cf84c8684fd],#[0x9d800000000038dc0000,0x56fd2dca152880b7704d,0x9c72d7a401050094e8ff,0x418cafdec1769d36,0x35b3782000000366193,0x3ced8000000241d11900,0x184af128730006a9c9,0x89412f00000000000,0x81a0001d8800035ae190,0x800000081e00006a1539,0x638e81bc1ac6500035e,0xd76000f2b717ea7e00,0x6706998ec00168b00000,0x3a0621b00000014c16,0xb5de65b95c001c660000,0x796a8fc24a48a8000001,0x200000004d2c5e000000,0xd1620504ac1e2ea9ec74,0x2c00000006a7538abe55,0xc0ca3400000000000025,0xa08d9bc262cf64a00004,0x16bd74fc0128c0,0x60080007864c68001141,0x1a47e26f4d6ace462aa4,0x1c4]]
set_option maxRecDepth 16000 in
def g255D11 := limbs80 #[#[0xf5284a0241db9745c110,0xf4b92e0907da54950483,0x7b0eba241db9745c120e,0xcba2e0a876e5d1704c33,0xae9c12e1d79755c150ed,0xa9aa298f6ee41745c337,0xeab8aa3dd5735c531faa,0x3ae8a1cf7e4d87547aea,0x298221d5d755cd53cdfc,0xaa0887fc50530443fe24,0xa8221ff14154110ff890,0xa0887de54950443fe2e2,0x8221f795454110dfcc12,0x887ee9d150443f72e8a,0x221bf98754110fbcbaaa,0x887fc48570442ff32ea8,0x21ff1515c110ff8a0ae0,0x86fe60970443bf2e4b82,0x1df9755c110efcba2e08,0x5fee55704437f30ab822,0xfb67448510fdaba24288,0xfd61d214437eb0a90a21,0x755354510dfac12a2886,0xd9d151443f6ae8a8a21f,0x58754510fbabaaa2887e,0x60971442feb2ea8a21bf,0x755c510efab9ae2886fd,0x45324437eb0ab8a21df5,0x45c9109fecc2a4885fde,0x1824427fb30b9221dbd7,0x60910ddf3a304886ef5d,0x434427ff2ec12213ff95],#[0xd10bfbc8ae6885fde45,0x444377b0aba2213ff926,0x1109ffcab08886ef6167,0x4436fb0abaa213ff9761,0x109fecc2ea8867f61d75,0x427ff2ec2a213ff92615,0x9ffcab0e884ffe49874,0x3fd2e4a0241fe9525012,0xfdcba2a0907fa5c95048,0xef2eaa8241fba7454120,0xfccbaa0906fe61d50483,0xf30ab8241df9755c120b,0xec2ae8905fee55704837,0xb0abaa41bbd859d120dd,0xcc2ea9067f61d754836f,0x2ec2a413ff91615209fe,0xab0e904ffe45874827ff,0x4a8261f7952541309ffc,0x2e0987de551504c37f70,0xb8261bfb825c130efcb9,0x49876f5d1724c3bf2e8,0x1261bdd53e09309fec8f,0x4986ef5d3824c37bae7c,0x2613fd95e0930ddf3a70,0x985f7e49734c27fb2fc1,0x613fd95e11309fec8f08,0x84ffe49854c27fb2fc22,0x17bf955d1409ffc930e9,0x4ffe5d855027ff22c2a8,0x3ff9561d409ffc8b0ea0,0xde54970542ff722b82a1,0xfb925c150efcb92e0a87],#[0xe5d170543ef2a8b82a17,0xd7454950ebebaae2a877,0x61d52543e7ce8a92a1f3,0x755c950edeba2e4a86df,0xd5735433fb0eb92a1d7d,0x261d509ffc8b0ea875f5,0x1515c3b7ae898ae13ff9,0x60570ebebaaa2b876f5d,0x815c27fb25c0ae1dbd74,0xc9709fecaf02b867f5d7,0x25c3b7ae8c12e19ff855,0x970cfebaf04b84ff6478,0x5c3b7ae8a9ae13fd95e0,0x70edeba306b875f5d553,0xc2bff2aba2e13fd92e0d,0xedfc9ae8b876fe45745,0x3b7f2aba2e1dbd855d17,0x9fecaf08b84ff647845c,0x7fb25c2ae13fd91e1570,0xffcab0ea0defe5574506,0x7f22ba2a93fd92e01739,0xec8702ba4ffe4587552f,0xb21c1ae93fd95e05749f,0xc8f0aba4ff643855d27f,0xac02e97bf91601749fe,0x2b02ba5efe55805d377f,0x1c0ae97bf9560574ddfc,0xf02ba6ef617815d2f7b2,0xc2ae97bd90e0d74bdeca,0xaba5ef643855d2f7f22,0x8221ff9424c110bdec8f,0x887fe5c950443ff284a],#[0x221ff9425c110ffcba2a,0x887fe64970443ff2a4b8,0x21ff9945c110ffcaa2e0,0x87fd54d21443ff32ab82,0x1ff57548510ffab9a428,0x7fd5d541443feae6a0a2,0xff57254510ffaa12a288,0xfd50971443feae8a8a21,0xf5545c510ffaa92e2887,0xf615424437fb06a1221f,0xd7254910dfec3a84886f,0x9d152443f7ae8a9221fe,0x8754910fbebaaa4887ef,0x4572442ffb2ea9221bfd,0x55c910efebaae4887fd6,0x172442fff2ab9221bfd8,0x60910dfea9b04886ff66,0x824437fb26c1221bfd73,0x910dfecab04886ff5d5,0x44437fb08b9a21bfd976,0x110dfec2ae8886ff61d5,0x443f7f2aba2217ff955d,0x10dfec930a886ff5d584,0x437fb2ec2a21bfd94615,0xdfeca30e886ff649874,0x3ff262a0241bfd9561d1,0xffcb8a80907fe5454048,0xff2e6a0241ff95350120,0xfc98aa0907fe5d540483,0xf2e6a8241ff97154120f,0xca8ae0907fe4c570483f,0x2a6b8241ff9915c120ff],#[0xcaae0907fe64d70483ff,0xe298a41ff5514c520ffc,0x9a62907f754d31483fea,0x898a41fbd744c520feeb,0xa62906ff61131483f7ce,0x98a417fd954c520dfec2,0xa2905ff65d314837fb0e,0x8a41f7d5354520ffab8a,0x2907ef9d151483f7ae8a,0xa41f7d7554520dfec22a,0x905ff65d514837fb0ea8,0x41bfd845c520efeb9ae2,0x6ff61571483bfaeab8a,0x1fbd7454d20feeb9aa69,0x6ff61153483f7ce8a9a4,0xbfd8754d20fbebaaa690,0xffe4573482ffb2ea9a41,0xfd755cd20dfec22e6905,0xfe55734837fb0ab9a41d,0xd9161520dfebab08905f,0x65d854837fb26c2a41bf,0x9361d20dfec8b0e906ff,0x9504c37fb2ac3a41bfd,0x25c130ffca12e0987fe5,0xb814c3ff328b8261ff99,0x50930feea9a84986ff50,0x424c37fb0aa1261fdd73,0x930dfec3a84986ffe15,0x15037fd30b9261bff875,0x540fdea1262a07fd5c53,0x503f7ae898a81fdd734c,0x40bfecba62a06ff61d31],#[0x3f7a84a8a81ff571545,0xfbebaaa2a07ef5d1515,0x2ffb2ea8a81bfd875454,0xefeb9ae2a07ef5097150,0xbfaeab8a81fbd545c540,0xdea9a84a06ff61571503,0x7aeaa1281fbd7350940f,0xebaaa4a07fb5c952503f,0xf22b92817fd9754940fb,0xbaae4a05ffe4d72502ff,0xe6a9a817ff955c940efe,0xaaa6a07ef5d153503fba,0xea9a81bfd8754d40fbeb,0x2e6a05ffe4573502ffb2,0xb9a81fbd545cd40bffc9,0xe6a06ff61573503bfaea,0x82a1ff9415c150bffcaa,0xa87fe64970543ff322b,0xaa1f7d524c550ffcca2e,0xa86ff61d41543efaeaa0,0xa1f7d545c550fbea92e2,0x87fe64172543efae6a92,0x1f7d955c950bffc8ae4a,0x7df551735437fb30b92a,0xfbf915d150bffc8ae8a8,0xff649875437fb22c3aa1,0xfd724c570dfeca30ea86,0xf5d1315c37ff0498ae1d,0xd7550570dffc2262b877,0x605515c37ff0aa0ae1df,0x8254570efeb92a2b87fd,0x11515c3bfae8a8ae1bff],#[0x260570bfecc2a2b86ffe,0x1815c37fb04c0ae1dfd7,0x60570dfec2302b877f5d,0x815c37fb0ac0ae1dfd75,0xc970efea9ae4b86ff553,0x25c3bfb0ab92e1dfd835,0x970efebab04b86ff60d8,0x5c37faa7c12e1bfd8560,0x70efeba2a6b85ffe6143,0xc2fff24c1ae1bff8454d,0xdfec2306b877f5d1835,0x2fff22c22e1dfd855d17,0xdfec2b08b877f5d5845c,0xfff20ba2637ff9561170,0xdfc82e898fef641744c6,0x7b20ba2a37ff905d151f,0xfc82e8a9fefe4174547f,0xf20ba2a7fbd905d153bf,0xbaa84887ff5cd42443f7,0xe498a81ffd955c910ffe,0x92e2a07ff5c951503ffa,0x2b9281ffd7354940ffea,0xae4a07ff54d72503ffb2,0xb92a1ffd955c940ffec9,0x62b87ff609315c3ffb22,0x8ae1ffd8550570ffec22,0x2b87ff611515c3ffb04a,0xae1ffd5360970ffeaa30,0x600a200ac0003ffb08a9,0xa7012301fa035c05b008,0x7f40ee01bb033405f80,0x51209b4123823a043c],#[0xb90338061a0b9c16582a,0x105c1f383c107540e241,0x809e6130c24e84770884,0xee05b60b3415bc2a4852,0x1b0835586710c6e18082,0x20eb01cc838606f00dbc,0x23080c0fea1f3c3d9879,0x243847688c7114221884,0xe137026204b389461268,0x4b8a62146e28304fa89d,0x2cf05900aff15b22ae05,0xb17cc2f005d48b9216c4,0x790ccc195631ec6280c1,0x37886de0d821a9a34606,0x81d2c39e872c8e331c10,0xa68f2c1e2a3be47698ea,0x3eec7cd0f8d1f003d907,0x6203440348000fee1fae,0x5c1097210041a4829103,0x45d88aa912521ea43648,0x1241847c08ea11b8232e,0x7d12d925704a2092e924,0x4ecc9c6936c268c4c809,0x828c450dca0b13f527b2,0xa3151b29ea533ca54948,0x5784add95a42b065588a,0x42cee5944b1816192c04,0x7696c72d745ab4b48968,0x5da8ba717372e225c10b,0xa2fba5edcbd5179d2ef8,0x2c184130366038c0097e,0x63ccc6698b1311661bcc],#[0x3334e65f0cad993f3232,0x279a38344c6828cf219c,0x6b6cd649aa8350e69c0d,0xc370a6db8da19b1835e4,0x3c1c4d38306fb4dde9b9,0x7564e971d0839a672c8e,0x33c2e77ecee81da53afe,0x649ea33d1879d4f2f1e3,0x7e30fae1f403e347ba8f,0x440307fdcff01fc43f5a,0x80a0e041608229032203,0x87390d4217d42a484b10,0xa44d2894911da21543e8,0xa6a32c460c8b5915aa28,0x8f151d2238d46f68da51,0x448e8914d21ba41647e0,0x98250f49f0938526524a,0x97912df259d4af8956d2,0xb4d629a0532626304c1e,0xd4a7924ef69d0539026e,0xa0ad40a28024fcc9f293,0xb5128a1cd430a84f507a,0x99291151f4a38d463a8a,0xa6954cc297c52d4a5394,0x35458a8414fca9e2538c,0x742acc554caa1552faa4,0xae215b3ab46565eac395,0x1580aafa55ebabbb5752,0x4cac7d58ccb115619ac2,0xb535693ad0659c0b2d56,0x35bd0b6f56d32d7b5abe,0x662eb55d3cb99171a2e1],#[0xbea17bc2f575e3abb8d7,0x605ec0758032fea5f9c,0x7d30c06166c25d83b305,0xc6b98c1b1676296c4818,0x864cec90590b31eb63b2,0x99331b6608cb79959b28,0xcf0d9d3b39066e8cd259,0xa68bcd11da10b40a67c8,0x7934db697ed2b5a4b347,0xd635ab135466a4ad425a,0x56c3cd7e1aee35c06b52,0x7eb6d76d4ed9f1b2b363,0xde9dbbe37606e7edc65b,0x461421e13801344382c8,0x1e1c27e1b84e08431c2,0x382e140c053800484328,0x5c480338010c907f87e1,0xe082110c608386e13852,0x8e1b84e08431c20e1b84,0x40878010c4d1c220844,0x784e004d10e122024617,0x178304b8013490918508,0xe082110c50642106384e,0x609384e082110c6e1b84,0x46e0c02e0442e004d1b8,0x4d1b85e0f8103b8013,0xe0780130501f85e0f81e,0x81e004d1c2810c2e1783,0xf804344d1430e1783057,0x43482102613445102602,0x314420a42602c6ce0212,0xbe004d1c0b848571084],#[0xb8082c942019e1783848,0xb04384cbe13850984d04,0xcc0be1109e1612437801,0x10c4d181282c4210c40,0x1282d8813446161282f8,0x419e178304a0be004d1e,0x2f85e0c3911e12e004d2,0xe178312e0be004d20210,0xda1c26e006c434a08412,0x101b0431d8402f8511c2,0x40be004d1e2102e870b5,0x4d10e0b2419e178388,0x10e172821e138560c48e,0xcf8411e2de150de006c,0x4d1c21617841360b10c6,0x4d2019e17830860be00,0x3450484611c3be160ce0,0x5c6c10c7e1783e00471,0x405c6c11070b60d82f84,0x8004c72830a0b60d82f8,0x20c2e0d02c3b0a62610b,0xc470b504e1626e001719,0x150ce007250e132e0d02,0x82c4d10330340ba1109e,0x36178082d43134510b80,0x783e020b134582d88134,0x2c2511f0fc33801347e1,0x22b8521383e020b13470,0x442785433801914385cb,0x84e020b13460cc0d02e8,0xf85e0f8082c4d1785e0d,0x100b0943bc3f0ce004d1],#[0x84e0c1c8b42f800d84d,0x50f43c0ec338982090b8,0xe0c190c28b841370b10c,0x470cc09e16260af8085,0x2c57e1117534431c4912,0x82c57e1117534441e0d8,0x761a2653542e00331a0d,0x4389b85e1187537800cc,0x8f83e010b13460984d11,0x2805437800d44d1b852,0x51193b0910be02431349,0x3b4490bc3288134744a8,0xe04310070e04210c4119,0x1183b42f8013480794d0,0x911d0be004d2012e1783,0xfc3380134a08785e0c3,0xc3b184b11c3b13c2502b,0x3b134660e429378050,0x9378050c471c0ae1783e,0x5e0f8011c4d1804e1583,0xc783f873091410c502b8,0x489e1b8483f824898710,0x880ce1187e1780334438,0x22604410cd8489810c44,0x2633412e020c26073361,0xc48848cde0043260ae16,0x37802620c2821e1385c0,0x830808412e104be16263,0x82784e1626084cde0098,0xb0f384e15143378010c9,0xc7e1626450cde0048184,0x1074f11444b84a1ccd10],#[0x260a4f11444b84a1ccd1,0x4b840f385430cde0143,0x5c0c48e00cd50e122814,0xce00cd50cb08821e138,0x71384b1203ce1098e15,0xf0760a26080c2e00720f,0x120889b85e1187337800,0x81c0460a26e14cde0064,0x4d198601226e14cde004,0x3e1345e142604b80250,0x13480484d10c309983e0,0xd1c2208704e1583e0043,0x43178560c480738010c4,0xb0413443101c61421134,0x100a0148de0035134608,0x72441345a0f800f84d,0x3461104d084d10c24678,0x90c4d140a01683e003e1,0x30278050c4f138507380,0x3443084d10c206c4d114,0x3134502991e003e13451,0xf090cd10c4e1701e014,0x344010c401c401084312,0xc1439e128733443181e3,0x4d14560eb84a1ccd10c6,0xb80135142785e0f8012c,0xe12278488687e142604,0x1821e138560c48e004d1,0xd10c6e15839378010c4b,0x4d848431a21e11160484,0x783e01121345e1021614,0x11058521261c4d10c5e1],#[0x4e004d830a8521261c4d,0x431412e104be162661e1,0xb801351220a2e104dc48,0x4d8309e10a2a0f8589,0x134612c48e111289b16e,0x12c4d1b830c385e0112,0x4de014312c702b85e0f8,0xa0be014313470138560e,0x1701e0143134748585a3,0xe0d21c07801346091216,0x261784e004d50c471f85,0x4a0926a424de00481e8,0x2c4d1b85e0f800844d14,0x13780120602b85e0f801,0x6e138212043218689996,0x4de024311c7088210838,0x14de024312c601385a0d,0x16835378090c4b1f8525,0x61701a578050c4d1c04e,0x1e178325701e004d1d21,0x852168449b800844d212,0xc602805e0048134508d,0x134431986e104b0904d1,0xc2144d10c48878442c24,0x86a1784e004d90c4b1d1,0xc488784448241344319,0x24c212c431009308471,0x481c0ae1783e00471346,0x4430804a1926a5a4de00,0x2338030c4f144d10c213,0x4431c4d10c2134430b85,0xc4d10560ca82e102493],#[0x8934431c4d10c2140319,0x3190c4d10560e824e121,0xc315f84c1d4d10c5128,0xeb84c1d4d10c60914d1,0x4431c4d10c2134430856,0x344308560ca82e102493,0x21344308508983113441,0x824e1218934431c4d10c,0x934412a260c44d10560e,0x182e1210843141982c44,0x83e178084a0b10c4d1d9,0x5c431e1282d851344315,0x6504d1e21e120b6464d8,0x11c481e21e142682f80,0x8710d421785e10269378,0xfe124d11c431a2182e,0x4b85e0c47e004b134809,0x2181ae00428306c14190,0xc1d07612010ba260a47,0x6261c85619850ce26136,0x50c410a261d03612100a,0x549b8082c4d199182c42,0xd43198582c4d50c460f8,0x520b1346a11919360b85,0x3120b135430f8549b806,0x87a444290c7c0a915364,0x10ba454d90c84ed1242f,0x5380c2c4d214748587e1,0xc2c4d10c42882209b852,0x941346a530b134441294,0xf80a504d278589b80c2c,0x2c4d212111c3942e26c3],#[0x120a2884e2538589b80c,0x6110b127858982de006c,0x2e1626a0f80c2c4d200d,0x46e178083243134b2882,0x4d12060ed1242d3b088,0x37801b0482a26e170be0,0x1b07c084719c3389b859,0x91c888160b6578046a43,0x741e0a8150208d848312,0x741c370d835465280cc,0xcc74203389913e154d83,0x1d080f43c0ed1a465420,0x2144912119614470d033,0xb90a431423a12294987,0x90b0928513643212145d,0x130b0984d2c440ec2544,0x810a261d04c2c26134b1,0x3d0f033465910ec721c3,0xc89100380282a1787218,0x2c4746584e144de0c3b1,0x124480cd196444719071,0x471909129850e1261905,0x4612c3b4658413785650,0xa43118760a0f30a2631,0x60a0f3099790c561e0f3,0x8773643198783cc290c4,0xa0f3099890c56120f309,0x89f8338084a4333c961,0x89a12e020c33473098e6,0x489a12e020c334761582,0x852820ce024333c96158,0x626e020c33468858263b],#[0x162633780830472221e1,0x65626e020c334702d84e,0x5c0e26e0048334888785,0x26337801204b20230718,0xc2e030c33c704b84e16,0x48ee030c33c78270121,0x82cc2e030c33c682705c,0x921f8582f80c30cf1c09,0xcaf31448260b50ccf100,0x1e8249cc2498c51b0382,0xa3a82448c2e01433348a,0x90270130b80c30cf1914,0x21a090ce168ee0143334,0x7012b889e030c33c7489,0x1705c0487e030c3346c1,0x1335430e0b30b80c30cd,0xd0a309441301335440f0,0x2305c0487e030c3346a1,0x48921123854338050ccd,0x622884c0785e030c3347,0xd441705c048ee030c334,0x2f80c30cd1a82428c2a5,0xe150ce0143334921b058,0x5e030c334745112a083c,0x1854cd50c408f05c049,0x28c25104c06153354413,0xc170125780c30cd1a874,0x24850ce1695e01433348,0x46c17012c380c30cd192,0x35441b05c04a3e030c33,0xe030c3347a10c242a87b,0x2c143334808f05c0495],#[0x80c30cd1914a138544b8,0xa273099890c5c170128f,0xec33898cde00c20f0a61,0x613803345d24756083d0,0x3343c2c3f0f836e1626,0x81384b12187e138589b8,0x33e12266438033448287,0x626e004833466084911c,0x122665b80334482c36e1,0x10e4d10781384b0f186e,0x4d1b0464443934424612,0x44393456158309b80122,0x2a826464d184503d0408,0x7a454d90c4a454d90c30,0xc36534610c11536430d0,0xb1836534610c11536430,0x45334489b850b7804706,0x68749e0b109431703c3c,0x33d431089c0c45c3ccf1,0xcf1809a08cf50c4a090f,0x30f3345c0cae22780c3c,0x468743c4250c5c0c87e0,0x7e030f334543ccd50c34,0xf80c3ccd18cd50c2c0c8,0x9e0b10a9750c502884e0,0xb335431303c3c4533444,0xc4c0c93e030f334503e0,0x1e0f10a431440a08cd50,0x83d8410987736431e116,0x70458683c42662431a11,0xc561f8428b0f3349410c,0x3ccd90c761f0f250cd90],#[0x3370f1c46338a2e1094c,0x602b0f2a47110846080a,0xc711b8428898c3ccd90c,0x30f334661884028cdc3,0xd150f335430cb0c0c95e,0x15335430f0325780c3cc,0x3ccd17032c380c3ccd14,0x30c0f33d430f0328f80c,0x325780c3ccd182b3354,0x3ccd1423a10cd50c42c3,0x84a8710d42170328f80c,0xbe178312f8011c4d2221,0x8509a4de004b12070640,0xc0f610249344b10c6e13,0xd1444a82e00424304d1,0x14611290a43151213643,0x854991444b804304d212,0x304d20904484d50c4a0b,0x120861226e161484b808,0xe1821e138509a4de0112,0x801209e1626e03121344,0xb05384e162613912137,0xc3c44b8489b16e024d12,0x12844484d50c41e04e12,0x20984d2c44c4826134b1,0x191df85e0f8012c4d2f1,0x24d50c4b2d8415c470ed,0x878138480f183e1784e0,0x1349140408bd4212d431,0x48921a0b8549a8ee010c,0x5415260268ee008d1a87,0x92c1a852160b0bd26314],#[0xd21a404d90c403809a0,0x5e0f8011c4d1a2630870,0x21e1526e010c134702f8,0x78560f80485439346489,0x50e4d082141d0f309431,0xb22877e1783e0047134b,0x4de004811c712c841183,0xa4de00471208a1385498,0x404d11d431682e138549,0xd21858b4c211d4316842,0x80861946785e0f8011c4,0x1946785e0c4be0047134,0x9b808304d2126308700e,0xe0048134888a21e15958,0x1204b1c2307385a0e26,0x801214d1b8489b851378,0x94de004b12080138589b,0x378012c482022e138589,0xe00941947a0f84e16265,0x98c21c048162602595,0x52c194443c2030943102,0x178060c2d50c6d2009a5,0x8e8443c4d50c508c1ce,0x4d12e4314852124d50c4,0x12d60826308731984258,0x900f61a845344b90c709,0x6448731d2f3084b90c40,0x4a30c6f102403d2f3082,0xbc523d09c0a4f30c5604,0x6064d30c421581128c31,0x81934c3148f934c30c24,0xc40911230c681024215],#[0x911230c68151523e4d3,0x548e916130b90d4d1885,0x30b338861a91c2e43534,0x354314a2253858984de0,0x28b0f335431282a3b0f3,0xcd90c5a0994c3ccd50c5,0xccd3270f1c47610b0c3c,0x1995c3ccd90c42378486,0xf1c4728c9d86f0f33471,0x1232482538433a1b3370,0x86a24a2237858984de03,0xd22a0a20e1526e0148a3,0x1524a090f8828e50c6a1,0x5224d1d1844a2630870,0x2150cc219224878549b8,0xe0b498c21c051592443d,0x8b8548226e014f1a8885,0x4910f2ae2d50c6a1b018]]
set_option maxRecDepth 16000 in
def g255H11 := limbs80 #[#[0x20030a2a04080020c586,0x869b040098c0e141000,0x40110010a030e0008526,0x1dd120408b12004050e1,0x81140828220000000604,0x1020c1001200080120c0,0x1c042aa381ce86041c18,0x40c380160008c0224f81,0x184800008300200c40a0,0x397421060c041c10500,0x6841a7c2870028684020,0x83264430a140050a5814,0xc0254e01001988682244,0x6000b60015285141801,0x8042011e8c08a0001f80,0xcc5db14699000129736d,0xaf1b0b6aee0780002d03,0xe80000a0b99000019c08,0x80000000001a50000041,0x39a1e7ea193622,0x780005ab20004c1a2ae0,0x500ca054bc9b461a,0xf6ccbcde61ab126a8000,0x9e85dc5331098b4dc98,0x121e3477626d874bca9c,0x159200009b7800192,0x14608001ca880008a0,0x91a76435c0006cfe0000,0xf13f694e9d3e02282b48,0x624c04,0xc6050fc31c6900000,0x36b8527d8000fa900000],#[0x3f68cd9db112c900006b,0xc5c000485952974b80b9,0x15b0fa1c00000000006,0x2610721ae35496c75980,0xcab80000002a3,0x17ad80000000000,0xf70a2000007028e00000,0xa140000000000167,0xe72000747a00046dc000,0x69020004,0xa3c00000,0xc1f000185c00016b8800,0x29d4439c5de0003d45,0x40347bb19992ad06e80,0x587e730cf8190ca19ad2,0x5b5dd8ca4dc2f02d0000,0x960000000244a2080001,0x5a32558931c2999,0x25a0000000000000,0xc0800000000004db3b86,0x1a95a6db8720002e580,0x99510aa3b066d8000000,0xdac00000000006ca2406,0xc0b1600000000ad60000,0x2ca3149e000349445742,0x3a1da4d2f653a9ed,0x418001ad8faf08e88000,0xd0000688355a000023be,0x28de31304f997b398123,0x8c9c7118474bf9ab0294,0x471bafb7a019381cab74,0xf875d669b0f5ec8ef132],#[0x332228592381794210ec,0x99e47008c437fcebade5,0x99b6f708bad426953655,0xfaa6646ec24e2b9b3bcc,0x2e747cba71a31e9f072e,0x9da31788744a800083ea,0x40000dcc000402aa8023,0x25fd14807a106c30a3d1,0x71c8ada8dd0117,0xd80000000ba757c09b00,0x11bbea170130001dd,0x226721e82e0000001e4f,0x6740e66e115cb20c1a53,0x9c3afa0a00038e544b5a,0x4eb00010c3fd5069cbc7,0xb17a96000633dcce6856,0x1235d9da7ab35c73,0x242a6014c12000000000,0x17bc05f20005b68c30,0x46ade293a0000001c578,0x98b1aaaa00000014067c,0xaa2f29f15a33be85ab95,0x3b266259c1aca000729c,0x7910a95000181d00006,0xf248e84000000000,0x89ead69ee4713935726a,0x4f42339bdfdf7801438a,0xe25da93e0000001c0e9d,0x6cc61247f3ca4a88b4dc,0xa2c0a240000000059b4,0x64b77617a90ad2fa4c0c,0xa91c00009280000001e9],#[0x3800010120f61807,0xc888001dbe88b60000,0x6000245000000000ad80,0x45d000000076e2225081,0x5923b4fa8a9ae27aba9a,0x53e19fa56c778000a,0x9ed166210fce3e7e4a00,0xe233b2c40000001e52,0x45abe2b70a3652a4a263,0x104bc228826da680001b,0x4d600017e0a469ad055e,0x1d03cfc6a80620002a19,0x59e4490f82156d80011,0x3289079b088aab56aa00,0x14040001a8a8000000,0x537d52f000103b8,0x9b5832a000000000000,0x78424edb934111000,0x7e33f9188b0,0x0,0x2b2800,0xf6a09e80000000000ea4,0x1800041b900db65c0007,0x20000000912000000011,0xc56d4fb989cb25886b,0x2d506e8ec80000000001,0x8246bcb0a9e7400008,0x3008e9abb8e000000000,0x8cc0000001c368000000,0x14c05d4ab5780000001,0xa0000c1910d2bbbaa380,0x4430001355bb9600004f],#[0x184b8994fc20574498c3,0x550800000011ce0,0x8e4c2cc800000048be00,0x1c3700007a2409c0d7,0x762912b5200000012b78,0xacba69824d98,0xe9294588d1947229000,0x7af40001b225258000,0x8000055700000c780000,0x169aae633c60000001fa,0xb3c7d61f800009be80b,0xfe00050d0000000003fc,0xa0007ec66e3269000056,0xdb2c51a48d899ec7b0e6,0x328bab24e622ff20a8ca,0x9d6304c30a7c8e00000b,0xee8ca200274000000011,0x833848d1842808351e43,0x7e0002b474a649b377d5,0x6e81a29222e1802c6367,0x412000000000004c2,0xc200001e119e00005ddc,0x280015a3800000047a02,0x49fff1df3ca0005b05e1,0x1600007ad856bc321ae4,0x96cbee967e50e0a00006,0x78f34cb339b26ec6,0x334ca1aa95a000000,0x3a000000046b01abe98a,0xa6c62cb0bb9f4553f5eb,0x6c560000248000676501,0x1c8000000000072e0000],#[0x8e10b09c308f8000dd26,0x180f319c0004210f7af9,0x13c1712800000008f,0x9880000000001269911e,0xcb68695ae34a0000000c,0x588e00000000d,0x4054000,0x5400062e8000003febf0,0x26f0bb6ba9db1ccaec4b,0x81178d3cea7aec327095,0x1e839a159d7125e,0xb800065be17d17a548c0,0x727e000000000000006b,0x8f771780008e49de6000,0x4e0001a6107b80000005,0x16cd9082000000024563,0x31260000a12000000,0xa19b1a84139720000000,0x90a52c01b24fa2599ad8,0x6ef0000000679928,0x12cd30ba23a0000d9b,0xf00001b480004012f410,0x40006acf178800000014,0x30c513200000000006e6,0x2680000007f86aafbac9,0x680006ee13955a28a6e9,0x8b3ee5a19c600043439b,0x9942e0aecde2a8000ae2,0x5374ea645e8001b595,0x80000001487e9a200000,0x75ee0004767f29f31,0x141680000000000],#[0x1b54a5408ba86a80,0x200a00]]
set_option maxRecDepth 16000 in
def g255D12 := limbs80 #[#[0x54110ff9304436f5d170,0x443fd48510ff970443fe,0xff571443fd54510ff541,0x5d110bfd83442ff60910,0x442ff61110fbe74443ef,0xff940482ff61d10bfd85,0x60d20ff970483fe54120,0x483ef9d120fbd74482ff,0xbfd87482ff61520bfd84,0xe0530ff9704c3fe54130,0x4c2ffe0930fdd324c2ff,0xfdd734c3f754d30fdd43,0x61130fbe744c3ef5d130,0x4c2ff61530bff844c2ff,0xbff874c2ff61d30bff85,0x5d140fbd54503ef50940,0x542ff61d40bfd85503ef,0xf7d54543df54950ff970,0x5d550fbe74543ef5d150,0x5c2ffe0570bfd87543df,0xbff835c2ffe0970dfd72,0x5d570bff845c37f5d170,0x4c7fd54531bff855c37f,0xfdd734c7f754d31ff571,0x61131fbe744c7ef5d131,0x506ff61d31bfd854c6ff,0xfbd74507ef55141fbd43,0x5c551bfd87506ff61541,0x547ef5d151f7d53547fd,0xbfd87547df5d551fbe74,0xe0143dfd755c77f5cd71,0x50fef55143bff8150eff],#[0xbff8550eff61543fbd74,0x5cd53bff8750eff61d43,0x54fef9d153fbd7454ff7,0xbff805ceff61d53f7d75,0x5d573bff845ceffe0573,0x553ef5d154bff855cf7f,0xbff815d2ffe0174bfd87,0x60174bff855d2ffe0d74,0x5d3ef60574fbf805d3ef,0xfbf835d3ef60d74fbf81,0x4c910fbf855d3ef61574,0x443ff54910ffd42443ff,0xffd53443ff50d10ffd72,0x5d110ffd54443ff5cd10,0x483ff4c520ffd75443ff,0xffd53483ff5c520ffd51,0x50530ffd75483ff5cd20,0x4c3ff54930ffd424c3ff,0xffd744c3ff55130ffd72,0x5c540ffd51503ff4c540,0x503ff5c940ffd52503ff,0xffd75503ff5cd40ffd53,0x5c550ffd41543ff4c550,0x543ff50d50ffd72543ff,0xffd315c3ff5d150ffd73,0x60570ffd515c3ff50570,0x5c3ff50d70ffd825c3ff,0xffd545c3ff60d70ffd53,0x5d131ffd855c3ff61170,0x547ff5d541ffd73507ff,0xffd7454fff55171ffd74,0xcf022804e0003ff55173],#[0xa08e81ec067816b04740,0xf843930d803240b5829,0x6b056714d04d411f4441,0xdc73b1bfc68d18b45f11,0x87f210c8221f747b31d,0x9ba25d495424f0909231,0x192b74aaa2994a3227b4,0x731a4c362f7cb912d30b,0x393cdef3684d4133cccb,0xffcfb13d68f1e3b88ea6,0x9d13443bd0b341dd03b3,0x5230483d1ee46c917f45,0x3594c512d84a71272494,0x9d51f144050113bf4e0d,0x154e551854014df52f94,0x59ad62f57f15c055ed55,0xf057855d0171f5b8d6a7,0x618a561ed84860317e25,0x99e06721995658991d63,0xb366bc5ab569c1a3d682,0xb071adc416ff1bc06e59,0x37969e0376b1d4c73d5c,0x804dfc57e01f3b7c69ec,0x58212d837e0a3817a034,0xd62cb8a1a23887861a58,0xa44590023bb8e6a33a8b,0x5f5972e56b94524c6922,0xb79da67129b1269198ea,0x8a41e8b9a1f68269faa7,0x190a21c36102f01c010c,0x240b1f0a84c182f004d,0xb26e002e4613064226e0],#[0x13000d059185c1887080,0x102102c862e1f0d85136,0xa13064226e001613230e,0x385c1e109b800585c80c,0x6e1f0a94c26001643283,0x1585c182f004d1812330,0x122170887c0134870b20,0x110c5c1e110e4d4442c6,0x284205e009a40270e102,0xc2e0c1780269412050ed,0x1f82218c210511d0f84,0x2c289b0012061387c361,0x144c87c0030a0fe1f098,0x802193451061b098210e,0x4070d84c121c86381419,0xc2080e1b098243910710,0x12219587c36130427218,0x98091e0530f85c243700,0x2421f0898c2a5c198021,0x60983096009a30884209,0x9a3616080c10e009a361,0xc010c9a26170682c0070,0xf0483c289b004d0e0e0c,0x2b8380e009a30049a430,0xc81f078580e009a3e14,0x68a2442c120380219347,0x90c32690c28240e02882,0x504c2e0e0380268e8526,0x80268f85c1e00384d141,0xe00384d141504c2e0e03,0x38713e1b0982218f85c1,0x87218c164c03c8443140],#[0x83d3042218b86c26081e,0x982e1b09824390c704,0x4e170983108489b800c1,0xf84c16144c140960018,0xa438911870b108244317,0x6a222430910b8443e009,0x64dc004830461306872,0xc2e0c2580269419c2e13,0x7004d1090210512d0f84,0x62460018502905844823,0xc4248884386c205f0a2,0x4d181283c2e11288dc01,0x5c1e43181585c1c0700,0x386c260a0e43184386c2,0x20630b8310e009a12241,0xd844b253004d109019c,0xa360c0981216009a3029,0x16009a36170781076009,0x781076009a360c05812,0x42c0b0781876009a3e17,0x290886160e0581179145,0x8bb004d1b0781c01089a,0x886180884430f0b83c0,0x54422186102690c3011,0x781c01346020409a431,0xc180b0242c0134603e17,0x68824052170781c01347,0xb83c0e009a360f02882,0x50130b83c0e009a381f,0x1346c2e0f020ec01346,0x862b131143c284f0781c,0x3486181084430c4c4d22],#[0x184261791432110c2039,0xe009a3c104c2f22884d2,0x315c013461860f0215c2,0x360f031544134542e0f0,0x6009a361707810ae009a,0xb8340e009e3617078118,0x1e17078111e009a302b0,0xe0f0215c013474293c86,0x785c1e044780268c30c2,0xc6020589a43102c4d218,0x6268c45c320709821210,0x188a84134209a2611042,0xb09828390c7c22184c4d,0x640e130424218e2007e1,0x188a84410409a43140b8,0x893442690c2c22084c4d,0x8a86420589a431508261,0x10b219347436104c4d18,0x3a44850b218c1dc2a0f0,0x826211370094858f84c,0x41a1f0985c0134870b2b,0x593460f42c9a43114422,0x5d8085934781a5700428,0x63c1e16422189854260c,0x593471221f0885859348,0x10c4712194361707808,0x49c30a04a601726c2abf,0xc943a150901933358580,0xa1a4c0bc2e119b808625,0x29704c9b0aadc0256184,0x9c9b0a8443e019b0c2e0,0x8cdc0431304c0446094],#[0x63a409a430d052609617,0x19347c141e084248d348,0x4326901cc2c0700942,0xb13486188a081cc2833,0x190a1e451c38852690c4,0xf83c043c8432081587c,0x412b70642c043d2e402b,0xb90c7c3c3c8494218a0a,0x10f210c8751611310f4,0x43a1300cd879209c3e0f,0xc858087a608518292783,0x2c010a244d1d0caf0560,0x268f078910886223a068,0x48712283282c2e0f0112,0x30d4422c221d0785c013,0x170630c04489a38ac9a4,0x24c221d0b122690c7426,0x31a420b87a3a1980268e,0x33004d224307c22409a4,0x4dc011c910866430187c,0x600905084320bc2e1306,0x620884021c3613058513,0x7a561980268e210f1348,0x985c1e00424d2603218,0x90e112c4d218a230e065,0x4482007e1b08901090c8,0x10c84b0b84c1937004b2,0xe0581872314c2f22902,0xa104d1a182e931348a2e,0xc26a21864226180a930a,0x9b004d210d83c0890148,0x8146299102021108c052],#[0x23060a6c00bc84302b07]]
set_option maxRecDepth 16000 in
def g255H12 := limbs80 #[#[0x31b02180021e10203,0x2850428009260c0060,0x41880e4410c2c1802f0e,0x61f0608412022020d202,0x830440c000e448010c00,0x108007810254a8b18001,0x5c18100101050c0000,0x20802802180010e00008,0x3c081081411130000031,0x40832a3808d526400a02,0x69e10085990e24097141,0x9c0463e34084840080,0xc0e0410e0e183906c002,0x89380000350100000008,0x450c88218b94a4580042,0x7c0007cb7f870000000d,0x3c1dc3ea89ba94de4fae,0x8ff538f0eb0000000000,0xa362d167498000a1f6,0x9333c000c5f400000000,0xe5b4f94485a820c454da,0x47cb52548ded9f22d89a,0xcbd91fd18524b12a6d39,0x127847612503b8c1975,0x4400003541966d650a50,0x480000000e2400004a1b,0xb2de02db36851e839a7,0xfab70b5d527976d25000,0x88610ee59615d2565235,0x1162dc2c800065c4000b,0x6bb800002,0xee6106ae6e1e49ccb000],#[0xf6000000043d00000003,0x5d440000540000433a6,0xc2a3833dcbe8b474ec00,0x41c99c0000000d2f8000,0x5c0000002d61000018e9,0xae333d9bc6800020ea8b,0x4bb33941a630f06843e7,0xcae37d82e314c000a2e9,0x54c0000e44ebc38ba4,0x7168000c549753247000,0x4182e500028c98178000,0x7573c00006f3a4b7195c,0xdc4f8283cc8000083773,0xd700e6eeb915a98e73d9,0xae0000342d3b548ec62d,0x3bb6547333400068c30,0xd1240007b26d6f4ac44e,0x2f6e8a00280008443c18,0xe400090f40000000000b,0x2510000f545a4150,0xb951402960000000000,0x55752de9d000000052e1,0xe8e940002184d9900036,0x4c363f4563816f74,0x1918c1a9828460000530,0x4eb2c511496854864c7b,0x517ee3fb4f7d2f24d1c2,0x242650a73400002caae8,0x7300000000002c720001,0x600003a426830d500008,0x40358dc0002d09964bd8,0x198c0000314b36],#[0xb0000ddd439d0003c950,0x646ac2ae2e3da40357f2,0x11709e8000db140001b3,0xad000292a00000007348,0x600024e200000000001c,0x210b7af74a,0x43e35e0002289121df3d,0x13cc0000000c5c1,0xc00076b5e54994650a00,0x8f6d0f90f875380009c9,0x4c0002c5da8f80000002,0xb4e658fcb2a403471ad5,0x9686eb40846a38000141,0x9b91890160e8d8d0778,0x3000021d4587c0b2c973,0x262ca0be8fbe60c2c7dd,0x86fd1d97f8ce34b6439,0xe3c4af5a2c61007949,0xed53562e28800000000,0x78bc0001d546e4f9ec00,0xe0002957adbac6e,0xd00001c9a86f0002f370,0x34,0x6470000000687a4a5a2c,0x3c540b478e6899430003,0xca60a29914f5467227b5,0xcb300000003c3fd0a98e,0xbc758a6404000f330000,0x4a4984092164359967f4,0xfb2bcb689804515d4694,0x57c36163a000018a4c8f,0x13212119733116a7e154],#[0x6317e1317158000c5a7a,0x5ccae2224e3b4b400a40,0x625b98e0240000002451,0x6e007359c00053080009,0xc0001b3a29b0000000a3,0x4b2d29ac15c000f44,0x1701de0de3b3c000fd94,0xa45ecc47c57e154b554e,0x2245b00c8c6a4dab3,0x2ff68b4d81ce90000196,0x1800014a400000015373,0x714815bfd3c000fb,0x11ea98fe0a75a5918,0xf27e2d000001ab3444,0x900336c8a4bc000b2080,0x2c65a1fbaf,0x6604018df81000033f,0x548f5caa7c7bb34c266b,0x8000756209d51e5ad12b,0x56b2858f202485c22,0xf423da400000003ad8,0xa815055e128449600000,0x80ca4d75e5f50c31378a,0xa82ed89036,0x3483a043d3200002460,0x8f0024400000,0x4b49f5db29ec4c000,0xf07cd51aa44eac4be198,0x3e04c0f2d204000f4b22,0x3b56246a81c062359,0xdc07960000000f044d3e,0x8c0000001c1e4641af25],#[0x3c30210c000646e54fb2,0xcaf6668000b435674000,0xd4e5d412e000307c0000,0x19036000000367de,0x35ccc7100d40004b5800,0x3ad8fb8b812ea0f414,0x894271a1693f92257a20,0xcc1732330d65384000c0,0x6ce1d9519000000080a,0xf0001cd900000000001,0x9e66249ca2cd81fcb878,0x1f5040c51560000d3,0xed3400048d8000,0x200007634000b67b8c00,0x697718c58160001c4e95,0xc28005655cf480535409,0x25ac000169c,0x3808c00005d097984140,0x147fda540000003b9,0x2b80f4a395aa1a7421,0xaf88db5ba48f55e85940,0x29782d92184bd8e79c34,0x768a02016c7d2bc743bd,0x9a0003cf980ecf951e8c,0x40000000a0e8000f3bf7,0x5489a2a0002d8c2d0644,0xd00000dd248415bbd229,0xab80b8536499a010000f,0x21a8e16490400001814a,0x33b0002c3819309a371c,0xa93413300000000003,0x781b619d000049200000],#[0x9342ef]]
def g255D13 := limbs80 #[#[0xffa41ff443df3a7bd74,0x31ffae1ff543fea07fd3,0xd43ffae3ff547fea0ffd,0xfd74ffaa9ff5cffea9ff,0xc4406108408c003febaf,0x61852bc4fc8c0f11a42c,0x1e00898d1c2153dc72cd,0x8107081c161a120e0a04,0xa160e12002c786848382,0x68786858482800c261e1,0x1c4e160c10060134a012,0x8786848382800f1e0870,0x780261e16120e0a00487,0x389218685848382010,0x80101d080862160e04be,0x5350a004c9150c874226,0x3814d8017241c14120e0,0x2c109934207060285848,0x178583812d8015201c50,0xc4e0e06141c120134942,0xa04030b8742268016208,0xe0490301e10605c9820,0x602858483814d801826]]
set_option maxRecDepth 16000 in
def g255H13 := limbs80 #[#[0x40001000048403000048,0x41410000010a400400,0x60c20,0xd8813900038520,0x0,0x0,0x16,0x0,0x1eca7000000000000000,0x6c58001d,0x8cbd9800042880000000,0x309a0000000002,0x1c0d683000000000010f,0x0,0x8c000000000000000000,0x596c00000000018,0x42580000,0xd200,0x2f0e,0x350e000000,0x0,0x12000000000000047900,0x330003a1c0000000002f,0x1a309,0x9000000000000000000,0x8ca0002aec000,0x1d9d210000,0x5c000000000000000000,0xd52b89400000000006,0x0,0x1c1e0000000,0x0],#[0x0,0x24c54207b000000000,0x0,0x94d444898000c3f00000,0x50a0000000000000000f,0x74b00000000000001,0x0,0x1016000000,0x1c6e000000000000000,0x3a000000388518f00000,0x5661320000000b,0xd056920000000000c338,0x0,0x1910000000000000000,0x148a5cc889800,0x38000431800000000000,0x19,0x2450,0xb958000000000000413c,0x2b27975,0x0,0x133e00,0x0,0x8ec00000000000000000,0x22f000000166a0005,0x0,0x0,0x1428000000000000,0x2b778000000000000000,0x53815de7,0x59000000000000000,0x0],#[0x0,0x1c94000000,0x0,0x98000000000000000000,0x25d0001c,0xe070000,0x32200000000000000,0x7424dc8000000000,0x5916081a000000000000,0x153400043,0x34340,0x46800000000000000000,0x7431,0x35460000000000000000,0x178a000000,0xd83000000000,0x0,0x0,0x0,0xd84f93a0000000000000,0x9998000000000416,0x1922000000025c00,0x32000000000000000000,0xb538a22f26499c100024,0x168200000000000009,0x0,0x0,0x3950000000000000,0x14001b6b000000000000,0xe6d0001e,0x2d45d22a00000000000,0x81200000000000000006],#[0x19a0000,0x0,0x226c00,0x28e800000000,0x7a5400000000035ec0,0x0,0x21200000000000,0x15320000000000000000,0x8a6218000000,0x307200000059cf11800,0x0,0x0,0x0,0x2188000,0x89f0000002f08000000,0x3c8c000000000000,0xf4000000000000000000,0x8f000046100000034,0x265e0000,0x0,0x0,0x10a4000000,0x28000000219800000000,0x10,0xa700000001aa00000,0x0,0x0,0xd37,0x18000000000e50000000,0x12,0x3cc800000000028ac0,0xe000000000002a540000],#[0x1c240000001,0xff0c0000000000000000,0x14ea222000297,0x50c000000000000000,0x0,0x80c00000000000,0x0,0x80000000000000000000,0xcafb980000000d83,0x871f25c6c000000000,0x0,0xb9dc7400000000000000,0x3917c4b0,0x6874,0x0,0x90000000000000000182,0x411000000000046,0x511000000000000,0x44e00072871bc0000,0x4800000000000000000,0x0,0x0,0x0,0x0,0x0,0x21640000000,0x78bc,0x14ac000,0x0,0x38000000000000000000,0x893000000000000030,0x59740000],#[0x0,0xd04350000033b0000000,0x1a0400000010fe131285,0x63e000000,0x73a7427d3c00000,0x2d000000000000000000,0xd1900000000007,0x247e0000000000,0x3e,0x0,0xa1a00008f400000,0x42b80,0x246da380000,0x0,0x4440000000,0x71e000000000191f000,0x143dc1f729000000,0x6a4800000000,0xbd354800000000010e00,0xe5889c0003,0x12030007814,0x40000000000000000000,0x722a80000000007c1d9f,0xa1,0x0,0x1440000000000000000e,0x4428000d30a0d9,0x0,0x6250000000000000,0x0,0x0,0x0],#[0x128900000000000000,0xd3880017380000000000,0x371800042e0000000000,0x100050d4000000000000,0x890f00000000000000c4,0x200000000002a6b3b94,0x2,0x0,0x80000000006008000412,0x20000000000000000840,0x38000000415000000186,0x1321000000206c000a2,0xc6e63800000000000000,0x16213]]
def g255D14 (j : Nat) := if j=0 then 0x3860a1018202008ff else 0
def g255H14 := limbs80 #[#[0x7402631c001c600,0x604003200f801c468a4a,0xd93cc6390540da792cd1,0xc69260d0006500342]]
def g255L : Nat → Packing
  | 8 => (20,6,7,0,0,11,0,g255D8)
  | 9 => (230,5,7,0,0,14,0,g255D9)
  | 10 => (488,4,7,0,0,15,0,g255D10)
  | 11 => (430,3,7,0,0,15,0,g255D11)
  | 12 => (169,2,7,0,0,14,0,g255D12)
  | 13 => (18,1,7,0,0,11,0,g255D13)
  | 14 => (1,0,7,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupWord 7 113 3 10 5 1 g255H9
  | 10 => lookupWord 85 509 6 13 8 1 g255H10
  | 11 => lookupWord 171 1019 7 14 9 1 g255H11
  | 12 => lookupWord 154 839 7 14 9 1 g255H12
  | 13 => lookupWord 60 1249 3 13 8 1 g255H13
  | 14 => lookupWord 5 29 4 10 5 1 g255H14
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
