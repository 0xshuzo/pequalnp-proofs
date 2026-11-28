import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_34872.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_34872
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
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xfffffffeffffffffffff,0xfefefffffffffffefffc,0xfffefffaeeeeaa00ffff,0xfffffffffffeffffffff,0xfffffefefffffffffffe,0xfffcfffefffaeeeeaa00]))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 4 && x 7) || (x 5 && x 7)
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
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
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
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 0 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 3 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7)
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



def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,2]⟩,⟨.or,[1,2]⟩,⟨.or,[5,9]⟩,⟨.or,[0,5]⟩,⟨.or,[6,11]⟩,⟨.or,[0,1]⟩,⟨.or,[7,13]⟩,⟨.or,[5,7]⟩,⟨.or,[6,7]⟩,⟨.and,[14,4]⟩,⟨.and,[12,3]⟩,⟨.and,[16,10]⟩,⟨.and,[15,8]⟩,⟨.or,[17,18]⟩,⟨.or,[21,19]⟩,⟨.or,[22,20]⟩], 23⟩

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

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([3, 4, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 4, 5, 0, 0, 0, 1, 0] : List Nat).getD i.val 0))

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
    (lower : Impossible true graph 13 sevenInputs.toFinset) (gates : List Gate) (o : Nat) (width : gates.length ≠ 15)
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
def g41Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ff63ff63ff63ff63f,0xf63ff63ff63ff63ff63f])),(BitVec.ofNat 152 (word80 [0x492049204920492049,0x20492049204920492049]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc7fbc7fbc7fbc7fbc7,0xfbc7fbc7fbc7fbc7fbc7])),(BitVec.ofNat 152 (word80 [0x924092409240924092,0x40924092409240924092]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf8fdf8fdf8fdf8fdf8,0xfdf8fdf8fdf8fdf8fdf8])),(BitVec.ofNat 152 (word80 [0x248124812481248124,0x81248124812481248124]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g41C : List ColumnInfo := []
def g41A : List (List Nat) := [[],[83],[48],[48,80],[80,48],[80]]
def g41D3 (j : Nat) := if j=0 then 0x7 else 0
def g41L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g41D3)
  | _ => emptyPacking
def g41I (_ _ : Nat) : Option (Nat × Nat) := none
def g41 : Forest := ⟨41,3,fun i => g41Y[i]?.getD (0,0),g41C,g41A,g41L,g41I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41P3_0 : block g41 3 0 1=true := by
  apply cellsBlock (ar:=3) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g41B3 : block g41 3 0 1=true := g41P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41T : checkedTables g41 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g41 0 0 0 = true)
  · exact (rfl : block g41 1 0 0 = true)
  · exact (rfl : block g41 2 0 0 = true)
  · exact g41B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g41G : graphValid g41 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low41 : Lower true (varsX 41) (graphGoal 41) 4 := lower_forest (g:=g41) (i:=0) (hints:=3) (before_sound [] baseKnown) g41G g41T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K41 := extendKnown [] 4 [(41,[]),(100,[32,16,83,67,100]),(104,[48,16,33,82,66,100]),(145,[67,117,101]),(146,[16,67,117,101]),(161,[83,67,116,100]),(164,[32,16,83,67,116,100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V41 : Known true K41 := extend_ok (m:=41) baseKnown low41 (by decide +kernel)
def g27Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe6de3fff03fff1ffe6,0xde3fff03fff1ffe6de3f])),(BitVec.ofNat 152 (word80 [0x648490a2850240206,0x48490a28502402064849]))),((BitVec.ofNat 152 (word80 [0x19e9c0fffc07fe3f19,0xe9c0fffc07fe3f19e9c0])),(BitVec.ofNat 152 (word80 [0x50e8db2c3161408450,0xe8db2c3161408450e8db]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xece607fffff8003fec,0xe607fffff8003fece607])),(BitVec.ofNat 152 (word80 [0x8a7b6b04185892808,0xa7b6b04185892808a7b6]))),((BitVec.ofNat 152 (word80 [0x1b3df8ffffffffc01b,0x3df8ffffffffc01b3df8])),(BitVec.ofNat 152 (word80 [0x891524c08206003089,0x1524c082060030891524]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g27C : List ColumnInfo := []
def g27A : List (List Nat) := [[],[64,49]]
def g27D3 (j : Nat) := if j=0 then 0xf else 0
def g27L : Nat → Packing
  | 3 => (1,0,1,0,0,0,0,g27D3)
  | _ => emptyPacking
def g27I (_ _ : Nat) : Option (Nat × Nat) := none
def g27 : Forest := ⟨27,3,fun i => g27Y[i]?.getD (0,0),g27C,g27A,g27L,g27I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27P3_0 : block g27 3 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g27B3 : block g27 3 0 1=true := g27P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27T : checkedTables g27 3 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g27 0 0 0 = true)
  · exact (rfl : block g27 1 0 0 = true)
  · exact (rfl : block g27 2 0 0 = true)
  · exact g27B3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g27G : graphValid g27 (boundsBefore K41) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low27 : Lower true (varsX 27) (graphGoal 27) 4 := lower_forest (g:=g27) (i:=0) (hints:=67) (before_sound K41 V41) g27G g27T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K27 := extendKnown K41 4 [(27,[]),(51,[83]),(53,[33,67,83]),(75,[96,16,49,67,84]),(77,[96,16,33,50,67,84]),(83,[16,99,83]),(86,[16,32,67,99,83]),(89,[48,65,33,96,32,82]),(90,[16,48,32,66,98,82]),(99,[96,16,49,84,67]),(113,[80,65,33,99,32]),(114,[96,65,32,83,50]),(139,[116,84,101]),(141,[33,116,84,101]),(170,[80,32,116,100]),(195,[16,99,116,83,84]),(197,[32,16,99,116,83,84]),(201,[97,33,115,67,82,84]),(202,[16,48,32,114,100,82]),(204,[32,49,113,100,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V41 low27 (by decide +kernel)
def g45Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfdf00fff81fc7e3ffb,0xe01fff03f8fc7ff7c03f])),(BitVec.ofNat 152 (word80 [0x45c09245142904808b,0x81248a28520901170249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe6a8703ffe007fc7cd,0x50e07ffc00ff8f9aa1c0])),(BitVec.ofNat 152 (word80 [0x96a9b6d618b228112d,0x536dac316450225aa6db]))),((BitVec.ofNat 152 (word80 [0xfbb781ffffff8007f7,0x6f03ffffff000feede07])),(BitVec.ofNat 152 (word80 [0x235249820c0312204,0x6a49304180624408d492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8])),(BitVec.ofNat 152 (word80 [0x249204100400400,0x4924082008008000924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g45C : List ColumnInfo := [(4,0,41,0,4)]
def g45A : List (List Nat) := [[],[48]]
def g45D4 (j : Nat) := if j=0 then 0x1f else 0
def g45L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g45D4)
  | _ => emptyPacking
def g45I (_ _ : Nat) : Option (Nat × Nat) := none
def g45 : Forest := ⟨45,4,fun i => g45Y[i]?.getD (0,0),g45C,g45A,g45L,g45I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45P4_0 : block g45 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g45B4 : block g45 4 0 1=true := g45P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45T : checkedTables g45 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g45 0 0 0 = true)
  · exact (rfl : block g45 1 0 0 = true)
  · exact (rfl : block g45 2 0 0 = true)
  · exact (rfl : block g45 3 0 0 = true)
  · exact g45B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g45G : graphValid g45 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low45 : Lower true (varsX 45) (graphGoal 45) 5 := lower_forest (g:=g45) (i:=0) (hints:=1283) (before_sound K27 V27) g45G g45T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K45 := extendKnown K27 5 [(45,[]),(57,[48,66,80]),(101,[32,99,67]),(102,[32,16,83,67,100]),(106,[48,16,33,82,66,100]),(149,[67,117,101]),(150,[16,67,117,101]),(153,[64,50,114,32,80,101]),(163,[33,83,67,116,100]),(166,[32,16,83,67,116,100]),(172,[32,16,49,113,65,100]),(178,[16,82,67,50,115,99]),(180,[32,16,65,83,115,99]),(210,[64,16,98,115,33,81,83]),(225,[98,115,66,67]),(232,[48,16,114,97,65,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V45 : Known true K45 := extend_ok (m:=45) V27 low45 (by decide +kernel)
def g105Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf1fe003ffc0f9f3f1f,0xe003ffc0f9f3f1fe003f])),(BitVec.ofNat 152 (word80 [0x241e49248a2142a241,0xe49248a2142a241e4924]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfe750fc7fff01fffe7,0x50fc7fff01fffe750fc7])),(BitVec.ofNat 152 (word80 [0x400012491042040400,0x1249104204040001249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff8af1f8ffffe03ff8,0xaf1f8ffffe03ff8af1f8])),(BitVec.ofNat 152 (word80 [0x800024922084080800,0x2492208408080002492]))),((BitVec.ofNat 152 (word80 [0x19fe00ffffffc001,0x9fe00ffffffc0019fe00])),(BitVec.ofNat 152 (word80 [0x959c924c308103095,0x9c924c3081030959c924]))),(0x0,0x0),(0x0,0x0)]
def g105C : List ColumnInfo := [(1,0,104,0,4)]
def g105A : List (List Nat) := [[],[83],[96],[96,83]]
def g105D4 (j : Nat) := if j=0 then 0x1f else 0
def g105L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g105D4)
  | _ => emptyPacking
def g105I (_ _ : Nat) : Option (Nat × Nat) := none
def g105 : Forest := ⟨105,4,fun i => g105Y[i]?.getD (0,0),g105C,g105A,g105L,g105I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105P4_0 : block g105 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g105B4 : block g105 4 0 1=true := g105P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105T : checkedTables g105 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g105 0 0 0 = true)
  · exact (rfl : block g105 1 0 0 = true)
  · exact (rfl : block g105 2 0 0 = true)
  · exact (rfl : block g105 3 0 0 = true)
  · exact g105B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105G : graphValid g105 (boundsBefore K45) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low105 : Lower true (varsX 105) (graphGoal 105) 5 := lower_forest (g:=g105) (i:=0) (hints:=50331651) (before_sound K45 V45) g105G g105T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K105 := extendKnown K45 5 [(105,[]),(108,[32,16,83,99]),(147,[33,49,65,81,113,97]),(165,[50,82,114,98]),(169,[48,118]),(177,[64,48,117,101]),(228,[96,16,33,50,67,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V105 : Known true K105 := extend_ok (m:=105) V45 low105 (by decide +kernel)
def g55Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe003ffc07ffffffe00,0x3fffff80ffd386b20f0f])),(BitVec.ofNat 152 (word80 [0x41a8128d052280541a,0x82502916291304a21111]))),((BitVec.ofNat 152 (word80 [0xfffc00007ff01fffff,0xc007ffff01a37d4800f0])),(BitVec.ofNat 152 (word80 [0x81311b160644c89893,0x136232244d835c485555]))),((BitVec.ofNat 152 (word80 [0xffffffff80001fffff,0xfff80000003f407df000])),(BitVec.ofNat 152 (word80 [0x5c05c18178702e01c,0x380bc38703340753333]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fffff,0xfffffffffe663f7600ff])),(BitVec.ofNat 152 (word80 [0x160260205808130120,0x2404c00000642314aaaa]))),((BitVec.ofNat 152 (word80 [0xffffffffffffe00000,0x19dd38dff00])),(BitVec.ofNat 152 (word80 [0x1803800060001c01c0,0x38070040808c9308cccc]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g55C : List ColumnInfo := []
def g55A : List (List Nat) := [[],[33,84]]
def g55D4 (j : Nat) := if j=0 then 0x1f else 0
def g55L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g55D4)
  | _ => emptyPacking
def g55I (_ _ : Nat) : Option (Nat × Nat) := none
def g55 : Forest := ⟨55,4,fun i => g55Y[i]?.getD (0,0),g55C,g55A,g55L,g55I⟩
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
theorem g55T : checkedTables g55 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g55 0 0 0 = true)
  · exact (rfl : block g55 1 0 0 = true)
  · exact (rfl : block g55 2 0 0 = true)
  · exact (rfl : block g55 3 0 0 = true)
  · exact g55B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g55G : graphValid g55 (boundsBefore K105) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low55 : Lower true (varsX 55) (graphGoal 55) 5 := lower_forest (g:=g55) (i:=0) (hints:=1348) (before_sound K105 V105) g55G g55T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K55 := extendKnown K105 5 [(55,[]),(87,[16,101]),(93,[48,33,65,16,96,80])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V55 : Known true K55 := extend_ok (m:=55) V105 low55 (by decide +kernel)
def g59Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf007ff0ffffff007ff,0xff87ffffd45c460f83ff])),(BitVec.ofNat 152 (word80 [0xa0500a201000a05014,0x1100082401806108421]))),((BitVec.ofNat 152 (word80 [0xfff8000ff87ffff801,0xfff87fc05373b2007c00])),(BitVec.ofNat 152 (word80 [0xc0622c40a122c46258,0x8a012108527132b5ad6b]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffff0007ffffffe,0x7ffcafd11df0001f])),(BitVec.ofNat 152 (word80 [0x280b002c20b008060,0x2c220a00a541186318c6]))),((BitVec.ofNat 152 (word80 [0x7fffffff,0xffff80004d2fe8007fe0])),(BitVec.ofNat 152 (word80 [0xb04c08b044c090481,0x30004c100d06c94a5294]))),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x33aa61bff8000])),(BitVec.ofNat 152 (word80 [0xc07000c00700e0701,0xc04470211aa6018c6318]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g59C : List ColumnInfo := [(0,2,41,16,5),(2,0,57,0,5),(8,0,51,0,4),(16,2,41,0,4),(32,0,27,0,4)]
def g59A : List (List Nat) := [[],[83]]
def g59D4 (j : Nat) := if j=0 then 0x4fd5120 else 0
def g59D5 := limbs80 #[#[0x480e140fd42fe20fd20,0x4088]]
def g59H5 (j : Nat) := if j=0 then 0x20 else 0
def g59D6 (j : Nat) := if j=0 then 0x18989f else 0
def g59H6 := limbs80 #[#[0x6e900000000000000,0x0,0x600200000000,0xc80000000000000]]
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
theorem low59 : Lower true (varsX 59) (graphGoal 59) 7 := lower_forest (g:=g59) (i:=0) (hints:=67) (before_sound K55 V55) g59G g59T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K59 := extendKnown K55 7 [(59,[]),(117,[80,65,33,50,48,99]),(118,[96,65,32,50]),(122,[96,65,32]),(186,[112,49,32,84,98]),(213,[112,97,33,48,66,84,83]),(218,[16,48,32,66,98,117]),(248,[80,65,32,113,98,33])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V59 : Known true K59 := extend_ok (m:=59) V55 low59 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xc007ff80ffe03fffff,0xffffffffff98eb9d81ff])),(BitVec.ofNat 152 (word80 [0x8050050200408000a0,0x14010000800003899249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff80000ffffc07ff0,0x1ff80ffc0619e0e8e00])),(BitVec.ofNat 152 (word80 [0xa61562c2a8a150ac3,0x584a1a290b419a0eb6db]))),((BitVec.ofNat 152 (word80 [0xffffffff0000007fff,0xfe0000ffff9f8a637007])),(BitVec.ofNat 152 (word80 [0xc8198483313261302,0x606c2c32121b88422492]))),((BitVec.ofNat 152 (word80 [0x7fff,0xffffff000009f56c0038])),(BitVec.ofNat 152 (word80 [0x2f05e070bc1c385c0b,0x817030bc1c09f4646db6]))),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6754f2ffc0])),(BitVec.ofNat 152 (word80 [0x30060000c00000600c,0x18040c0202444304924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g61C : List ColumnInfo := [(4,0,57,0,5)]
def g61A : List (List Nat) := [[],[80,66]]
def g61D5 (j : Nat) := if j=0 then 0x3f else 0
def g61L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g61D5)
  | _ => emptyPacking
def g61I (_ _ : Nat) : Option (Nat × Nat) := none
def g61 : Forest := ⟨61,5,fun i => g61Y[i]?.getD (0,0),g61C,g61A,g61L,g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5_0 : block g61 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B5 : block g61 5 0 1=true := g61P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g61 0 0 0 = true)
  · exact (rfl : block g61 1 0 0 = true)
  · exact (rfl : block g61 2 0 0 = true)
  · exact (rfl : block g61 3 0 0 = true)
  · exact (rfl : block g61 4 0 0 = true)
  · exact g61B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K59) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 6 := lower_forest (g:=g61) (i:=0) (hints:=1283) (before_sound K59 V59) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K59 6 [(61,[]),(103,[96,49,32,33,65])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V59 low61 (by decide +kernel)
def g79Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x1fff0007ff803ffc01,0xfffffffffff245f3f007])),(BitVec.ofNat 152 (word80 [0x502a8350250681482d,0x550950a414040f37b6d]))),((BitVec.ofNat 152 (word80 [0x1ffffff800003fffff,0xffe001ffe001b15bc038])),(BitVec.ofNat 152 (word80 [0x854c2a62b62b159148,0x2986d84c8661a159c6db]))),((BitVec.ofNat 152 (word80 [0x1fffffffffffc00001,0xfffffe00000ce425d1c0])),(BitVec.ofNat 152 (word80 [0x6703383384c19e270,0x4e04e06f0b88a425d6db]))),((BitVec.ofNat 152 (word80 [0xe00000000000000001,0xfffffffffff22fedae07])),(BitVec.ofNat 152 (word80 [0x7803c03c0701e0380,0x700700700c022d0c8492]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffffffe,0xdfa9e5ff8])),(BitVec.ofNat 152 (word80 [0x1800c0040000200001,0x80180180100452820924]))),(0x0,0x0),(0x0,0x0)]
def g79C : List ColumnInfo := [(2,0,77,0,4)]
def g79A : List (List Nat) := [[],[33]]
def g79D4 (j : Nat) := if j=0 then 0x3f else 0
def g79L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g79D4)
  | _ => emptyPacking
def g79I (_ _ : Nat) : Option (Nat × Nat) := none
def g79 : Forest := ⟨79,4,fun i => g79Y[i]?.getD (0,0),g79C,g79A,g79L,g79I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79P4_0 : block g79 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g79B4 : block g79 4 0 1=true := g79P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79T : checkedTables g79 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g79 0 0 0 = true)
  · exact (rfl : block g79 1 0 0 = true)
  · exact (rfl : block g79 2 0 0 = true)
  · exact (rfl : block g79 3 0 0 = true)
  · exact g79B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g79G : graphValid g79 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low79 : Lower true (varsX 79) (graphGoal 79) 5 := lower_forest (g:=g79) (i:=0) (hints:=16778851) (before_sound K61 V61) g79G g79T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K79 := extendKnown K61 5 [(94,[64,33,49])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V79 : Known true K79 := extend_ok (m:=79) V61 low79 (by decide +kernel)
def g91Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf003ff0ff87ff007ff,0xff87fffcd47c560003ff])),(BitVec.ofNat 152 (word80 [0xa4280a201120a45214,0x81102080501c1694a529]))),((BitVec.ofNat 152 (word80 [0xfffc000ffffffff801,0xfff87fc35353a20ffc00])),(BitVec.ofNat 152 (word80 [0xc0302c40a002c06058,0xa01010a425122318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffff0007ffffffe,0x7ffcafd11df0001f])),(BitVec.ofNat 152 (word80 [0x140b002c20b008060,0x2c220a00a741086318c6]))),((BitVec.ofNat 152 (word80 [0x7fffffff,0xffff80004d2fe8007fe0])),(BitVec.ofNat 152 (word80 [0x982c08b044c090481,0x30004c100d22c94a5294]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x33aa61bff8000])),(BitVec.ofNat 152 (word80 [0xe03000c00700e0701,0xc044702118a6118c6318]))),(0x0,0x0),(0x0,0x0)]
def g91C : List ColumnInfo := [(1,0,90,0,4),(2,0,89,0,4),(8,0,83,0,4),(16,0,75,0,4),(64,0,27,0,4)]
def g91A : List (List Nat) := [[],[97,67],[16,99],[16,48,64,96],[48,100],[48,65,96,16],[64,49],[64,97,48,49],[96,16,49,67],[96,65]]
def g91D4 (j : Nat) := if j=0 then 0x57d4d10 else 0
def g91D5 (j : Nat) := if j=0 then 0xc1a0fd20fd10 else 0
def g91H5 (j : Nat) := if j=0 then 0x20 else 0
def g91D6 (j : Nat) := if j=0 then 0x23440bf else 0
def g91H6 := limbs80 #[#[0x65aa00510000000000b6,0x63000000e29e0000,0xc00037000000008b]]
def g91L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g91D4)
  | 5 => (2,1,3,0,0,4,0,g91D5)
  | 6 => (1,0,3,0,0,0,0,g91D6)
  | _ => emptyPacking
def g91I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g91H5
  | 6 => lookupWord 2 29 0 8 1 3 g91H6
  | _ => fun _ => none
def g91 : Forest := ⟨91,6,fun i => g91Y[i]?.getD (0,0),g91C,g91A,g91L,g91I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P4_0 : block g91 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B4 : block g91 4 0 1=true := g91P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P5_0 : block g91 5 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B5 : block g91 5 0 2=true := g91P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91P6_0 : block g91 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g91B6 : block g91 6 0 1=true := g91P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91T : checkedTables g91 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g91 0 0 0 = true)
  · exact (rfl : block g91 1 0 0 = true)
  · exact (rfl : block g91 2 0 0 = true)
  · exact (rfl : block g91 3 0 0 = true)
  · exact g91B4
  · exact g91B5
  · exact g91B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g91G : graphValid g91 (boundsBefore K79) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low91 : Lower true (varsX 91) (graphGoal 91) 7 := lower_forest (g:=g91) (i:=0) (hints:=16777283) (before_sound K79 V79) g91G g91T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K91 := extendKnown K79 7 [(91,[]),(115,[97,67,83]),(203,[116,84]),(205,[33,116,84])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V91 : Known true K91 := extend_ok (m:=91) V79 low91 (by decide +kernel)
def g107Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffc01ff0ff0ffc03f,0xf0ffffff24d65b0000ff])),(BitVec.ofNat 152 (word80 [0x282a140a202282a2a0,0xa2820820048653999999]))),((BitVec.ofNat 152 (word80 [0xffffe000fffffffc0,0xff0ff0c6353900f000])),(BitVec.ofNat 152 (word80 [0x42b098ac45402b030a,0xc4142242823539777777]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffff000ffffff,0xff000fff39b5260f0f0f])),(BitVec.ofNat 152 (word80 [0x80c0203001840c0403,0x184080383100222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf00000000000ffffff,0xfffff000134bf8f00ff0])),(BitVec.ofNat 152 (word80 [0x300c0c0860830080c,0x200304034828444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc0301000800c03030,0x8c08c084480c4888888]))),(0x0,0x0),(0x0,0x0)]
def g107C : List ColumnInfo := [(0,2,41,64,5),(1,0,106,0,5),(2,0,105,0,5),(8,0,99,0,4),(32,0,75,0,4),(64,2,41,0,4)]
def g107A : List (List Nat) := [[],[83]]
def g107D4 (j : Nat) := if j=0 then 0x5ed4132 else 0
def g107D5 (j : Nat) := if j=0 then 0xc8404fd32 else 0
def g107H5 (j : Nat) := if j=0 then 0x90 else 0
def g107D6 (j : Nat) := if j=0 then 0x23468bf else 0
def g107H6 (j : Nat) := if j=0 then 0xc else 0
def g107L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g107D4)
  | 5 => (1,1,3,0,0,0,0,g107D5)
  | 6 => (1,0,3,0,0,0,0,g107D6)
  | _ => emptyPacking
def g107I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 2 0 4 0 0 g107H5
  | 6 => lookupWord 1 2 0 4 0 0 g107H6
  | _ => fun _ => none
def g107 : Forest := ⟨107,6,fun i => g107Y[i]?.getD (0,0),g107C,g107A,g107L,g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P4_0 : block g107 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B4 : block g107 4 0 1=true := g107P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P5_0 : block g107 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B5 : block g107 5 0 1=true := g107P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P6_0 : block g107 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B6 : block g107 6 0 1=true := g107P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact g107B4
  · exact g107B5
  · exact g107B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K91) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 7 := lower_forest (g:=g107) (i:=0) (hints:=16777315) (before_sound K91 V91) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K91 7 [(107,[]),(121,[96,65,33]),(155,[16,48,64,80,112,96]),(171,[48,118]),(211,[97,67,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V91 low107 (by decide +kernel)
def g109Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff1fc7fc03f,0xe1fe1fffd599a00000ff])),(BitVec.ofNat 152 (word80 [0x1450a8a0a40942a2a1,0x450441084589a9999999]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffff001ffffffc0,0x1ffe1fc493e300f0f00])),(BitVec.ofNat 152 (word80 [0x5882c0c2c8500b0305,0x88280411093a33333333]))),((BitVec.ofNat 152 (word80 [0x1ffffffe007fffff,0xfe0001ffbe1b40f0f00f])),(BitVec.ofNat 152 (word80 [0x6103010300620c0406,0x3088203a1202222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffe0000000007fffff,0xfffffe000be08f00fff0])),(BitVec.ofNat 152 (word80 [0x800402040080100808,0x400040000004444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffff800000,0x6446ffff0000])),(BitVec.ofNat 152 (word80 [0x180c080100603030,0x118111824444c8888888]))),(0x0,0x0),(0x0,0x0)]
def g109C : List ColumnInfo := [(1,0,108,0,5),(4,0,105,0,5),(8,0,101,0,5),(64,0,45,0,5)]
def g109A : List (List Nat) := [[],[32,99]]
def g109D6 (j : Nat) := if j=0 then 0x2709f else 0
def g109L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g109D6)
  | _ => emptyPacking
def g109I (_ _ : Nat) : Option (Nat × Nat) := none
def g109 : Forest := ⟨109,6,fun i => g109Y[i]?.getD (0,0),g109C,g109A,g109L,g109I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109P6_0 : block g109 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g109B6 : block g109 6 0 1=true := g109P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109T : checkedTables g109 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g109 0 0 0 = true)
  · exact (rfl : block g109 1 0 0 = true)
  · exact (rfl : block g109 2 0 0 = true)
  · exact (rfl : block g109 3 0 0 = true)
  · exact (rfl : block g109 4 0 0 = true)
  · exact (rfl : block g109 5 0 0 = true)
  · exact g109B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g109G : graphValid g109 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low109 : Lower true (varsX 109) (graphGoal 109) 7 := lower_forest (g:=g109) (i:=0) (hints:=33555715) (before_sound K107 V107) g109G g109T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K109 := extendKnown K107 7 [(109,[]),(173,[32,48,112,96]),(179,[16,32,80,67,112,96]),(181,[32,64,83,48,112,96]),(185,[48,66,80,118]),(229,[98,115,67]),(233,[96,114,66]),(236,[48,16,114,97,65,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V109 : Known true K109 := extend_ok (m:=109) V107 low109 (by decide +kernel)
def g110Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc00ffc07fe03fff,0xe007fc0ff810c7b401c0])),(BitVec.ofNat 152 (word80 [0xa4a96a528d2a458a25,0x4b5129a292d0c7b5b6db]))),((BitVec.ofNat 152 (word80 [0xfffff00007fffc07f,0xfff8000ffff706cc0e07])),(BitVec.ofNat 152 (word80 [0xc1304c1b160c891309,0x8261b2c3249302cc9249]))),((BitVec.ofNat 152 (word80 [0xfffffffff8000007f,0xfffffff0000be8947038])),(BitVec.ofNat 152 (word80 [0x1c0701c180f0e1c0e,0x381c303c70b60949249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf0000000000000007f,0xffffffffffe6fe67803f])),(BitVec.ofNat 152 (word80 [0x60180602030102030,0xc02000400049c212492]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffff80,0x1911bbffc0])),(BitVec.ofNat 152 (word80 [0x80200800040000040,0x10040008000000024924]))),(0x0,0x0),(0x0,0x0)]
def g110C : List ColumnInfo := [(2,0,108,0,5)]
def g110A : List (List Nat) := [[],[50]]
def g110D5 (j : Nat) := if j=0 then 0x3f else 0
def g110L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g110D5)
  | _ => emptyPacking
def g110I (_ _ : Nat) : Option (Nat × Nat) := none
def g110 : Forest := ⟨110,5,fun i => g110Y[i]?.getD (0,0),g110C,g110A,g110L,g110I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110P5_0 : block g110 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g110B5 : block g110 5 0 1=true := g110P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110T : checkedTables g110 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g110 0 0 0 = true)
  · exact (rfl : block g110 1 0 0 = true)
  · exact (rfl : block g110 2 0 0 = true)
  · exact (rfl : block g110 3 0 0 = true)
  · exact (rfl : block g110 4 0 0 = true)
  · exact g110B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g110G : graphValid g110 (boundsBefore K109) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low110 : Lower true (varsX 110) (graphGoal 110) 6 := lower_forest (g:=g110) (i:=0) (hints:=18896224) (before_sound K109 V109) g110G g110T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K110 := extendKnown K109 6 [(110,[]),(151,[48,33,16,84,118]),(167,[48,32,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V110 : Known true K110 := extend_ok (m:=110) V109 low110 (by decide +kernel)
def g182Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc01ff87fc3fff00,0xffff1ffed2e680007c1f])),(BitVec.ofNat 152 (word80 [0x222894451108808a4a,0xa02444252268a5294a5]))),((BitVec.ofNat 152 (word80 [0xffffe0007ffc3ffff,0xffffe11773400f83e0])),(BitVec.ofNat 152 (word80 [0x40b018162050082c0c,0x2c140089146346318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffff80003ffff,0xff001ffce8f541f0001f])),(BitVec.ofNat 152 (word80 [0x84c120980261113010,0x30588900a8d154a5294a]))),((BitVec.ofNat 152 (word80 [0xf0000000000003ffff,0xffffe0005f98fe0003e0])),(BitVec.ofNat 152 (word80 [0x701c0e0438221c060,0x40600e104b9898c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffc0000,0x3280bbffffc00])),(BitVec.ofNat 152 (word80 [0x80201000400020080,0x80801000000021084210]))),(0x0,0x0)]
def g182C : List ColumnInfo := [(2,0,180,0,5),(4,0,178,0,5),(16,0,166,0,5),(32,0,150,0,5),(18,0,164,0,4),(36,0,146,0,4)]
def g182A : List (List Nat) := [[],[82],[33,84],[33,65,81],[65],[65,82],[81,33,66],[81,66]]
def g182D4 := limbs80 #[#[0x9bd89544426d6215110,0x31825f635474]]
def g182D5 := limbs80 #[#[0x7c54443f280885bd4940,0xfea8885f95110beaa221,0xbd4940bfa8a81fb40502,0xcc8d018160c02faa3a07,0x882188201141080d176b,0xc110204810001]]
def g182H5 := limbs80 #[#[0x0,0x1000000000000000900,0x88400000c20000]]
def g182D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x3140cc503]]
def g182H6 := limbs80 #[#[0xc0000000000000000089,0x4020000000000003c045,0x22170,0x18400,0x319f0c000000000,0xc0000000000000000000,0xc4,0x0,0x30700,0x0,0x1c60000000,0x0,0x0,0x6200000111c240000,0x0,0xf1400000000000000,0x5]]
def g182D7 (j : Nat) := if j=0 then 0x1605f else 0
def g182H7 := limbs80 #[#[0x58a500000004,0x20000358ba0062400000,0x391240000764000,0x2c200850000]]
def g182L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g182D4)
  | 5 => (10,2,3,0,0,7,0,g182D5)
  | 6 => (3,1,3,0,0,6,0,g182D6)
  | 7 => (1,0,3,0,0,0,0,g182D7)
  | _ => emptyPacking
def g182I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 29 0 8 2 2 g182H5
  | 6 => lookupWord 4 137 2 10 4 2 g182H6
  | 7 => lookupWord 3 31 1 9 2 3 g182H7
  | _ => fun _ => none
def g182 : Forest := ⟨182,7,fun i => g182Y[i]?.getD (0,0),g182C,g182A,g182L,g182I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P4_0 : block g182 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B4 : block g182 4 0 3=true := g182P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P5_0 : block g182 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P5_1 : block g182 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B5 : block g182 5 0 10=true := (@block_merge g182 5 0 1 9 g182P5_0 g182P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P6_0 : block g182 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B6 : block g182 6 0 3=true := g182P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182P7_0 : block g182 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g182B7 : block g182 7 0 1=true := g182P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182T : checkedTables g182 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g182 0 0 0 = true)
  · exact (rfl : block g182 1 0 0 = true)
  · exact (rfl : block g182 2 0 0 = true)
  · exact (rfl : block g182 3 0 0 = true)
  · exact g182B4
  · exact g182B5
  · exact g182B6
  · exact g182B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g182G : graphValid g182 (boundsBefore K110) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low182 : Lower true (varsX 182) (graphGoal 182) 8 := lower_forest (g:=g182) (i:=0) (hints:=270599488) (before_sound K110 V110) g182G g182T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K182 := extendKnown K110 8 [(182,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V182 : Known true K182 := extend_ok (m:=182) V110 low182 (by decide +kernel)
def g199Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xe003ff80ffe03ffff0,0x1ff80ffc0009ede81c0])),(BitVec.ofNat 152 (word80 [0x45a8a51a2a458a12a2,0xd4251a148b009e8eb6db]))),((BitVec.ofNat 152 (word80 [0xfffc0000ffffc07fff,0xfe0000fffff8da218e07])),(BitVec.ofNat 152 (word80 [0x8130362c0c891304c0,0x98362c191248d2019249]))),((BitVec.ofNat 152 (word80 [0xffffffff0000007fff,0xffffff00000ff10e7038])),(BitVec.ofNat 152 (word80 [0x1c038300f0e1c0700,0xe038301e1c0ad10a1249]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fff,0xffffffffff99af6d003f])),(BitVec.ofNat 152 (word80 [0x1602c040b01020580b,0x14000a000112c646db6]))),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6754f2ffc0])),(BitVec.ofNat 152 (word80 [0x18030000c00000600c,0x18040c0202500704924]))),(0x0,0x0)]
def g199C : List ColumnInfo := [(2,0,197,0,4)]
def g199A : List (List Nat) := [[],[33]]
def g199D4 (j : Nat) := if j=0 then 0x3f else 0
def g199L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g199D4)
  | _ => emptyPacking
def g199I (_ _ : Nat) : Option (Nat × Nat) := none
def g199 : Forest := ⟨199,4,fun i => g199Y[i]?.getD (0,0),g199C,g199A,g199L,g199I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g199P4_0 : block g199 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g199B4 : block g199 4 0 1=true := g199P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g199T : checkedTables g199 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g199 0 0 0 = true)
  · exact (rfl : block g199 1 0 0 = true)
  · exact (rfl : block g199 2 0 0 = true)
  · exact (rfl : block g199 3 0 0 = true)
  · exact g199B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g199G : graphValid g199 (boundsBefore K182) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low199 : Lower true (varsX 199) (graphGoal 199) 5 := lower_forest (g:=g199) (i:=0) (hints:=16778855) (before_sound K182 V182) g199G g199T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K199 := extendKnown K182 5 [(199,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V199 : Known true K199 := extend_ok (m:=199) V182 low199 (by decide +kernel)
def g214Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff007fe1ff0fffc03f,0xfff0fffff95e0200f0ff])),(BitVec.ofNat 152 (word80 [0xa0501440220028281,0x40220020980602111111]))),((BitVec.ofNat 152 (word80 [0xffff8001fff0ffffc0,0x1fff0ff01c35b90f0f00])),(BitVec.ofNat 152 (word80 [0x2c06058814020b0305,0x81402042183511333333]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffe0000ffffff,0xe0000fff23b566f0000f])),(BitVec.ofNat 152 (word80 [0xb028160058442c0406,0x5844280213164666666]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff,0xfffff000134bf8000ff0])),(BitVec.ofNat 152 (word80 [0xc0b058116088b02828,0x16000b040348e8cccccc]))),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc060018000c03030,0x18088c08468880888888]))),(0x0,0x0)]
def g214C : List ColumnInfo := [(4,0,210,0,5)]
def g214A : List (List Nat) := [[],[113,98]]
def g214D5 (j : Nat) := if j=0 then 0x3f else 0
def g214L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g214D5)
  | _ => emptyPacking
def g214I (_ _ : Nat) : Option (Nat × Nat) := none
def g214 : Forest := ⟨214,5,fun i => g214Y[i]?.getD (0,0),g214C,g214A,g214L,g214I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g214P5_0 : block g214 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g214B5 : block g214 5 0 1=true := g214P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g214T : checkedTables g214 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g214 0 0 0 = true)
  · exact (rfl : block g214 1 0 0 = true)
  · exact (rfl : block g214 2 0 0 = true)
  · exact (rfl : block g214 3 0 0 = true)
  · exact (rfl : block g214 4 0 0 = true)
  · exact g214B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g214G : graphValid g214 (boundsBefore K199) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low214 : Lower true (varsX 214) (graphGoal 214) 6 := lower_forest (g:=g214) (i:=0) (hints:=285279808) (before_sound K199 V199) g214G g214T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K214 := extendKnown K199 6 [(214,[]),(227,[32,81,16,64]),(234,[81,33,50,67,118]),(242,[82,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V214 : Known true K214 := extend_ok (m:=214) V199 low214 (by decide +kernel)
def g230Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffc01fe1fe1fff007,0xf87f87ff0d85e0a07038])),(BitVec.ofNat 152 (word80 [0x50a85414424402a150,0x510910022981e08db6db]))),((BitVec.ofNat 152 (word80 [0x7fffe001ffe1ffff8,0x7ff87ff3c94d4381c7])),(BitVec.ofNat 152 (word80 [0x60301818808040c060,0x6202010401804d049249]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7ffffffe0001fffff,0xff80007ff233d69c0e07])),(BitVec.ofNat 152 (word80 [0x80c060200308830180,0x800c2208021380892492]))),((BitVec.ofNat 152 (word80 [0xf800000000001fffff,0xffffff80013c2ae00ff8])),(BitVec.ofNat 152 (word80 [0x50281411411140a05,0x500050402c02724924]))),((BitVec.ofNat 152 (word80 [0xffffffffffffe00000,0xce2917ff000])),(BitVec.ofNat 152 (word80 [0x60301801800180c06,0x4604460846010724924]))),(0x0,0x0)]
def g230C : List ColumnInfo := [(2,0,228,0,5)]
def g230A : List (List Nat) := [[],[118],[82],[82,118]]
def g230D5 (j : Nat) := if j=0 then 0x3f else 0
def g230L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g230D5)
  | _ => emptyPacking
def g230I (_ _ : Nat) : Option (Nat × Nat) := none
def g230 : Forest := ⟨230,5,fun i => g230Y[i]?.getD (0,0),g230C,g230A,g230L,g230I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g230P5_0 : block g230 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g230B5 : block g230 5 0 1=true := g230P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g230T : checkedTables g230 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g230 0 0 0 = true)
  · exact (rfl : block g230 1 0 0 = true)
  · exact (rfl : block g230 2 0 0 = true)
  · exact (rfl : block g230 3 0 0 = true)
  · exact (rfl : block g230 4 0 0 = true)
  · exact g230B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g230G : graphValid g230 (boundsBefore K214) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low230 : Lower true (varsX 230) (graphGoal 230) 6 := lower_forest (g:=g230) (i:=0) (hints:=287311200) (before_sound K214 V214) g230G g230T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K230 := extendKnown K214 6 [(230,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V230 : Known true K230 := extend_ok (m:=230) V214 low230 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffffffffffffffff,0xf8a5b238c872c00f83ff])),(BitVec.ofNat 152 (word80 [0x28002a00250014805,0x38252220002282108421]))),((BitVec.ofNat 152 (word80 [0x1ffff00007fffc00,0x1f582a4bb06d80007c00])),(BitVec.ofNat 152 (word80 [0x14c814c41b62099019,0x9b582a4b806196b5ad6b]))),((BitVec.ofNat 152 (word80 [0x1ffffffff8000000,0x73623e14bd881f00000])),(BitVec.ofNat 152 (word80 [0x6702a7015380ade0ae,0x53623614ad88e739ce7]))),((BitVec.ofNat 152 (word80 [0x1fffffffffffffff,0xc858e56c4e4f7e00001f])),(BitVec.ofNat 152 (word80 [0xb80338019c00ce0130,0x50c14c4a4d4c6318c6]))),((BitVec.ofNat 152 (word80 [0xffe000000000000000,0x4579a17773c00007fe0])),(BitVec.ofNat 152 (word80 [0xc013c009e004f001c0,0x4029014771c294a5294]))),(0x33aa5dc49781bfff8000,(BitVec.ofNat 152 (word80 [0x1c000e0007000200,0x2881c809500318c6318]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g63C : List ColumnInfo := [(4,0,59,0,7)]
def g63A : List (List Nat) := [[]]
def g63D7 (j : Nat) := if j=0 then 0x7f else 0
def g63L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g63D7)
  | _ => emptyPacking
def g63I (_ _ : Nat) : Option (Nat × Nat) := none
def g63 : Forest := ⟨63,7,fun i => g63Y[i]?.getD (0,0),g63C,g63A,g63L,g63I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63P7_0 : block g63 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g63B7 : block g63 7 0 1=true := g63P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63T : checkedTables g63 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g63 0 0 0 = true)
  · exact (rfl : block g63 1 0 0 = true)
  · exact (rfl : block g63 2 0 0 = true)
  · exact (rfl : block g63 3 0 0 = true)
  · exact (rfl : block g63 4 0 0 = true)
  · exact (rfl : block g63 5 0 0 = true)
  · exact (rfl : block g63 6 0 0 = true)
  · exact g63B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g63G : graphValid g63 (boundsBefore K230) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 8 := lower_forest (g:=g63) (i:=0) (hints:=1347) (before_sound K230 V230) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K230 8 [(63,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V230 low63 (by decide +kernel)
def g95Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffffffffffffffff,0xd925ba38c873c00003ff])),(BitVec.ofNat 152 (word80 [0x28802a40252014805,0x1925322080239294a529]))),((BitVec.ofNat 152 (word80 [0x1ffff00007fffc00,0x3ed8224bb06c800ffc00])),(BitVec.ofNat 152 (word80 [0x14c014c01b60099019,0xba58224b006086318c63]))),((BitVec.ofNat 152 (word80 [0x1ffffffff8000000,0x73623e14bd881f00000])),(BitVec.ofNat 152 (word80 [0x6702a7015380ade0ae,0x63623614ad88e739ce7]))),((BitVec.ofNat 152 (word80 [0x1fffffffffffffff,0xc858e56c4e4f7e00001f])),(BitVec.ofNat 152 (word80 [0xb80338019c00ce0130,0x58c14c4a4c4c6318c6]))),((BitVec.ofNat 152 (word80 [0xffe000000000000000,0x4579a17773c00007fe0])),(BitVec.ofNat 152 (word80 [0xc013c009e004f001c0,0x4028814771c294a5294]))),(0x0,0x0),(0x33aa5dc49781bfff8000,(BitVec.ofNat 152 (word80 [0x1c000e0007000200,0x1801c809501318c6318]))),(0x0,0x0),(0x0,0x0)]
def g95C : List ColumnInfo := [(4,0,91,0,7)]
def g95A : List (List Nat) := [[],[64,49]]
def g95D7 (j : Nat) := if j=0 then 0x7f else 0
def g95L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g95D7)
  | _ => emptyPacking
def g95I (_ _ : Nat) : Option (Nat × Nat) := none
def g95 : Forest := ⟨95,7,fun i => g95Y[i]?.getD (0,0),g95C,g95A,g95L,g95I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95P7_0 : block g95 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g95B7 : block g95 7 0 1=true := g95P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95T : checkedTables g95 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g95 0 0 0 = true)
  · exact (rfl : block g95 1 0 0 = true)
  · exact (rfl : block g95 2 0 0 = true)
  · exact (rfl : block g95 3 0 0 = true)
  · exact (rfl : block g95 4 0 0 = true)
  · exact (rfl : block g95 5 0 0 = true)
  · exact (rfl : block g95 6 0 0 = true)
  · exact g95B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g95G : graphValid g95 (boundsBefore K63) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low95 : Lower true (varsX 95) (graphGoal 95) 8 := lower_forest (g:=g95) (i:=0) (hints:=16778819) (before_sound K63 V63) g95G g95T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K95 := extendKnown K63 8 [(95,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g119Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf8001fffffff00ff1d,0x200797b23c000003f03f])),(BitVec.ofNat 152 (word80 [0x520d4825205216141d,0x390b2391451451451]))),((BitVec.ofNat 152 (word80 [0xffffe0007fffff0063,0x6e8ba06688003f000fc0])),(BitVec.ofNat 152 (word80 [0x604981360464242623,0x2609a066085145145145]))),((BitVec.ofNat 152 (word80 [0xffffffff800000009d,0x8e68c9a5400fc0fc0000])),(BitVec.ofNat 152 (word80 [0x800e00380178383815,0xa48c1a54030c30c30c3]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffffffa0,0x49e585ccf40000000fff])),(BitVec.ofNat 152 (word80 [0x49012404980000080,0x49e40508c6aaaaaaaaaa]))),((BitVec.ofNat 152 (word80 [0x91,0x75183e5b43f000fff000])),(BitVec.ofNat 152 (word80 [0xe003800e00404080,0x64102e4800c30c30c30c]))),((BitVec.ofNat 152 (word80 [0x4e,0x937660389bffff000000])),(BitVec.ofNat 152 (word80 [0x7001c007000808048,0x91260010930c30c30c30]))),(0x0,0x0),(0x0,0x0)]
def g119C : List ColumnInfo := [(1,0,118,0,7),(2,0,117,0,7),(4,0,115,0,7),(0,16,100,3,6),(16,0,103,0,6),(32,0,87,0,5),(64,0,55,0,5)]
def g119A : List (List Nat) := [[],[16,101]]
def g119D5 (j : Nat) := if j=0 then 0x4ef7259654 else 0
def g119D6 := limbs80 #[#[0xbd8954bb58854be58054,0x59654fbd8954cfd5254b,0x4018a1141f3185b2c0bf,0x81102628]]
def g119H6 (j : Nat) := if j=0 then 0x9 else 0
def g119D7 := limbs80 #[#[0x47888807f953faa9fc54,0x2a547436598a1d90ea61,0x190e]]
def g119H7 := limbs80 #[#[0x92000080c8007564,0x610000000023]]
def g119D8 (j : Nat) := if j=0 then 0x468817f else 0
def g119H8 (j : Nat) := if j=0 then 0x128c808cc0000 else 0
def g119L : Nat → Packing
  | 5 => (1,3,3,0,0,0,0,g119D5)
  | 6 => (6,2,3,0,0,6,0,g119D6)
  | 7 => (3,1,3,0,0,7,0,g119D7)
  | 8 => (1,0,3,0,0,0,0,g119D8)
  | _ => emptyPacking
def g119I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 2 0 4 0 0 g119H6
  | 7 => lookupWord 1 19 0 8 3 1 g119H7
  | 8 => lookupWord 1 11 0 7 2 1 g119H8
  | _ => fun _ => none
def g119 : Forest := ⟨119,8,fun i => g119Y[i]?.getD (0,0),g119C,g119A,g119L,g119I⟩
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
theorem g119P6_0 : block g119 6 0 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P6_4 : block g119 6 4 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B6 : block g119 6 0 6=true := (@block_merge g119 6 0 4 2 g119P6_0 g119P6_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119P7_0 : block g119 7 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g119B7 : block g119 7 0 3=true := g119P7_0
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
  · exact g119B5
  · exact g119B6
  · exact g119B7
  · exact g119B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g119G : graphValid g119 (boundsBefore K95) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low119 : Lower true (varsX 119) (graphGoal 119) 9 := lower_forest (g:=g119) (i:=0) (hints:=16778564) (before_sound K95 V95) g119G g119T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K119 := extendKnown K95 9 [(119,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V95 low119 (by decide +kernel)
def g123Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffff83fffff242e8,0x44f46d0000000fe03fff])),(BitVec.ofNat 152 (word80 [0x80a4010808040240a0,0x4444d42850a142850a1]))),((BitVec.ofNat 152 (word80 [0xffffc1ffe06b488,0xfcbc20003f8001fc000])),(BitVec.ofNat 152 (word80 [0x12c08a00410822b088,0x78b40162c58b162c58b]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff000001ffffbd84e,0x91211a01fc07f000007f])),(BitVec.ofNat 152 (word80 [0x3002c10805001804c,0x1121120c183060c18306]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f6,0x691ab3000000001fff80])),(BitVec.ofNat 152 (word80 [0x240930001260480456,0x6810b2a952a54a952a54]))),((BitVec.ofNat 152 (word80 [0x91711,0xa28774fe0007ffe00000])),(BitVec.ofNat 152 (word80 [0x3801c0210380881601,0xa282203060c183060c18]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0xc00e00421c01044912,0x484005c183060c183060]))),(0x0,0x0),(0x0,0x0)]
def g123C : List ColumnInfo := [(1,0,122,0,7),(2,0,121,0,7),(8,0,115,0,7),(16,0,107,0,7),(32,0,91,0,7),(64,0,59,0,7),(0,2,41,80,6),(0,16,104,3,6),(1,16,104,2,5),(2,16,104,1,5),(17,0,106,0,5),(18,0,105,0,5),(64,2,41,16,5),(66,0,57,0,5),(3,0,104,0,4),(3,16,104,0,4),(9,0,114,0,4),(10,0,113,0,4),(33,0,90,0,4),(34,0,89,0,4),(40,0,83,0,4),(72,0,51,0,4),(96,0,27,0,4)]
def g123A : List (List Nat) := [[],[83],[96,65],[96,65,83]]
def g123D5 := limbs80 #[#[0x50940483aa5954250120,0x483ca5514254120eab65,0x1d372595208ef825d954,0x10185b54f032b]]
def g123D6 := limbs80 #[#[0x25fba2ca907a94250120,0xdbec6a12217edc14244,0x837db2a80906f9655012,0x20fd6e4a8241fa509504,0x4837cb22a09077954541,0x520bf6e8a8241bed9150,0x2483d6aa284906bf6450,0x5120ddecaa1241bb5954,0x644827fbaac8904fd765,0x59520bdee4b2a413f5d7,0x16548377b92ca905bf74,0x459520d7ee8b2a41af1d,0xd9425427eba6ca904ff7,0x74d8950b7ee8b12a13f9,0x5c3644867eba6c090cfd,0xf75585429faebb02853f,0x1a8c85e2810858260057,0x6c32978ae50249087638,0x2e9446a2906803c9c8de,0x1084b458ab956a450a69,0x101a2070c042019c120,0x4041c206941050400000,0x10059410000404101100,0x1028810000404010040,0x3081000019]]
def g123H6 := limbs80 #[#[0xf17a9c00000121000005,0x6000d172000440008]]
def g123D7 := limbs80 #[#[0xe54120fe50120b7d8d10,0xd9120bf59120fb50920f,0x8950bfd9520bf59520bf,0x142bfd9121bfd8121bfd,0x20ff50520ff50910bfd8,0xff55120ff58520ff545,0xff50930ff59520ff5912,0xfd8950ff58950ff50950,0x58542ff58142ff50931f,0xd47f0b911214814800ff,0x50a7f49087cfb1b83024,0x36c6a2cbd86af9592ad5,0x1e00c1607be6796ec1c7,0x84b0872440424842e4c4,0x94209c14048310c31a18,0x40728488070c14181804,0x7080c0085070c0c0e548,0x4a1018120395201c3250,0x5801c30303922a220386,0xc383003088a101a81844,0x44187081c305038d0141,0x203234230d0c10626143,0x2885091048216201111c,0xa880141110a0e1952091,0xc306140220ca90488840,0x4b0908c5091084805442,0x4c886]]
def g123H7 := limbs80 #[#[0x8c112,0x438000000002814000,0x18640000038440000,0x43d41c00000087400000,0x2a13b1800000221d,0x105c0000000000000000,0x3c4000,0x281b618000,0x30580000000000,0x1d1400000000000000,0xc20000002070,0x0,0x0,0x0,0x0,0x824000000000538e2400,0x0,0x0,0x1400000000c4c00,0x68000000000003c7c000,0x1c,0x384800000191000000,0x0,0xc00000102c0000028040,0x312,0x2c50000000,0x0,0x42800000000000000,0x478000000000002c60,0x32c0000000,0x0,0x2080000000000000],#[0x303300880ec540000000,0x2034c6e51800141000]]
def g123D8 := limbs80 #[#[0xd21fea87f4c3fa41fd10,0xd210c024007f50bfa63f,0x10882640e230f161cea5,0x2259222891464009648e,0x98c23071648a3221300,0x18040899222cc2059018,0x1c65258e]]
def g123H8 := limbs80 #[#[0x44800000001d8ac1280,0x528180032c0000000000,0x1a5c002130018,0x40100000000000000000,0x4f51e40001d800000000,0xa18c00000784000001c,0x5ce001c44000009,0x287000d04000c3000000,0xb00000122c0000064600,0x2e5800a1ec995,0x92a0240000031a000000,0x14c001e6000143,0x3c278a0000000000000,0xccfd9c116b6e9e35e0e0,0xf4400000000000001,0xedc00000000518002b1]]
def g123D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g123H9 := limbs80 #[#[0x86b86100014005,0x78800dc0000000000,0xa000000025d900227460,0xa00036200000030,0x158006080]]
def g123L : Nat → Packing
  | 5 => (5,4,5,0,0,6,0,g123D5)
  | 6 => (33,3,5,0,0,9,0,g123D6)
  | 7 => (26,2,5,0,0,11,0,g123D7)
  | 8 => (7,1,5,0,0,9,0,g123D8)
  | 9 => (1,0,5,0,0,0,0,g123D9)
  | _ => emptyPacking
def g123I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 17 3 9 3 2 g123H6
  | 7 => lookupWord 11 227 2 12 6 2 g123H7
  | 8 => lookupWord 11 113 3 11 5 2 g123H8
  | 9 => lookupWord 3 41 1 9 3 2 g123H9
  | _ => fun _ => none
def g123 : Forest := ⟨123,9,fun i => g123Y[i]?.getD (0,0),g123C,g123A,g123L,g123I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P5_0 : block g123 5 0 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B5 : block g123 5 0 5=true := g123P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6_0 : block g123 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P6_2 : block g123 6 2 31=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B6 : block g123 6 0 33=true := (@block_merge g123 6 0 2 31 g123P6_0 g123P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7_0 : block g123 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7_1 : block g123 7 1 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P7_12 : block g123 7 12 14=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B7 : block g123 7 0 26=true := (@block_merge g123 7 0 1 25 g123P7_0 (@block_merge g123 7 1 11 14 g123P7_1 g123P7_12))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P8_0 : block g123 8 0 7=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B8 : block g123 8 0 7=true := g123P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123P9_0 : block g123 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g123B9 : block g123 9 0 1=true := g123P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123T : checkedTables g123 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g123 0 0 0 = true)
  · exact (rfl : block g123 1 0 0 = true)
  · exact (rfl : block g123 2 0 0 = true)
  · exact (rfl : block g123 3 0 0 = true)
  · exact (rfl : block g123 4 0 0 = true)
  · exact g123B5
  · exact g123B6
  · exact g123B7
  · exact g123B8
  · exact g123B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g123G : graphValid g123 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low123 : Lower true (varsX 123) (graphGoal 123) 10 := lower_forest (g:=g123) (i:=0) (hints:=16777283) (before_sound K119 V119) g123G g123T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K123 := extendKnown K119 10 [(123,[]),(219,[16,48,64,96,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V123 : Known true K123 := extend_ok (m:=123) V119 low123 (by decide +kernel)
def g125Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffffffffffffffff6,0x88e80739cb0000007fff])),(BitVec.ofNat 152 (word80 [0xa402900400802006,0x88200708484a5294a529]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff0003ffe01fff00e,0x7249cc0cf0003e0f8000])),(BitVec.ofNat 152 (word80 [0xac06b0128340a416e,0x5049c00cd018c6318c63]))),((BitVec.ofNat 152 (word80 [0xffffffc00001fffff3,0x4ccf90e21807c1f0001f])),(BitVec.ofNat 152 (word80 [0x13004c01b0580c8240,0x40cd80e2101084210842]))),((BitVec.ofNat 152 (word80 [0xfffffffffffe000000,0x94f7681bb100000003e0])),(BitVec.ofNat 152 (word80 [0x5c097025c0612f0380,0x14d76813b1b5ad6b5ad6]))),((BitVec.ofNat 152 (word80 [1,0x1710a38776f801fffc00])),(BitVec.ofNat 152 (word80 [0x600180060080300401,0x7002001222108421084]))),((BitVec.ofNat 152 (word80 [0xc,0xe9177e4005fffe000000])),(BitVec.ofNat 152 (word80 [0x800e00380101c00800,0xa8121e0005c6318c6318]))),(0x0,0x0),(0x0,0x0)]
def g125C : List ColumnInfo := [(4,0,121,0,7),(8,0,117,0,7),(16,0,109,0,7),(0,16,108,1,6),(64,0,61,0,6),(1,0,108,0,5),(1,16,108,0,5),(32,0,93,0,5)]
def g125A : List (List Nat) := [[]]
def g125D5 := limbs80 #[#[0x26ebb4a9185d77155230,0x9dee4b2a813ddc56550,0x2ebb8aa8a1cf7715974,0xf624c3]]
def g125D6 := limbs80 #[#[0x755230bdd8554b759230,0x59540fe54140f795230f,0x5150bf59740bfd9540bf,0x154f755143bfd9150df5,0xbf58254fdd8554bfd8,0xa0907b706a503b2b2010,0x61201d6422e42cbc0b0,0xe18010062080431241b,0xc41001188262021882d2]]
def g125H6 := limbs80 #[#[0x9af900da0000000a4000,0x6000000007]]
def g125D7 := limbs80 #[#[0xd50ffa07f503ba87de30,0x38291a0b007f953faa9f,0x2c339644b0d912a25647,0xce9512c32144bb0ce951,0xa69152e3bad2448]]
def g125H7 := limbs80 #[#[0x2dd34d5c60077005b508,0x86900003ceaf300f100f,0xb]]
def g125D8 (j : Nat) := if j=0 then 0x681117f else 0
def g125H8 := limbs80 #[#[0x0,0x36800,0x6e0000000000000100,0x5000000000000,0x0,0x0,0x1c00000000,0x0,0x3580000000000000000,0x540000000000000000]]
def g125L : Nat → Packing
  | 5 => (6,3,3,0,0,5,0,g125D5)
  | 6 => (14,2,3,0,0,8,0,g125D6)
  | 7 => (7,1,3,0,0,8,0,g125D7)
  | 8 => (1,0,3,0,0,0,0,g125D8)
  | _ => emptyPacking
def g125I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 1 17 0 7 3 0 g125H6
  | 7 => lookupWord 3 19 4 8 4 0 g125H7
  | 8 => lookupWord 1 113 0 7 3 0 g125H8
  | _ => fun _ => none
def g125 : Forest := ⟨125,8,fun i => g125Y[i]?.getD (0,0),g125C,g125A,g125L,g125I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P5_0 : block g125 5 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B5 : block g125 5 0 6=true := g125P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6_0 : block g125 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6_2 : block g125 6 2 12=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B6 : block g125 6 0 14=true := (@block_merge g125 6 0 2 12 g125P6_0 g125P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7_0 : block g125 7 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7_2 : block g125 7 2 5=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B7 : block g125 7 0 7=true := (@block_merge g125 7 0 2 5 g125P7_0 g125P7_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P8_0 : block g125 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B8 : block g125 8 0 1=true := g125P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125T : checkedTables g125 8 := by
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125G : graphValid g125 (boundsBefore K123) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low125 : Lower true (varsX 125) (graphGoal 125) 9 := lower_forest (g:=g125) (i:=0) (hints:=33555715) (before_sound K123 V123) g125G g125T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K125 := extendKnown K123 9 [(252,[112,16,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V125 : Known true K125 := extend_ok (m:=125) V123 low125 (by decide +kernel)
def g126Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc00fffffffffffffe,0xd60912f74a68000f801f])),(BitVec.ofNat 152 (word80 [0x481610542128429028,0x540812f642414a5294a5]))),((BitVec.ofNat 152 (word80 [0xfffffffe0003fff801,0x60153daec91001f003e0])),(BitVec.ofNat 152 (word80 [0x90a402980db01320cd,0x601538aa4810c6318c63]))),((BitVec.ofNat 152 (word80 [0xfffffffc000001,0x39c4f2134e803e007c00])),(BitVec.ofNat 152 (word80 [0xe13804e009c01bc171,0x3184b2034e00c6318c63]))),((BitVec.ofNat 152 (word80 [0xffffffffffffff,0x428bea0b99e80000001f])),(BitVec.ofNat 152 (word80 [0x1c0a7014e029c0181,0x283e80999aeb5ad6b5a]))),((BitVec.ofNat 152 (word80 [0xffff00000000000001,0x22fa117cb687c0007fe0])),(BitVec.ofNat 152 (word80 [0x38007000e00200,0x2680154908318c6318c]))),(0x9d26ecc07137ffff8000,(BitVec.ofNat 152 (word80 [0x200c0018003000400,0x88024400212421084210]))),(0x0,0x0),(0x0,0x0)]
def g126C : List ColumnInfo := [(4,0,122,0,7)]
def g126A : List (List Nat) := [[],[50]]
def g126D7 (j : Nat) := if j=0 then 0x7f else 0
def g126L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g126D7)
  | _ => emptyPacking
def g126I (_ _ : Nat) : Option (Nat × Nat) := none
def g126 : Forest := ⟨126,7,fun i => g126Y[i]?.getD (0,0),g126C,g126A,g126L,g126I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126P7_0 : block g126 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g126B7 : block g126 7 0 1=true := g126P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126T : checkedTables g126 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g126 0 0 0 = true)
  · exact (rfl : block g126 1 0 0 = true)
  · exact (rfl : block g126 2 0 0 = true)
  · exact (rfl : block g126 3 0 0 = true)
  · exact (rfl : block g126 4 0 0 = true)
  · exact (rfl : block g126 5 0 0 = true)
  · exact (rfl : block g126 6 0 0 = true)
  · exact g126B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g126G : graphValid g126 (boundsBefore K125) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low126 : Lower true (varsX 126) (graphGoal 126) 8 := lower_forest (g:=g126) (i:=0) (hints:=18961728) (before_sound K125 V125) g126G g126T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K126 := extendKnown K125 8 [(126,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V126 : Known true K126 := extend_ok (m:=126) V125 low126 (by decide +kernel)
def g159Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ffffffffffffffff,0xfe98ba2e079c9000f0ff])),(BitVec.ofNat 152 (word80 [0x5805000a8012801480,0x5290a82c040881111111]))),((BitVec.ofNat 152 (word80 [0xfc003fffc0003fffc0,0x1e50ab87c19600f0f00])),(BitVec.ofNat 152 (word80 [0x9029805300db009901,0x99a50aa8641843333333]))),((BitVec.ofNat 152 (word80 [0x3fffffffc00000,0x738da5275700f00000])),(BitVec.ofNat 152 (word80 [0xe0ce0a9c0a9c0ade0a,0xe0718ca5275707777777]))),((BitVec.ofNat 152 (word80 [0x3fffffffffffff,0xfc85179497b3d000000f])),(BitVec.ofNat 152 (word80 [0x1702ce02ce02ce013,0x5179093b35eeeeeee]))),((BitVec.ofNat 152 (word80 [0xffffc0000000000000,0x45f462f96d0f000ff0])),(BitVec.ofNat 152 (word80 [0x1800f000f000f001c,0x401442994504444444]))),(0x0,0x0),(0x0,0x0),(0x33a4dd980e26ffff000,(BitVec.ofNat 152 (word80 [0x20030003000300020,0xa411000a028888888]))),(0x0,0x0)]
def g159C : List ColumnInfo := [(4,0,155,0,7)]
def g159A : List (List Nat) := [[]]
def g159D7 (j : Nat) := if j=0 then 0x7f else 0
def g159L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g159D7)
  | _ => emptyPacking
def g159I (_ _ : Nat) : Option (Nat × Nat) := none
def g159 : Forest := ⟨159,7,fun i => g159Y[i]?.getD (0,0),g159C,g159A,g159L,g159I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159P7_0 : block g159 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g159B7 : block g159 7 0 1=true := g159P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159T : checkedTables g159 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g159 0 0 0 = true)
  · exact (rfl : block g159 1 0 0 = true)
  · exact (rfl : block g159 2 0 0 = true)
  · exact (rfl : block g159 3 0 0 = true)
  · exact (rfl : block g159 4 0 0 = true)
  · exact (rfl : block g159 5 0 0 = true)
  · exact (rfl : block g159 6 0 0 = true)
  · exact g159B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g159G : graphValid g159 (boundsBefore K126) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low159 : Lower true (varsX 159) (graphGoal 159) 8 := lower_forest (g:=g159) (i:=0) (hints:=1859) (before_sound K126 V126) g159G g159T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K159 := extendKnown K126 8 [(159,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V159 : Known true K159 := extend_ok (m:=159) V126 low159 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffe001ffffff01fc,0x5eab85c0600001f07c1f])),(BitVec.ofNat 152 (word80 [0x500540d40940522c50,0x5e8300c0610842108421]))),((BitVec.ofNat 152 (word80 [0x3fffffe001ffffe01,0x9993613740003e0003e0])),(BitVec.ofNat 152 (word80 [0x988984984d84644899,0x9993013545294a5294a5]))),((BitVec.ofNat 152 (word80 [0x3ffffffffe0000002,0x54dc3874c007c00f8000])),(BitVec.ofNat 152 (word80 [0xe02e00e00e017870e0,0x548c3874c318c6318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffffffffffffe,0xa08ef66320f8000003ff])),(BitVec.ofNat 152 (word80 [0x13009009009800002,0x200cf6020a5294a5294a]))),((BitVec.ofNat 152 (word80 [0xfc0000000000000002,0x4970938fdf00000ffc00])),(BitVec.ofNat 152 (word80 [0x1c00e00e00e008102,0x170830b0c6318c6318c]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [1,0x37050a181ffffff00000])),(BitVec.ofNat 152 (word80 [0x20010010010000000,0x108421084210]))),(0x0,0x0)]
def g183C : List ColumnInfo := [(1,0,182,0,8),(2,0,181,0,7),(4,0,179,0,7),(16,0,167,0,6),(32,0,151,0,6),(6,0,177,0,5),(17,0,166,0,5),(18,0,165,0,5),(20,0,163,0,5),(34,0,149,0,5),(36,0,147,0,5),(128,0,55,0,5),(19,0,164,0,4),(22,0,161,0,4),(38,0,145,0,4),(130,0,53,0,4),(132,0,51,0,4)]
def g183A : List (List Nat) := [[],[33,84]]
def g183D4 := limbs80 #[#[0x32a87993746007154d43,0x81dc16550f1c304c0ae0,0x75c830db92a921e38e0b,0xaa74e39259170185538,0xf624c3021e730b22e03]]
def g183D5 := limbs80 #[#[0x5d9544c7955915354531,0x4c63de0576551318fb80,0xe0576d51318ef825d954,0x507318ef825d2654c63d,0x9e7825d351cc67560e75,0xdc554cc67560f7155331,0xcc63ee017655331cb564,0xe0974997318ef825d954,0xd4d41f155350d515063b,0xa9f8654d43d063be0976,0xdc553d073558f7154f41,0xd07275d163d4f419b584,0xe095458f41a5f8558f53,0x58f41ad9801d563d07a3,0xacd821d563d06b560475,0x9d563d06b5e057558f41,0x54679e0974d4551c5f75,0x54f7150f518ef825d363,0x50f51cd563dc543d4755,0x97585dc543d472d59371,0x5d943d463ee017650f51,0x50f0fd977454d438ef82,0x6046554d43a798019553,0x54d438fb805d95350e9d,0xd97741c55350ef460071,0x1955350f351db7154d43,0x50ed56046554d43b5980,0xe1d6519543c79655c065,0x59543cf1815c06550e1f,0xcf371dc16550f3c1c770,0xdc16550f3c2077059543,0x50f39dc87159543cf381],#[0xdd37359543ce772dc565,0x58a43ec78154d6290f27,0x8ed86dc95490eb360f54,0x5516014fb4e055358053,0x14f35e1d5358453aeb82,0xe055358853ae78255161,0x54c538ef875516214fb1,0xcd776dc55314fa559371,0x5c06154f35e077654c53,0x54f3cd917018553cf164,0xe096418553af38059061,0xd85538f7875906154eb9,0xae7825936154ebce0164,0x5d36154e3ee0174d8553,0x54eb9e0954d85538ef82,0x60c74d8553e375495361,0xd8553cb5741d36154eb5,0xae7825d36154ebce0174,0x5906454e73e0974d4d53,0x94e73e0974d4e538bf87,0xe0576d4e53b4f825d353,0x3c00ae9801c964d4f95,0xfc390cc2d09c2106c15,0x1e0721b06615c5112c45,0x2a0a2270962408a2107e,0x360d2330c6300ba2d0ae,0x4450b414f63c0ea390de,0x5053b4d52f4a52347517,0x5c56b5955f5655353547,0x6859b6558f625835f577,0x7b1e6781da751ce721b9,0x872168420a811fe7e1f2],#[0x2418d22e8a222,0x1020800000000000,0x0,0x90400000000000,0x0,0xe2300400000000000000,0x6182]]
def g183H5 := limbs80 #[#[0x0,0x240000,0x10000000000,0x0,0x0,0x34011f400000,0x1f400]]
set_option maxRecDepth 16000 in
def g183D6 := limbs80 #[#[0x67bb8aca98f555354531,0x1baae7a8e63d554f51cc,0x677b92caa0e7565d473,0x439dee4b26a3a755163d,0x50e7ab88caa1cf970195,0xa439eee2b2a873edc165,0x114f6ca9ac029ecd5358,0x4c53d9aa6b10a7b554d6,0x6154e6fbb2a629e9d645,0x59353cbaeda9ca77c5c0,0xd514c7f2a92a290cef72,0x154d31deac8a8a63f554,0xc9544c76eb22a698fd77,0x7655131d7ac8aa2637bd,0x5c7544c67fbb2a898cfd,0xd76d5131bbae7aa2637d,0xfdd5644c77bb8ac898cf,0xff7459531deee2b2a633,0xf554d41cc67eba4ca98c,0xef56550731f6aa8a0e63,0x3f554f51cc6fb3aa8398,0x8df574d4731faae7a8e6,0x63bd5db51cc77ab2ea39,0x98edd6454f31faee2a9e,0x6637bdc954cc6fbb8aa9,0x998cfd7655331d7ac8aa,0xa663775cf54cc67fbb2a,0xcb98cff75593319faeda,0x32e633fdd165cc77bb8a,0xaa2a0fb543545419fae9,0x8a8a83ddd4d51507baa9,0x9a86a0fb77150d41f6aa],#[0xeaa1a83af59543507cea,0xb8aa6a0dbf7550d41b7a,0xae3a9a833fdd953506fb,0xebb6a6a0dbd74d4d41be,0x5ee4aa283eddc5545067,0x7bb8acaa0dbf7355141f,0x9fee6b2a83bbdc965507,0x7cea9a87a0cfd7399541,0x1b7aeaa1e83af59543d0,0x6fbb8aa7a0dbf7550f4,0x419faeca9e83b758d53d,0xd076eb1ea7a0cff7654f,0xf419faeda9e836f5d353,0x3d067fbaac7a0ebd5458,0x8f41dbaeab1e83b71d56,0x54d076fbaac7a0ede755,0x59741b7ee6aa683ebdc9,0xf515467eb9ccba0cff73,0x4d4551beae7a8aa3dd54,0x8d43547aea9a86a8df57,0x7154d519feeca1aa3b7d,0x5d363547bbb8aa6a8df7,0xf7255151beee2aa2a33f,0xf5cf64546f7b92c8a8de,0x5d5350f51beee2a1ea33,0xaf59143d476eb1a87a8f,0xcff7650f519faeca1ea3,0x3bddc563d47bbb8aa7a8,0x8def72553519fee8b1ea,0xa3bbdc964d46f7b92c9a,0xa1edd53d85439fee6b26,0xa873f5d76150f5eaa6c2],#[0x6a1dbf7454d43beee2a9,0x9a879fd955350f3e32aa,0xa6a1fd47154d439faeca,0xa9a8777dc95350febb8a,0x2a6a1f9e5454d43f3aa8,0xaa9a87e7dd15350fce3a,0xb2a6a1f5f6554d43eb8c,0xeb29a87e79525350f6e3,0xba6a6a1dde7694d43bba,0x2e032a879fd975350ede,0xeb28caa1df57119543bf,0xf6e0b2a873f9d86550f3,0x3fb2acaa1df77159543b,0xde8e2b2a87bedc16550f,0xe7fb8acaa1ef77159543,0x39fee6b2a87b7dcd6550,0xe7eb9ccaa1e7f659954,0x43ddaa8b14873f5c7655,0x90febb8aa721eef5458a,0x243bdee4aa487b7dd953,0x490f3eb2aa921ddf7355,0x5243bbae7aa4879f9955,0x6014f7caa2c029e7d65d,0x58453deaa8b08a7be951,0x16214f76aa2c429ef654,0x454c53faee2a98a7bb95,0xc95414f6fbb2a629edd6,0x64950539feecaa0a77bd,0x5906154e7ebb4a829ebd,0x67618553deec830aa7bd,0xdd8b6154f7ab16c2a9df,0xf763d8553faea7b0aa7b],#[0xbd1936154febb9ec2a9e,0xef664d8553deac9b0aa7,0x73f5d36154f7bb26c2a9,0x9ef772d8553deae5b0aa,0xa7bd5536154f7bb9ec2a,0xa9ef754d8553deca9b0a,0xaa7bd5d36154f7a3a6c2,0x4a9ef774d8553dece9b0,0x9aa73f5d36254efbb8ac,0xa8a9ddf7355153bbae9a,0x2a2a7cfd525454eeeb9c,0x2c8a9ebd6419153d7ec9,0x4b22a77ddc56454efdb8,0x24c8a9df57199153bdee,0xe5b22a73f5c76454f5fb,0xba6a729f5e54d4e539fa,0xce9a9ca7d75d35394eee,0x7b92c9a9ddd7395253eb,0xd8e4b26a73fdc564d4ef,0x7fb92c9a9eef7259353d,0x101d81801280b0078002,0x83c03883703182c02682,0x6685d05785204c847041,0x508187c07887506f86c0,0x89809489108f88a08688,0xaa8a70a38a209e89d099,0xf0bb8ba0b68b30b18b00,0x8d40ce8cd0cb8c80c28b,0xe68e50e18e00de8db0d9,0xf0fb8f80f48f10ed8ea0,0x91210e90d1099081048f,0x2a92712191e11a919115],#[0xd13993813493112d92c1,0x95415094f14b94614293,0x6c96b169966162959155,0x317f97e17897316f96e1,0x99a19699318d98a18698,0xb09a91a59a21a099d19b,0x71c39c01be9bb1b79b61,0x9d81d69d51d19ce1ca9c,0xf29ef1eb9e81e09dd1db,0x9205a04202a011ff9fa1,0xa2221ea1b217a1220ca0,0x30a2d229a28226a25223,0x7243a42240a3d23ba362,0xa5c258a55251a4c248a4,0x74a7126da6a264a6325f,0x9285a84282a7f27ba782,0xaa62a2a9d299a98292a8,0xbcabb2b5ab22aeaad2a9,0x32cface2ccac72c5ac42,0xae42e2add2d9ad82d6ad,0xf6af32efaec2eaae92e5,0x7305b02300afd2fbafa2,0xb1a316b1330fb0c30ab0,0xe00d0f27b24322b1f31d,0x83f8020f07e00f8010b,0xb078020ae00b80107e0,0x7e00b80103802c2100f,0xe0081f80207e0081c182,0x8020f090d0c101f80207,0x82c10b0408042e0041f,0x400200082c1002410341,0x81001c1001c100041030],#[0x4107040001004209040,0x81043d04281041c102,0x10400200080e8820,0x10904241230408101041,0x41034209041410424,0x4100081010410100101,0x504100002043c2420107,0x4104810a0c100041030,0x101000c100101030108,0x4105041046260071,0x41002d0c20b430804100,0x2042d042830410104050,0xc1014104001040003c10,0x1041c100080020342c10,0x21040410207041c10404,0x4003000400004002841,0x8a842c30404841090408,0x20b0424100000004a109,0x2c103048810321081084,0x17802000400100000000,0x1000410000004001e008,0x6101030484144030820,0x588104040c8420000103,0xb048810b058810b0,0xc0828442c1c0101c1,0x14160050c16260080c1,0x89803010c84243050c10,0x2041c100002000800025,0x8410006260090c10006,0x4000101c107041000400,0xc10b0400304021040210,0x400304003042c162040],#[0x2]]
def g183H6 := limbs80 #[#[0x6844008808020007c860,0xce52f263506002615800,0x94075385100000000073,0x7ae000000b45625,0x94da420000000000,0xfb100023b727288eb,0x62363083964400053e,0xaf806000f03c550,0x92fd2b000000b0e00,0x23671674700000050d,0xe04c3f22cfa3a4efb20,0xc1100094be0242461200,0x32862110ba3192ec1a,0xe2d0ad1010008480000,0x582534014a1c00000,0x3304a12091de10013215,0xb1f2299410008,0xa3d605b07000f1b00,0x4f10c4a871e8320a9337,0xa000fa2000000708400c,0x2a83800000000064310,0xa0fa17000000000,0xc000084435b3aa497460,0xa09254222219f18f4]]
set_option maxRecDepth 16000 in
def g183D7 := limbs80 #[#[0xb58a43b798f41b758f41,0x58453be58053e7d0e43b,0x9053af59053bb58853bd,0x521d7d4e53bdd8553af9,0x31bf99521bf59521fd54,0x1bf59131f754d31fd545,0xfd50731bf99531bf5953,0xf59331f754f31fdd4731,0x54541bf99731bf59731b,0x9541ef55141ef50d41fd,0xf41ef50f41bf99541bf5,0x41bf59741ef55341bf58,0x1bfd8951fdd4551bf997,0xbfd8d51dfd4d51df54d5,0xf54f51bf58b51bfd9151,0x59351bf58f51dfd4f51d,0x8543bf99443bf59443bf,0x543f794d43f754d43bfd,0x43bf99543bf59543bf19,0x3bf59243f754e43bfd95,0xf754c53bf99643bf5964,0xd18553bf99453bf59053,0xd8953bfd8553fdd8553f,0x4e53bfd9153f7d4d53bf,0x753bf59653bf59253f7d,0x31bf59353bf58b53bf58,0x1ff55331ffd5131ff551,0xffd4d41ff54d41ffd533,0xf54951ffd4f41ff54f41,0x54d51ff50d51ff58951f,0x9151ff55151ff58d51ff,0xf51ff54f51ff50f51ff5],#[0x43ff59351ff55351ff58,0x3ff54d43ffd8543ff585,0xff59543ff19543ffd4d4,0xf55243ffd9543ff99543,0x95053ff55053ffd5243f,0x8953ffd8553ff58553ff,0x153ffd4d53ffd8953ff5,0x53ffd5153ff95153ff55,0x3ff99153ff59153ff191,0xffd5253ff95253ffd915,0x1b000ff99353ff59353,0x90e70c50a308105f03d,0x1d51b318a16814612b1,0x2a728c27124f22d20b1f,0x8e37335833630d2eb2c9,0xc45343140f3ed3d23b03,0x53a5184f64db4c049e47,0x1a5f85d65b459257755c,0xb7026e76cc69566c63c6,0x8137ea7c879f77d75472,0x18d88b689b88085e83c,0x69db9b299096e9459239,0xa98a7da62a4ea33a119f,0x55b33b1fb0bae9aceab3,0x4bf0bd5bbaba6b92b70b,0xcb4ca7c85c55c3ac18c0,0x94d79d65d3cd13cf1ccf,0x5e21e0ddf2dd0dbcda8d,0xec2ea7e9ae86e6be57e3,0x803890426010241c0283,0xb101c308202600e24411,0xe20b11803882c4600e20],#[0xc8c018809803882c4600,0x1478ec03441623007110,0x6863b00b1a2101e3b00d,0x82c4e01a20bc03431f80,0x64061300d1620f098068,0x83f04110201c1203c02,0x2058a130411020bc0244,0x12343463f00e10241c0,0xc2c41e0f00e105e01c1e,0xbc028389805070c1e01,0x162838380509047e0142,0xe12181c0404070700a,0xd107e01a18fc03431e37,0x80d1018ec03c4083f00,0xd105e00e18bc03431d8,0x1300710583c038416130,0x6162700d10404c01c410,0x588c01c5c42d0830980,0x38032004104078078e1,0x28202101e0148601e182,0x82c208c01c516104600e,0xc4082300716284118038,0x16284162300714588c01,0x1e010789c034408203e0,0xf102601a184c0343c486,0x5880808b07805200f00,0x118038a103e0102080f8,0x26020344098078d10584,0x70c2220e18104105e014,0x85890618444041882c48,0x307042062c3890c1890,0x88407850e0901e18b0e1],#[0x1e20f0e10f0e10407047,0x203170441e8848611141,0x4862d1090c5870858708,0x1080c4068420e2421688,0xd121401018c0c5840c5a,0xb080c31608b44850082,0x802c2161018812122062,0x3842c242830050909141,0x21634220342160d0863c,0x5042030d141080c4820c,0x210444850080c4850458,0x618b0420308584061a11,0xb042221]]
def g183H7 := limbs80 #[#[0x201480c0048091600,0x151702340101880f0355,0x100d11300001103358c,0x227012f0039220d0563,0x520500110929299740,0xf3238d0624430c0304,0x6af9080b0d02040d0e03,0x17c9fa8df6286a002cb5,0x3088cab8f5b36aa7c3da,0x826196795f4546c08002,0x95b9af0005793756f32,0xf0004246ac54ae42eb05,0x77cc039800073258f9d9,0xed2f69c7c919ba79012,0x426d6e246f731d8e39c6,0xe9008ebe3083d268f604,0x1a968040ebd3aba5a953,0xda1bb54015ecfb056a08,0x9f61784937c56baa8f5a,0xc444e067909f495693e0,0x6340e4001a2270b0d308,0x92427add0800593743c8,0xe8d9e839a229ff269997,0xd726bda0d21c00017e8,0x573480000016b43515a7,0x2507c94c0499dc0892b,0x7900000021a824500000,0x91c158a9825e40f902f8,0xc8700033661c2ea0845d,0x88dc9136e7000198f0d5,0x69ee0e80003d6,0x9ab3206945884a80ec00],#[0xbadf75c032cc2ae04c6,0x47d8ac577cd000000008,0x638aed707b0188a48a45,0xa6d28cddc426e7538003,0x2041c6b40402aa454cb0,0xb828351049223185f800,0xfb83f154c5d4d2acdbd0,0xa6074f19d4199a5f5b72,0x21752e2de24f376a502d,0x2510323e71f58000c1d1,0x81da0328c59b8102d163,0x9c07e2df231c9756fbb5,0x7468ea9bfa2ddd80030b,0x4c4c302fa046582000c4,0xc85886dd579600e8a0b4,0x1cb66c5a1614c9ab2183,0xa626376b7a71f43c493d,0x304b63f120533b5918e4,0xa661621bc6c40de20800,0xfff27688a2d246bc5989,0x2d7003655501ad8950a9,0x2ac0016d286e426546ac,0x82ef09288e870661a595,0x34152ec7c370a551b,0x5ce30000002db6f43342,0x1b4dacab26645989ce8e,0x380002450002c64ae812,0x2765085c030182f634,0x26338f3705e462968c70,0x529a]]
def g183D8 := limbs80 #[#[0xf41fea0ffcc7fa63fd21,0x87fd43fe21ffd47faa3f,0x3fea7fe53fea9ff14ffc,0x3a998a8421989c300c00,0x3433a0343cc5eab92c84,0xa10780e0c9060204260,0x3a034504f3a03451c18,0x1c528980d1081201c405,0x4410204b2201c7084220,0x43e03451088071011203,0x40]]
def g183H8 := limbs80 #[#[0x850082c0108001044082,0x508f0a708200f0,0x66d00001108000a00,0x17e3764dfca93a000e1e,0x6e42c02b3b7e896b4532,0xf13000ee693460d93,0xf943625904,0x145111d01542045e0000,0x92800091c35d000c12bb,0x8d4000000b61338a33,0xab9a000156847b6c9de0,0x9279cd00000046,0x30652c6e1661f1000d29,0xf00042c000e680004465,0xb2b6708b09d7c9b53,0x6160005e134aef023c,0xb000000000dcb700e140,0xf4000000014824e00020,0x74d2f53500000034cce7,0x9d0c32e57900000076db,0x70e0006710000002e,0x58b000703165e31101,0xb19f08000eb216362d0,0x944000b49059e2200000,0x1100051f000b09273378,0x200042640aa1a275418a,0xb07d5fd4100000026,0x5c00009029d000372000,0x7d917615b4f70001696,0xb10c6001b1e095455,0x19c04facc15a0df,0x23d000f584210000000],#[0xa23a5500000000020600,0x3944500069e8dc467f57,0x4124000000c050007a02,0x64b000932c2ad6,0x13e17700000026f]]
def g183D9 (j : Nat) := if j=0 then 0x8200ff else 0
def g183H9 := limbs80 #[#[0x61a6a00c50,0xa00467ac0000000011b0,0xa0000001920000003f9b,0x265ed000000000340008,0xf0000e30000001a70033,0x45c135,0x94000000000,0x5c7e7c4550007a]]
def g183L : Nat → Packing
  | 4 => (6,5,5,0,0,5,0,g183D4)
  | 5 => (86,4,5,0,0,10,0,g183D5)
  | 6 => (238,3,5,0,0,12,0,g183D6)
  | 7 => (122,2,5,0,0,12,0,g183D7)
  | 8 => (14,1,5,0,0,9,0,g183D8)
  | 9 => (1,0,5,0,0,0,0,g183D9)
  | _ => emptyPacking
def g183I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 97 0 7 3 0 g183H5
  | 6 => lookupWord 24 149 5 12 7 1 g183H6
  | 7 => lookupWord 74 331 8 13 8 1 g183H7
  | 8 => lookupWord 38 227 6 12 7 1 g183H8
  | 9 => lookupWord 6 67 2 9 4 1 g183H9
  | _ => fun _ => none
def g183 : Forest := ⟨183,9,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P4_0 : block g183 4 0 6=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B4 : block g183 4 0 6=true := g183P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P5_0 : block g183 5 0 86=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B5 : block g183 5 0 86=true := g183P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_0 : block g183 6 0 21=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_21 : block g183 6 21 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_117 : block g183 6 117 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_213 : block g183 6 213 25=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B6 : block g183 6 0 238=true := (@block_merge g183 6 0 117 121 (@block_merge g183 6 0 21 96 g183P6_0 g183P6_21) (@block_merge g183 6 117 96 25 g183P6_117 g183P6_213))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_0 : block g183 7 0 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_11 : block g183 7 11 63=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_74 : block g183 7 74 48=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 122=true := (@block_merge g183 7 0 11 111 g183P7_0 (@block_merge g183 7 11 63 48 g183P7_11 g183P7_74))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P8_0 : block g183 8 0 14=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B8 : block g183 8 0 14=true := g183P8_0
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
theorem g183G : graphValid g183 (boundsBefore K159) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low183 : Lower true (varsX 183) (graphGoal 183) 10 := lower_forest (g:=g183) (i:=0) (hints:=1348) (before_sound K159 V159) g183G g183T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K183 := extendKnown K159 10 [(183,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V183 : Known true K183 := extend_ok (m:=183) V159 low183 (by decide +kernel)
def g187Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1fffff62ae,0xa02d1a00000fc0fc0fff])),(BitVec.ofNat 152 (word80 [0x28028008400040220a,0x20011201041041041041]))),((BitVec.ofNat 152 (word80 [0xfc003fffe0ffe02d42,0xa6e2f08003f00003f000])),(BitVec.ofNat 152 (word80 [0x304b04500210822502,0xa4e2d00b2cb2cb2cb2cb]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffc00000ffffbd84,0x995842c000003f00003f])),(BitVec.ofNat 152 (word80 [0x420c21608485001c84,0x895840e69a69a69a69a6]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6156a9c0fc000003ffc0])),(BitVec.ofNat 152 (word80 [0x809009800026048045,0x1142994514514514514]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc3f00003ffc0000])),(BitVec.ofNat 152 (word80 [0xe00e010838088161,0x10a08c18618618618618]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300300210c0104890,0x4a000060820820820820]))),(0x0,0x0)]
def g187C : List ColumnInfo := [(1,0,186,0,7),(2,0,185,0,7),(8,0,179,0,7),(16,0,171,0,7),(32,0,155,0,7),(128,0,59,0,7),(0,2,41,144,6),(0,8,146,33,6),(1,8,146,32,5),(9,0,178,0,5),(10,0,177,0,5),(16,2,41,128,5),(18,0,169,0,5),(32,8,146,1,5),(34,0,153,0,5),(128,2,41,16,5),(17,0,170,0,4),(26,0,161,0,4),(33,0,146,0,4),(33,8,146,0,4),(41,0,146,0,4),(48,0,139,0,4),(144,0,41,0,4),(144,2,41,0,4),(146,0,41,0,4),(160,0,27,0,4)]
def g187A : List (List Nat) := [[],[112,49,84]]
def g187D5 := limbs80 #[#[0x50d504c3ccdd15454110,0x4c2d66154354130f1954,0xd915354130e596454d50,0xd8940f195350d5050396,0xb6785230602b9e0553,0x50400]]
def g187D6 := limbs80 #[#[0x3e8a1a60887615254110,0xeb2a6a8261dc5515044,0x43f8ba260884ed75d894,0x20fe6e8a8221fc5d1504,0x4c3eca1aa0985f77154d,0x130ef2a8a8261f6dcd50,0x34c37db22a0986f96454,0xd30dbacaa1a61e75514,0x434c2eebaa86986df655,0x54d30dbac8a9a6177dd5,0x5644c27ebb2a8986df64,0x3595309faebb22613fdd,0xd1654c36fb9aca985df7,0x43541409fae9b2a613fd,0xdd150503bca9aa0a07b9,0xd53d8940ddec498a81ee,0xfdd543503cea9a86a06e,0xfd74d8d509fceca1aa16,0x5a0d0160027ebaec0a1c,0xfa3b0de360ca2d08e1e0,0x8a5f1665613a49116400,0x1a851f6781da7119e661,0x92a126e9825a932468c2,0x10404c5c317130aaea62,0x7c0099c005c364670017,0x4c16213084821918840,0x84c1130508000044c10,0x5c00217045c110431713,0x81c1808044001411704,0x605c40317100800702,0x1040130401513081c082,0x4207020800007098426],#[0x18]]
def g187H6 := limbs80 #[#[0x500000000e00088003a3,0x2000000f40000007b00c,0x510000000026a37]]
def g187D7 := limbs80 #[#[0x954910fc54110fc4c110,0xd8940f994b10f994910f,0x5110fd50d10bfd9110bb,0x310fd50f10fdd9110fd5,0x30f750d30fe54130fd55,0xbfd9130bf59130f754d,0xfe54140bfd9530bf5953,0xfd8143bfd8d50ef50d40,0x55130ff54d20ff54520b,0xc540ff59530ff59130ff,0xd50ff50d50ff54d40ff4,0xff58143ffd8d50ff58,0x1dc2f8470730be12c148,0x738cf16e2b45188b102,0xc984ad256ea392f22e3e,0x104057d4ee9cc37d6c4c,0xc98841716464788bb10a,0x50b845c985931082e210,0x6cb8f0c40f0064b00886,0xe4c2265c20e0a00b823c,0xc226602488a40b803c62,0x164c6211930886946304,0xa1320827805c42a50841,0x8281264062a421860a04,0x2e405201c202305c6281,0x161464c78c949861c202,0xa4c6801c2022e295291a,0x890e1890e18328182812,0x4880844906325c990110,0xb121210c0c190425c32a,0x7088212e197265438484,0xa9220351201801]]
def g187H7 := limbs80 #[#[0x1010880344,0x0,0x145c0000000000,0xb92000000005060000,0x40400000000000d44000,0x70100000000000,0x3c94460000000000000,0x0,0x1a78,0x14a80000000000,0x2480000000,0x0,0x24a0a000000000000000,0xf0006840000000000000,0x71000000000000003e,0x0,0x680004394f43c9b,0x6647093720531ae00000,0x1a,0x73800000000000000,0xc000b800000000000000,0x83c0040,0x3c0000000c8c000000,0x80000000000000000000,0x2380009fb4,0x0,0x0,0x31a,0x20000000000000000000,0xa583000000000a44f,0x0,0x4140008309d02200000],#[0x1600000000d2c0000000,0x21fa,0x40058900000000000386,0x181,0x0,0x462000000000]]
def g187D8 := limbs80 #[#[0xd30fe907f443ee21f510,0x83fd31fe90ff543fa81f,0xde51210a82a007f50ffa,0x42220171b5580b15121c,0x402cf1e422204060606,0x6220b009951349104222,0x85060a58e14c74039648,0x28d2c81248e13e220500,0xc936280b38f1a480f444,0x54496084b88d0]]
def g187H8 := limbs80 #[#[0xc0323812002712042,0x4800035650a994dab1a1,0xd807e83256871c02014,0x4433514751f03a0032b0,0x7723f080032e00281000,0x2e728cb3912f0854121,0x8dbd5001f1c088000000,0x20121543f26699000b45,0x4f2cf62c44c03,0x25f0c00418ebf820c280,0x2956]]
def g187D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g187H9 := limbs80 #[#[0x736000001d5000001000,0x73c1400000000000,0xd8000010300000,0x6e40000000000000000,0x9f100048000000001710,0x18100000000000001a94,0x1c6d50000000000000,0x5e000000000000006900]]
def g187L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g187D5)
  | 6 => (38,3,5,0,0,10,0,g187D6)
  | 7 => (34,2,5,0,0,11,0,g187D7)
  | 8 => (11,1,5,0,0,9,0,g187D8)
  | 9 => (1,0,5,0,0,0,0,g187D9)
  | _ => emptyPacking
def g187I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 29 2 8 3 1 g187H6
  | 7 => lookupWord 13 271 2 11 6 1 g187H7
  | 8 => lookupWord 13 67 6 11 6 1 g187H8
  | 9 => lookupWord 4 71 0 9 4 1 g187H9
  | _ => fun _ => none
def g187 : Forest := ⟨187,9,fun i => g187Y[i]?.getD (0,0),g187C,g187A,g187L,g187I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P5_0 : block g187 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B5 : block g187 5 0 7=true := g187P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_0 : block g187 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_1 : block g187 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P6_5 : block g187 6 5 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B6 : block g187 6 0 38=true := (@block_merge g187 6 0 1 37 g187P6_0 (@block_merge g187 6 1 4 33 g187P6_1 g187P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_0 : block g187 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_6 : block g187 7 6 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P7_23 : block g187 7 23 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B7 : block g187 7 0 34=true := (@block_merge g187 7 0 6 28 g187P7_0 (@block_merge g187 7 6 17 11 g187P7_6 g187P7_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P8_0 : block g187 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P8_2 : block g187 8 2 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B8 : block g187 8 0 11=true := (@block_merge g187 8 0 2 9 g187P8_0 g187P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187P9_0 : block g187 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g187B9 : block g187 9 0 1=true := g187P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187T : checkedTables g187 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g187 0 0 0 = true)
  · exact (rfl : block g187 1 0 0 = true)
  · exact (rfl : block g187 2 0 0 = true)
  · exact (rfl : block g187 3 0 0 = true)
  · exact (rfl : block g187 4 0 0 = true)
  · exact g187B5
  · exact g187B6
  · exact g187B7
  · exact g187B8
  · exact g187B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g187G : graphValid g187 (boundsBefore K183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low187 : Lower true (varsX 187) (graphGoal 187) 10 := lower_forest (g:=g187) (i:=0) (hints:=67) (before_sound K183 V183) g187G g187T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K187 := extendKnown K183 10 [(187,[]),(245,[80,65,33,99,32]),(249,[80,65,33,99,114,48,32])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V187 : Known true K187 := extend_ok (m:=187) V183 low187 (by decide +kernel)
def g190Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc00fffffffffffffe,0xcf0912f74a48000f801f])),(BitVec.ofNat 152 (word80 [0x481610542128429028,0x450812f642414a5294a5]))),((BitVec.ofNat 152 (word80 [0xfffffffe0003fff801,0x701535aec91001f003e0])),(BitVec.ofNat 152 (word80 [0x90a402980db01320cd,0x701130aa4910c6318c63]))),((BitVec.ofNat 152 (word80 [0xfffffffc000001,0x39c4f2135e8000007c00])),(BitVec.ofNat 152 (word80 [0xe13884e109c21bc171,0x3984f2035e04e739ce73]))),((BitVec.ofNat 152 (word80 [0xffffffffffffff,0x428bea0b89e83e00001f])),(BitVec.ofNat 152 (word80 [0x1c027004e009c0181,0x283a00989aa94a5294a]))),((BitVec.ofNat 152 (word80 [0xffff00000000000001,0x22fa117cb687c0007fe0])),(BitVec.ofNat 152 (word80 [0x38007000e00200,0x26a0154808318c6318c]))),(0x0,0x0),(0x9d26ecc07137ffff8000,(BitVec.ofNat 152 (word80 [0x200c0018003000400,0x88044c00300421084210]))),(0x0,0x0)]
def g190C : List ColumnInfo := [(8,0,182,0,8)]
def g190A : List (List Nat) := [[],[65]]
def g190D8 (j : Nat) := if j=0 then 0x7f else 0
def g190L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g190D8)
  | _ => emptyPacking
def g190I (_ _ : Nat) : Option (Nat × Nat) := none
def g190 : Forest := ⟨190,8,fun i => g190Y[i]?.getD (0,0),g190C,g190A,g190L,g190I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P8_0 : block g190 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B8 : block g190 8 0 1=true := g190P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190T : checkedTables g190 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g190 0 0 0 = true)
  · exact (rfl : block g190 1 0 0 = true)
  · exact (rfl : block g190 2 0 0 = true)
  · exact (rfl : block g190 3 0 0 = true)
  · exact (rfl : block g190 4 0 0 = true)
  · exact (rfl : block g190 5 0 0 = true)
  · exact (rfl : block g190 6 0 0 = true)
  · exact (rfl : block g190 7 0 0 = true)
  · exact g190B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190G : graphValid g190 (boundsBefore K187) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low190 : Lower true (varsX 190) (graphGoal 190) 9 := lower_forest (g:=g190) (i:=0) (hints:=270619968) (before_sound K187 V187) g190G g190T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K190 := extendKnown K187 9 [(190,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V190 : Known true K190 := extend_ok (m:=190) V187 low190 (by decide +kernel)
def g215Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfff0007ffffff00ff5,0xb361d03e280001f0001f])),(BitVec.ofNat 152 (word80 [0x42a135092845216141,0xb261d01428294a5294a5]))),((BitVec.ofNat 152 (word80 [0xffffff8003fffff002,0x16e8554587003e007fe0])),(BitVec.ofNat 152 (word80 [0x4c02601b006424262,0x10605505810842108421]))),((BitVec.ofNat 152 (word80 [0xfffffffffc00000009,0xd8c2c299d107c00f8000])),(BitVec.ofNat 152 (word80 [0x17003801c017838381,0x98c24019d118c6318c63]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffffffffffffffffa,0x4fe283ab8f8000003ff])),(BitVec.ofNat 152 (word80 [0x980240120098000008,0x48a282a105294a5294a]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [9,0x1711a3877600000ffc00])),(BitVec.ofNat 152 (word80 [0xe00b805c02e0040408,0x711a28226e739ce739c]))),((BitVec.ofNat 152 (word80 [4,0xe9177e4005fffff00000])),(BitVec.ofNat 152 (word80 [0xc00600300080804,0x41140240048421084210]))),(0x0,0x0)]
def g215C : List ColumnInfo := [(2,0,213,0,7),(4,0,211,0,7),(0,64,145,6,6),(1,0,214,0,6),(64,0,151,0,6),(16,0,199,0,5),(65,0,150,0,5),(128,0,87,0,5),(18,0,197,0,4),(129,0,86,0,4)]
def g215A : List (List Nat) := [[]]
def g215D5 := limbs80 #[#[0x31fb2aa8987595354130,0xeb2a7a86613edc1654c,0x4f3cb2ea1985d973d433,0x53d72a9b02a77c5c4605,0xe35cafb299a06ba54d81,0x183b]]
def g215D6 := limbs80 #[#[0xb58853bd58453be58053,0x54130d7d4e53bed8153b,0x5130f794d30f754d30fe,0x330bfd9530bf59530ef5,0x30ef55330f754f30fed4,0xdf54f50df54d50bf597,0xfed8153fe18153bf58f5,0xf95153ef55153bfd8153,0x95253ef55253bf58253e,0x481e0a83000bf59653ef,0x509c4b241147e3c1b0c0,0xf1d4e46c34998c05a2b9,0x39010b80e1c9a350e843,0x608e08a3e01e008f804,0x60860800060800003820,0x38204608f18400608000,0x182382]]
def g215H6 := limbs80 #[#[0x1432000000,0x7800000075000000,0x0,0x2700,0x0,0xf600000000f10000,0x0,0xa00000930000]]
def g215D7 := limbs80 #[#[0xd50ff987f4c37ca9bd54,0xa7fe53fea9ff14ffea1f,0xd0bf4d9f0ba3e0f803fe,0x478c0c291228c059d445,0x82453c60628a72c60614,0x828c1239451818e314d1,0x8a3028e410ce58c07194,0xa41460918e41]]
def g215H7 := limbs80 #[#[0xe40000780,0x7480000000000000000,0x8000000000000000000c,0x5980000000011,0x2e0000000002de000071,0x9180000770000000009d,0xdb0000000001880000,0x192aa00000d00000000,0xa25c00c08039b7100594,0xe3a,0x500003d60000728e6000,0x3]]
def g215D8 (j : Nat) := if j=0 then 0x3421017f else 0
def g215H8 := limbs80 #[#[0x900000000f300c80044c,0x800056d591d2c77]]
def g215L : Nat → Packing
  | 5 => (9,3,4,0,0,6,0,g215D5)
  | 6 => (27,2,4,0,0,9,0,g215D6)
  | 7 => (10,1,4,0,0,9,0,g215D7)
  | 8 => (1,0,4,0,0,0,0,g215D8)
  | _ => emptyPacking
def g215I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 2 79 0 8 4 0 g215H6
  | 7 => lookupWord 6 101 2 9 5 0 g215H7
  | 8 => lookupWord 2 17 2 8 4 0 g215H8
  | _ => fun _ => none
def g215 : Forest := ⟨215,8,fun i => g215Y[i]?.getD (0,0),g215C,g215A,g215L,g215I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P5_0 : block g215 5 0 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B5 : block g215 5 0 9=true := g215P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P6_0 : block g215 6 0 5=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P6_5 : block g215 6 5 22=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B6 : block g215 6 0 27=true := (@block_merge g215 6 0 5 22 g215P6_0 g215P6_5)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P7_0 : block g215 7 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P7_2 : block g215 7 2 8=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B7 : block g215 7 0 10=true := (@block_merge g215 7 0 2 8 g215P7_0 g215P7_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215P8_0 : block g215 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g215B8 : block g215 8 0 1=true := g215P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215T : checkedTables g215 8 := by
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g215G : graphValid g215 (boundsBefore K190) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low215 : Lower true (varsX 215) (graphGoal 215) 9 := lower_forest (g:=g215) (i:=0) (hints:=16778820) (before_sound K190 V190) g215G g215T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K215 := extendKnown K190 9 [(215,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V215 : Known true K215 := extend_ok (m:=215) V190 low215 (by decide +kernel)
def g222Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3ffffffffffffffff,0x451d37930c4801f003ff])),(BitVec.ofNat 152 (word80 [0x581400540128029029,0x40141692044042108421]))),((BitVec.ofNat 152 (word80 [0xfc00fffe0003fff800,0xfa255c2e0c903e007c00])),(BitVec.ofNat 152 (word80 [0x90a602980db01320cc,0xea055c220c80c6318c63]))),((BitVec.ofNat 152 (word80 [0xfffffffc000000,0x39c4d2d3ab80000f8000])),(BitVec.ofNat 152 (word80 [0xe13844e089c11bc170,0x3944d293a982d6b5ad6b]))),((BitVec.ofNat 152 (word80 [0xfffffffffffffe,0x428bca0bd9efc000001f])),(BitVec.ofNat 152 (word80 [0x1c017002e005c0180,0x2894809d9898c6318c6]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffff00000000000000,0x22fa317cb680000fffe0])),(BitVec.ofNat 152 (word80 [0x98013002600200,0xaa214c1205294a5294]))),((BitVec.ofNat 152 (word80 [1,0x9d26ecc07137fff00000])),(BitVec.ofNat 152 (word80 [0x200e001c003800400,0x1522a0402036318c6318]))),(0x0,0x0)]
def g222C : List ColumnInfo := [(4,0,218,0,7)]
def g222A : List (List Nat) := [[]]
def g222D7 (j : Nat) := if j=0 then 0x7f else 0
def g222L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g222D7)
  | _ => emptyPacking
def g222I (_ _ : Nat) : Option (Nat × Nat) := none
def g222 : Forest := ⟨222,7,fun i => g222Y[i]?.getD (0,0),g222C,g222A,g222L,g222I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g222P7_0 : block g222 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g222B7 : block g222 7 0 1=true := g222P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g222T : checkedTables g222 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g222 0 0 0 = true)
  · exact (rfl : block g222 1 0 0 = true)
  · exact (rfl : block g222 2 0 0 = true)
  · exact (rfl : block g222 3 0 0 = true)
  · exact (rfl : block g222 4 0 0 = true)
  · exact (rfl : block g222 5 0 0 = true)
  · exact (rfl : block g222 6 0 0 = true)
  · exact g222B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g222G : graphValid g222 (boundsBefore K215) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low222 : Lower true (varsX 222) (graphGoal 222) 8 := lower_forest (g:=g222) (i:=0) (hints:=285304384) (before_sound K215 V215) g222G g222T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K222 := extendKnown K215 8 [(222,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V222 : Known true K222 := extend_ok (m:=222) V215 low222 (by decide +kernel)
def g231Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfff8007ffc03ffff,0xeddd2482c1c000f0000f])),(BitVec.ofNat 152 (word80 [0x162151351128689485,0x2d590480c1c555555555]))),((BitVec.ofNat 152 (word80 [0xffffffff800003ffc0,0x1a4929b458700f000f00])),(BitVec.ofNat 152 (word80 [0x240a602605b0b01909,0x9a412894585333333333]))),((BitVec.ofNat 152 (word80 [0xfffffffffffc0000,0x7638e099c40f000f0f0])),(BitVec.ofNat 152 (word80 [0x3803803801c0c01e0e,0x74380009c4111111111]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffffff,0xc8137847aa9f000f00ff])),(BitVec.ofNat 152 (word80 [0x400c00400600002000,0x3807021222222222]))),((BitVec.ofNat 152 (word80 [0xff0000000000000000,0x45c463c7720000fff00])),(BitVec.ofNat 152 (word80 [0xb00580580102c010,0x1c4628212ccccccccc]))),(0x33a4d3e0015ffff00000,(BitVec.ofNat 152 (word80 [0x80c006006002030020,0xa44360000888888888]))),(0x0,0x0)]
def g231C : List ColumnInfo := [(2,0,229,0,7)]
def g231A : List (List Nat) := [[]]
def g231D7 (j : Nat) := if j=0 then 0x7f else 0
def g231L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g231D7)
  | _ => emptyPacking
def g231I (_ _ : Nat) : Option (Nat × Nat) := none
def g231 : Forest := ⟨231,7,fun i => g231Y[i]?.getD (0,0),g231C,g231A,g231L,g231I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_0 : block g231 7 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B7 : block g231 7 0 1=true := g231P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231T : checkedTables g231 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g231 0 0 0 = true)
  · exact (rfl : block g231 1 0 0 = true)
  · exact (rfl : block g231 2 0 0 = true)
  · exact (rfl : block g231 3 0 0 = true)
  · exact (rfl : block g231 4 0 0 = true)
  · exact (rfl : block g231 5 0 0 = true)
  · exact (rfl : block g231 6 0 0 = true)
  · exact g231B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231G : graphValid g231 (boundsBefore K222) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low231 : Lower true (varsX 231) (graphGoal 231) 8 := lower_forest (g:=g231) (i:=0) (hints:=16778597) (before_sound K222 V222) g231G g231T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K231 := extendKnown K222 8 [(231,[]),(238,[48,118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V231 : Known true K231 := extend_ok (m:=231) V222 low231 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ffe0ffffffffa24a,0x822e764003f000000fff])),(BitVec.ofNat 152 (word80 [0x28414210401040a048,0x2225249249249249249]))),((BitVec.ofNat 152 (word80 [0xfc0000ffe0ffe065b0,0xc6733080fc0000fc0000])),(BitVec.ofNat 152 (word80 [0x301584028204826180,0xc25330871c71c71c71c7]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff0000ffff3586,0xb9c8428000003f03f03f])),(BitVec.ofNat 152 (word80 [0x410600430441001582,0xa1c80012492492492492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffff0000084d,0x6156a9bf000fc003ffc0])),(BitVec.ofNat 152 (word80 [0x801800040006040804,0x40142884104104104104]))),((BitVec.ofNat 152 (word80 [0x1171,0x18b1dc40000ffffc0000])),(BitVec.ofNat 152 (word80 [0x26008980898080071,0x1820c468a28a28a28a28]))),((BitVec.ofNat 152 (word80 [0xce93,0x4f80057ffff000000000])),(BitVec.ofNat 152 (word80 [0x38010e010e0100613,0xd800530c30c30c30c30]))),(0x0,0x0)]
def g235C : List ColumnInfo := [(2,0,233,0,7),(32,0,203,0,7),(64,0,171,0,7),(128,0,107,0,7),(0,2,41,192,6),(1,0,234,0,6),(8,0,227,0,6),(3,0,232,0,5),(10,0,225,0,5),(64,2,41,128,5),(66,0,169,0,5),(72,0,163,0,5),(128,2,41,64,5),(129,0,106,0,5),(33,0,202,0,4),(34,0,201,0,4),(40,0,195,0,4),(65,0,170,0,4),(74,0,161,0,4),(96,0,139,0,4),(131,0,104,0,4),(136,0,99,0,4),(160,0,75,0,4),(192,0,41,0,4),(192,2,41,0,4),(194,0,41,0,4)]
def g235A : List (List Nat) := [[],[48,118]]
def g235D5 := limbs80 #[#[0x4c930483b2591324c120,0x483725d1324c120ecb64,0x54d524c120dcb744c930,0x4c120bc98394930483d2,0xf91434c5404839659553,0x54940483b4d8d3150120,0x483b4d8d3190120f2954,0xa19434c520e956450d31,0x4c520ad584d8d31482b5,0x8ef825d943482b5e0d64,0x4c93088237e0d7655120,0x883e450d3150220ec962,0xe0d624c620bab8250d40,0x50e20e956450d31882b5,0xf89424c9404c32b59372,0x54d404c3c65515350130,0x4c3725c93290130d5975,0xe095354130b59854c950,0x55130dc9724ca504c2d6,0x8ef825d3654c23be0976,0x58931903a550f624c540,0x942b5e0d624c650ad783,0xe097650e50c3d7655242,0x50d31bc7825c1434c63b,0x3884361507802e561270,0x13d9d4cc601f8e4662d1,0xeb155a953e9949a350e8,0xdf2f376b9dc2db662f56,0x83238ec5e230b82bf,0x8270044300000000000,0x208,0x82430400]]
set_option maxRecDepth 16000 in
def g235D6 := limbs80 #[#[0x35ab2262106d5634c420,0xdaae2b18413ddd93108,0xc36bb1a62907c9324c12,0x409dee4b2261d654d504,0x5427bbb26320795434c5,0x9109eae7b0aa9d554d31,0x2842fdb8265085fb704c,0xca10dbac699421bb5893,0x628427ebb265086bd644,0x4c120f9a64982413fdcd,0x930483f4a9260906df63,0x34c120fb2a698241fa94,0x91304837cb2260907db6,0x744c120bf2e898241bed,0xd95304837cb2a60905fb,0xb648c120df2c918241be,0xfd9140482fcba460906f,0xe95250120fe262a0241a,0xbe58d40483dca1a80907,0x5fb7350120df6c6a0241,0x1eed9140483dcaa28090,0x6f96390120fe2632024,0x417e5ce404837db1c809,0x907d5434c520dbec698a,0xa41bd59131483ebb1a62,0x6906bd6450d20deec898,0x1a413f9d9434827ebb28,0xc6904ff7458d20dbec6b,0xaa2417ddc5544827eba6,0x2a8904fd7655120d7ec8,0x6b2241afd91644827f3b,0x9ec8904ff75591209fee],#[0x64984413f5d7644827eb,0xb2261106f9624c220fb2,0x262a04417e5d1308837c,0xcb1a81107b94350220fe,0xaa8698c41bd589318837,0x6eb1a65106f5644c620f,0x9fee6b14413f5d932883,0x35eb2287105ef7250e20,0xfb264a02613f5d94388,0xc37db1280987b9425013,0x30fb2a6a02617edc9404,0x4c2fcbaa80987b954501,0x130fb265202617edd540,0x4c3ec992a0985f97290,0x4130fb26528261de5495,0x504c3bcaa4a0985f9729,0x4c930afeeab0a617e5d2,0x1424c36fb2264986dd64,0x390930bf2e121261af59,0x4d524c27ebb484985dd7,0x7094930cfacaa9261d75,0x5ce524c2fab8ca4985f9,0x970989309faed2926177,0xf5d7624c27eba6c4985f,0x5d5454d30bbee4a9a613,0xaf591544c2fbb8aa8987,0x4fd7655130cfecaaa261,0x17bdc9644c2f6392c898,0x86ef7259130dd8e4b226,0x613fdd5644c27fb92c89,0x984fd75d91309fae5b22,0xa613fdd1654c27fb92ca],#[0x1184fd74d95309fae5b2,0x1461be589408c3dca128,0x85184fd7650a30d7ac8a,0xb14613f5da428c2fcb84,0x262a07b5424c5409fee8,0xaa1281afd8d425037bb1,0xa2a4a05fb7054940b7ae,0xe7b1281af50f625039ea,0xb9286a04fd75d89409fa,0xecaa1a81af59543502df,0xfbaa86a05bd7550d40d7,0x7aa8a9a817edc153502d,0xf7b92c6a067d6554d40e,0xd7aa9b1a813f5cb63502,0x27fb92caa04fd75d8d40,0x9fae5b2a813fdcd6550,0x37ab1263204fd73d954,0x50afaeb212a13fdcd629,0x942bfb92a6a84fd76909,0xa50e7aa9214a1bd58931,0x29427fb9ac5284fd7690,0xe509fee8b14a19f5516,0x439435eb22872873d545,0xd8131cfaa8b1ca13f5d9,0xb604c6fab90c098cfd72,0x50d31faae0a1a637d5c,0xc96050feab928698fd67,0x7498143bbae7302877bd,0x5cb6050e7ebb4c0a1dbd,0xd75d8143d7aa9b02873f,0xf5d76250e7eb86c4a1cf,0xfd70d95439fee0b2a873],#[0x80f00780027eb96caa1c,0x3b83603282b027820018,0xc05885505385004c8450,0x86b06986606286105d85,0x7b87a07687507186e06c,0xc08888508388208087f0,0x8a109989809689309188,0xaf8ac0a88a70a58a40a2,0x40c08bf0bd8ba0b68b30,0x8d90d38cc0c88c70c58c,0xed8ea0e68e30e18e00de,0xfc8f90f78f60f48f10,0x90d10990810690510190,0x2391e11a91711391210e,0x213092f12d92c12a9271,0x93f13d93a13893513393,0x5395014c94b149946142,0x416296115d95a1589551,0x97d17b97416e96916796,0x8b98818698518398017e,0xa19699519399018e98d1,0x9a51a39a019e99d19b99,0xc19bc1ba9b71af9ac1a6,0x21dc9d91d39cc1c89c31,0x9f31f19ec1ea9e91e79e,0x7a06202a011fd9fc1f8,0x6214a1120fa0e20ca092,0xa2b225a24222a1f219a1,0x49a46240a3f239a3422c,0xc25aa55253a5224ea4d2,0x136812c3a04d4b0e5da5,0x210d82362c34d4ba0a11],#[0xb041c4010d0c0010605,0x6184d0c930a853441318,0x1001010104000041011,0x41050400000004141000,0x10400000004100181000,0x30000204082110a0811,0x1304001000000010c098,0x100001040410104041,0x20401000c0c100000,0x414102040000110b081,0x8101040000060404101,0x401000410000000101,0x4041436008441c106881,0x4001040000000000010,0x18100005040410604006,0x188100040050400104,0xc0a80246030800304,0x2040000060400000604,0x14100006040000,0x4430204148020004504,0x80108004000806106198,0x204601421805200c6011,0x80000180108621420,0x10004100081040008004,0x4002040000010400014,0x2004200006046004218,0x40ac24440084c38ac30,0xc1001810004149020,0x810000400080]]
def g235H6 := limbs80 #[#[0x20de0c036b014345315,0x6bccd6240004780052e0,0x203e0fa500030ef04000,0x30c0256188442686400,0x22115ae915040e96a300,0xc04000160002000025be,0x800000c4600000000001,0x56a113a0020fa248b487,0x8b88988a4831a08432e6,0xe1013160e1c001122e07,0x89800000000e3705000,0x61400000b3]]
set_option maxRecDepth 16000 in
def g235D7 := limbs80 #[#[0x758c20bd58420af59210,0x50d31bd58640af59020b,0x8e10bf58a10bdd8554f5,0x120bf58c20fd4c420bf5,0x20fe50120fe8c120fe4c,0xfd8c520fd4c520fe901,0xbf59120bfd8d20bf58d2,0xe50220fe4c220bfd9120,0x58e20bf58a20fd4c620f,0x130fe50130bf59220bf,0x930fe94130fe54130fe9,0x30f754d30bfd8930f74c,0xbf59530bfd9130bf591,0xbf58a30fe50230bfd953,0xd8c540fd4c540bf59230,0x50d40bfd8940ef50940f,0x9540ef55140bfd8d40ef,0xa40fd4c640bfd9540bf5,0x50fd4c550bf58e40bf58,0xbf58a50fd4c650df54d,0xbf59250df55250bf58e5,0xdd8131fd18131bfd8131,0x55143bfd8943bfd8143f,0xc910bfd9543bf59543ef,0x120ff4c120ff4ca10ff4,0x20ff58520ff4c520ff50,0xff58d20ff50d20ffd85,0xff59120ff55120ffd8d2,0xf50e20ff4ca20ffd9120,0x58530ff50530ff50130f,0x4930ff90930ff50930ff,0x930ff58930ff94930ff5],#[0x30ff59130ff55130ff98,0xff90a30ff50a30ff595,0xff54d40ff58940ff5494,0xf50950ff59540ff58d40,0x90a50ff50d50ff90950f,0x8143ff58143ff50e50ff,0xff59543ff58943ff9,0x30d30b108806d052030,0xb1f91de1bc19315512c1,0x31f2fd2c628f27423621,0x294003d03ae37735533a,0x350a4e14c64ab4894674,0x66163860f5df5a157853,0x6b73b70b6e96ce6b3691,0x58538238017df7b678d7,0x94891f90b8db8b989787,0x60a30a0e9de9b599396a,0x4b09aeeaccab1a96a82a,0xbaab96b82b67b4cb38b2,0x4bc37c15c01bedbd2bbe,0xacd8cbdcb0c9cc7ac66c,0xd95d7ad66d44d29d15cf,0x75e5ae38e1de02deedbe,0x308c0a246ecdeb2e97e,0x386345870c606121c491,0x6acc092f0c2181c51a2c,0x9102cb878424d843012,0x3659018009183850a046,0x83438b1c28f870900443,0xc9084108d0c2861c8440,0x851a2a12038b1a1910b0,0x121003a128483403c243],#[0x828406080211c80e080c,0x8e0c1812419106049081,0x90219a38d161c888186,0x1a386023438b107c609,0xa0900468b0e445080808,0x1110d1c2111d802c4868,0x80e0e2231c18e8904689,0xd1008d14203018870a14,0x22389840600322824961,0x20282006901818400385,0x228608091e01c3161c18,0x8c101008234589806c12,0x1c68a84c08182601b048,0x3c2488898c8920d09424,0xc02122313c6808894230,0x260a0a4631430206080,0x899a2140c0489814886,0x8046871c3010e2c68919,0x1618846891a6a1302060,0x1c302030c3891a2a1302,0x91302c7301060808043,0x9044a514309183c40e18,0x4060098a986091e2261,0x1a098102840600593183,0x5304c42c4c3053260627,0xc14707082900c2070830,0x3868020f0c305444440,0x901c8430a4c208802101,0x220888b0901708305421,0x444704189850d090083,0x1c18e1610f088c388282,0x382468030e10a8e08322],#[0x9911c8844038b8638120,0x40c882862c2845870d0c,0xa58c110c88b091c22a44,0x911a25023189911c2d08,0x30349861910d0c68b08b,0x4c70814c130c34344144,0xc084c80b0c4a02619116,0x162680]]
def g235H7 := limbs80 #[#[0x1400000e0d0401180502,0x3508011d0000020103,0x80111411a1c0300,0x42051640081925180d0f,0x16030151050200003c20,0x84080316520201134d,0x62bf8d6858560a000100,0x4857000000381d92d000,0x28003c8de54e080000c3,0x66000e5e649a90468a42,0xa30e8000000047f2159,0xc9c3a804778cbc88c6cb,0x51ab510000f518001,0x2854b13080c63e861523,0x4d560829906000210000,0x7026deb5301600d27040,0x78893c9b60708b896126,0x988001f3364b0000c4b0,0x2211980a93c7c0005536,0x6c34214000bb22663986,0x743d22dcac94eb769d49,0xbb4d0168a09a58d1686b,0x14abe538000c7600045,0x3910b57b476830694c0,0x8fd03344d712f8a541d7,0x92651f44d0000c5dbda3,0xe22c000ccd3921495cb0,0x4467820e2b60c748490,0x3490c0003278001ace00,0x7088e827400033b81a49,0x1945510adc9480004bba,0xd0000003d16866434f],#[0x11f0000c28e5f0a78001,0x4000000346000176d25b,0xe7dac0000002378a11cf,0xd88ba25ff57507e00044,0xbac85800000083de54e6,0x22800082cc17be640932,0x7103d01822b2e5c32,0x64a0000030f95a832000,0xd509b0704fe47490fe9e,0x64000e357d3b1c912334,0xb1c800300c25fcb702,0x21f352d430006aab52a0,0x2a18cded100000008b2d,0x618c66a000c130944001,0x4a290006a07ce2517000,0x80f08ce0000004805d4,0x1ba3e4000102782,0x54a82c51222c096683c0,0x71957300019b902a4645,0x68912cce97a0d8003,0xe031423f1bf4ad11beae,0xb0000802d81a2d00075b,0x94001855caf20bb6bfe2,0x313093ce400000000002,0xf0e9882a00004316b13a,0x494d4c65e202222f0609,0xd1de49356a54f826f00b,0xd21eb398478001617f5c,0x711fc6]]
def g235D8 := limbs80 #[#[0xc20ff087f443ec63f531,0x81fe30fe987f883fa41f,0x7fa63fe50fea87f903fa,0x780c001fd54fea1ff50,0x300a524c7e1bc6012030,0xb01cd51a42cf6390d5,0x3910983922b2002a2428,0x9a58e38401108a612,0x8342696388242a242061,0x11034468238a3087440a,0x1709a10e31a89709318e,0x230d14218e28d142a080,0x48240f09890840e00261,0x3201a5c2c0c2a6147016]]
def g235H8 := limbs80 #[#[0x8008140014b080840514,0x8080000c60a1a300041,0xc500033824a283cb000a,0x98747475004000303100,0x1a0c0000000000004,0x105c0028c000000,0xce95b4000000868,0x4001e2c0000018140000,0xd44d1e07f4fbe35ac8a1,0x168484d43c054,0x56c001b10000ccdda80,0xa5112131b31e2fb0b800,0x358c00000114d48c000,0xbcb765dabe00a2ae90c0,0x13c002c3b34102442e52,0x93c03f640012db0480cb,0xa85ac4250b0fe55893b4,0xc7562d5c6f723290008,0x2b8c000d73073112ec0,0x1940019b140c0019340,0x9d42b9045b98dc00000,0xa40009a000279c0a3c67,0x94304ed6d4000002da40,0xd8887975da4e0d1d86e3,0xa61ae05357ff62b814f1,0x34600000004ad0468826,0xf4001edc2f000033c00,0x1d1514800306c943933,0x4314002cbc1508e40000,0x4200018a94844d7d8352,0x7329211a56519bd69c97,0x8000001592c3400181fb],#[0x956f0577d99dcb0ae835,0x7bc1952f4e3ea872e811,0x2d774d80000000000021]]
def g235D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g235H9 := limbs80 #[#[0x12c00250000009050a57,0x8000010231067c2e4600,0x2a2a304351f8a93c09d3,0xca64a381dad6f801ee00,0x8ab050000d3206948]]
def g235L : Nat → Packing
  | 5 => (39,4,5,0,0,9,0,g235D5)
  | 6 => (198,3,5,0,0,12,0,g235D6)
  | 7 => (111,2,5,0,0,12,0,g235D7)
  | 8 => (17,1,5,0,0,10,0,g235D8)
  | 9 => (1,0,5,0,0,0,0,g235D9)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupWord 13 79 4 11 6 1 g235H6
  | 7 => lookupWord 65 331 8 13 8 1 g235H7
  | 8 => lookupWord 38 211 7 12 7 1 g235H8
  | 9 => lookupWord 7 37 4 10 5 1 g235H9
  | _ => fun _ => none
def g235 : Forest := ⟨235,9,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P5_0 : block g235 5 0 39=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B5 : block g235 5 0 39=true := g235P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_0 : block g235 6 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_12 : block g235 6 12 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P6_108 : block g235 6 108 90=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B6 : block g235 6 0 198=true := (@block_merge g235 6 0 12 186 g235P6_0 (@block_merge g235 6 12 96 90 g235P6_12 g235P6_108))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_7 : block g235 7 7 61=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_68 : block g235 7 68 43=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 111=true := (@block_merge g235 7 0 7 104 g235P7_0 (@block_merge g235 7 7 61 43 g235P7_7 g235P7_68))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_0 : block g235 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P8_2 : block g235 8 2 15=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B8 : block g235 8 0 17=true := (@block_merge g235 8 0 2 15 g235P8_0 g235P8_2)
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
  · exact (rfl : block g235 4 0 0 = true)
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
theorem low235 : Lower true (varsX 235) (graphGoal 235) 10 := lower_forest (g:=g235) (i:=0) (hints:=16777315) (before_sound K231 V231) g235G g235T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K235 := extendKnown K231 10 [(235,[]),(243,[97,67,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V235 : Known true K235 := extend_ok (m:=235) V231 low235 (by decide +kernel)
def g237Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7ff83ff83ffffd58f,0xb110a000fc0000000fff])),(BitVec.ofNat 152 (word80 [0x50850841080210118f,0xa1002249249249249249]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf80003fffc1ff83aea,0x1987003f00003f03f000])),(BitVec.ofNat 152 (word80 [0x6016100a004021186a,0x190600c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xfffffc00001ffff950,0x5c583000000fc0fc003f])),(BitVec.ofNat 152 (word80 [0x8218010c1088406850,0x18581492492492492492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffe0000016,0x8a225fc003f000ffffc0])),(BitVec.ofNat 152 (word80 [0x2000100000800000,0x104104104104104]))),((BitVec.ofNat 152 (word80 [0xfad,0x4669000003ffff000000])),(BitVec.ofNat 152 (word80 [0x4c022602113020785,0x46210a28a28a28a28a28]))),((BitVec.ofNat 152 (word80 [0x6651,0x63c4cffffc0000000000])),(BitVec.ofNat 152 (word80 [0x7004380421c046610,0x42c0cc30c30c30c30c30]))),(0x0,0x0)]
def g237C : List ColumnInfo := [(1,0,236,0,7),(4,0,233,0,7),(8,0,229,0,7),(32,0,205,0,7),(64,0,173,0,7),(128,0,109,0,7),(5,0,232,0,5),(9,0,228,0,5),(12,0,225,0,5),(65,0,172,0,5),(68,0,169,0,5),(72,0,165,0,5),(129,0,108,0,5),(132,0,105,0,5),(136,0,101,0,5),(192,0,45,0,5),(33,0,204,0,4),(36,0,201,0,4),(40,0,197,0,4),(73,0,164,0,4),(76,0,161,0,4),(96,0,141,0,4),(133,0,104,0,4),(137,0,100,0,4),(160,0,77,0,4),(196,0,41,0,4)]
def g237A : List (List Nat) := [[],[98,115],[32,99],[32,48,112,96],[48,118],[48,114,96,32],[96,32,50,115],[96,114],[112,50],[112,98,48,50]]
def g237D4 := limbs80 #[#[0x10c92e1592d95324c110,0xc110c92e159294d624c1,0xc60c58617915c8724]]
set_option maxRecDepth 16000 in
def g237D5 := limbs80 #[#[0x90221cc9764c93048110,0x714c32044217f28c3ac6,0xa0a9aa498e40887704c9,0x221b638554931c8110f,0x54c720443aa2eaa9a639,0x1c3b02996408865ce157,0x2215e39760532c8110cf,0x485304421f32fc32a790,0xb226490a60887b059132,0x21dc1744c9214c110f61,0x8530443b86e899242982,0xa28490a60885f064e324,0x17c193909214c110ed0b,0x530443e82a6a92429822,0xca490a60887585d55248,0x7a1941c9214c110be0c9,0x30442ec32a3924298221,0xa690a60886d461553485,0x7385dd5214c110be0c94,0x4433a50e99442982219,0x910a608847ce61748853,0x9854cb214c1108f8cc6e,0x443d82c49926298221b4,0x98a60886f0e09324c530,0x7554d314c110f28b2aa6,0x432e70bbaa6298221d53,0x8a60887b0589328c5304,0x5cc9514c110de0c12651,0x3a62e8aa2a2982217519,0xa60886f0609329453044,0x5d2514c110cb9bab0728,0x78304990e29822157395],#[0x608857824974dc530443,0x9324c110ec4ba284992,0x832321264982216c9965,0x885b265a424c930442f,0x9324c110f25b2aa49926,0x32d29264982217c19194,0x887325d1624c930442d9,0x324c110e65ba2c499260,0x2b31264982216cb94589,0x85f0644724c930442e93,0x24c110bc4ca0e4992608,0x5b226498221749951c93,0x5b264b654c930442d932,0x4c110d2dc2eca9926088,0xb2e64982216cb9259332,0x9661953549304434b30a,0xc110d64c1ac529260886,0x9ac498221669951c9624,0x6e165358930442d93252,0x110b2cca906b12608869,0xe4982215e3915c8724c,0xd958294d304432d30ab9,0x10d39b2f02aa26088696,0xe8982216c99220d644c1,0x1b825d1304433c105c0a,0xaf0c9503ba2608863a2,0x2a02215d193a07744c11,0x54248540443d46c6a124,0xf90aa2a490a80885e865,0xa02211f197e054390110,0x6354d504420fb2fc2ac7,0xb9cab03994a088794e45],#[0x82213739560643941109,0x11c1324430f70fc2ac72,0x8c2ae2382648866c6117,0x2211f3985c4704c910cb,0x1c132443172ecc20e099,0xcab0eb22648843ee6176,0x218af7460b644c91083f,0xd13244296b23ba6c8992,0xab05b2a648841fe5586d,0x147591dd7654c910c37b,0x93244217f28c3eca9922,0xf00bb2648863ce07805d,0x83f85211764c910c3c42,0x3244307f0bc22ec99221,0x4b266488539e49645c7,0x7f9561d64cc910c56ba7,0x24420ff2ac3acb992210,0x6b80848853ae49635c04,0xb9558d7010910a5dca2c,0x44319ae7c12c62122147,0xb188488617e157358c42,0x97e15631091083f4c2ea,0x420ff2ac3ac62122107d,0x2a8488517e55865cc424,0x5d7655091086fc9b0eb,0x315f09c12eca122147b9,0x4848852de51635c64244,0xe116390910b17caac7a1,0xff2ac3ac7212212ad92,0xa48851de55635c652442,0xcc7358910936c970ab1c,0x3c86c1ee8b12210df985],#[0x68841f65f8558e624431,0x77058d10c3dc2f00bb2a,0xf30b90e4b1a21c7375dc,0x8861e1d7805c9634421d,0x7258d10c1fba908b92c6,0xebc22e4b1a2183c75e11,0x841fa60755c96344307e,0x558d1085fca305baac68,0x4416eab1a214759120b7,0x50f25182dd5634430db0,0x4c210a1fca305baac688,0xb22a698421a3b8559171,0xaae497459130843c332a,0xc610b4dc9b02b2261085,0x1a8298c216959650d414,0xe59180dc931842d2f2ca,0x610a5dc82e8b22630862,0xac898c21a9583605644c,0xe55875913184295f24c3,0x1083fcab0dba2630850f,0xc8a1c218b964603714ca,0x43745915384297321baa,0xa5bc8b0eb22a70852e6,0xca18414779161d6550c2,0x17558e430821ef22c2ee,0xa5dc82eab248610536e4,0x9824147b905d56590c20,0x32905304835930c99462,0xa5c2a64b8a60906b2619,0x8241569951c9714c120d,0x44c930483b16e8a1a649,0xbba303b2262905b26476],#[0xa4107f9561b744c520c5,0x58e4148256b23c22c720,0xcc2e238ac69041fe5587,0x418f3716027158d2087b,0xd30883176e9c02e8b1a,0xab0dba263106aa593825,0x14af925d164cc62083fc,0x9538820ff2ac3c86b0c4,0x2e8b24a71043de4584dd,0x7f9561f628c530a57c9,0x614c30ef0fc2ac230a61,0x8312c298572641724c8,0x3f75a106258530c1fbab,0x14c20ff31ba8c4b0a618,0x4b22c29861bdd4825916,0xd98dd66458530c37baf0,0x4c339306c02e530a6107,0xb94c29852be51865ca61,0x9420172d8530a37cab0c,0xc237728c0ee0992614b9,0x8264984f2649811c1324,0x4607704c930de0c93023,0x24df2ac0ec51926139b9,0x6c49861b5d781588624c,0x60b7458730a574c684ba,0x17f28c16eab0e618ae42,0x180062d90581dd162cc2,0x2203405c0a01101c0180,0x820e41b02e0560a0128,0x41bc360690c215028849,0x30420810fc1ec3c0750e,0x580ad14a2884f89711e2],#[0x8cf198324630c31802e0,0xc1d2398718e01ba3686b,0x23f87d8f81ea3c8778e,0x4588991021a428839042,0x89592824a4888f91c232,0x816d2a24e89b9342624b,0x8f30e5fcbe1792ec5ccb,0x352698d19a033a668c91,0x26f8dd9b836a6c8d79ac,0x58e99d039a728e39c438,0xf59e83ca788ef9dc3b27,0xa003fa7e8fb9f43e27b8,0x842a84907a0c41281901,0x5a8a913a244428790da1,0x9091fa3c4728d919a304,0x92ba544a293925a4848a,0x7a6c4d299931a604ba96,0x845029f93da784ea9c93,0x532a5949a9051aa2943a,0x2ab955aa854aa894fa9c,0x1961ac057aae95bab456,0x6dad85aab4967acc592b,0x1000ba973ae45c2b79,0x8810000000ac10000004,0x40420080040804800400,0x800422,0x800400206040304000c1,0x3040000000a001688102,0x0,0x0,0x71441200400000000000,0x8982048819061608],#[0x7141000904090400000]]
def g237H5 := limbs80 #[#[0x4040000000014000,0x0,0x0,0x1f200000000000000,0x20]]
set_option maxRecDepth 16000 in
def g237D6 := limbs80 #[#[0x48420443705cd2108110,0x443785cd2108110da174,0x5d13108110dd1734c420,0x8110d71754c4204436c,0xdd1815cc204427ce1d31,0x485304421fe15764c110,0x4427ca1e214c110fc132,0xdd6514c110f515354530,0x4c110ec9624c9304435c,0xe5b6594d304439659553,0x48540443acd07644c110,0x4439658d5354110fa142,0xe1576cc9108bf845d932,0x94d10c7b65dc1524421f,0xa5d83d96534431ed9570,0x4c930843b2589324c210,0x843a6593324c210e9964,0x595534c210e996454d30,0x54210e996494d3084396,0xcb9645c3318439658d53,0x5c2438432e59170cca10,0x832e5917094e10cb964,0x5937250c20ccd63dc943,0x4c120c6d65dc9430832b,0xecb644c930483b24cb61,0x8c93048372dd1324c120,0x482da614724c120bc983,0x595534c220bc98294d30,0x50e2087f855d93188396,0x8f787584614c32b59372,0x1c1324c2f4604704c930,0x4c2d6614704c930b9984],#[0xe1d6218930c6d7558862,0xd893087f855c7624c23b,0xdf1734c4204432bd0974,0x4c1204437c6057308110,0x4433e5d93048110fc932,0xe096348110cf5764c520,0x48110a7f8558d20442bb,0x9fb805cd204423f61d63,0x5d9204427de057348110,0x4437c5c530c81108ff83,0x4c930c8110bf3814c320,0xc8110dd9734c320443f2,0xfc932cc320442fc60730,0xcc320442fa60b30c8110,0x4427d61d31c8110dd973,0x4c971c81109f7874c720,0xc8110cf5635c72044379,0xa7f8558f20442bbe0963,0x4c7204423fe1d63c8110,0x443f854931c8110fe132,0x94d31c8110fd1534c720,0xc8110df1734c720443f4,0xbf1854c7204437c5d531,0x54720442fce1531c8110,0x443dc54d51c8110fe132,0x60532c8110df17354720,0xc8110de9754cb20443f8,0xbeb854cb20442fa61532,0x54b204437ae1d32c8110,0x4437a5cd52c8110f6953,0xe1953c8110d797554f20,0xc81109f98754f20442be],#[0xbe98294f20442fc60653,0x58f204427e61e53c8110,0x442dee1563c8110beb82,0x60a63c81109fb8758f20,0xc81109f98798f20442fa,0x9fb855cf204437c60573,0x501304437cdc5404c110,0x442fc607404c110cf976,0xdd3404c110bd983d0130,0x4c110b7985d01304436e,0xde77248530443f14c921,0x4c9304427d60b714c110,0x4433bdc9624c110ecd62,0xe15634c110adf8358930,0x4c110adf83591304429f,0x9ef825d1304427de0574,0x5d9304423fe09764c110,0x443f24c9214c110c7f85,0x8c9214c110fe13248530,0x4c110fd33248530443f8,0xfe24248530443f850921,0x48530443f8549214c110,0x443f81c9214c110fe252,0x54d214c110fe37248530,0x4c110fd25348530443f4,0xbf38348530442fc60d21,0x48530443bc591214c110,0x4437c5d1214c110ef364,0x5d5214c110df37448530,0x4c110df375485304437c,0xbf38548530442fc61521,0x88530443f44ca214c110],#[0x442fc60a214c110fd332,0x592214c110bf18388530,0x4c110df17488530443bc,0xfc932c85304437cdd221,0xc8530442f660f214c110,0x4427e61f214c110b7985,0x4c9314c1109fa87c8530,0x4c110ef1624c530443f4,0xbf3824c530443bcd8931,0x4c530443f454d314c110,0x443bcd95314c110ef165,0xdd5314c110df1754c530,0x4c110fd1328c5304437c,0xbf1828c530443bc58a31,0x8c530443bc592314c110,0x4437cdd2314c110df174,0xcc9514c110fd13254530,0x4c110f715354530443f4,0xdf17454530443dc55151,0x945304437cdd1514c110,0x443f4cca514c110fd132,0x60e514c110bf18294530,0x4c110df17494530442fc,0xf7375945304437cdd251,0x1c530443f44c8714c110,0x442dee15714c110bf182,0x9cb714c110fd132dc530,0x4c110bf182dc5304437c,0xdf174dc530443f454f71,0xdc5304437c5d7714c110,0x443ba589324c110bf185,0xa05324c110fd1814c930],#[0x4c110fc9424c930443f4,0xfc9524c930443f290932,0x4c930443f2949324c110,0x443f2989324c110fc962,0x1c9324c110edb624c930,0x4c110fcb724c930443f2,0xedb644c930443b659132,0x4c930443765d1324c110,0x443b6595324c110ddb74,0x615324c110edb654c930,0x4c110bdb854c930442f6,0xee9628c930442fc60632,0x8c930442f660e324c110,0x443b658b324c110af986,0x593324c110edb62cc930,0x4c110edb64cc930443b6,0xddb74cc930443765d332,0xcc930443b6597324c110,0x442f6617324c110edb65,0x60c424c110bf18110930,0x4c110b798510930442f6,0x9f98710930442be61842,0x509304427ea1c424c110,0x442be619424c110db974,0xd0a424c110bf18190930,0x4c110bd98390930443ea,0xdb974d0930442be61a42,0xd0930442be61b424c110,0x4427ea1f424c1109f987,0x54d524c110ee96254930,0x4c110e7b6554930443d6,0xaf986549304435e5d552],#[0x94930442fc606524c110,0x442f660e524c110ee962,0xe0d624c110af98694930,0x4c110ee87258930442f6,0xed95358930443badc962,0x58930443b694d624c110,0x443b6e0d624c110ed883,0xdd1624c110cf97458930,0x4c110afb84589304433e,0xbd98398930442bee1562,0xd8930442de616624c110,0x4433edd3624c110cf974,0x604724c110af984d8930,0x4c110de9721c930442fc,0xbba841c930442ee61072,0x5c930442de614724c110,0x442fc606724c110bf381,0xdd1434c110bf38150d30,0x4c110dbb74d0d304436e,0xe796554d30442be61b43,0x54d304435edd5534c110,0x442f6e09534c110fd181,0x60a534c110f5b7554d30,0x4c110bf38155130442f6,0xe7b65551304436e5d154,0x551304435edd5544c110,0x4427ea1d544c1109f987,0x61a544c110db97495130,0x4c1109f98795130442be,0xbdb83591304427ea1e54,0x59130442bee09644c110,0x443b6e0d644c110ed883],#[0x616644c110bd98399130,0x4c110af982d9130442de,0xbf3815d1304427ea1c74,0x5d130442fa209744c110,0x4436edd1744c110beb82,0xe05744c110df0815d130,0x4c110de8825d1304437c,0x9fb855d1304437ae0974,0x9d1304433e219744c110,0x4436edd2744c110bf181,0x607744c110b79859d130,0x4c110df181dd130442fc,0x9f985dd1304437ca0774,0xd9530442be60b654c110,0x4439edd7654c110af984,0xdd5754c110bf3815d530,0x4c110df3815d5304435e,0x9f984dd5304427ee1175,0x58a30442fce0d218c110,0x442fce05438c110cfb87,0xe1d648c110db97450e30,0xcc110df171503304433e,0x9f58748730443795c921,0x5c7304433d58971cc110,0x4433d59171cc1109f782,0xe0d62cc110ced7258b30,0x50110adf8359330442b7,0xef36348540443f854921,0x885404437c5d52150110,0x443ec5095150110bf183,0xdcd5150110f715354540,0x50110df373945404437c],#[0x9fb874c940442fc60e51,0xcc940442fc6073250110,0x442be61b3250110bb984,0x58952501109f987cc940,0x50110bbb8458940443ba,0xebb8458940442bee0d62,0x58d40442be60f6250110,0x442dee156350110bbb84,0x60b6350110bb98498d40,0x90110dd9734ca40442be,0x9fb874ca40442be61932,0xcca40442fc6073290110,0x442be61b3290110dd973,0x5cd62901109f987cca40,0x90110afb8358a404433e,0xdd97350e40442fce0543,0x90e40442fc6064390110,0x442be61a4390110dd973,0xe156390110afb8258e40,0x90110cfb8758e404439e,0xdb5435c7404437c60573,0x50f404433d58d71d0110,0x443375cd63d0110d3d75,0x5d563d0110abf8458f40,0xd0110a7f8558f404431f,0xb79854c9504423fe1d63,0xcc9504427ee1d3254110,0x442de6173254110bf181,0x61f3254110af986cc950,0x54110bf38150d504427e,0xb798590d50442fc60643,0x90d50442be61a4354110],#[0x443dc60553541109f987,0x58d5354110b7b8254d50,0x54110ef38158d504439e,0xdd9734ca504439ee1563,0xcca504427ee1d3294110,0x443765cf3294110bf181,0x61f3294110af986cca50,0x94110bf38150e504427e,0x9f98750e504436e5d143,0x90e50442fc6064394110,0x4427e61e4394110af986,0xe156394110cf97458e50,0x94110cfb8758e504439e,0xdf1711c1324427ee1173,0x1c132442ee610704c910,0x4433e5d8704c910b7985,0x9c7704c910df171dc132,0x4c910cf976dc1324437c,0x9f581dc1324433e9db70,0xdc1324437c607704c910,0x4437a94b704c910df281,0x58f704c910cfb62dc132,0x4c910cfb63dc1324433e,0x9f985dc1324427e61370,0xdc5324433ea1b704c910,0x443e350d424c9109f980,0x61a424c910be58190932,0x4c910be58194932442bb,0xb6d8598932442bb61a52,0x90d32442b760f624c910,0x442bbe09634c910bd980,0x60b634c910a7f8558d32],#[0x4c9108fd8759132442bb,0xaed82d91324423fe1d64,0xd91324432fdd3644c910,0x4427ee01744c9108fd87,0x607744c9108ff865d132,0x4c9108fd86dd1324427d,0xc7f75d9532442bb60b65,0x5d5324423f61f654c910,0x4423fe19754c9109fb80,0x61b754c9109f581dd532,0x4c910abf845d9324423f,0x9bf845d9324429fe1576,0x5d9324425fe15764c910,0x4433de05764c910cfb80,0xe0d764c9108ff815d932,0x4c910cbc845d93244337,0x8ff845d9324432fe1176,0xdd9324423f603764c910,0x4423f617764c9108fd84,0xd8d718c910cf5635c632,0x8c910aef8258e324433d,0xaed82d8e324429fe1563,0x5c3324433ed8970cc910,0x4433ed9170cc910cf964,0x59570cc9109fb845c332,0xcc910cfb655c3324433e,0xcf7625c7324427ee1570,0x5c7324433d59171cc910,0x4433d59571cc910cf764,0xe1571cc910cf7655c732,0xcc910add83d8b324427d,0xcbd7459332442bbe0964],#[0x593324423f61d64cc910,0x4423f61f64cc9108ff87,0x5d565cc9109f7815d332,0xcc9108fd87597324431f,0x97f855db324423f61f65,0x5db324423fe1176cc910,0x4431fe1576cc910c7c85,0x58d70109108ff855db32,0x10910cfb635c0424433e,0xcdd7358c42442bbe0963,0x58c424431f5d56310910,0x4423f61d6310910a7f85,0x5cf63109108ff8758c42,0x10910c7d75d8c4244337,0xdd9805cc424423f61f63,0x5cc42443376197310910,0x4423fe0d7610910cde86,0xe1d6350910a7f8558d42,0x509108fd87d8d424423f,0xc7d75d95424423f61d65,0x5d5424423f61f6550910,0x4423fe1975509109fb80,0xe0d7650910cef825d942,0x909108ff855d9424423f,0xcf7635c6424433d58d71,0xd0a42443ab58f4290910,0x442afe116390910eaf63,0x61d6390910a7f8558e42,0x909108ff8758e424423f,0x9fb805ce424423f61f63,0xdc1524423fe0d7690910,0x4427e61370549109f983],#[0xe156394910cf5635c652,0x949108fd8758e524429f,0x9fb805ce524423fe1d63,0x58d624423fe0d7694910,0x44337dcd6358910aef82,0x60a6358910a7f8558d62,0x58910cdf7398d62442bb,0xcdd731cd62442bbe0964,0x5cd62442af6107358910,0x442afe117358910af781,0xdce7358910af5819cd62,0x589108fd84dcd6244337,0x8fd85dd1624423f60f74,0x58e62442bbe096398910,0x4431f5d56398910cdd73,0xe1173d8910a7f8558e62,0x54d108ff835d3624423f,0x9f980dc9534437c5c570,0xdc9534427d6077254d10,0x4429fe156354d108fd86,0xe156354d10edb8058d53,0x54d10cfb805d95344397,0xc7f855d9534423fe0976,0x5c2534423f60b7654d10,0x4427ee017294d109fb84,0xe156394d10c7f655ca53,0x94d108ff825da5344397,0xdf371dc1634431fe1576,0xdd5634435edd77058d10,0x4431fdd77058d10d7b80,0x6137058d10ef371dc163,0x58d10e7875dc163442be],#[0xaf985dc1634439edd770,0x1c9634433b5c87258d10,0x442bee017258d10c7f75,0x2117258d10af7815c963,0x58d10abf845c963442af,0xc7f755c9634431f1d572,0x9c9634429fe157258d10,0x442bd6067258d10af980,0xdd67258d10cef729c963,0x58d10a7d859c9634431f,0xc7f75dc9634431f1d772,0xdc9634423f6137258d10,0x442bee017558d108fd85,0x60b7558d10e7b80dd563,0x58d10c7d80dd5634423f,0xc7c82dd5634431fe0375,0xdd5634431f60b7558d10,0x4431fe0b7558d10c7e82,0xe1172d8d10c7d83dd563,0xd95108ff835cb654423f,0x8ff825cf654423fe1172,0x4c530843bc585314c210,0x843ae591414c210eb964,0xe15714c210eb9645c530,0x4c210ee9624c930842de,0xedb764c930843ae59132,0x5c930843b6587324c210,0x842bee19724c210eb964,0x591534c210eb96450d30,0x4c210e796554d30843ae,0xedb7654d30843b659153,0x59130843b6592534c210],#[0x843ae605644c210eb974,0x5d5644c210eb98359130,0x4c210eb98559130843ae,0xafb865d130842fae0974,0x5d5308427e617744c210,0x8427ee11754c210afb86,0x613754c210cfb865d530,0x4c210af982dd9308427e,0xaf985dd930842be61376,0x90d50842de6164354210,0x8427e61e4354210af986,0x507704c610e796354d50,0x4c6109f984dc1318437c,0xed56350531843e550d41,0xdc931843ad591414c610,0x8433758f724c6109f980,0x61b724c610cbd64dc931,0x4c610e9d6450d318423f,0xadf8650d31842b761943,0x90d31843a7592434c610,0x842b7e11634c610add86,0xdd1644c610cbd7459131,0x4c610eb581591318432f,0xe9e8359131843a760d64,0x591318432f61d644c610,0x8427ee01744c610cbe87,0x58970cc6108fd86dd131,0xcc610cf9645c3318433e,0x9fb805cb318433b5c962,0x5cb318433758d72cc610,0x843a759143cc610cbd64,0x5d164cc610add8650f31],#[0xcc610e9d83593318432f,0xabd8650d418432f61d64,0xcc961842afe194350610,0x842bd6073258610af980,0x58b704ca108fd87cc961,0x4ca10ed963dc132843ba,0xcf963dc1328433e5db70,0xdc5328433e61b704ca10,0x8433b58b714ca109f980,0x593714ca10cdd63dc532,0xcca10cdd635c7328432f,0x9f980dc5438432f59171,0x591438432f5937150e10,0x8427e6037550e10cbf75,0xe157650e108fd86dd543,0x90e108fd85dd9438423f,0xcbd645c6438433e59570,0x596438432f5d56490e10,0x8423f61d6590e10c7d75,0x6156454e10cbf7459153,0x54e10cbd87591538438f,0x9f980dd1538432fa1d64,0x5d9538423f61b7454e10,0x8423f6137654e108ff84,0x5d16494e10cf9645c253,0x94e108fd87592538432f,0xa7f855c5638432f61d64,0xdd5638423f6177458e10,0x8432f5cd71592108fd84,0xe057359210abf835c564,0x59210cbd755cd64842af,0xabd819cd64842afe1573],#[0x5d564842af6167359210,0x82bde154358420abf83,0x58f7250c20af58590d61,0x50c20ead64dc943083b3,0xced76dc9430839b59772,0xdc9430833b58f7250c20,0x833b61b7250c20ced65,0xdd56450c20cdf7558d43,0x50c20c7f75595430832f,0xc7d87595430838f61165,0xdd5430831fa1d6550c20,0x823fe157650c208fd86,0x5d56390c208fd85dd943,0x90c20cbd755924308337,0x8fd87596430831f5d565,0x5d6430831f61d6590c20,0x823f6177458c209fb80,0xe157458c20ecf825d163,0x59020add85dd163082b7,0xcbd755cd64083abe0973,0x9cd64082afe157359020,0x482afe0d7559020abd85,0xe01324c120fc9804c930,0x4c120fc9324c530483f2,0xaf9868c530483f24ca31,0x90530483f24c9414c120,0x482be61a414c120fc932,0x61a514c120f595354530,0x4c120fc93258530482be,0xfc93298530482f6e0d61,0xd8530482f660e614c120,0x483badcb614c120ee932],#[0x4c9714c120fc9321c530,0x4c120de8725c530483f2,0xb7b855c530482fae0971,0x9c530483f24ca714c120,0x483f24cb714c120be982,0xd91324c120fc9434c930,0x4c120deb744c930483ba,0xfcb744c930483f25d132,0x4c930483f2611324c120,0x483f221d324c120fcb84,0x5d3724c120fc953dc930,0x4c120be985dc9304837a,0xfc98254d304836edd143,0xd9130483d6dd5534c120,0x482fae09744c120af981,0xe09754c120af981d9530,0x4c5209ed82dc131482fa,0xadd83d8531482bd61a41,0xd8d31482bde05634c520,0x482bd607644c520af581,0x61f644c520cbf74d9131,0x4c5208ff865d1314823f,0xabf845d9314823f61b74,0xdd9314826fe11764c520,0x482bde05638c5208fd84,0xd8570cc520af581d8e31,0xcc520dd9535c3314833e,0x9fb845c3314833ed9170,0xd87314833ed9570cc520,0x4823f61f64cc520add83,0xe1163905208ff845db31,0x905208fd8758e41482af],#[0x8ff835da414823fe1d63,0x98d6148337dcd6358520,0x482bde056398520cdf73,0x6037150d20cdd7358e61,0x50d208fd86dc5434827e,0x9f980dd543482afe1163,0xdd9434823f61b7550d20,0x4823f6177650d208fd81,0xe057690d209ef855ca43,0x58d208ff855da434823f,0xcfb71dc1634837adcb70,0xdc163483badcb7058d20,0x4833d5c47158d20af984,0xe117158d20afb805c563,0x58d20af9809c563482af,0x8fd84dc5634833ddc671,0x5d163482bee017458d20,0x4823f6077458d20aef82,0xe0d71d91208fd85dd163,0x4c2208ff815cf644823f,0xed93258530883bc58531,0x58530883b6cc9614c220,0x882dee15714c220cfb74,0xe19714c220cfb765c530,0x4c220ee9624c930882be,0xeb96450d30882fae0943,0x54d308839e595534c220,0x883b6dd9534c220ed964,0xe09744c220ed96494d30,0x4c220afb865d130882fa,0xaf981dd930882bee1975,0xdd930882be613764c220],#[0x8833ddc9614c620af985,0x90d614c620ed54358531,0x4c6209f980dc931883b5,0xcbf7459131883a759143,0x5d9318823f61b744c620,0x8823fe11764c620a7f85,0x613764c620c7f855d931,0xcc620cf9625c3318823f,0x8fd8758b318833e59170,0x59331883a759143cc620,0x8823f61d64cc620cbd74,0xe0132586209ef825d331,0x58620af980cc961882be,0xaf78150d61882bd60732,0x90d61882be6024358620,0x8823f61e4358620af581,0xdc97050e208fd86dc532,0x50e209f980dc5438837a,0xead64dc9438823f61b71,0xdc9438833b5db7250e20,0x8827b6077250e20de980,0x5977250e20ced63dc943,0x50e20ced86dc9438833b,0x9f980dd5438832fdd564,0x5d9438823f61b7550e20,0x8833be097650e208ff81,0x6077650e208ff855d943,0x90e208fd85dd9438823f,0xc7d75596438833e59570,0xdd1538823f61d6590e20,0x8823fe117654e208fd86,0x5917094e208fd84dd953],#[0x94e20cbd74592538833e,0x9ef825d2538823f61d64,0xdc5638829fe157158e20,0x882bbe097458e208fd84,0x6177458e208fd81dd163,0x4c5308fd84dd5638823f,0x9f982dc1314c3764cb70,0xdc1314c37654f704c530,0x4c27e617704c5309f984,0xdd7654c530e5f6554d31,0x8c530dd9325c2314c31f,0xaf582d86314c33ed9170,0xd8a314c2bd613618c530,0x4c23f61f628c530ced72,0x5c961185308fd87d9231,0x18530e7785584614c33d,0xdcd724c8614c33de1d61,0x5c8614c23fe1d6218530,0x4c2bbe0964185309f980,0x60174185308ff8759061,0x58530d7875dc1614c27e,0xdcf724c9614c35edd770,0xcc9614c357dd53258530,0x4c277a1f3258530d5f75,0xa106258530abd8418961,0x58530c7f75189614c2af,0x8fe87189614c29f61462,0x989614c31fdd56258530,0x4c31fdd66258530cef72,0xd955358530c7f75d8961,0x58530d5f7554d614c397,0xaec82591614c357dd653],#[0x991614c2bbe096458530,0x4c31fdd66458530cbf74,0x1d76458530a7d8599161,0x58530c7f75d91614c31f,0xaf582d86614c35ee0375,0xcca614c3735c93298530,0x4c3735cb3298530dd970,0xe0562985309dd87cca61,0x98530de9805ca614c2bd,0xcef645ca614c37360d72,0x58b614c33b6197298530,0x4c23f61e32d8530afb80,0x20172d8530afb805cb61,0xd8530cfb805cb614c33e,0x8ff855cb614c23fe1172,0x5d3614c23fe0974d8530,0x4c2be60274d85308ff85,0x61674d8530add839d361,0xd85308ff825d7614c29f,0x9f981dc1324c23fe1175,0xdc1324c27e613704c930,0x4c2f6604704c9309f985,0x607704c930bda861c132,0x4c930fcb62dc1324c2f6,0xbd985dc1324c2f661370,0x5c6324c2f6e01744c930,0x4c2bb607628c930cef62,0x60171189309f9805c462,0x18930aef81588624c37c,0xcef625c6624c33be1d62,0x5d3624c25fe1571d8930,0x4c29fe1571d8930daf42],#[0x21571d89308ff845c762,0xd8930c7f855c7624c31f,0x8ff815d3624c23fe1571,0x5d7624c23fe1574d8930,0xcc23fe1175d89308ff81,0x2117258730a7f855c161,0x58730abf845c961cc2af,0xa7d859c961cc2bd60672,0xdc961cc23f6137258730,0xcc2bd60674587308fd85,0x61774587308fd82dd161,0x587308fd82dd561cc23f,0xabf845c562cc23f61375,0x9c562cc2be6027158b30,0xcc23f6137158b30aed82,0x6077458b308fd85dc562,0x58b308fd85dd162cc23f,0x8fd81dd562cc2bee0175,0x1800023f6137558b30,0xa80240078018004800c,0x3804a410803c00c60300,0xc07501aa064817a05881,0x8dc228086420107c81e,0xbac2d30ac829109e4258,0x5c33f0cc03210c483030,0x43d80f2439f0df83660d,0x45f114044a10a44110fe,0xf813c84d112c048f11b8,0x2150c52b147050d13f84,0x167458e15d8570158455,0x7705d6171c5c116c85ac,0x6c61517f45f717c45eb1],#[0x86541938648190862a18,0x68a1a1067e19bc660196,0xc91ac46ab1a9469f1a64,0x11c086f31bb46e71b606,0x1d0473b1cb07261c8071,0xe007711dac75c1d34747,0x687d41f147ad1e787981,0x882e207c81020047f21f,0x88821e486a2190855211,0xd023048b2228c8942238,0xc24b491524188f7237c8,0x2640981258095a255093,0x7a89db270c9ab2670996,0xc8a232850a0527d89f02,0x4a622970a4d291ca3828,0xabc2ab4a9e2a18a8029c,0x1f2c64b0a2becaec2b2c,0x22dccb5b2d30b3d2cb8b,0x2eecbac2e74b972e44b8,0xcbf42fb8bdf2f64bca,0x8c333090c1e3060c123,0x4c7231b0c66315cc4831,0xcde3360cc932c4c90320,0x263480d113408cea3390,0xe35a0d62354cd4434d4d,0x369cd983624d8335d0d6,0x7e0de93768dd43714db6,0xe283888e133834e073,0xe9d3a38e76399ce5839,0xeee3b7ced03b04ebb3ab,0x363cc0f2a3c6cf0c3bf4,0x93e28f843dd4f663d38f],#[0x3f48fcc3ef4fae3ea0f9,0x4500b4014ff63f9cfd8,0x4104140ed02c40750174,0x509b420d074419505f41,0xd143090bc42d90b0428,0x22447110d441d0f843a5,0x545d915e453d14944e91,0x47411ca46c91a3465118,0x83d20947e91f447951df,0x812514909233489121e4,0xd2994a2928449d526649,0x2d84b492c34ad12a54a7,0x294c4530b4bf12ed4b9d,0x84d893534d3533e4cbd3,0x4ef13a44e553864ddd36,0x113fe4fe13e94f693cb,0x2d485519145550f54375,0x54d652f94a6525d49152,0x54254f152d54314fd539,0x8155ed56c557554e5521,0xb57315c656dd5a856415,0x58515fc57d95f057a95d,0x94d64d58f963858a5623,0x916955a1968059c56625,0x56ef5b816d15b096b35a,0x72e5ca17195c296fb5bd,0x7f5dc176a5d497435cd1,0x55ebd7a95e8d7945e157,0x5fb97df5f417ca5f117b,0xb58276061809600d7f4,0x6588161c9863615183c6,0x58db63318bd62dd89f62],#[0x91a642d90563b58e7638,0x59654d94d64d59266481,0xf660197a65ad965657d9,0x67219b966cd9a4665598,0x81d9f867a59e367519ce,0x3da4068e9a2b6871a166,0x1a6d699da61696da5569,0xabe6abdaa06a45a8b69f,0xfd6bddadf6b65ad36b11,0x36c91b156c3db096c0da,0x6db1b5d6d5db516d09b3,0xe89b9c6e59b906e05b7b,0x85bd26f31bc66eddba86,0x9c087009bfc6fd9bf06f,0xc477105c3b708dc1d703,0xe07345cb97261c7771a1,0xa74d1d2e7435cf57399c,0x75a9d5b7531d467501d3,0x6a5da37675d8e75fdd70,0xa1de27771dd6771ddc17,0x9e187849e0377f5df777,0xe7b798de547915e2d787,0xc37ad1eae7a7de907a29,0x97bcdee47b79ed87b25e,0x7ca5f1a7c51f0e7c21ef,0xd7df597d4df4d7cf9f2f,0x9fb37e91f957e19f777,0x200d801dff87fc9fe37f,0x55813e04980ea034807,0x8b821607f81e606a816e,0x383120be82be0a9826a0,0x847a10f84020fa838a0d],#[0x59a157854614b84f212d,0xba19f864218185ee1758,0x61e787861d287321bd86,0x214883a208880a1f387b,0x65897e24788e2229886a,0x68ac22a18a6e28c89f62,0x8c062f28b8e2d48b162b,0xd6e3558d1a3378c7e307,0x6a38b8e163768dc23618,0xe3c18eee3b58ebe3a98e,0x3ee8f7e3d98f4e3cd8f1,0x24907a40f90264038fd2,0xa915244e912244290ce4,0x9272496921e47891a645,0x3b64e793624c092ea4b4,0x6a514943a508940a4fc9,0xa553951253594be52994,0x5a4965658f9602571958,0xda972e5c596fe5b096aa,0x982a5fb97d65e697825,0x990263a98d261c985a61,0xa2267999aa65b9956646,0x1e6c19aca6ac9a766979,0x26ee9ba26e29b726d69b,0x73f9cc27219c6e7039bd,0x6c9d767579d4674b9d16,0x29e727969e427819dca7,0x9fda7d59ef67ae9ea27a,0x11e838a0a6811a02e7fc,0x62889a1ea874a196856a,0x68daa3528bca2b689ea2,0x94fa502931a4428efa3a],#[0xa0a64698ba5f296da57a,0xca7f69eea7a29d9a72a9,0xa9a6a5aa92ea3ca86ea0,0xb56ac6aadea9faa1ea78,0xbab5facfab26ac16aeda,0xabb0ae86b92ae32b7dad,0xc01afcabe3af52bceaed,0x49b10ec3db0bac1fb042,0x6b1c2c6ab192c5eb13ec,0xb252c8eb222c82b1f2c7,0x306cb2b2b2ca6b282c9a,0xdece8b38acdcb336cc7b,0xed39b4aad1bb432d06b3,0xd5db55ed51b52ed45b4f,0x8ab612d75b5bed69b58e,0x9b70edb4b696d9fb666d,0xb80adf3b792ddeb762dc,0x8e2e29b88ee14b83ae08,0xdee71b98ae5cb936e3eb,0x6e9eba62e92ba32e7db9,0xee6bb5eed1bb2eebcbab,0x2ebc7ef10bc2af04bbd6,0x4bd7af4fbd26f43bcf6f,0xbe52f85bddaf70bdaaf6,0xf72fcdbefafb8bea6f9a,0x27003bff6ff7bfa2fe2b,0xb030c0ab024c05700fc0,0x5dc15f051c10b03cc0d,0x9cc25b087c207072c1b3,0x9c30f0bdc2df0b1c2af0,0xc3e70eac36f0d5c33f0c,0x52b13bc4b3114c43b108],#[0x4b183c5af15cc55b150c,0x71c2c6f31adc67b198c6,0x213c8131f5c79b1e0c74,0x5bc93323dc8df231c88b,0xcca9b2a0ca6b282c9cf2,0xcc032e8cb8b2cacacb2a,0xcff339ccab31bcc33306,0xfb378cdcb36ccd77357c,0xb3c0cea33a2ce4f384cd,0x3f6cfc33e1cf6f3d5cf1,0x23d077417d04740bd017,0xd10743bd0d742fd0a74,0xd29348cd1f746ed17f45,0x38f4ddd33b4bfd2e74b3,0x1f501d3ef4f5d3bf4e9d,0x352ed4a3522d47350dd4,0x564d55754fd527543d4d,0x9ad65358ed5ff570d5ab,0xd72b5bbd6d75afd6a75,0xd7bb5e8d78b5dcd75b5d,0x820b05020b05020b0502,0x5820a05820a05820a05,0x904010061000a05820a,0xc4830218080583080582,0x1923080616080e080300,0x582037142813102c1308,0x8191822e230523040088,0x84130805c30805c26185,0x5820170c2c100b87230b,0x23042c085c2c148c2e10,0x828085180148c10983,0x90402e20442e130c28c],#[0x100b84030b84c3098213,0xb001002c100b86030b84,0x98402e184c20170c2c0,0x400025640386130805c3,0x6081c0c10181a082640,0x201040a0408000020304,0x2041000008022040000,0x8a020900080240004000,0x4002020c04100000001,0x8104022b040400000000,0x10008302080582080001,0x8200041c0820000204,0x285020424040158202,0x81814003830706810800,0x4000020104070008000,0x80050008141000000200,0xe044408ac82108814002,0x11200203020611042,0x10201000910264910003,0x400044088802119010,0x20088100000888108028,0x60006080008301040400,0x10340600181c10182030,0x2030500080010646080c,0x8005000a8802100c1510,0x8080041a0a8812082000,0x4100000020a88101440,0x1004000200840100200d,0x83224004139104830182,0x800300040e0608000009,0x44084c1090210040,0x10400080c11102000010],#[0x88109820304001820,0x41116042112042024608,0x111038304440108060e0,0x222040608001c082000c,0x85d23080000208041018,0x82000404082030444810,0xc0818100040028004001,0x881c08200000008040,0x20160c10802060c10182,0x1840104000011020088,0x80080200581830216,0x10444010a82080a20502,0x306010802080c151020,0x2081060400182000c1,0x804004020907060e0c10,0xc1c1820000804011020,0x28c101820018100020e,0xe0802204020800ca084,0x2400224040c0d04100,0x82030400080c1120,0x404040224100662c9050,0x80800002b80200304832,0x20441044922082601084,0x20830922a1030082450,0x20104183024104000,0x9141002208181228102,0x82004410349020000002,0x18241040c0804504022,0x50700083c1000201040,0x8201040a080000410302,0x1a8008020814100040,0x282000000010b0200141],#[0x820014100440d0410000,0x18104c88200820014182,0x402100130304c5040c08,0x50084000004c11202031,0x140984010400002080c,0x200001000008000000,0x2000410000182001410,0x20810100060814100,0x1000200000000001,0x410008083c10002,0x4c101820000000314001,0xc1208200003040208,0xa080c10000000182,0x504000000001820004,0x81a28100418003140810,0x40502008391e0700183,0x62260840204001020501,0x80c1000000018a04010,0x4000130416080410016,0x141000018a080c501,0x8285010401040000208,0x8001000208140410141c,0x100000020000100000,0x40008000040000018200,0x4020904801000000e0,0x4421060c220800101020,0x28042008200581000008,0xc1060c08000016040c,0x100160810606800800,0x41c083c1001e0b080008,0x1042c080003810002160,0x204042c0800100820014],#[0x146080000c1040600,0x300c10281a082030400,0x3820040191822201840,0x100418080c1918203040,0xc054608294610240e100,0x4200801004008020000,0x8808000000000000022,0x20c0410000080048c10,0x20a8c100020004000000,0x8102800200052a882010,0x400000000002008,0x2820004020c8c100820,0x8000041000000200881,0x20000000080220400000,0x4000800004000000800,0x10400202000014082a3,0x110410000000000080,0x20000000000131820028,0x40000000010202040010,0x10004a10006a38104000,0x800100020100040000,0x40010200040000200040,0x800004031c0820102000,0x8820301200301808001,0xc10982070404081c1,0x82060410061181c40182,0x5c0c181c140020304011,0xc1210383040c0a001088,0x30406085426120106160,0xa0b40061381841509841,0x420080801030c0613082,0x30800802180400602420],#[0x20304000830100138,0xa08000003040008001,0x0,0x40804100000020000504,0x4040408001000,0x400002000000000,0xc10000002004c100020,0x40018200301000000008,0x802000100400182030,0x20800084100021004000,0x40008141000028200064,0x400000000080000020,0x20704002820004000020,0x2000000001c1000010,0x2000000400000000,0x100020800404,0x88383042208000000,0x100000800d0010848420,0x21604000020814021500,0x203040c18203040a00,0x107020014004220d001a,0xa01081c0d0c2c1038,0x2002340082025080000,0x140042c0c8410000749,0xc1000000a0020219861,0x104006828201800b,0x10400002,0x21004220840103820000,0x406080005410c04820a8,0x282000000000000c30,0x20000008100000,0x8000004040000008041],#[0x20400000000000]]
set_option maxRecDepth 16000 in
def g237H6 := limbs80 #[#[0x43898a04056063604280,0x481001c00810104060,0x10b400c00020181830c,0x400182929d0614082020,0x2520cf001c044040a70,0x880801200d87bf08703,0x1a1068d1000082446048,0x9807ee01398036c1c10c,0x80099901a00773402d08,0x70000005bf07c50a6408,0x3802a00006048a025061,0xc3816b09a00009060f44,0xb000d60800000a414d4a,0xf000054c2b417d030a06,0x200004068802620afb09,0xf10830000e031000092a,0x912a002321320000d04,0x908e100e00008458000,0x782400000000800a000,0xf0000701b9021a03c000,0xb4638087f423307d411,0x622b205d006f0000000,0x8e0c3e0ba6433641e093,0xf92d00007032a0a300a,0x21039b0b6205a0000000,0x5669603e8061704ba01,0x720fe049000050b1000,0xd00000000000000a5000,0xd4016612584180000f83,0x10000000000009437f14,0x3603b0000000080bd101,0x1e074f34a64c3f40fd0b],#[0x50000f12b00007290620,0x5843f0003945a0000a07,0x90000b09380be90a0c3a,0xa0000e6130000a0b4d0b,0x6081296be31,0x0,0x5153303700000000000,0x600580a47092d642000,0x3f20050c7d26cf109439,0x78278696af08b9150d39,0xe931440d0000954,0xc00000000308a0000000,0x80000b05200003024102,0x8e92e221e0000b01e003,0x80000105600000000b02,0x2a03400000000e40a340,0xf726d726be6100000a46,0x65007c2740000803d200,0xab500c40bf2054222,0x9a01c514cb0650000000,0xb086000004570000b61,0x6d02f24a6602d0000000,0x400006009c0bc961bc07,0x6627f0b8b07f0000600,0xae01d00003001509b544,0xc02e00000000b06c407,0x495090000304d308c000,0x500000000e050d406c4c,0x300005066b2040000104,0xc0000c006d2240000641,0x5069f641f047042,0x506a613d0000a00b000],#[0xe05880aed456e044000,0x6a40b0000b4360000000,0x8000030907220f0a9362,0x921c304100000000c24,0x510591035412c0000000,0x834109070307b80a7341,0x481482209d0847082f0c,0xf401693f443ee43,0x6b405000034a2b432000,0x2e1bab0436072d0c0209,0xa302990b534c10000200,0x1018000030973091503,0xb80b0000000000000000,0x500003046a0b71412b0b,0xf0000e0732438a085f09,0x37036f04070570000592,0x1c6828063c349003f805,0x400005254700830c9a0c,0xac0ad701fe4644252e90,0xe0154e293527f90c200a,0x900001064304a041c804,0x5c0780014708de05c580,0x93094d0791017e45994a,0x300000000b32bc441d40,0xb060f000000b2c071103,0xb0a2805f0000a08f402,0x940c505ef4691051000,0x56022a0ac806e2020000,0xae06223282000234e505,0x9422360c4804230a1b0c,0x70000109ce74e6407401,0x6b67f404c00000000b06],#[0x800000000206d000000c,0x7027d909f14b8169a09,0xe0000d01590c56247801,0xb09d5152609]]
set_option maxRecDepth 16000 in
def g237D7 := limbs80 #[#[0x2ecb9840887e12108110,0xaf2ea102216e5d02044,0x835cb22610847f7558d1,0x10ddac499021f24c9304,0x427ebb264086dd634c8,0x810dbac7990213fdd932,0x30436eb1aa6084fd76cc,0x4c109faeca98219f5955,0x530436eb1ca6084ff765,0x58c109fee4b18213f5da,0xc20443f898840884ff75,0x1c81109faec902217e5c,0x4720443f898e40885f57,0x52c8110fd26590221fc5,0x5d720442fcb9e40887e9,0xd764c110beee2982217e,0xc88530443f890a60884f,0xf2314c110fe26298221f,0xfc94530443f8a8a60887,0x7f3714c110fe0e298221,0x1f6cc930443ec9926088,0x86fb624c110df2c49822,0x21f694d30443eca9a608,0x886fb644c110df2c8982,0x2217edd130442fcba260,0x886fb654c110df2ca98,0x82217edd530442fcbaa6,0x60886f9628c110fe2431,0x18221be59230442fcb9c,0xa80885f571cc110bf2e9,0x2a0221fc88540443f890,0x1280887f25150110fe2a],#[0xc6a0221bed89404437cb,0xb1c80886f96290110df6,0x2e9202217e5ce404437c,0xebae80885f571d0110bf,0xf2a6a8221de54950442b,0x7cb1ca0886f96354110e,0xbf2e9282217e5ce50443,0x2fab8864885f9700c910,0xb7ce8192216f5d03244,0x427ebb0648857d750c91,0x109faec992217edc1324,0x442fab8c64884ff764c9,0x910bf2e1992213f5da32,0x24427ebb664885f571cc,0x910bbae6212217e5c04,0x42442beba884885de731,0x909109faeca12213f5d8,0xa42443d7a1484885f571,0x194910bf6e0a92213f5d,0xcd624427ebb4a4885f57,0x75989109fee8b12213fd,0x5d3624427eb9ec48857d,0xd6554d10dbac6a9a213f,0xfdd9534427ebb2a68867,0xdd6394d10bf2e129a213,0x3f5da534433fb2ca6886,0x6fb7058d10afeeab1a21,0x13fdc9634427fb82c688,0x867f7558d10cf8eab1a2,0x213f5cb634427fbaac68,0x84fd73d95109fae5b2a,0x4217e5cf20843f499641],#[0x1087db324c210fb26498,0x8421f654d308437cb126,0x61086f9644c210fb4a69,0x98421be59530842fdba2,0x261085fb754c210bf2ea,0x6a8421de54d508437dbb,0x1a63085fb704c610df2c,0xc898c21af591318436eb,0xb1e63085f970cc610d7c,0xcc998c21af593318436e,0xdb8265086bd6450610d7,0xbac699421bb58932842f,0x5f32265086bd644ca10d,0x9feec994213f5d932843,0x36eb1e65085f970cca10,0xd7cc999421af5933284,0x435eb2287084fd76cca1,0x109feeca1c213f5d9438,0x8435eb2487085f97090e,0xe10dbac6a9c213f5da43,0x38435f322a7086bd6454,0x4e109faeca9c219f5955,0x53842fcb84a7084ff765,0x94e10d7ac929c21b758e,0x9638427ebb4a7086be64,0x558e109fee8b1c213fdc,0xcd648435eb8ac9084ff7,0x7559210d7ce6b2421af5,0x58d310837ab0a62106bd,0xe644c420d7ac898841b7,0xfdd9310827ebb262106b,0xdd63cc420deac3988413],#[0xaf993310835eb2662106,0x6f543584209faed98841,0x1bd5cd610837b21ac210,0x6f54398420dece6b084,0x417bdc9430837b21cc21,0x106bd6450c20dbac6a18,0x8419f995430833eb2a86,0x6104ff7650c209faeca1,0x1841af592430836eb1c8,0x861067e6590c20cfacb2,0xb18413fdc5630827ebb4,0xac6106dd7158c209fee8,0x8b1841b75d1630836fb8,0x9ac8106bd7359020dbee,0x6498241af5d5640835f3,0xbb260905ef724c120f9a,0x26498241bed85304827e,0xd99260907ea324c120fd,0xd6e498241fa1c930483e,0xed29a60907d9534c120f,0xbf6e898241bed9130483,0x2fcb9c60906fb654c120,0xbf2e018a417b5cb3048,0x827ebb062905bd740c52,0x209faed18a413fdd9314,0x4827ebb662905f970cc5,0xd209fae7b0a413f5da41,0x3482fcb8486904ff7650,0x8d209faed21a417b5ca4,0x634827fb82c6906fb705,0xd8d209fee8b1a413fdc5,0xf644827eb8ec8904fd71],#[0x24c220df2c2984413f5c,0x4d30883ed99261107d93,0x644c220fb4a698441f65,0x59530882fdba261106f9,0x5614c620df6ec98441be,0xfdd9318827ebb263106f,0xfd76cc620bf2e198c413,0xb758d32882fdb8265104,0x6dd63cca20bf2e199441,0x1af59143882f7b928710,0x4ff7650e209faeca1c4,0x413f5da43882fcb84871,0x1067d6554e20dbac6a9c,0xc413fdd9538827ebb2a7,0x7106dd6394e20bf2e129,0x1c413fdc5638827ebb4a,0xc2184ff7558e209fee8b,0xb1061bd5d1610c37ab92,0x462985fb704c530ddae2,0x230a61bdd86314c2fcb8,0xaac29857c7558530deac,0xe530a61bdd86614c2bfb,0xb96c2985ee7298530bda,0xca7b0a61b754f614c27e,0xebaec2984fd74d8530db,0xb0e0992617edc1324c27,0xfcb8464987db704c930f,0xbbae719261bbd8a324c2,0x2fab88c4985dd75cc930,0xddac4312617d9c4624c,0xc2df3a0c4985bd741893,0x30afcea312615f5d4624],#[0x4c27eb8ec4986ef62989,0x7309faebb12613f5d362,0x1cc27fba2c3984ff7258,0x8b309fee2b16613fdd56,0x320427fbaac5984ff745,0x54c10dfaec99021bf58d,0x9630437ebb2a6086fd63,0x48110dfaeab1821bf5c,0xc920443fa98a40887f93,0x7348110dfac690221fb4,0xcc320443fc98640885fd,0xd32c8110fea6390221fe,0xf5cf204437eb1e40887e,0xfa53c8110ff2a7902217,0xfe98f20443fcb1e40887,0x7fb404c110ff28098221,0x1fd4c530443fa90a6088,0x87df324c110fba649822,0x217fdc9304437eb12608,0x886fd644c110dfac6982,0x2217fdd130442feba260,0x887fb214c110ff24298,0x8221fedc530443fcb8a6,0x60887fa324c110ff2649,0x98221fe50930443fc212,0x260887fb424c110ff484,0x498221fe94930443fca9,0x9260887fa624c110ff2c,0xe498221fe5c930443fc3,0xa1a60887fb724c110ff4,0x2a698221fed0d30443fc,0xd2a260887f9544c110ff],#[0xf4c898221fe59130443f,0xfcba260887f8744c110f,0xff6e898221fe9d130443,0x3fdbaa60887f9754c110,0xff28718221fe4ca3044,0x43fa90e60887f940cc11,0x10dfac598221f74cb304,0x4437eb2660885fd72cc1,0x110ff2e2a02217f5d330,0x443fd99280887f93250,0x110ff2c4a0221fe5494,0x40443fd31a80887f9635,0x90110ff66520221fe4ca,0xf40443fd21c80887f943,0x3d0110dfac7a0221ef50,0xc950443fc992a0885fd7,0x4354110ff284a8221fec,0x4ca50443fd21aa0887f9,0x94394110ff66528221fe,0xf5d832443fd21ca0887f,0xfb704c910ff0e0992217,0xfd5c532442ffb8264887,0x5ff714c910fece299221,0x1fb90932443f6a126488,0x87ed624c910fdca49922,0x21bfd8932443f7312648,0x887de434c910fba86992,0x221bfd8d324437eb1a64,0x4886ff644c910dfac899,0x92217fdd132442feba26,0x64886ff654c910dfaca9,0x992217fdd532442febaa],#[0x264885fd764c910dfaec,0x5192217fdd9324437f3b,0x1c64886fd638c910fdac,0xed192217f5ce324437fb,0xb8e64885fd70cc910bfa,0xac999221bfd8b32442fe,0xeba664886ff64cc910df,0xfecb99221bf59732442f,0xfebb664885fd75cc910d,0xdfec621221bf58c42442,0x2febb084885fd7310910,0xdfec6a1221bf58d4244,0x437fb2a84886fd655091,0x10bfaeca12217f5d5424,0x4437fb1c84886fd63909,0x910bfaed212217f5ce42,0x2442feb9ca4886fd6394,0x8910dfcc6b1221bf58d6,0x624437eb22c4885ff735,0x58910df8e6b12217fdd1,0xd624437f39ac4886fd73,0x458910dfae8b1221bfdc,0xce624437eb1cc4886ff7,0x7254d10ff2e0a9a217f5,0x5d9534437eb1aa6885ff,0xb7058d10bfae529a21bf,0xfdd563442ffb92c6887f,0xfc7258d10dfee0b1a21d,0xbf9c9634437eb92c6886,0x6fd7558d10dfee4b1a21,0x17f5ca634437fbaac688,0x87f9414c210ff2629842],#[0x21fe4c930843fcb8a610,0x87f9434c210ff2e4984,0x421fe5d130843fca9a61,0x1087f94354210ff2ea98,0x8c21fd50531843fd21aa,0x63085ff724c610dfac49,0x98c21f790d31843eea1a,0x263086fd644c610dfac6,0x598c217fdd131842feba,0x1e63085fd72cc610dfac,0xe998c21bf59331843eea,0xb1a83087bd4350610bfa,0x6e099421bfcc9618437e,0xeb1a65085ff714ca10ff,0xfae399421bf5d9328437,0xffb8a87087f97050e10b,0xdfacaa1c21bf58d43842,0x37ebb287085ff7550e10,0xdfacb21c217f5c64384,0x43fcb82a7085fd7590e1,0x10dfac8a9c21bf58d538,0x8437ebb2a7085ff7454e,0xe10bfae929c21bf59253,0x38437eb92c7086fd7158,0xc420dfaeab1c21bf5d16,0x430837ebb262106fd634,0x50c20dfac6a1841fbdc9,0x943082ffbaa86106fd65,0x590c20dfacb21841bf5d,0xd1630837eb8ac6105fd7,0x324c120bfee298241bf5,0x4c5304837eb1a60907ed],#[0x9414c120ff46298241fe,0xe54530483fd20a60907f,0xf9614c120ff4a298241f,0xfe1c530483fd30a60907,0x7fa714c120ff2e298241,0x1fe5c930483fdb8a6090,0x7f9434c120ff6e49824,0x41fe5d130483fca9a609,0x907f9754c120ff6e8982,0x241fe4c630483fdbaa60,0x2905fd760c520bfae398,0x8a41fd90531482ffb826,0x62907f6614c520feac29,0x98a41f750d314837fb0a,0xa62906fd634c520fbc86,0x898a41bfd91314837fb1,0xb262905ff744c520bfae,0xec98a417f5d9314837eb,0xb0c62905ff764c520dfc,0xec718a41bf58e31483fa,0xebb462905fd738c520df,0xfec398a417f5c331482f,0x7fb2662907dd43cc520d,0xbfaed98a417f5d331483,0x2feb9c82906fd6390520,0xdfcc6b0a41bf58d6148,0x837eb1cc2905ff735852,0x20ff2e0a1a417f5ce614,0x4837eb1a86905ff7150d,0xd20dfaeca1a417fdd543,0x3482febac86905fd7190,0x8d20bfee2b1a41fedc16],#[0x634837e38ac6906ff705,0x58d20dfce2b1a41bf5c5,0x1634837eba2c6906ff71,0x14c220bfae331a41bfdd,0xc930883fcb8a61107f93,0x434c220ff2e498441fe4,0x5d130883fca9a61107f9,0xf724c620ff2ea98441fe,0x790d31883eea1a63105f,0xfd644c620dfac698c41f,0xbf5d931882ffba263106,0x5fd72cc620dfac598c41,0x1bf59331883eea1e6310,0x6fd3258620bfae998c4,0x41bf50d618837f992c31,0x105ff714ca20dfc86b0c,0xc417f5c7328837eb1a65,0x7105ff7150e20ff2e0a1,0x1c41bf58d43883f7b928,0x87105ff7550e20dfacaa,0x21c417f5c6438837ebb2,0xaa7105fd7590e20dfacb,0x8a9c41bf591538837eb1,0x24a7106fd7654e20bfee,0xe2b1c417f5d2538837eb,0xba2c7106fd7258e20dfa,0xee098a61bf5d5638837e,0xfb1262987dd324c530bf,0xbaa698a617fdc9314c37,0xee99462986ff654c530f,0xbfae518a61bfd8a314c3,0x2feba462986ff648c530],#[0xdfac430a61f74c8614c,0xc37eb20c2985fd721853,0x30ff6e0b0a617f5d0614,0x4c3ef992c2987dd32585,0x530dfac4b0a61bf18961,0x14c37fb12c2986fe6258,0x8530fbaa6b0a617fdc96,0x614c37eb22c2987de535,0x58530dfec8b0a61bf991,0x5614c37eb2ac2985ff74,0x558530ef8eab0a61bfd9,0xca614c2ffbaac29877f7,0x6298530fbe6530a61f74,0x5ca614c37fb14c2986fd,0xd7498530dfec930a617f,0xf58b614c3ee996c2985f,0xfd72d8530dfcc5b0a61b,0x7f5d3614c3eea9ec2985,0x5fd75d8530dfacbb0a61,0x1bf8cb614c37e996c298,0x86fe72d8530dfae5b0a6,0x61bf5d3614c37ea9ec29,0x986fd75d8530dfce9b0a,0x2617fdd1324c2ffb8264,0x4987df704c930fbae099,0x9261f7dd1324c3eeba26,0x64985fd718c930fb8ec9,0x31261f7597324c3eeb16,0xac4987fb7058930bfae2,0xab12617fdd1624c2ffb8,0xaac4986ff6558930dfac,0xe3b12617f5c6624c2ffb],#[0xbaec4985fd74d8930bfa,0xce3b1261bf5c7624c2fe,0xebaec4986fd74d8930df,0xfae4b0e61bf5c161cc37,0x7eba2c3986fe7258730d,0xdfaeab0e61bf9d161cc3,0x37eb8ac5986fd7058b30,0xdfae8b1661bf9c562cc,0x5800580006fd7558b3,0x800ca012801b802c0042,0x6980c0015a0278045807,0x468085810001e203880,0x802ca05680a5813c0252,0xe381b4034a06680c3817,0x88810781f803d207580,0xc051a09e81338250046a,0x7d82ec05b20b18155829,0xd4819f832c06320c281,0xc073a0e381bf837006ca,0xfd83e807ba0f381dd83a,0x113821d842c083210381,0xc09221208239846408b2,0x7384dc09a212f8255849,0x14d829185100a0a13c82,0xb2a16082b7855c0a92,0xfd85e40ba216f82d785a,0x1988327863c0c5218582,0xd7a1aa834b86880cea,0x9987200e1a1bd837186d,0x1dd83b3875c0ea21d083,0xfaa1ee83d7879c0f12,0x17882810321ff83f587e],#[0x222843b886410a221084,0xc11ba232845d88ac1132,0x9d892c123a243847f88e,0x25f84b7896012aa25184,0xc139a26e84d789a01322,0x178a1c141a27f84f789d,0x2a1853b8a6414a228f85,0x415c22b3855d8aa81532,0xa58b3816522c585818af,0x2e885c98b8016da2d785,0x17fa2fa85eb8bc41762,0x358c5c189230d86118c1,0x32e86558c98191231e86,0x81a1233d86738cd81992,0xb78d5c1a9a34f86958d1,0x37186d98da01b1a36086,0x41c4238386ff8dec1bb2,0x418e741cca39587238e3,0x3b687638eb41d4a3a487,0x41e5a3c787838ef81dd2,0xc98f841ef23da87ab8f4,0x3f587e38fb81f623e887,0x4204a40588038ff81fd2,0x49908020e24178821903,0x43a886b90cc216242888,0x4228244c88919114220a,0xd39198231245d88b3915,0x47d88f191d0238246c88,0xc249a48e891592182412,0x539294250249c8935925,0x4bd897192d4258a4ac89,0x269a4ce899393182612],#[0xd793a027224e089b9936,0x4fc89f393d427924ef89,0x288a50e8a0f941027fa,0x5994a4291a51e8a33945,0x5438a7d94e829a25308a,0x42aca5548a9f952c2a3a,0xeb95c42b625678ac1957,0x58d8b1196102bfa57a8a,0x2cea59a8b2f96502c8a,0x6396bc2d525a68b45968,0x5c38b7f96f02dd25b68b,0xc2ea25d18b9d972c2e3a,0xcd97902f025dd8bb3975,0x5fb8bed97cc2f725ea8b,0x305a6088c0b98082ffa,0x4b988430e26188c27984,0x63a8c6d98cc317262a8c,0x4326a6498c8d990c31fa,0xc5997832da6568ca7994,0x6728cdf99b433526678c,0x4341267f8cf999e833b2,0x299a44347268a8d0f9a1,0x6a98d4d9a8c34f26988d,0xc35da6b88d699ac0356a,0xa19b3436526c68d839af,0x6df8db99b6836c26d48d,0x8378a6ed8dd39b983712,0x79c0037ea6fb8df19bd,0x7118e1b9c30384a7058e,0xc390271c8e359c5c38a2,0x699cc4396a7298e4d9c8,0x7428e7f9cf039c27378e],#[0x3a9274e8e979d243a32,0xcf9d943b1275f8eb79d6,0x77c8ef39dd43b8a76b8e,0x83c5a7888f099e083bfa,0x3b9e6c3cc27958f259e3,0x7ad8f579ea03d2a7a18f,0x83dfa7ba8f719ed43d82,0xa19f383e5a7c88f899f0,0x7dd8fb59f643eaa7d38f,0x3f627e98fcd9f903f0a,0xfb9fec3fc27f58fe39fc,0x80e9015a01c402a8018f,0x40ea819902da0544092,0x61a0b4414a8269047a08,0x840907da0ec41ba83390,0x426a84a908fa118421a,0xc3a17842d285790a7a14,0x87090dba1ac434286490,0xc441a87f90f7a1e043a2,0x31a250448a88d9115a21,0x8a79149a28444f289b91,0xc45da8b79167a2bc4552,0x9fa334464a8c59185a2f,0x8dc91b5a36046aa8d391,0x475a8e891cba38446fa,0xfba3ec47ba8f491e5a3c,0x90e9217a41c482290191,0xc48d2918922ba44c4882,0x59a4a849429249241a47,0x93d9273a4d849a293092,0x4a4a9469285a5084a0a,0xb1a55c4aa2951929da53],#[0x96692c7a5844af295b92,0x4baa97292dfa5b04b4a,0x7a6044bfa97c92f5a5e,0x98f931ba62c4c4298693,0x84cda998932da6544c9a,0x5ba6a44d2a9a2933fa67,0x9bc9371a6d84da29b093,0x4e6a9c9938ba7084df2,0xbba76c4eba9d493a5a74,0x9ef93d7a7a04f229e093,0xc501a9fe93f7a7dc4f9a,0x2ba84c507aa0c9413a81,0xa259443a87c50e2a1994,0xc51baa349461a8b4514a,0x9ba924523aa43947da8e,0xa5e94b7a96452aaa5194,0xc537aa6c94d1a994531a,0x3a9fc53e2a7894eba9c,0xa91951daa2c544aa8595,0x5512a9c9535aa5c54a2,0x61aab85562aa9954daa9,0xabf9577aae455baab395,0x45672aca958dab0c560a,0xbfab7856daad895a9ab4,0xaee95d5aba0572aae295,0xc57faafb95f1abd4578a,0x27ac405862b09960bac0,0xb21963dac7058d2b1796,0xc59a2b309659aca45922,0x8dad105a0ab3d9675acd,0xb5596a3ad385a5ab4996,0x85850216140ad6c5ac2],#[0x584c4a38608505821614,0xc4020023031713185c40,0x4c410174113100c5d044,0xd044c41741130c41045c,0x40645c317411310105c8,0x9170840645c30319170c,0xc4041719100c8c645c31,0x44505831719100c5e044,0x3160c200c584c4161408,0x3141608440418504081,0x185038086142e1200185,0x4904058380862e141200,0x41902018411100402161,0x19288188c61064221610,0x885846400a2231614040,0x405831064a216104192,0xc8848184c66406100d9,0x180c1c406101323108c,0x160c608c5831022160c2,0x1016102824180c41023,0x22800610548804244640,0x8858310a3160c0c58264,0x30c20584c31022160c60,0x16130c24884058403161,0x4c41124231610584c203,0x688645841316081b1450,0x81914504c40914160c2,0x5831416130c245821316,0x30c584c2a422160c4010,0x1716121b0c644c40a161,0x40582111608605821913,0x313104c5821009221610],#[0x231310205c8c4c401172,0x723131304908c5c4c117,0xc5011310205c8c4c4c11,0x5c4c30504120c1410222,0x44c8c4080317131020,0x8148c624a2001123144,0x5c4c308241710444010,0x905c4c12423171048209,0x40c4c403082417130c20,0xc20905c40813170c501,0x4f0cb85840803171313,0x14200c584c4c30816131,0x50140c4c40805040706,0x160c1008583121786131,0x85830316088c5820313,0x888c584040216181010,0x16191a8c211102316104,0x6110a8e1821110230402,0x6050402181008584440,0x858416043c385831110,0xc100c5840402160e8c10,0x40205c4c463040216105,0x30c48405c4c41708130c,0x161017104c405c317101,0x30cc110131058405c318,0x5c5831610170c044c40,0x17160c444022210160c4,0x405832211160c5c58218,0xe8c5850309a3a2161044,0xa216a310405822210160,0x3a3160a13128c5850309,0x5c4c30317130c4c045c],#[0x128c5c503a3811713104,0x10044c5c48410011713,0xa313105c8c4c30117131,0x1171310128c5c5038117,0x1005011312940e044c40,0x4c40113100c1404544c4,0xc583050113101296068c,0x5d1058409a3171610405,0x40105c5840317160e8c,0x160c5c58403041817161,0x4a31610245e8c5841723,0x17131010105c40584174,0x41710161014044c40401,0x6563411310298c584c40,0x5036316130d95044d8c4,0x28c585031016140c0c58,0x140c4058503a34244161,0x31016140e8c58503a316,0x8503424416a3128c5850,0x18c5046563801410405,0x91058518c36316140d96,0x890a02098c6446380821,0x50340141042950050414,0xa345401410328d00504a,0x30540151410401500504,0xc504a540a31412944050,0x405034540a3141031028,0x40c14405031614100c14,0x65801410405850310161,0x46563801411944050310,0xc4c3630c140d96018c50,0x40045c4c51710130c8c5],#[0xc08004c8c51013170c48,0x404c8c5c400031317105,0x823170c1c4020010170c,0xc4c11310170c408c5c31,0x2317104c405c31310170,0x31623140c588c5031213,0xc585030504110c8c5850,0x401410048c60210230c0,0x45c4c3080316131048,0x130c408c4c3050113151,0x70848408c14044c61223,0x5040118044c485c4121,0x117130c14044c3121007,0x5840117130c0c505c30,0x404c3121017131026084,0xc58405c318101617105c,0x1610170c404c20610130,0x584c2a40316103048403,0x84030402111610401008,0x5c484c30402101610085,0x30c5c404c31210171310,0x44c403a1130e24117231,0x404c2050115131040140,0x60c405c5830501101310,0x18171040105c58403171,0x41723160c5c584030416,0x40402161010105c4058,0x4c3041710161014044c4,0xe0c584c31683130e0c58,0x10160b08405831040110,0xc5820fc316171044582,0x6130c28230c58410160b],#[0x160848401c1410046c31,0x41505020910144058210,0xc510c540121040100858,0x5c30340120c480c4c405,0xc5c4c51710130c4c40,0x4c405c41810031710484,0x71049905c3c313160c20,0x17102090405c40813101,0x310170c584c403081310,0x1131044401810140861,0x40011104010045c41005,0x2161110140800444050,0x50113121014100048404,0xc20240100c10045c4840,0x708403020540100c401,0x881c1830607084030210,0x1084516000840722060e,0x8122410c8d048a044120,0xd16040830280060c181,0x1412e0e0418883128006,0x6082418281220a04b828,0xa0030380084020183231,0x60c200e003068009081,0xa80030c4441141844210,0x820380060c548a000440,0x4108405822322160c201,0x48106220c4818888c403,0x88840681130c8c8a0458,0x18b8406228164108e041,0xc8c201842322160c8e04,0x411088405832216230c1,0x200100e0c89043128307],#[0x8c5830664230c541822,0x9230611905828106086,0x4406832364108c5820a,0x6090440283160854260d,0x41831206220c58402181,0x42060820182240608245,0x60c0c2821206080c202,0x4c32206130c241821509,0x18419132e4e14148818,0xc901821124160c1c902,0x58124061204182228106,0xc1058304060892041831,0x60c8a05043041506088,0x6430c81410e044c2810c,0x109081812241000c3018,0xd0418883080708241824,0x8120c49000434100220,0x4c212000848210018413,0x10807060c48882220450,0x31404504c24106030c18,0x30e04482060209141808,0x84821213060c18112061,0x12060e081820625120c5,0x421225240c191510345,0x24506020c1c182030019,0x8201c21222060c1808,0xc54103060c00442011,0x4c1830313060c900a060,0x31806081a8c203160854,0x83450423160214449440,0x201c208071206108c085,0x183160b082c182450b08],#[0x10210504c24506082c94,0x1c21206080818245048,0x23220c48881831602082,0x84c10807230c0c88216,0x613030c200c584c40813,0x8504c208030706100c11,0x82122308588c38308130,0x8316048c582180608605,0xa3860c40882160614481,0x858082410e084058225,0x4058316044009043160e,0x3000a080d04212220844,0xc1c11222230c304418,0x1009070e006040315108,0x44830c243020c0440302,0x100421483000c1c44223,0x111090c45008c3440309,0xd001c34400110d100028,0x209a3085411400120c0,0x2030608402820a04540,0x809004031400120c890,0x21510130c50004431007,0x8305420440100c5400,0xc3038400110c24402150,0xc60403038418000c240,0x844000c6030243054010,0x540020ca3090c403021,0x100908401c211100c061,0x84018240a1100c40302,0x2090c1009029040402c0,0xc31009420c0064543150,0xc401821900180c24328],#[0x32380081e020c3021009,0x782081e082110448401c,0x62307105c10782084c10,0xa0c5c407830a088c2080,0x83100708401834208441,0x8608c5c315130800410,0x2180c8342104c4021513,0x20806081c4421104405c,0x7048c201c18401044408,0xa0414481210c1c840c30,0x724110c1c8c04307010,0xc1d151031144070c1c1,0x1081c20183000112524,0x8201820711081c04207,0x80c1c244040c1c20210,0x441c2130108484021507,0x20806230c0c842232108,0x50708544c21123088c04,0x20711084c11507084c11,0x11007080c8420704601c,0x4c101040411713010c04,0x30182110484442121308,0x42801040481c3022308,0x83011042090c608c2151,0x4038105120484311000,0xc45100031106090c050,0x1010012080c1c2104506,0x21206080854003030909,0xc240c1831509060c0c18,0x110c49008c38321000,0x2150241001054404c321,0x20854304824010100b00],#[0x3001108404c21500083,0x81500403001808240c3,0xc243100c08600021809,0x70c40301830215000c30,0x3100c08410824312100,0x89004044022800c42050,0x5400d105811121070c20,0xc32240100d008a003102,0x40102824240100818201,0x30122100e0c1032280,0x6084440183241008220e,0x45c2430e160c5c442170,0x6220c205c403210e088,0x8908421110160c58111,0x5811121240c29002160f,0x586085810d2543401014,0x20108881402208445822,0x4084c10608220c884022,0xe00108040e004030a2,0x1524100c0c5840312221,0x22004031810160c36002,0x40582100408402801008,0x305100858402041008,0xc40490031213084209,0x31203130d002c203124,0x848401c306080900484,0x31210070c20844031817,0xe10085c1121308488884,0x49418404210808485c20,0x100c60405c31509100c4,0x4020422100c884020117,0x61108484421110160c14],#[0x70c604421104544421,0x44824012084c48443121,0x4018120c5]]
set_option maxRecDepth 16000 in
def g237H7 := limbs80 #[#[0x8a30000210020084e9,0x51840088410000300400,0x400094012048000401,0x4010002000022081c1,0x8824000000006100081,0x400100002808008800,0x4300d4108466204c2,0x80010803100030a420,0x8c1008811800360401,0x1000031802100021,0x89200800020c0608560,0x18c040840348180088e2,0x10400280203843500021,0x38000088611080350c02,0x880321d211000100002,0x18004018020888b30404,0x10002101000050208420,0x1401088201082800d20,0x3820000200016021820,0x9004100600000508000,0x28440380273840000401,0x1c81000430896010443,0x800000031902101824,0x4230946000c0101000,0x28420000420254100420,0x10001504200840110483,0x2008011800400010044f,0x10420090801800100c45,0x1080023000048004,0x100a00040300021,0x5900c56086c00002844e,0x5233000000c0827c1b],#[0x1b2800000003a0000000,0x34,0xf8052db0b33121764b3c,0x2d8937a054784ab,0x4bd84e7830b4042e000,0x181bcf8302422c722,0x602cc000000000000000,0x0,0x4248143811f3a0660000,0xc6620000038392e03,0x77e000038c4eab27d00,0x100bc09c77698f14,0xe640f6c0470000068163,0x6043,0x99600000000000000000,0x1c067c000030,0xe25a800000,0x923740000,0xb006c00000000,0x19b3828f64094c23c400,0x93d8d0602e63604,0xfc19d000000000128130,0xd5018d00000e08432415,0x3585e00000502aff02,0x0,0x8975000000,0x5e01f40000689a400000,0xf03e,0xd169e11c9000,0x0,0x8044c0000241ff800000,0xb6a041a],#[0xc339bc821c00000000,0x384000014485c0000000,0x32c700000000020da320,0x18287512abe81505082e,0xf01c000000ccb3,0x4c802120000000000000,0x7000000000000001c0,0xd450000000000000006,0x381890000000003,0xa13036833,0x201138000000000000,0x83097074a00,0x1813de0266000000,0x200002c9a68000000000,0x803880000343c,0x67c00000000000000000,0x100bb80000a1,0x0,0xb81fa000034cb41803d,0x9051c203e800000000,0x3ac4119605c80000000,0x39800001ec2d0911e01,0x1016a00000000039009d,0x4000000000000002c0f5,0x7023a0000041073016,0x405e400,0x0,0x3c07c800008938c00000,0x603f9f23dc0000,0x280ff803f2000,0x0,0xa05cc000000000000000],#[0x1,0x0,0x21e00000000050283000,0x803c800000000090,0x0,0x802c400000000048aa2,0x9fd41f60080800000000,0x10900000000004182e02,0x6a,0x1403e0,0x70000000000000005494,0x3c07,0x4d12039b10854464f000,0x38,0x18086c,0x2404a80000000000000,0x42800000000000000000,0x224140f8000000000128,0xa4a98d9d80000c07f16,0xa000000000780af00001,0x2f4093c0000000009025,0x3d00033000af68319841,0xc07b5c19f48943e6,0x8410a000000000000000,0x81028c004a8052,0x0,0x93800000000000000000,0x885228,0x0,0x6818d00000000005014,0x5120c620160c9a8000,0x828b0000140b4000],#[0xe51b8000000001ac2600,0x2492d800000000000001,0x184a780000405420000,0xaba42188000000000000,0x1011c681150000144,0x0,0x100d100000,0x20dda000000000,0x0,0x0,0x409a0000000005120d0,0x1a00000000005893f,0x10260000000000,0x1ec23000ac800,0x24ac265200000000000,0x40c3400007,0x148d600000,0xed80000f169824588000,0x81ac85550608c919,0x701f700000000000,0x800002303a0083e00000,0x1e0a0,0x3e000000000060246000,0x602c3000002e,0x68d74c08400000000000,0x101e1c83b200000,0x1090800000000000000,0x266147008e000,0x388530835d00,0x1ce1000000,0x70000020274000000000,0x524dee4ac80000589a],#[0x1823600000000,0x96300001a0860000000,0x341c74,0x120e200000,0xb3800000000000000000,0x2584000038c,0x409ae70332000000,0x24898183b00000000000,0x0,0x0,0x8940000000000000000,0xf980049f30878339d8,0x140328000000000,0x926a0000,0x7b000000407c702bc000,0x8268df290e0f00fce0,0x4056000ed545a5304397,0x20000000003c04b00000,0x265160813,0x16132000000000000,0xe073e00000000000,0x583c7f25020000000000,0x7c0011a030200003c0bc,0x4b000000000000000c1d,0x1c45cc41,0x0,0xf07fa00000,0xc03be0000,0x101e900000000,0x0,0xc0fa5041408391901640,0xe0000000000000000000],#[0x5c8ced029,0x1c24079801b900000000,0x1089b0000000,0x24c9cedcf484a590160,0x0,0xde00000288e781228000,0x84205c7d182,0x2046c000000,0x0,0x0,0x5026a00000000,0x18530326000000000000,0xca494c,0x800001abdb0000000000,0x6bd0448000000001409a,0x993ab842,0x300c0000302130000000,0x290340000000001c,0x100530000000000,0x111bba81ef0000,0x0,0x2ada0b04859d8000000,0x307e4000000000000000,0x4468000002400d50bff,0x4000001044bf88928000,0x603aa0000000001a0,0xb072fd28c4000000,0x38098300420000000000,0x1a04180000,0x1b9a0a100000ec954000,0x93e800000000140e51c1,0x412f0c41f40],#[0x360d600000,0x2c24,0x2088e0000000000000,0x9cf1502000000000000,0x404d000000000000053a,0x2086f,0x8a68015807be90530000,0x25600000000021187c12,0xa1,0x501740,0xd0000000000000000000,0x5a00000604c04de15844,0x112ec20c53585fe03,0x15d000b400000418180,0x810b000007,0x1017500000000000000,0x0,0x84300000206000000000,0x54cd62991c0256c05191,0x280ae0000020112,0x2073a0000,0xd8c00000000000000000,0x438000031961842fbc0,0x10945691ebb058f0,0x80094009119392d00000,0x36481800006040,0x208e5909cd000,0x1357c0c62a07fe11e800,0x730e5a41b481d1800003,0xf049ae8f7640f8988b0,0x306360000104040000,0x14074800],#[0x2fa0000000000000000,0x1480cad0495,0x66826300000000000000,0x8ce02072410800000409,0x1448000000000000001d,0x814b8000000000000024,0x1c022d826200000a09f8,0x26901c52347f07916280,0xb15642f70330042ace09,0x10340000600700000040,0xc,0x0,0x0,0xc268000001b8e000,0x74dc499902044113400,0x502860000308d4800002,0xc4b390b3f,0xd6000000000288ae8000,0x1d8725a3a10540000381,0x9277e00d400000000048,0xd01460000380162,0xd0000000000000000000,0x3ffa09ff84a2e0289e4e,0xe08258026c01,0x898000000001808b00,0xc0504006600001a027c,0x1000e7f05c34843,0x1dc00000000000000000,0x7e1c86b00000a7430c0,0x4,0x4061248d2e80ec00000,0x28000000000000000000],#[0x3c1df081be753,0x1a4a1c00000000000,0x0,0x0,0x150180000,0x8076bc12e800,0xa0551014a00,0x1a05c400000,0xcc1400000,0x0,0x0,0x0,0x200340000000001601bc,0x301f100000d0357e4a4,0x41d080000202b0000,0x0,0x503d7000000,0x91352,0x0,0x6100000285a200000000,0x904b0000010,0xbac0000000000,0x541401cf006f80000,0x3d0000000000c05e0000,0x601760000180a2883,0x1bf0000120e1c000000,0x1bb5407f900c4800000,0x0,0x10423e2594000,0x0,0x419180000a20d4000000,0x203bb143f9e0bb9],#[0x1043b107f60000,0x0,0x2820a1812a0000000,0xa045c000000000b00440,0x24d7e04a7000008209e,0x4c20e900000000000000,0x11d1c02,0x529c0000000000000000,0xb035c0000000000a05fa,0x209ec80000,0x8f9085e0000000000000,0x1a06e00000141,0x8332000000108cc12e00,0x946a000034894e,0x204240000,0xd582fb0000180388000,0x603eec1,0xc0c5800009010c421f00,0xc00000000000000810d7,0x311f800001f002,0x9ec0000640dc00000000,0xd080000182560000084,0x14,0x320e0640d9e810a4062c,0x88cc382ac8436,0x58337000,0x3819600,0x8214b8024400002bbb90,0x0,0x3485c8000,0x8f5000000000390f9800,0x8004000008236541aa14],#[0x121580000000005,0xb02c0000000000,0x2079e00000000,0x6427c00,0x40fe0000000000000000,0xa00a1e4654,0xa0a3000000000,0x43800000000,0x81800000000000000000,0x1e,0x0,0xce000000000000000000,0x304,0x32603d000000000000,0x1e832c0000000009,0x0,0xa2000000000001600000,0x80d7f8169820,0x0,0x80000000000000000000,0xf2168000034137,0x60000008215e00000000,0x140,0x0,0x180d480000804ca00000,0x0,0x1b9092b0000000000000,0x40ebb81d0820b5e0,0xb093e485eb03d9107a40,0x0,0x0,0x5ec000014033c205c000],#[0x801c0000060,0x636d800000412bca03a0,0xa000000015ec01f88299,0x1c0d540000303f,0x0,0x0,0xe830f000000000000000,0xb982fc1036b664e8048f,0x7960236301d528201015,0x50f89133000004822b08,0xc12c1848855,0x81b7800000000040f54,0x7c000000000a41aa0000,0x2809700000a04,0x384a1000000000000,0x6eee80000390ee000000,0xe436000000000000000,0x2884e000000000,0x3412a8134e000,0x182a8000000000000,0x1864f941b1000000,0xa036c000000000,0x1c05a000000000,0x2c200000000000000000,0x14a0000080d46c14940,0xd05ff88df400001,0x79bbd0000000003010e,0xbef03bd000018c294000,0x1eee0094e680241,0x446380,0x0,0x2015a28030000000000],#[0x6928000000000,0xcb4c0000000000000000,0xe09e4002380000000002,0x416b0a04884368,0x649c90000,0x1e240b19c04050aaa000,0x61120000000007017b02,0x241f5800008,0x180696a4e2b010b,0x604a581978000,0x1e000000000000000000,0x7217600000000070,0x0,0xcaa05800001c82200000,0x549c30000000001010,0x2880000000000000000,0xc8889029a001b200000c,0x510f31005d0000000000,0x2c0000481f49078da01b,0xc400000000070627008,0x54de0ece03d4a0837a8,0x1d5601b4a01fb8,0x5c0944c2018000070796,0x19a0a30000000000611b,0x380c980000504,0x93c0e6888cbea32c00,0x3400c000000000082596,0x1c67fc000068295,0xd00c164d9400000000,0x3216483e000000000000,0x2464ee03b4000008,0x603db00000000011c960],#[0x806b40000,0x0,0x10780000001a4a083400,0x6055bc0c76c,0x184d30000000000e6624,0x29023001e5000000000,0x3ff48580000000000000,0x6eb180572240900aa0c,0x7214ac0e5603d3106778,0x780dab0053e00e5d20b0,0xb800003085b68329f008,0x4dc063df418600000346,0xc07a0892ac83de12,0x0,0x40000000000000000000,0x160850421fa034,0x32200001e02f80000000,0x10,0x22c0000000000,0x4844e3255ac01904041,0x725827c00000407e8000,0x344,0x882930405a02d760a980,0x1,0x0,0x382a700000000,0x0,0x200c500000000000,0x3119480000005fc,0xc8cf00000000000000,0x0,0x8023400000000000],#[0x900a600001583e4233a0,0xc000012a6400000082e8,0xf100001a05bc00007029,0x5055e000000000080,0xa05b800000000000,0x821f3881e604d28,0x20000000001044780000,0x36000000000000002c4a,0x180,0x811cf0870405c460fd00,0x2,0x3884c00000b034c0000,0x0,0x1c8cd403950000000,0x40281000000,0x289945299200000,0x0,0x38de8cf9d1a580000000,0x201bf4832430,0x7414800002c08a101470,0x1c0e200000,0x1cc5b8000,0x0,0x0,0xc05a0000080b7400000,0x9070400002c0a4,0x102b50000000000000,0x0,0x1106400000000000,0x0,0x449f401ce940ba0000,0x38c00000000000000000],#[0x40,0x1039e732c80,0xa06da01f18000080090,0x0,0x17600000000002051000,0x2410b0127fa6,0xc9099c0c1000000,0x763f5a0b30000000000,0x59000000000000000000,0x27400001c0be000004aa,0xe06ea00000dddfb8,0xb4360c86f988c10,0x35232400001442740000,0x2e800001076228237420,0xe880000000004ad2389,0x8896e83a900001c10638,0x781b600000307dc00003,0x110501104a3241d40cd,0x8a000000000000000000,0xd640000738f98015220,0x8111120910000000001e,0x4bae2c4669,0x5a00001405c000000000,0xea47d9c7600000a08,0x1242400b7c0a1181aa00,0xa01ed9c76800004,0x60120000038cc6783df,0x92000000000240178000,0x701,0x645f8000000,0x80000104520000000000,0x69834d0000000000c082],#[0x201310000000000485,0x18752007860b20000000,0x1b400000e011600003c,0x60224123287465c00003,0x4839ca03993233,0x14db6e24218207a000,0x268c00006b150406d200,0xe777a8,0x3c20b8000000000,0x2417c800000000,0x0,0x1e46a000000000000,0xa116e21116817e800000,0x5300bcc0b2bc05800000,0x246c0000000000380f,0x1005940000000,0x2484700,0x3899d00000204d800000,0x0,0x6082b0000000000000,0xb000cc0ea000,0x81e48000000000000000,0xa8d6f80000f21d600001,0x1a05f,0x1c80000a12c8000,0x7758408800000000000,0x808f00000a24cb4,0x1225ec000000000202ec,0x48000000000000000000,0x43e00002089a80000102,0x5440000140198000010,0x40036249db4858c034ae],#[0xf20b3464d8000000000,0x241ab0000,0xec505aa000000000000,0x29,0x0,0x78000000000000000000,0x82e0503b3f2402409,0x0,0x0,0x782910000000000,0x0,0x0,0x3e479800000000000,0x2008c405ae02ae000000,0x200f38026900000,0x7c0000340e0000000000,0x2760000000001025e961,0x1728200a000005b09b70,0x801fc0000580f08,0x447ad2013bc0b380000,0x4d9019a0000000000000,0x23,0x101f080,0x521e7000000000105f50,0x5b2bcfc0222000000000,0x600810a7d04c9,0xf2800000000120bd000,0x110a00000000002d,0x0,0x0,0x78c00006836090484000,0x11ace00d76029a80],#[0x601e29079a0,0xb4126,0x20000000000080a10000,0x504,0x35032f004b00,0x607140000000000,0x10000000000813680000,0xc02b500afb401d4234,0x50e0000,0x835b000013276c000000,0x480c7000000000000005,0xf80000002a4000000000,0xb3000000000000000818,0x1b9c206ef0148e103981,0x16f8000000000000008,0x3801500000a0854,0x3488580000000000000,0x3c000004909000000000,0x44c548cb7a3385054bce,0xc0817c06131188b128f2,0x299c65327,0x140ba40000000000000,0x1b094380b2703f3000,0x4078a0eb000000000000,0xc01a00000f,0x0,0x0,0x0,0xf60da0000148c580,0xa412aa44cb08e78,0x80000000489a0210d0de,0x9ce808f000006908ae46],#[0x4b6102710000000002c1,0x0,0x8000000000971d600000,0xd400000000000000e093,0x66400001811800000e0f,0x8190000000000231cd22,0xa0e2c00000000000001c,0x20000040650000000000,0xe80000000005a999c12f,0x300e4d06,0x0,0x0,0x14e83e401a9099f,0x53a1,0x4168800,0xb9d30000000001805580,0x1c8de400007,0xa2801f71330000000000,0x2c87,0x1e0c5400,0x2022370456000000,0xd101b980dee23b000000,0x20000068085f07a04034,0x201bd8000000000802,0x3815df42040000000,0x3c100c392e000000,0x180b34d1872813e2000e,0x126500000000000d082,0xc492c000000000000,0x5029e00,0x34002000000000000000,0x904dc0000000000832a],#[0x101c0000088ff0000,0xacf740aa000000000000,0x833f0000000000000009,0x30327000000000000007,0x10aff00000,0x831e2026720afc000,0x5512800e000000000000,0x4fd5,0x1e030c,0xd436a0000,0x0,0xb03a600,0x823c8000021abb000000,0x0,0x1c04040000000008055,0x0,0x5a400000817b8000000,0x1e0773584b6911fa,0x0,0x40ac400000000,0x0,0xc036000000000000,0x7800f00000847c6c8d60,0xfb810700000000020995,0x5000004004a2252c043,0x81,0x5945e000000,0x6245400000,0xc4000000000000000000,0x1d08,0xce000a5889867089200,0x4],#[0x4193d00000,0x9a60a180000000000000,0x812,0x1820000251bfc230f00,0x62505a06be81a3b02d74,0x6611fc048b905680000,0x0,0x31ca4135886cc0000000,0x10,0x5b160f0488ff8,0x40000000000c03200000,0x638ef000012027b821,0xae000000040ca0bc400,0x48af00000a0062000010,0x3,0x0,0x2db08720000000000000,0xa4d01bf8000000000e0,0x4042e000016,0x28dc1248,0x1a0072020c800000000,0x2815e98440000,0x5037100,0x7020600002c1a4f91ce0,0x2c1c794862,0x1603d800000000,0x0,0x29d0000000000000000,0x3c85e1,0x5b843000000000000000,0xc2a83430000000000801,0x890b842580819a428940],#[0x808100000802ab22a780,0x40000000000000000002,0x90ab00001e43b,0x2c0648000000000000,0x14026000001408600,0x0,0x4000000000000001448a,0x1080,0x12090c000079875000,0x3c934c909200,0x0,0x90000000000000050357,0xdc000000000000003807,0x1cb00000000000155f80,0x80920051000000000028,0x12260800003,0xc00000000006111dc473,0x119d1065000000813,0x1e467000,0x0,0xe00c5027c4,0x503640000,0x830000000000c6658000,0x6459013c0140d60b7b2,0x419880000000014,0x8ec368000000000c3584,0xe41a,0x3700053a502998422000,0x8142d01a804,0x6081e0000000000919e0,0x0,0x51000000000000000000],#[0x7215c0000288b0390,0x2c4000000,0x20809e65a501d10,0x0,0x0,0x0,0x73b6f263e8000000,0x0,0x822b40000,0x5832ec0530000,0x281ff000000000000,0x51d280000000000,0x0,0x4b884380000000000000,0x602,0x1800df01c9d208600,0x504c1e0985011d800000,0x34000000000000000,0x3d206200000000000000,0x27a20468000000000702,0x5f0000033,0x8000000000e091c00000,0xd8000000000442ebd958,0x408c6c16,0xd28c800,0x1a02040,0x892900001c0b64,0x823f000000000,0x32292000,0x3525200,0x2c4a300000000000,0x4daab00d600000],#[0xcedc00000000000000,0x28200003c84880000000,0x42c0000000000598b120,0x503860000000000a056b,0x1605f740f24207a,0x48c13540000000000000,0xd5c00e4000010015402,0x9230000000000070,0xa2424000000000000000,0xf6893d107ec00002c1c4,0xccc827a000000000300e,0x20f503b8e86ba0000208,0x503b503da00000206f0c,0x61356000016c3a3,0x5a150000000000,0x0,0x10225591711049800,0xc811f185cba80e000000,0x220f38610290304907df,0x1841ac000000000b024,0x0,0x87a80d2c00000000000,0x80362000021033d8063a,0x206f64c3f41054,0xf07da0000004930000,0x18600000000000000000,0xb9d2103d744140000028,0x6c8cfa08820000000007,0x1005c00000,0xa9270000000000000,0x7135020a6c00,0xd857500a86015a000000],#[0x601d0607f6,0x151c011274b05de0000,0x0,0x57c0000000000000000,0xc420c0,0x17275000000000000000,0x2a000000000081ec0000,0x2a600000000000000613,0x1843980000602b363,0x8c8e0802e0,0xc0dd8c09e80000,0x8a6006400002647f8000,0x43236e04000000799,0x3059f68908000000,0xb02744064301f38,0x1004a,0x60900000,0x0,0x0,0xc00007a33f0000000000,0xdc1627c1dad5246c4f5,0xd5400005819c00000328,0x1d61199a0270604efe4,0x18311000014,0x60700,0x460000000004819b0000,0x398b0612bb103,0x2720000000001820800,0x2013a8033cc,0xc094dc07300000,0x4b00001e069c00000000,0x3ee0232000000000584],#[0xb09700001726eb40cf29,0x1,0xa818c0000,0x0,0x93d00000061740000000,0xc0b0a008a00000000038,0xc0000103e40000000001,0xa8000000000000002002,0x281f42209470785208,0x9b00000000000000000,0x4065c000043205803280,0x38254f06f1,0x1c0d040000000000000,0x100bf80000000,0x0,0xb05ea44f6d0035800000,0xb045c80e0c000000000,0x3300001401f800000000,0x2e600000000000000203,0xb038e00000000040,0x62e0000000000,0x38000000000000000000,0x707ee00001004,0x43080d068b0063800,0x490200000000000,0x3c1f6382ec3009e00000,0x180000000000000100d7,0x4099cb33f1403,0x0,0x2908380000d93b80,0x0,0x0],#[0x4660000000005018f000,0x68c00000000000000a9,0x60d4c0000000001,0x3044000000000000000,0x3000000000000000000,0xb075b40a0380b3702,0x4034800000000000,0x900f000002a5130,0x12499c0000,0x2c0c,0xcb580000000000000000,0x401dc03ea00000e0bc84,0x80000000000000000001,0x7c00003a1e8102a20a04,0x601,0xb500000103670000000,0x62686921380000000016,0xd03ec,0xc83f000000000,0x0,0xc1e20000000,0xa0593486fc0000208c70,0xc0000000000000000000,0x721840000000006038,0x2e700000000000000000,0x81e14073200000000078,0xe916600000e048000004,0xd8411f00000000010067,0x80078a0c18c84,0x520f80000000,0xc0e48000000000ec2500,0x380b6000005074ec8389],#[0xbdc81d80000000000000,0x11800000800d00000408,0x7918d0000160,0x25f8c84ca49c44045a0,0x600000000062997e0015,0x21f6803b,0x75c00000000000000000,0x2c1958000040,0x2ce0,0x0,0x0,0x15700000000000000000,0x911b0000000000000059,0x7009a000000000000005,0x0,0x4400600000000,0x85c0000000001e239c00,0x1d,0x5230800000,0x705700000,0xc800000000000000000,0x10240000000000000061,0x809a000000000000000c,0x1,0x281c20000,0x4000002c09e50385000,0x600bab0,0x146f6610040000000000,0x1c015800000c25a,0x381db0000,0x25281272000000000000,0x88108000000],#[0x808840000000000,0x3002e60fc40000,0x0,0x0,0x7825a00000000000,0xff800000000120d38,0xc4000000000000000000,0x3902200000604be049,0x3019a0000000,0x281dc80000000000,0x1a403800004804200000,0x1643dd4172502ed0000,0x140620000000000000,0x1e075000000005c00,0x4020de480800000,0x8000008e888000000000,0x15024f825,0x454800,0xf08a0e4982103780,0x800000000000000119e8,0xd80000e02186072380dd,0x90290b5000016004ecc9,0xe080000521010abbf94,0x30234c03680,0x50016524c400000,0x30059000000000,0x400003900f00000000,0xcb4000000000c46afc0,0x1c1af0000000001a,0x60000000005339d00000,0xfd60db554a600000204b,0xe03],#[0x2e46e0000000,0x48af011e000000,0x8060e000000000381f5,0x412f40000000000000,0x60669243800000000,0x386404fb207cc000000,0x32aaa000000000000005,0xd0000000000083c80000,0xa780000000000000080b,0x101,0x0,0x80000000000000000000,0x2000000834890822686c,0x1891a00000000304c4,0x1095ef41fe00,0x0,0x800001411980000c00b6,0x822358000000000e065,0x44400000000000000a05,0x380d830,0x1008000086f80240,0xb0000000000000000000,0x10000000003c044b096,0x1b7e61100000000006a1,0x48,0x803180000000000,0x0,0x96183520000000000000,0x5828a000014454fc8,0xc15d190f830482000000,0x380ad9117f7331c00000,0x4008cc023b4100],#[0x4a0912d3f7424000,0x2d0000000000b046000,0x201b800000000004,0x1600314c3880000003f6,0xd600000c21d000000000,0x40baa80b700000c04,0x42b8000780000392b600,0x111d00000310b7000005,0x200001e0f14000000000,0x2809c681a,0x426901e6486bc0000000,0x90120000022474000068,0x7,0x58407000000000049ed,0x4b09e0000000000000,0x17280000063d60000000,0xe0d638,0x0,0x1805e88026000000000,0x583ab61548000,0x0,0xc0674000000000000000,0x3167b,0x0,0x4c200000000000000000,0x77800000000000000d2,0x61ce01b0e8c007,0x300000000000000118bd,0x1a04a381485818,0xb0826000000000000,0x927e0000160050000000,0xa00e8885f000005],#[0x9d9952a015904b480000,0x2092,0x40221000000000000,0xe0ddc0,0x341f0781040000000000,0xf3c1dd00000c084f8054,0x10f0000000000210,0x119652134000,0x406980,0x60000000006000300000,0x6e0000000003897c9421,0x167c09908498382f3207,0x83a00000106f8000092,0x289d3c04348,0x20215dba21,0x3f006f9ea2d800000000,0x801500000410,0x70799c856f01cb00,0x302e3000000000000000,0x1a49621d06,0x1f1996a0000000000000,0x4aa0500001001db40,0x1923e000002113c0,0x18077800000000000000,0x1907000000000000000,0x13000000000000000000,0x204ad7838dd044901,0xe0270000020144300200,0x1,0x4e000000000000000000,0x2d200000000000000902,0xc0],#[0x84056000000000000000,0xa0000164ac2647b00000,0xd27640000300a,0xe330e000004062000,0x7a1074000000000000,0x302b90000000003cc08a,0xe10cc0000,0x40660000,0x0,0x580eb00000000000,0x5485b80000b07a3c48ec,0x2c000000000f01ba60f9,0x81eb0000062256409,0x4b8000000000607ba00,0x225dc000000000000000,0x40000000000000000000,0x40f73005c80000103a,0x0,0x1841c400000000000,0x2405fba1580,0xc000000000141da00000,0x39fc812e01e50814,0x172545bbaa7e80000000,0x307e0ce85f0877a9,0x682b6000000000201a00,0x8190660000080aa80000,0xc0191d20000000003c08,0x205ab271c42ae2458525,0xc47b9987f1214f802dd8,0x40000702460000000003,0x181e06c347b0766e0aa,0xd0cc0348000000000000],#[0xd24f80a,0x403080000000000,0x0,0x3411a800000000,0x20b69516c80000000,0x408a00dbb98468000000,0x5,0xac06c800000000000000,0x6038,0xd400000000000000000,0x940ee0000341c820,0x1c0c9400000,0x8000024372000000000,0xc80603,0x7f00000b00240000000,0x94cdb804d00000000024,0x780580000000000,0x0,0x0,0x1118000000000a054800,0x204388208e000016,0x60009f4221a891e00000,0x100654000000000b46c,0x0,0x2142404dc00000000000,0x142e060214db00c2,0xe4039a80338000000000,0x72000000000000004aa4,0x1c85db4159082,0x88a900,0xf9200000000000000000,0x823d40dc],#[0x0,0x409d800,0x9883f821d00001c4eac0,0x208ab00001c1090,0xe8000000000000000000,0x5fc00000000000000a0d,0x524182bb020e40224a2,0x180040000000001a,0xf8032c000038beb00000,0xa0000000000000000436,0x1f60000200c380000406,0x4116000000000082cb99,0x1c108000004a33bd,0x3c20b00000]]
set_option maxRecDepth 16000 in
def g237D8 := limbs80 #[#[0xd58420af99210af59210,0x98c20b758c20bd98420b,0x8430af99020af59020b7,0x830bb58830bd98430bd5,0x10bf58c10bf58810bb98,0xfec8110fe08110bf594,0xfe50110fe8c110fe4c11,0xe94110fe54110fe90110,0x58d10bfd8910bf58910f,0x9510bf59510bfd8d10bf,0x210fe4c210fec8210bfd,0x10bf58a10bf58610fe54,0xbf59610bf59210bf58e,0xbf59020bf58c20bf5842,0xfd8520fe8c120fe4c120,0xd9120bfd8d20bf58d20b,0x8a20bf58620fe4c220bf,0x620bf59220bf58e20bf5,0x30bf58830bf58430bf59,0xf7cc930f74c930bfd85,0xbf58a30bf58630bfd893,0xf58b30bf58730bf58e30,0x54c10ffcc810ff4c810b,0x8110ff48110ff94c10ff,0x110ffcc110ff4c110ffc,0x10ff0c910ffd0110ff50,0xffcc910ff8c910ff4c9,0xff90910ff50910ff1091,0xf58910ff94910ff54910,0x94d10ff54d10ff98910f,0xc610ff98d10ff58d10ff,0xa10ff50610ffcc610ff4],#[0x10ff50e10ffcca10ff4c,0xff94e10ff54e10ff90e,0xff50c20ffcc420ff4c42,0xfcc120ff4c120ff90c20,0x8c520ff4c520ff0c520f,0x520ff50520ffcc520ff,0xd20ff98520ff58520ff9,0x20ff58d20ff90d20ff50,0xffcc620ff4c620ff98d,0xff50e20ffcca20ff4ca2,0xf94e20ff54e20ff90e20,0x18530ff8c530ff4c530f,0x8530ff98530ff58530ff,0x930ff8c930ff4c930ffd,0x30ff98930ff58930ff18,0x8f036812c044000ffd89,0x5c028011e07e03681620,0x24a11788503c81c20cc8,0xcac6042e015b8a544d8,0xe4051f18f0473036f1a3,0x936095e48d239110884,0x9a5a42c11564a7c51c28,0x5399dccaa63330897bcb,0xed87513979c50dd66c93,0x42a20e50127e73df1e38,0x52a292f47c233d14c876,0x9523a8793ce9c54ce260,0x256b2b2257caad1516a6,0x8d635b125840bf05e02e,0x6edb24d5b695b4259a4c,0xee275239d1c7ae1b6f23,0xc009f96f9b7aebcede16],#[0x113e887432614f054815,0x248ee4331e98d5c6262c,0x253629924bee58929b93,0x7fd35a93145a9fccf427,0xc85619af156aeacd536a,0x60800a0a5c01626259ca,0x82006440400b1410b9,0x8080032c5052c080141,0xc988002022c2160400a,0x3262970200199263172c,0x4988080032c5052e00b0,0x2e199005c801263032e0,0x2810058a0804b140c199,0x3151232658406880232c,0xcb0a880932c2013250b1,0x2658a0a889960d101325,0x1232c283440499614b83,0x664b9610202465840a10,0x898c4c4170c1992e5840,0x26584125cb065c190005,0x816262830104b9314403,0x60c4972c2032c4c32e00,0xa0840b02005050658a0,0x2e4c40600ba326283180,0xa32e4c40684b9310323,0x318194265c4028cb9310,0xc4070899610b830040b1,0x261970040b13141862e4,0x213065830624b9610196,0xa002020640b0c5cb0326,0xc6205c19310100065c98,0x26243265830004197204],#[0xb0a5c800065898c1a197,0x6381245c19314202220c,0x2f0519310903048cbc12,0x2a3325c330141a3325c6,0x61e1a326584868d1132c,0x22128cb0a42122002519,0x161a326584868cb13121,0x54505186264882c8cb93,0xd18e19197104c5044a2a,0xc416485c64b15106824,0x82e325461a2c3284c747,0x99868c9972c323861898,0x1118826584868d116262,0x4070922246589248c996,0x840b11242448cb0e602c,0x1ca92488919619222465,0x4108cb0a462244620196,0xe097263c346585131622,0x824c7825d19310903048,0x54a120a3263158a112a3,0xcb0a602c406911972c44,0x10883028cb141a2242e8,0x5080d2a380508028cb14,0xc9971e2a5090119418ac,0x160a1268cb8a420a1008,0x485011a10e597268cb14,0xc90e8cb14100918a9622,0x5098c9524588861400e8,0x6262c34658989152c346,0x5193208a32c4c44620b9,0x960a1464c62b142414a8,0x1425d193150a32e4c48a],#[0x9196148c402911c22c39,0x149414684197263c4490,0x482950a326441425d193,0xcb11152c1428c98c5628,0x90ba32c2980b101a4465,0xb112424446021000cd88,0x488a242000cb10048454,0xb0a28424068801620410,0x122214221961d222210c,0x2e4c192901a2005880c4,0x1000c9971c1108284900,0xc510841802640b8e410c,0x41088864cb8c84b90864,0x84017064c80c]]
set_option maxRecDepth 16000 in
def g237H8 := limbs80 #[#[0x4d19804601800b0c014b,0x1822100891610411001,0x3401800d320c38110,0x824024100408a5010a0,0x10003812800000a51400,0x7010860300000618b01,0x13c41810d90001c4080,0x20c30810403800810010,0x2031d805408c0830821c,0x5f0000430000092c12c0,0x10031810056441011460,0xc204534304708120200,0x400040030415050c4140,0x309568218ca480030430,0x8131a04348090204000,0xc00970450800480453c0,0x10403820042c55449401,0x2570c26053c504064a09,0x82080140240313202004,0x10c91800c438090108b0,0xa45600adb50d0c20830c,0x4601d7801db002746359,0x658b8023490062440862,0xd0400038064d70004800,0x85500200385149505,0x11475c80480001c64602,0x4284024c3601c202024,0x31338cbd5da000018067,0x40b8e08480000d00b38c,0x60000000090000000002,0xe2c603,0xc2f60],#[0x30b10000,0x136700000a0c640,0xb1c000000001897a0000,0x46cc0000c00018002b0,0x52f56ad15c743a32883a,0x8ac75014cc128c050289,0x20046105e8000000000,0x14710e097f092d000,0x3a1c0000b034800000,0x21e0000000000000,0x2c280000000,0xc84439516bc00000000,0x1c0719029c000020,0xdf000029587407180000,0x58370000342579184890,0x5ac44d7099001e54015b,0xa8c8051e0aa40000025,0x8084725b9805abc1b16,0x5400001821641230000,0x101b0100f28,0x150000090482d0290000,0x75a74000000000000029,0x262034f50588042d8e89,0xd142d8272003b100,0xdad01ef85f4000072024,0x1f2c83f900704587902,0x900bc0000b,0x8f4406d0821b00000000,0xfc1bb00003416d108304,0x58400008048a04208288,0xb07e285d700000000032,0x86626ad80a07211c0000],#[0x804f00002c58f10538c1,0x40b7f4265e0545,0x7fec2ac000000000000,0xee27e70248c914f418ec,0x342ec0000295f,0x2daca6262502a7c09040,0x7f4000060bea91170000,0x80be302ddb0ae4000081,0x125a4c1a8b9718c15a,0x105f80000e081800,0xe8906bb04d4d30500000,0x5508239d04440000d29,0x4106dfc2b6c04b0c281a,0x40432404ad08d1517,0x745a40,0x9fa8159c006086e30000,0x2001f62,0xfcd57900000c35a00000,0x2013400002198140,0xe8000050560526e10a6c,0x1c571a0a95cda6e21,0xe566540000849bc1c600,0x24d2121b4049f009ec22,0x3021c0000000004073b8,0x12280c40000090c90000,0x847df148e54281d05090,0x9008c0000e069ddeb5,0x650100000000050b0400,0xb80000e0838000040aa1,0x9240000f08600000f27,0x850becc007a0b7055fd3,0x80a8800002044d029],#[0xfd164000029969c40ac0,0x8d4c82fe281402796438,0x5197100f4301de819380,0xbc900140000310b991b4,0x1163000020834e4b611e,0xb1bd4000000001,0x40dc0000608b7802b000,0x754c0ac31e80a3140f34,0x2a1e0316c2c330640427,0x74304901c8c034c08cf4,0xb0bf600afb081,0xa02ce82d811680d1d500,0x311d4976fc0000,0x42995016e0000000,0x1c8222082a4022f0170,0x426e7cdd7000,0xd0000040b08369dc0760,0x22f846db01dfa11d101e,0x40000a0ac9c1a1953b04,0xb3000007609985a5f0af,0x916380000809f4000062,0x3dd7a000000000,0x2080e429400b4000,0x48000000000000000000,0x7a59c61310f60a81005,0xe710f90061c011000005,0x242000038ea990096c2e,0xf03900000000038,0xc1400000000101560000,0x810c79de200002c23650,0x9ce210d408000000657e,0x808b408900000f09ef42],#[0x1405501b88c06200003,0x63c0000000000000000,0xb513bc0000000010225b,0x742080000110cc0e8,0x6c009a06b989cc000000,0xa7a41f6000008134f25d,0x4491c4879309e0008440,0xa05d7830f000000000,0x9062340c2b7ae000,0x2859c00000,0xafe91b880a0c0000000,0xd0625014d000011059b,0x82da0043a468849c0000,0x3091046c0000057988,0x101eef066400000000,0x429500000000000,0x456fb054cdde6,0x816b6058400000000000,0x1c42f940ba0c1ccb01b8,0x8ff813c1096e4aabe0a,0xa0405a548600417448b2,0x1408f60c75c11,0x700740000280dde0c180,0x2c1fa0000280b5d00b,0x902fb916211a24000000,0x8118d42750000081e0,0x4a1b0000182450000000,0x382c000001808900001,0x5a40000d22614237000,0x200750,0x50ac40000301e0000,0x40000000028da8000000],#[0x4f4524a40bd340e3d0a7,0x876acc8f900000000014,0x1e0000186f7a004b01aa,0x9984be6558870b9241,0x9a40bb1269c000000002,0x2dc155b0306826d629,0x88c0000b294581d32,0x89c180000108a6029,0xe0226f110c0000204480,0xa7b012700000004750b6,0xc1108c3160000340bfb1,0x1cf0b145e8da079d0979,0x1262808751dc5604c3e0,0x5400000000340d560598,0x6ebc2d102811c230340,0x900670ca7800001410e6,0x117542060181b05f7c17,0x19200000ce218089ec,0x1fbd0210000000000262,0xb167dd29a000000000b2,0x8d0000145a4a025dc26e,0x2915d00002c0,0x9f497ca04424aca00000,0x81c4341100000c91,0x0,0x17b0000080cf00000000,0x40000000000000000020,0x47592966055c0000300a,0x40486096fd0a2d40ae43,0xd61028cc0de5041cc0ea,0x924fb43a100ce339f040,0xa602ff4065c40216512c],#[0x457c82bc000000000e09,0x9c07aa0291b3a7000001,0x73000014003703f540f,0x413c40000d003d4,0x180d00000311600000,0xb207e416300000000000,0x920e,0xc1180000140c60000000,0x81c12e00000000000001,0x3674000000001024f31b,0x3000000000e001b00952,0x2a0e01ac000000001183,0x8c29a000000000000010,0xa2800007495000009474,0x280ffd0570000087,0x3bb01e9065d401980000,0xc0e00000000009040056,0xd4c0a1b0a588028709f1,0x416c0000302f39304e07,0x4522e412b4,0xa1a00725c208e7780000,0xc458d00003c83eb0ad1c,0x25cce00001c213e099,0x4113049c100,0xc185400005098c0000,0xc9c9e197c00000000000,0x82c6c0740000090952,0x51c90042a09ea41cf000,0x1050a220c490cfb,0x12b2440ede819c000,0x40768c133000000,0x7580000b4ac48c480000],#[0x35161c0,0xce0000000008094c0000,0x13b318d814a00000c2,0x30436b16c588375257e,0x4998000080b85c043000,0xd,0x60000014a6b0000286d,0x8000090268018b1036e0,0x106ef0000142e0b040,0x451c250d38496881b600,0xf36184c0000000000000,0x90d1e202c00000000010,0x25a5300001,0x6b64a6200001a57b000,0xf72680000070504e4668,0x43b0000102d4000018c3,0x21638000000000241574,0x241f90000,0xe06124ca842b210a2600,0x8564649414be23d502b5,0x12d3202041d930512c0,0x680000d06b14109c0b5d,0x384389739024f89ffa09,0x3820d00175d27c0,0x4e500002d6fd000020a0,0x6d24ee281e4826000000,0x74b85a2c092e40eb613b,0x107f4c270d96efc03a92,0x749184340fe044ecd42d,0x645248679ceb4f031d49,0xf489b100003407b64077,0x5a312d2000000000933],#[0x1000000e5c0000000000,0xc000002895b10218c47,0x2810f00000c256000010,0x14a8a067075c0000a010,0x206680000c060c418a40,0x2416709a2542e6,0x542842cdd093800,0xb40171b03e180b9d49e8,0x4658c202109ac6705a10,0x2598000000000092cb,0x3cd93802e8000,0x6c1f1d4316c10d000000,0x3340000000000000b024,0xb0aaa82f799773c0b770,0x0,0x2970000345a1a0c6800,0x1825d78d00000d0456,0x30f800008030c0000000,0xa5d90000000006,0x2b800000000000000000,0x80000000021879238330,0xaac0000d9502c04c9065,0x94a409018609a8446f50,0x6d00002c31c00000d615,0x4e24a0407006ad225340,0x2ec6149122502cbc0333,0x2805414770081c195428,0x830034801400001c1b86,0x7f449774a800053049e,0x49cfe707d00000000028,0x941c87f00002dde4d410,0x14ea100003c82123],#[0xc0b24000081bf40000,0x16443a400006097000,0xea85b000000000000002,0x34252035c40096703,0x0,0x99940b78831294064000,0x800003258c0000000014,0x9000000000101bca23d,0x35635f2,0x276a0aa2b23e1101b,0x410000000000000000,0xc1003822939c0a200001,0x51bf00dcb16758148c00,0xc279080000827621103a,0x25e5271dc1c1c465c830,0x2c98a0000000001280f4,0x7280000d0c8841db6058,0xe07dd1e3000001c08309,0xf0908ca80f0c38b6c9c0,0x902c4403170c0f02,0xe4c82e605ff415ff7920,0x661c9a5000000000f75,0x2f0240000000000027fb,0x143649ab802ed2712029,0xfc3148032fc03e50222c,0x10136644f2c015a5b7,0xc091e015d02708408a00,0xcb87ff481a1285801a3,0x10cc42243c03f51b318a,0xb79435401b1030dc3a23,0x5b0925ea00b4849a6202,0x1145dc1d891012e81198],#[0x23a00001c9adb074494b,0x2c271632635252516458,0x2011f0000341030000,0xa0b2219daa0bac423c00,0x141730276097b79dde,0x28ed90700000510d400,0x3c424400000c1a990021,0x97b00000603c8c1a666b,0x20d85c65cf50d2f,0xc0a7c0000000010a5,0x306e6305d38315000000,0x285370000310bf0000,0x682c1e160974000000,0xf0943c1d2000000000,0x402afc873523cc00,0x54c04e00001c0bd91934,0x1807d80a19c18271b,0x282619054000000,0xa08c741b267188000,0xe00da82a4000000,0x0,0x7006c428200,0xa38640a1e443ca8162,0xa1fc2585000,0x404f4000000bbc,0x182e76791690f1000,0x48400000000000,0x28000002c2cae4a54000,0x4000000001828f000001,0x35c4307000030215e006,0xc7a2fc22c00000000000,0x3c00000000031b2c0000],#[0xd6bfa25aae4690000208,0xb036781e28017b,0x59c080000000,0xb032549efa39aa009d0,0x9224457c14f00000000,0xf00f110852c28d00003c,0x346c05800000ca0a208e,0xa4564a5ba00003889150,0x9956aa00000425c00000,0x8913e29c2c05f44704c2,0x644114543e1515a94007,0x608480df00002d051d01,0x6316ba8164a212349fbd,0x50812c2004197b811,0x54a98000000000818440,0x37800c800000000030c0,0xc064a07280000a4,0x4401fb5099f974a0586,0xd2550075686df1213680,0x32069f000000000f0293,0x5bc419e000035003c49,0x1440000000,0x85ea026c0000302a4000,0xc0000030f40000000020,0x75d810ad49964070b081,0x27418268733f2c0f682,0x3f000018259e006a05c3,0xc441b0b4cc18500000c5,0x88425520c8f8a1900002,0x3538149b113d0288a0b,0x900652c142306cfd9d05,0xa5b071cc2adc606809e],#[0x5426c916680000e05e20,0x70f55ada06af4c4014bc,0x20c92c01db7a240000d2,0x8b1a70431100a4f2464,0x89c87671f81ec446d411,0x10000000c5dc03dc0694,0x5b2f49db673fc01d470a,0x7e43c0c986b0c29915b3,0x18df46541a20f5975c03,0x4c1be2204e00a8b44068,0x7f241bd0494c0000320d,0x5264dc266f05970a6a12,0xe83435410dbb4c0505ad,0x3007bc0aa6070a40,0x19d5fb1069342f5651d8,0x56c825100002c22874c,0xf00000000000001c31f2,0x31aa000003012,0xa84870000281ef7435c0,0x43214e1d30af,0x3266c0000543989a5200,0xb420d030200002dcfc,0x88170000000000000000,0xa600002c1800262f,0x1013a000,0xd215c0000607c9830e0,0x11cc4c220221600ec000,0x6c0f5003b9409e000038,0x7ac0106f168c0000e0a2,0xe0ae94e6f433fcc201c0,0x8261f0108d13b380e9,0xc0e6c51cf91f80000000],#[0x94000000000cc4100001,0x572e1642c50d00b,0x77717d422a3061f81c30,0x926c3812300002805,0x14445000000000000000,0x9b0000000003c2e90000,0x2413f802b0000042,0x18f027c8087716330959,0xd611d370d8845704c9da,0x604aa5b876865c020b67,0x90c6c4baa5523409,0x530194409830bcc00000,0x1dc245ac45857064546e,0x7c240000034440904e04,0x3844079703ed11162073,0x870a575f0000010,0xcb804f8c2fc50238c24c,0x1016e4ad10000281,0x7bc04500000000000000,0x403bd884cb71,0x2087c00000,0x82500000000000000000,0x382d5643924a1d497a08,0x3405a0000000000000,0xc2f1045cc000000,0xc1000014068000000000,0x81e40000000000000219,0x1428a00003c15e00000,0x80b8c0000000,0x3305f0000030bfb88390,0x2cfe09fa08f7c56b0406,0x6c20f000000000000034],#[0xacbc2bb249100000f08f,0x206bc000000002823e84,0x3900000c819000000000,0x808ce4a2640,0x4601dd30bb6c273609bc,0x5ce02434087a89ec400,0x9b02040000d078f8eba2,0x19b000028eb300001a5c,0x5ca6fb200100f76489dc,0xaddd0f4731278985304c,0x110c80000d0a9b410440,0x40accc262316b3c2af,0x806f0000014710000000,0xd9c1fc905ddc1453005e,0x7000000f2a86816c454,0xe082e424a348ac0000d,0x5aa000030094e0880000,0x88310000010964819841,0xab9000ee04e5c2c2b091,0xc1fb107ccd16d40,0x1c3130000116f5,0x814600001444e8072000,0x3809c12056,0x206fc0320000,0x700003413b0000000000,0x2086955a9501a500e,0x5c219e26900000000000,0xb300000160880000843b,0x23e8000050,0x6b00003400c400280000,0x505af27440000c212dd2,0xd901f0f4ac1c1a200001],#[0x4446305,0x325c681e6504dd00e50,0x408ac0000005c8000,0x280ca000000000d43340,0xd04a44995d43b,0x389ac00000000000,0xb500003515cd74640000,0x496500001127e302d081,0x3c12510baa,0x493128e00002c0e2000,0x8c077a412aa871e03009,0xc0c415bc4448872790d,0x2019db0c6c5,0x9c7d1b7609d24126705c,0x40c84000050980405062,0xda00002869da20cc1038,0x1fe900d749a1f020a00,0xd124d24579c21010004,0x49f44536a48a142da849,0xbc95f540b2500ccd13a1,0x1085e831800002030,0x382f20000141e8d04740,0x632c02a220c000000000,0x90a140000f0c20000090,0xcbc088b019fa076282d6,0x820900000000084174d1,0xe06e402b0a10fd,0x142380000281c5000]]
def g237D9 := limbs80 #[#[0xd20fe107f843fa21fc10,0x61fe30fe987f0c3fc41f,0x19508a379506c1e003fe,0x5c5103093059009f96db,0x815930091440c2040587,0x51030560940085c51030,0x5930091440c10805d320,0x20564c30095c5103081,0x64c02451020430065c51,0x1440810031971440810d]]
set_option maxRecDepth 16000 in
def g237H9 := limbs80 #[#[0x300814a0cb303202,0xf0490803030000841041,0x60346928e1c024624208,0x6003140002240260032,0x1043000047cdb0402120,0x60108c6a840722c301,0x78a180794c2040000000,0x64b12b024b5770104fc7,0x607410403e1051987957,0x1780555181105d725048,0x1f1045504d70387025e0,0x39b95bb086b3641020a0,0x79d114a975a348e074b0,0x6f5008e20f504e806845,0x4a00009078455f517fc0,0x778115a94ae02c000080,0x6350670000876f451ff7,0x5fb267f03d0000c13e87,0x3bb05c0000544378,0x3c502ec24f3023d05800,0xf363000040,0xe36ba014000000,0x11a10a3049b081113400,0x7cb428000099406466d0,0x46d01671397186d02631,0xf021f65962,0xd67cc938400000,0x7c9007d20cd427204200,0x305a0000803192,0xb041f0487378012e00,0x5a000000000000613800,0xe06b0464911252],#[0x124cd07cc93f807d00,0x63f002541d0000612900,0x8085a42d644b265894,0x290000435ef137000000,0xbe07f24380000d11e40,0x70770000500c207260,0x949c166a377210800,0x806c0000000000,0x33a06030731022e74d00,0x4b000010840000605330,0x975e0000103f20,0x444305f102b311600,0x850000735df047f14600,0x3a00005037e46f547071,0x69806e100f9251801da0,0x43706df1650000400af2,0xd5082011b70040000a0,0x76000000002212895150,0x66f24a54290000b03210,0xc75d00009083a0,0x27000000008018901b00,0x4e8015b2457109214530,0x62a2402674f407d03037,0xe0000e13a844c0000d0,0x18137055558064824780,0x6905b217bf216224492,0x6c000000004465000024,0x65d51bb128502a505092,0xe07b0000640fd0,0xf98200000000705600,0x11205e0000d024c21400,0x904c56730000b013e1],#[0x594006f542b44a611f00,0x28436f8554901c000070,0xb036206a000090,0x6900000000d070b08000,0x19000072520000851560,0x4b126ac0340000e01ea0,0x7a00005262a07e49,0x40d18200000000700900,0xb4,0x25419079000000,0x6ca47654820000000000,0x7400000000e13b000034,0x701214494135a217b2,0x3f8259f02d3057b00300,0x434268a0440000a07182,0xe94f035a8261321112,0x3fa136c119645cc17e00,0x350000c01a0213310be4,0x7ac02f924960636248d0,0xd475a2102061000058,0x73000000000000000000,0x5f075d0460000c17de2,0xb258795c00009215e0,0x57ad1836976105400,0x539001a052b184913d00,0x945b0560c2]]
def g237D10 (j : Nat) := if j=0 then 0x3f else 0
def g237H10 := limbs80 #[#[0xa94398840022420c9061,0x2a9e22f43239492e0213,0x33e923149aafb4999000,0xa821533423c894329004,0x800184743d82e0152370,0x3800000738018800701,0xa0446a4544e491248002,0x228f3100064ab1,0xb8c41308c34000184800,0x28000000198005080003,0xea9000291000203613f4,0x1812a491c00e14593189,0x5a858a00000001ad]]
def g237L : Nat → Packing
  | 4 => (3,6,5,0,0,4,0,g237D4)
  | 5 => (203,5,5,0,0,11,0,g237D5)
  | 6 => (1105,4,5,0,0,14,0,g237D6)
  | 7 => (805,3,5,0,0,15,0,g237D7)
  | 8 => (135,2,5,0,0,13,0,g237D8)
  | 9 => (10,1,5,0,0,9,0,g237D9)
  | 10 => (1,0,5,0,0,0,0,g237D10)
  | _ => emptyPacking
def g237I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupWord 1 37 0 9 2 3 g237H5
  | 6 => lookupWord 84 461 7 16 8 4 g237H6
  | 7 => lookupWord 476 4783 5 19 11 4 g237H7
  | 8 => lookupWord 360 2137 6 18 10 4 g237H8
  | 9 => lookupWord 76 419 6 16 8 4 g237H9
  | 10 => lookupWord 15 79 5 12 4 4 g237H10
  | _ => fun _ => none
def g237 : Forest := ⟨237,10,fun i => g237Y[i]?.getD (0,0),g237C,g237A,g237L,g237I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P4_0 : block g237 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B4 : block g237 4 0 3=true := g237P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P5_0 : block g237 5 0 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P5_96 : block g237 5 96 96=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P5_192 : block g237 5 192 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B5 : block g237 5 0 203=true := (@block_merge g237 5 0 96 107 g237P5_0 (@block_merge g237 5 96 96 11 g237P5_96 g237P5_192))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_0 : block g237 6 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_2 : block g237 6 2 53=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_55 : block g237 6 55 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_151 : block g237 6 151 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_247 : block g237 6 247 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_343 : block g237 6 343 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_439 : block g237 6 439 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_535 : block g237 6 535 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_631 : block g237 6 631 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_727 : block g237 6 727 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_823 : block g237 6 823 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_919 : block g237 6 919 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_1015 : block g237 6 1015 90=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B6 : block g237 6 0 1105=true := (@block_merge g237 6 0 439 666 (@block_merge g237 6 0 151 288 (@block_merge g237 6 0 2 149 g237P6_0 (@block_merge g237 6 2 53 96 g237P6_2 g237P6_55)) (@block_merge g237 6 151 96 192 g237P6_151 (@block_merge g237 6 247 96 96 g237P6_247 g237P6_343))) (@block_merge g237 6 439 288 378 (@block_merge g237 6 439 96 192 g237P6_439 (@block_merge g237 6 535 96 96 g237P6_535 g237P6_631)) (@block_merge g237 6 727 192 186 (@block_merge g237 6 727 96 96 g237P6_727 g237P6_823) (@block_merge g237 6 919 96 90 g237P6_919 g237P6_1015))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_0 : block g237 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_7 : block g237 7 7 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_103 : block g237 7 103 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_199 : block g237 7 199 96=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_295 : block g237 7 295 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_338 : block g237 7 338 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_434 : block g237 7 434 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_530 : block g237 7 530 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_626 : block g237 7 626 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_722 : block g237 7 722 83=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B7 : block g237 7 0 805=true := (@block_merge g237 7 0 338 467 (@block_merge g237 7 0 103 235 (@block_merge g237 7 0 7 96 g237P7_0 g237P7_7) (@block_merge g237 7 103 96 139 g237P7_103 (@block_merge g237 7 199 96 43 g237P7_199 g237P7_295))) (@block_merge g237 7 338 192 275 (@block_merge g237 7 338 96 96 g237P7_338 g237P7_434) (@block_merge g237 7 530 96 179 g237P7_530 (@block_merge g237 7 626 96 83 g237P7_626 g237P7_722))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P8_0 : block g237 8 0 12=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P8_12 : block g237 8 12 51=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P8_63 : block g237 8 63 72=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B8 : block g237 8 0 135=true := (@block_merge g237 8 0 12 123 g237P8_0 (@block_merge g237 8 12 51 72 g237P8_12 g237P8_63))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P9_0 : block g237 9 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B9 : block g237 9 0 10=true := g237P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P10_0 : block g237 10 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B10 : block g237 10 0 1=true := g237P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237T : checkedTables g237 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g237 0 0 0 = true)
  · exact (rfl : block g237 1 0 0 = true)
  · exact (rfl : block g237 2 0 0 = true)
  · exact (rfl : block g237 3 0 0 = true)
  · exact g237B4
  · exact g237B5
  · exact g237B6
  · exact g237B7
  · exact g237B8
  · exact g237B9
  · exact g237B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237G : graphValid g237 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low237 : Lower true (varsX 237) (graphGoal 237) 11 := lower_forest (g:=g237) (i:=0) (hints:=33555715) (before_sound K235 V235) g237G g237T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K237 := extendKnown K235 11 [(237,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V237 : Known true K237 := extend_ok (m:=237) V235 low237 (by decide +kernel)
def g246Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc007ffffe0ffff7266,0xb10b2600000fc003f03f])),(BitVec.ofNat 152 (word80 [0x82500a004204403242,0x21032205145145145145]))),((BitVec.ofNat 152 (word80 [0xfff800ffffffe0391a,0x8666708003f000fc0fc0])),(BitVec.ofNat 152 (word80 [0x602c02800082380a,0x844250030c30c30c30c3]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffff0000ffffad84,0xb8d842c0fc000000003f])),(BitVec.ofNat 152 (word80 [0x881302b0429008984,0x90d840da69a69a69a69a]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6156a9ff00003f000fc0])),(BitVec.ofNat 152 (word80 [0x300400c000e040044,0x211429cc30c30c30c30c]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc0000003ffff000])),(BitVec.ofNat 152 (word80 [0x2c0580b008b0088131,0x18a08430c30c30c30c30]))),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300600c010c0104411,0x4a000420820820820820]))),(0x0,0x0)]
def g246C : List ColumnInfo := [(64,0,182,0,8)]
def g246A : List (List Nat) := [[],[82]]
def g246D8 (j : Nat) := if j=0 then 0x7f else 0
def g246L : Nat → Packing
  | 8 => (1,0,1,0,0,0,0,g246D8)
  | _ => emptyPacking
def g246I (_ _ : Nat) : Option (Nat × Nat) := none
def g246 : Forest := ⟨246,8,fun i => g246Y[i]?.getD (0,0),g246C,g246A,g246L,g246I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P8_0 : block g246 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B8 : block g246 8 0 1=true := g246P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246T : checkedTables g246 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g246 0 0 0 = true)
  · exact (rfl : block g246 1 0 0 = true)
  · exact (rfl : block g246 2 0 0 = true)
  · exact (rfl : block g246 3 0 0 = true)
  · exact (rfl : block g246 4 0 0 = true)
  · exact (rfl : block g246 5 0 0 = true)
  · exact (rfl : block g246 6 0 0 = true)
  · exact (rfl : block g246 7 0 0 = true)
  · exact g246B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246G : graphValid g246 (boundsBefore K237) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low246 : Lower true (varsX 246) (graphGoal 246) 9 := lower_forest (g:=g246) (i:=0) (hints:=287376704) (before_sound K237 V237) g246G g246T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K246 := extendKnown K237 9 [(246,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V246 : Known true K246 := extend_ok (m:=246) V237 low246 (by decide +kernel)
def g250Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fffffc1ffff726c9,0x8c6c880003f8001fc07f])),(BitVec.ofNat 152 (word80 [0x280280084044032480,0xc0c880a142850a14285]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc003ffffffe03d12c,0x5d9c60000000fe03f80])),(BitVec.ofNat 152 (word80 [0x310b1050080823c12c,0x54940468d1a3468d1a3]))),((BitVec.ofNat 152 (word80 [0xffffc0001ffffad8ca,0xb3211a01fc000000007f])),(BitVec.ofNat 152 (word80 [0x404c0560829008504a,0x9321123468d1a3468d1a]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f6,0x491ab3fe0007f0003f80])),(BitVec.ofNat 152 (word80 [0x8010018000e04004c2,0x810b3183060c183060c]))),((BitVec.ofNat 152 (word80 [0x91711,0xa28774000007ffffc000])),(BitVec.ofNat 152 (word80 [0x26026011300881211,0xa28204a142850a142850]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0x38038021c01048915,0x604004c183060c183060]))),(0x0,0x0)]
def g250C : List ColumnInfo := [(2,0,248,0,7),(32,0,218,0,7),(64,0,186,0,7),(128,0,122,0,7),(0,8,146,96,6),(8,0,242,0,6)]
def g250A : List (List Nat) := [[],[81,67,118],[97,67,117],[113,101]]
def g250D8 (j : Nat) := if j=0 then 0x2c6881bf else 0
def g250L : Nat → Packing
  | 8 => (1,0,3,0,0,0,0,g250D8)
  | _ => emptyPacking
def g250I (_ _ : Nat) : Option (Nat × Nat) := none
def g250 : Forest := ⟨250,8,fun i => g250Y[i]?.getD (0,0),g250C,g250A,g250L,g250I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g250P8_0 : block g250 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g250B8 : block g250 8 0 1=true := g250P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g250T : checkedTables g250 8 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g250 0 0 0 = true)
  · exact (rfl : block g250 1 0 0 = true)
  · exact (rfl : block g250 2 0 0 = true)
  · exact (rfl : block g250 3 0 0 = true)
  · exact (rfl : block g250 4 0 0 = true)
  · exact (rfl : block g250 5 0 0 = true)
  · exact (rfl : block g250 6 0 0 = true)
  · exact (rfl : block g250 7 0 0 = true)
  · exact g250B8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g250G : graphValid g250 (boundsBefore K246) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low250 : Lower true (varsX 250) (graphGoal 250) 9 := lower_forest (g:=g250) (i:=0) (hints:=288444480) (before_sound K246 V246) g250G g250T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K250 := extendKnown K246 9 [(250,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V250 : Known true K250 := extend_ok (m:=250) V246 low250 (by decide +kernel)
def g127Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf3a38808b46acc81d5,0xe080000000000fe03fff])),(BitVec.ofNat 152 (word80 [0x41218800946a4c00c5,0x8010a142850a142850a1]))),((BitVec.ofNat 152 (word80 [0x92add040298bc3743,0x1b400001fc00001fc000])),(BitVec.ofNat 152 (word80 [0x610adc040218ac3741,0x9458b162c58b162c58b]))),((BitVec.ofNat 152 (word80 [0x7508f40f734115d35,0x84000fe0007f0000000])),(BitVec.ofNat 152 (word80 [0x83508f00f334104d15,0x843870e1c3870e1c387]))),((BitVec.ofNat 152 (word80 [0xf25c4eb7aac1d04140,0x69007f0003f80000007f])),(BitVec.ofNat 152 (word80 [0x25c46862281904100,0x6803060c183060c18306]))),((BitVec.ofNat 152 (word80 [0x85835f63a014663a,0xd68000000000001fff80])),(BitVec.ofNat 152 (word80 [0x84035b618010403a,0x56aa54a952a54a952a54]))),((BitVec.ofNat 152 (word80 [0x116648158062bf0a8,0x15ff800003ffffe00000])),(BitVec.ofNat 152 (word80 [0x20001080023b028,0x118c183060c183060c18]))),((BitVec.ofNat 152 (word80 [0xce93272055b22080f,0xc3ffffffc0000000000])),(BitVec.ofNat 152 (word80 [0xca120700442000002,0x43060c183060c183060]))),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(4,0,123,0,10)]
def g127A : List (List Nat) := [[]]
def g127D10 (j : Nat) := if j=0 then 0xff else 0
def g127L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,g127D10)
  | _ => emptyPacking
def g127I (_ _ : Nat) : Option (Nat × Nat) := none
def g127 : Forest := ⟨127,10,fun i => g127Y[i]?.getD (0,0),g127C,g127A,g127L,g127I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127P10_0 : block g127 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g127B10 : block g127 10 0 1=true := g127P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127T : checkedTables g127 10 := by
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
  · exact (rfl : block g127 9 0 0 = true)
  · exact g127B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g127G : graphValid g127 (boundsBefore K250) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 11 := lower_forest (g:=g127) (i:=0) (hints:=16778563) (before_sound K250 V250) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K250 11 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V250 low127 (by decide +kernel)
def g191Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfff607e0a2c1076a19,0x3208000003f000fc0fff])),(BitVec.ofNat 152 (word80 [0x28202e08241036008,0x10081041041041041041]))),((BitVec.ofNat 152 (word80 [0x24634980a8df1f6,0x41ac0000fc000003f000])),(BitVec.ofNat 152 (word80 [0xcc2063098080d71f4,0x418cb2cb2cb2cb2cb2cb]))),((BitVec.ofNat 152 (word80 [0xeb23483c9688551,0x5cd0003f00003f000000])),(BitVec.ofNat 152 (word80 [0x570e323483c9288151,0x1cc071c71c71c71c71c7]))),((BitVec.ofNat 152 (word80 [0xffe4b93a5eaa878214,0x87c00000000fc000003f])),(BitVec.ofNat 152 (word80 [0x9804b91a588a848214,0x86c269a69a69a69a69a6]))),((BitVec.ofNat 152 (word80 [0x10b8c759f40b063,0x2c600fc000000003ffc0])),(BitVec.ofNat 152 (word80 [0xe00009046596408003,0x2c614514514514514514]))),((BitVec.ofNat 152 (word80 [0x22c13057070590e,0xe157f000000ffffc0000])),(BitVec.ofNat 152 (word80 [0x4010430401802,0x61158618618618618618]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x19d049c814980680,0x9c8ffffffff000000000])),(BitVec.ofNat 152 (word80 [0x11c0080000900600,0x80020820820820820820]))),(0x0,0x0)]
def g191C : List ColumnInfo := [(4,0,187,0,10)]
def g191A : List (List Nat) := [[]]
def g191D10 (j : Nat) := if j=0 then 0xff else 0
def g191L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,g191D10)
  | _ => emptyPacking
def g191I (_ _ : Nat) : Option (Nat × Nat) := none
def g191 : Forest := ⟨191,10,fun i => g191Y[i]?.getD (0,0),g191C,g191A,g191L,g191I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_0 : block g191 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B10 : block g191 10 0 1=true := g191P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191T : checkedTables g191 10 := by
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
  · exact g191B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191G : graphValid g191 (boundsBefore K127) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low191 : Lower true (varsX 191) (graphGoal 191) 11 := lower_forest (g:=g191) (i:=0) (hints:=1347) (before_sound K127 V127) g191G g191T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K191 := extendKnown K127 11 [(191,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V191 : Known true K191 := extend_ok (m:=191) V127 low191 (by decide +kernel)
def g223Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfb02da18b421cc2951,0xe0c00001fc0000003fff])),(BitVec.ofNat 152 (word80 [0x4102d81094204c0841,0x80c48912244891224489]))),((BitVec.ofNat 152 (word80 [0x1228d2402d89e9fc1,0x1b0000fe00000fffc000])),(BitVec.ofNat 152 (word80 [0x61008c2402188c1fc1,0x90183060c183060c183]))),((BitVec.ofNat 152 (word80 [0x758ad02f634115537,0x8407f000007f0000000])),(BitVec.ofNat 152 (word80 [0x87188d02f634105513,0x803870e1c3870e1c387]))),((BitVec.ofNat 152 (word80 [0xf25c4ce7abc3f04140,0x6900000003f80000007f])),(BitVec.ofNat 152 (word80 [0x25c04e623c3904100,0x6913264c993264c99326]))),((BitVec.ofNat 152 (word80 [0x85814f63a014663a,0xd6bf80000000001fff80])),(BitVec.ofNat 152 (word80 [0x5010b618010603a,0x520a142850a142850a14]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x116669158062bf0a8,0x15c0000003ffffe00000])),(BitVec.ofNat 152 (word80 [0x26211080023a028,0x14ec58b162c58b162c58]))),((BitVec.ofNat 152 (word80 [0xce93272055b22080f,0xc3ffffffc0000000000])),(BitVec.ofNat 152 (word80 [0x8e022400043220004,0x43060c183060c183060]))),(0x0,0x0)]
def g223C : List ColumnInfo := [(4,0,219,0,10)]
def g223A : List (List Nat) := [[]]
def g223D10 (j : Nat) := if j=0 then 0xff else 0
def g223L : Nat → Packing
  | 10 => (1,0,1,0,0,0,0,g223D10)
  | _ => emptyPacking
def g223I (_ _ : Nat) : Option (Nat × Nat) := none
def g223 : Forest := ⟨223,10,fun i => g223Y[i]?.getD (0,0),g223C,g223A,g223L,g223I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223P10_0 : block g223 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g223B10 : block g223 10 0 1=true := g223P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223T : checkedTables g223 10 := by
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
  · exact g223B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g223G : graphValid g223 (boundsBefore K191) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low223 : Lower true (varsX 223) (graphGoal 223) 11 := lower_forest (g:=g223) (i:=0) (hints:=16778819) (before_sound K191 V191) g223G g223T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K223 := extendKnown K191 11 [(223,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V223 : Known true K223 := extend_ok (m:=223) V191 low223 (by decide +kernel)
def g239Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffbd2098ac105c1b4b,0xa100003f000000000fff])),(BitVec.ofNat 152 (word80 [0xa2920980c101c1a02,0xa1249249249249249249]))),((BitVec.ofNat 152 (word80 [0x2a093e03583687ec,0xc2000fc000003f000000])),(BitVec.ofNat 152 (word80 [0x332a093e0248168768,0xc21c71c71c71c71c71c7]))),((BitVec.ofNat 152 (word80 [0x79b70e040513a532,0x903f000000fc003f000])),(BitVec.ofNat 152 (word80 [0x5c79b50c0401138522,0xc30c30c30c30c30c3]))),((BitVec.ofNat 152 (word80 [0xff909c6d568c4e9189,0x1400000003f000fc003f])),(BitVec.ofNat 152 (word80 [0x60109c65400c428189,0x4492492492492492492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x252c2726a934642,0x20fc0000fc0000ffffc0])),(BitVec.ofNat 152 (word80 [0x800202023262000040,0x104104104104104104]))),((BitVec.ofNat 152 (word80 [0xca90509d3a05010,0xbf000000ffffff000000])),(BitVec.ofNat 152 (word80 [0x400000990a05010,0x39a28a28a28a28a28a28]))),((BitVec.ofNat 152 (word80 [0x674430c92480a8b5,0x54ffffff000000000000])),(BitVec.ofNat 152 (word80 [0x44000c104802095,0x14c30c30c30c30c30c30]))),(0x0,0x0)]
def g239C : List ColumnInfo := [(2,0,237,0,11)]
def g239A : List (List Nat) := [[],[48,118]]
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
theorem low239 : Lower true (varsX 239) (graphGoal 239) 12 := lower_forest (g:=g239) (i:=0) (hints:=16778595) (before_sound K223 V223) g239G g239T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K239 := extendKnown K223 12 [(239,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V239 : Known true K239 := extend_ok (m:=239) V223 low239 (by decide +kernel)
def g247Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x828c2c9673ca242490,0xfe0000001fc07f])),(BitVec.ofNat 152 (word80 [0x82840c92528a202092,0x24489122448912244891]))),((BitVec.ofNat 152 (word80 [0x62bb4498503613c030,0x7f000007f0003f80])),(BitVec.ofNat 152 (word80 [0x428944985036124020,0xa142850a142850a14285]))),((BitVec.ofNat 152 (word80 [0xccc73d801411da3100,0x3f800003f80fe00000])),(BitVec.ofNat 152 (word80 [0xcc822d801410922100,0x60c183060c183060c183]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x9532339aa84c988c40,0x1fc00000000000003fff])),(BitVec.ofNat 152 (word80 [0x143233002840888c45,0x4a952a54a952a54a952a]))),((BitVec.ofNat 152 (word80 [0x10a98a692c12ec42af,0xe0000001fc000fffc000])),(BitVec.ofNat 152 (word80 [0x1029004828004c4221,0x83060c183060c183060c]))),((BitVec.ofNat 152 (word80 [0x6154172748a10167d0,0x1fffff0000000])),(BitVec.ofNat 152 (word80 [0x2154122700810104de,0x1c3870e1c3870e1c3870]))),((BitVec.ofNat 152 (word80 [0x3f00c064938102186f,0xfffffffe000000000000])),(BitVec.ofNat 152 (word80 [0x210080248101001008,0x10204081020408102040]))),(0x0,0x0)]
def g247C : List ColumnInfo := [(2,0,245,0,10),(4,0,243,0,10),(64,0,183,0,10),(1,0,246,0,9),(32,0,215,0,9),(128,0,119,0,9),(16,0,231,0,8),(65,0,182,0,8),(0,16,100,131,7),(0,64,145,38,7),(129,0,118,0,7),(1,16,100,130,6),(2,64,145,36,6),(4,64,145,34,6),(17,0,230,0,6),(32,64,145,6,6),(33,0,214,0,6),(80,0,167,0,6),(128,16,100,3,6),(144,0,103,0,6),(48,0,199,0,5),(97,0,150,0,5),(129,16,100,2,5),(145,0,102,0,5),(160,0,87,0,5),(192,0,55,0,5),(161,0,86,0,4)]
def g247A : List (List Nat) := [[]]
def g247D6 := limbs80 #[#[0x654c305f98595731cd64,0x97805cd64d1bddb92611,0x7e9165dce73593a3ba45,0x2a3da4e6165dcd64f0,0x58189c59]]
def g247D7 := limbs80 #[#[0xb2ac8a078e5978059140,0x87c3f97595645038792e,0x5d6559143f0eb2906b22,0x35938bacab98e6b270f2,0xcb2f00b9ac91df985cc7,0x2cab2717597739cd64d3,0x63d9420d6559347f09c0,0x8459530f1fca2cab2261,0xc38feecc22ca985dbe49,0x2f00b2661c7f76e11654,0xb9878fe516559330f3cb,0xf9261165cc2ef720c22c,0x59540f1fcbacab228176,0xc7f28b2ae0b25cf65387,0xca39ac9e3f9459770593,0x269fe61651cd64f1fca2,0x459673593c7f28b2ae6b,0xd64f1fca2cbb9ac9e3f9,0x156378660069fe6165dc,0xc74fab84c7aa69da226f,0x5ad63d71505233ccb124,0x71bbaea9a2e5b8adfb77,0x7a4060b413c3e0a18bce,0x91e1f003c60c323c3e00,0xc2c13c3600b5185b1241,0x3713c216103069f0f802,0xb898be1f07106f105829,0x841e2c9b89e0f0858549,0xc4c1787c0171ca06bd17,0x9c48b0878505900ca4d0,0x2403c365841606c88208,0x8532208800a401e170c1],#[0x9910619060a840b46c40,0x84b104c40453220b462]]
def g247H7 := limbs80 #[#[0x20001200000000000c00,0x29800002a006]]
def g247D8 := limbs80 #[#[0xc7f7659530ed96358130,0xe3d6559140eb96458140,0x9fb805d943e3d6559143,0xb77815cd65e3f8459564,0xd5f739cd65a7f865cd65,0xb6f825d165a7d869cd65,0xef96458130a7f865d165,0xbfb8059330e7d6559130,0xef96358140e7d6559330,0xbf9809cd40bfb805cd40,0xd7c8759540fbb8059140,0xbfb805d940d7f8759540,0xefb8059160dfb805d940,0xd7c8759543f9c8359143,0xe7d655c164d7f8759643,0xddd731cd64e7d65dc164,0xbfb805cd64e7d651cd64,0xaff865cd64e7d655cd64,0xe7d659cd64ddf739cd64,0xe7d65dcd64afd869cd64,0xe7c8359564e7f8059564,0xd7d74dc165e7f8359564,0xb7d84dc165d7f74dc165,0xb7d84dcd65b7d841cd65,0xf7d8459530b7f805d165,0xffb8059330f7f8459530,0xf7f8459730f7d8459730,0xf7d84dc165f7f8759540,0x4c1160e00a2064036000,0x626023220c1e61c01821,0x39236433e3002e22ac28,0x44de4a846a4343f63c0],#[0x664861a5e459657053a5,0x7d27a475e7287026b468,0x649269008c288c856808,0x6a68a52a249f69b098a9,0xd238b87805c6adaac4a9,0x8384287e412e1e04e140,0x1716e0e1471c105c5b8b,0x518143d8b8780586900f,0x8f83843c608c4e2e1e0a,0x28a6e30fe1c50c1c4a8b,0x4e1e00f12138780443c4,0xe3a4e0c50d1787804c3c,0x6e1e0121710278780544,0xe1c6160e908b8780485c,0xb1712930c8b838718587,0x17178b838440585e1e00,0xb838b8694406e2e1e010,0x6464846e1e00fa5501c5,0xe2e1a5101d21183f8780,0x5c584387802861716e0,0x838b851858643e1e0161,0xc5c4a229e1e0c4161a11,0x8a66216e0e10a2787803,0x16985b87809c60629c41,0x387805c60726c4e2e116,0x589c4e2e0e11614158a1,0x161060a7128c4d8b8384,0x313889b8384586e1e014,0x5c51829c41262e0e1172,0x62e1e016181b88638780,0x5418d9a885b87803c984,0x3c5861822e1e00f17186],#[0xe0e164c5091c608b8780,0xc50f1f83843c644302b,0x1387803c5c4192826e1e,0x7169387818c8e1e00f16,0x8851585614e4814a0982,0x5192c5c6160a15913922,0x3c264c34b46a214570d8,0x8924a3191140]]
def g247H8 := limbs80 #[#[0x52745f4808c021d802,0xb6f802b7be9d475000,0x830062e38007500000,0x67a47a6b2e15c17d2800,0x7918018c00003a007127,0x4]]
def g247D9 := limbs80 #[#[0xd434c3fcb02619f59564,0x1a61f758d30fbc86987d,0x30bfee8985fd744c3ef3,0x5ff764c2febb261df595,0xeba661f758f30fba8798,0x8140bfaed9877d65cc2f,0xa05ff73503dea1a81fe5,0x2febb281df59540f7ac8,0xf59160dfac6b05ff7650,0xc6a1fdd6350effb8287b,0x50fbeb2a87ef59143fbc,0x77f5c243bfeeca1dfd76,0xfaed21f7d6590feeb1c8,0x7098effba2c77fdc163b,0xac97fdc164bfae931dfd,0x5efee0b2f7d70596ffb9,0x7e73597beb9acbdf1cd6,0xba2cbdf5d165efee6b2f,0xd40ffac9987fd644c3bf,0x7fd73503ff31a81ff58,0xfeb82c9ff5d940ffce6a,0x5cd64ff8e6b27ff70593,0x8007ff73593ff39ac9ff,0xa488c87806004b83381b,0xb1269120fd8e90d48b90,0x1e01bd9a598a16b15693,0x9d285270a5523d221a06,0xab26311afd2e1ac9ab1a,0xbbcba8393b7f367352b3,0x6845744642e40bbf3bdb,0x8d0d4f54d9cc1c9f4804,0xdcddb2593574558d40d2],#[0x82a21f8f0e0883e085ec,0x498219218905c5870171,0xe02e362c29301717161,0x486c58700e24283118b,0x8e93161c05c5490f161c,0x161c05c50a8b212c380b,0x987016170e2c04870a23,0x61c0585c58700b262e24,0x2c5868b246c184b0e931,0x5a262c1845118b0e026,0x9218804078b0e02c3972,0x1e04b8b09626262c3821,0xd1174a3f0612c510085e,0x1c8172d8b061143d0890,0x2c380b8c18b25c18b090,0x852e59262c18450e2c1e,0x8a261c09458d13161c05,0x5c5870161b144c380b0b,0x700b1d10f89870161820,0x16262c380b0b101a5c58,0x6c5130e02e2c4c587017,0x3161c05c5443e261c05c,0xc184b8b93062c22c98d1,0xe02c2e2c38071215262,0xa29747130e2c0588498b,0xc380b0f1a262c38228b1,0x9848cbc51f8701625307,0x700f2c212843f0e02e31,0x843f0e02c361c03cb898,0x792493638a9306112426,0x91718926480b1e0c314,0xd262c1863161d262c38],#[0x2c298b0f13161c02cb8d,0xc61d83161205864b1306,0x80b62c26871783161205,0x60b902d8b0611441721,0x97303842e5b161c08cc1,0x213c58309620292c5830,0x318884b160c25c7308e,0x6c5830963]]
def g247H9 := limbs80 #[#[0x4ab810187178ac4e0802,0xc764e0001f2646200375,0x3425a000000019c2c400,0x4c8001955e0028cdc000,0xd8000000a002ed04def,0xc9800001560034215506,0x8d4700000002d86938b,0xfba940020900c8025cdb,0x13d458dfe004b81ead68,0xb0080858d00000bd0a9,0x91e133359c00]]
def g247D10 := limbs80 #[#[0x60ff503ff30ff4c37d65,0xfe63ff58ffe43ff50ffd,0xfa10cc4b1985400ff593,0x890a48c58601bc1b0ba4,0x38a11871a59080e18a03,0x2464250e012188896480,0x228162175860e48a180a,0x50d71218221881850e11,0x1461d30c690b88586024,0x68c51208a11e48e2860]]
def g247H10 := limbs80 #[#[0x1848079440100040089,0x0,0x0,0x132d6a0,0x0,0x1bb188002920,0x748eb80000000000000,0x572001020,0x2bdc30000,0x2640000000000000000,0x1580000,0x0,0xac00001070000,0xdfa6bd000006d4000000,0xa2320029738fdb93c38e,0x2f60000000000000005,0x5f0000000047c000000,0x3440000000000000000,0x13a9ebbe00000000000,0x62a00000a64a80,0x0,0x35e00001918000,0x142e300039a0,0x3660016f288000,0x70800000000,0x5801ed00000000001780,0x31f1762400000003d09,0x2a000000a4000000000,0x6552c1f4000000000000,0x58e000000054d7]]
def g247D11 (j : Nat) := if j=0 then 0x1483080437f else 0
def g247H11 := limbs80 #[#[0x1219f800000000640b,0xb0c300e7f5013600]]
def g247L : Nat → Packing
  | 6 => (5,5,5,0,0,6,0,g247D6)
  | 7 => (29,4,5,0,0,10,0,g247D7)
  | 8 => (56,3,5,0,0,12,0,g247D8)
  | 9 => (63,2,5,0,0,12,0,g247D9)
  | 10 => (10,1,5,0,0,9,0,g247D10)
  | 11 => (1,0,5,0,0,0,0,g247D11)
  | _ => emptyPacking
def g247I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupWord 1 29 0 7 3 0 g247H7
  | 8 => lookupWord 7 41 5 9 5 0 g247H8
  | 9 => lookupWord 14 79 5 10 6 0 g247H9
  | 10 => lookupWord 15 233 3 10 6 0 g247H10
  | 11 => lookupWord 2 17 4 8 4 0 g247H11
  | _ => fun _ => none
def g247 : Forest := ⟨247,11,fun i => g247Y[i]?.getD (0,0),g247C,g247A,g247L,g247I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P6_0 : block g247 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P6_1 : block g247 6 1 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B6 : block g247 6 0 5=true := (@block_merge g247 6 0 1 4 g247P6_0 g247P6_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P7_0 : block g247 7 0 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P7_11 : block g247 7 11 18=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B7 : block g247 7 0 29=true := (@block_merge g247 7 0 11 18 g247P7_0 g247P7_11)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_0 : block g247 8 0 13=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_13 : block g247 8 13 36=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P8_49 : block g247 8 49 7=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B8 : block g247 8 0 56=true := (@block_merge g247 8 0 13 43 g247P8_0 (@block_merge g247 8 13 36 7 g247P8_13 g247P8_49))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P9_0 : block g247 9 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P9_1 : block g247 9 1 49=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P9_50 : block g247 9 50 13=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B9 : block g247 9 0 63=true := (@block_merge g247 9 0 1 62 g247P9_0 (@block_merge g247 9 1 49 13 g247P9_1 g247P9_50))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P10_0 : block g247 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g247P10_1 : block g247 10 1 9=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g247B10 : block g247 10 0 10=true := (@block_merge g247 10 0 1 9 g247P10_0 g247P10_1)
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
  · exact g247B6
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
theorem low247 : Lower true (varsX 247) (graphGoal 247) 12 := lower_forest (g:=g247) (i:=0) (hints:=16778564) (before_sound K239 V239) g247G g247T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K247 := extendKnown K239 12 [(247,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V247 : Known true K247 := extend_ok (m:=247) V239 low247 (by decide +kernel)
def g251Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x906c4e40a230000001,0xff000000000ff803ffff])),(BitVec.ofNat 152 (word80 [0x104c0e002231088442,0x21108844221108844221]))),((BitVec.ofNat 152 (word80 [0xb47a47580100003fe,0x3fe00007fc0000])),(BitVec.ofNat 152 (word80 [0x94624608000582c16,0xb0582c160b0582c160b]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xc4105daea500000000,0x7fc01ff0000001ff])),(BitVec.ofNat 152 (word80 [0xc41040a6850432190c,0x86432190c86432190c86]))),((BitVec.ofNat 152 (word80 [0x9a3000be54c007fc00,0x7fffe00])),(BitVec.ofNat 152 (word80 [0x8220009e54c2a150a8,0x542a150a8542a150a854]))),((BitVec.ofNat 152 (word80 [0x69a412c84a8ff80000,0xff80001ffff8000000])),(BitVec.ofNat 152 (word80 [0x92010480880c06030,0x180c06030180c0603018]))),((BitVec.ofNat 152 (word80 [0x2740a10167f0000000,0xffffffe00000000000])),(BitVec.ofNat 152 (word80 [0x22008101627b0582c1,0x60b0582c160b0582c160]))),((BitVec.ofNat 152 (word80 [0x649b8102186fffffff,0xff000000000000000000])),(BitVec.ofNat 152 (word80 [0x64918100000c060301,0x80c06030180c06030180]))),(0x0,0x0)]
def g251C : List ColumnInfo := [(2,0,249,0,10),(8,0,243,0,10),(16,0,235,0,10),(32,0,219,0,10),(64,0,187,0,10),(128,0,123,0,10)]
def g251A : List (List Nat) := [[],[97,67,117]]
def g251D11 (j : Nat) := if j=0 then 0x222b837f else 0
def g251L : Nat → Packing
  | 11 => (1,0,3,0,0,0,0,g251D11)
  | _ => emptyPacking
def g251I (_ _ : Nat) : Option (Nat × Nat) := none
def g251 : Forest := ⟨251,11,fun i => g251Y[i]?.getD (0,0),g251C,g251A,g251L,g251I⟩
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
  · exact (rfl : block g251 9 0 0 = true)
  · exact (rfl : block g251 10 0 0 = true)
  · exact g251B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g251G : graphValid g251 (boundsBefore K247) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low251 : Lower true (varsX 251) (graphGoal 251) 12 := lower_forest (g:=g251) (i:=0) (hints:=16777283) (before_sound K247 V247) g251G g251T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K251 := extendKnown K247 12 [(251,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V251 : Known true K251 := extend_ok (m:=251) V247 low251 (by decide +kernel)
def g253Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xd04762914ccc358000,0x7f000000001fffff])),(BitVec.ofNat 152 (word80 [0x104460114c0c210001,0x22448912244891224489]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xa886586e7369ba000,0x3f800003f80fe00000])),(BitVec.ofNat 152 (word80 [0x280658086169ba000,0x60c183060c183060c183]))),((BitVec.ofNat 152 (word80 [0x2a728988905dc0ad10,0x1fc07f000007f])),(BitVec.ofNat 152 (word80 [0x2a0281889050c0ac14,0x48912244891224489122]))),((BitVec.ofNat 152 (word80 [0xc1b7259ab000925ce0,0x1fc00000000000003f80])),(BitVec.ofNat 152 (word80 [0xc0b3058ab0009254e2,0xc58b162c58b162c58b16]))),((BitVec.ofNat 152 (word80 [0x4a998692412e442af,0xe00000fe0007ffffc000])),(BitVec.ofNat 152 (word80 [0x429180020000400a0,0x81020408102040810204]))),((BitVec.ofNat 152 (word80 [0x7154152740a10967d0,0xfffff800000000])),(BitVec.ofNat 152 (word80 [0x5154002740a100434b,0x162c58b162c58b162c58]))),((BitVec.ofNat 152 (word80 [0x3f00c2649b8102186f,0xffffff00000000000000])),(BitVec.ofNat 152 (word80 [0x29008264018100080c,0x183060c183060c183060]))),(0x0,0x0)]
def g253C : List ColumnInfo := [(16,0,237,0,11)]
def g253A : List (List Nat) := [[],[112,50]]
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
theorem g253G : graphValid g253 (boundsBefore K251) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low253 : Lower true (varsX 253) (graphGoal 253) 12 := lower_forest (g:=g253) (i:=0) (hints:=33555715) (before_sound K251 V251) g253G g253T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K253 := extendKnown K251 12 [(253,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V253 : Known true K253 := extend_ok (m:=253) V251 low253 (by decide +kernel)
def g254Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0x910a572e601f82ea54,0xfe00000fe0007f])),(BitVec.ofNat 152 (word80 [0x10a470e000f82c840,0x142850a142850a14285]))),((BitVec.ofNat 152 (word80 [0x6854cd410476876c08,0x60007f000007f0003f80])),(BitVec.ofNat 152 (word80 [0x2854cd000416836408,0x40c183060c183060c183]))),((BitVec.ofNat 152 (word80 [0x3dc96d04922260b16e,0x4000000003f8001fc000])),(BitVec.ofNat 152 (word80 [0x3dc94d04902220206e,0x48d1a3468d1a3468d1a3]))),((BitVec.ofNat 152 (word80 [0x90e260b55411dd262b,0xc03f800000000000007f])),(BitVec.ofNat 152 (word80 [0x10e020a154105d260a,0xc68d1a3468d1a3468d1a]))),((BitVec.ofNat 152 (word80 [0x6260ae31f8268c8c0,0x5fc00001fc00001fff80])),(BitVec.ofNat 152 (word80 [0x20202e30300488800,0x3060c183060c183060c]))),((BitVec.ofNat 152 (word80 [0x8b93402c1cc0c1599,0xa0000001ffffffe00000])),(BitVec.ofNat 152 (word80 [0x20300040c0041191,0xb42850a142850a142850]))),((BitVec.ofNat 152 (word80 [0x6741939828201310a7,0xbffffffe000000000000])),(BitVec.ofNat 152 (word80 [0x4401101028200010a5,0x383060c183060c183060]))),(0x0,0x0)]
def g254C : List ColumnInfo := [(2,0,252,0,9),(4,0,250,0,9),(8,0,246,0,9),(64,0,190,0,9),(16,0,238,0,8),(32,0,222,0,8),(128,0,126,0,8),(0,16,108,130,7),(128,16,108,2,6),(144,0,110,0,6)]
def g254A : List (List Nat) := [[]]
def g254D9 := limbs80 #[#[0x3484803fd64ff58ffd43,0x2239e728452312728c10,0xa167282]]
def g254D10 (j : Nat) := if j=0 then 0xca864023ff else 0
def g254H10 (j : Nat) := if j=0 then 0x1894000000001e else 0
def g254L : Nat → Packing
  | 9 => (3,1,4,0,0,7,0,g254D9)
  | 10 => (1,0,4,0,0,0,0,g254D10)
  | _ => emptyPacking
def g254I : Nat → Nat → Option (Nat × Nat)
  | 10 => lookupWord 1 11 0 6 2 0 g254H10
  | _ => fun _ => none
def g254 : Forest := ⟨254,10,fun i => g254Y[i]?.getD (0,0),g254C,g254A,g254L,g254I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P9_0 : block g254 9 0 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B9 : block g254 9 0 3=true := g254P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254P10_0 : block g254 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g254B10 : block g254 10 0 1=true := g254P10_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254T : checkedTables g254 10 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g254 0 0 0 = true)
  · exact (rfl : block g254 1 0 0 = true)
  · exact (rfl : block g254 2 0 0 = true)
  · exact (rfl : block g254 3 0 0 = true)
  · exact (rfl : block g254 4 0 0 = true)
  · exact (rfl : block g254 5 0 0 = true)
  · exact (rfl : block g254 6 0 0 = true)
  · exact (rfl : block g254 7 0 0 = true)
  · exact (rfl : block g254 8 0 0 = true)
  · exact g254B9
  · exact g254B10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g254G : graphValid g254 (boundsBefore K253) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low254 : Lower true (varsX 254) (graphGoal 254) 11 := lower_forest (g:=g254) (i:=0) (hints:=287397184) (before_sound K253 V253) g254G g254T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K254 := extendKnown K253 11 [(254,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V254 : Known true K254 := extend_ok (m:=254) V253 low254 (by decide +kernel)
def g255Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fe00000000000,0x7fc01ffff861ca85a3])),(BitVec.ofNat 152 (word80 [0x108844221108844221,0x10884422110820c28423]))),((BitVec.ofNat 152 (word80 [0x7fc000000003fe00,0x3fe000000600f019])),(BitVec.ofNat 152 (word80 [0x582c160b0582c160b,0x582c160b05802005011]))),((BitVec.ofNat 152 (word80 [0xff8000000007fc0000,0xff80000000000803062f])),(BitVec.ofNat 152 (word80 [0x381c0e070381c0e07,0x381c0e070380000042f]))),((BitVec.ofNat 152 (word80 [0xff80001ff,0xff980040895])),(BitVec.ofNat 152 (word80 [0x432190c86432190c86,0x432190c8643080000094]))),(0x3ffff0020008305a,(BitVec.ofNat 152 (word80 [0x2a150a8542a150a854,0x2a150a8542a200082008]))),((BitVec.ofNat 152 (word80 [0x1ff0000001ff,0xffffc000000410703f04])),(BitVec.ofNat 152 (word80 [0xc06030180c0603018,0xc06030180c010103b00]))),((BitVec.ofNat 152 (word80 [0x1ffffffffe00,0x7e07fc060])),(BitVec.ofNat 152 (word80 [0xb0582c160b0582c160,0xb0582c160b07606f8040]))),((BitVec.ofNat 152 (word80 [0xffffffe00000000000,0x7ff800040])),(BitVec.ofNat 152 (word80 [0xc06030180c06030180,0xc06030180c05cd000040]))),(0x0,0x0)]
def g255C : List ColumnInfo := [(2,0,253,0,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(1,0,254,0,11),(32,0,223,0,11),(64,0,191,0,11),(128,0,127,0,11),(5,0,250,0,9),(65,0,190,0,9),(136,0,119,0,9),(0,8,150,97,8),(0,64,145,46,8),(33,0,222,0,8),(96,0,159,0,8),(129,0,126,0,8),(160,0,95,0,8),(192,0,63,0,8),(0,4,27,224,7),(1,8,150,96,7),(4,64,145,42,7),(8,64,145,38,7),(32,8,150,65,7),(32,64,145,14,7),(32,4,27,192,6),(33,8,150,64,6),(36,64,145,10,6),(128,4,27,96,6),(97,0,150,0,5),(97,8,150,0,5),(160,4,27,64,5),(161,0,94,0,5),(224,0,27,0,4),(224,4,27,0,4)]
def g255A : List (List Nat) := [[]]
def g255D8 := limbs80 #[#[0xe0a85d5bb3619755c150,0x65d570542eb5d934cbaa,0x747d032cc3aa1f5aec9a,0x86b7ba5e819661d50d7b,0x9875435e7d1f44cb30ea,0xd1b2cc3aa1adbe97a265,0xdba3e819859570d6bf4b,0x5c33bdd2f40cc2cab867,0x5e1a4019f3e8fa266165,0xc9b85aab3489bc6dfeee,0x4e47d0bf06e3704f81f0,0x607704f85f03e18e52e0,0xc0608c0e383c104b8d04,0x18080cd8c100cd8c100,0x2e0020301]]
set_option maxRecDepth 16000 in
def g255D9 := limbs80 #[#[0x7558150f1e5d97558150,0xd5ee59755c150d5e65d,0xd985d9508fbe89985d95,0x758f7e8d96e1d508f7e8,0x9975581508fbe8996e01,0x150f5e619755c150f9e6,0x699755c150f5e659755c,0xc150bf6e8d865c150f5e,0xf619765d550bdee95965,0x5d550bd7e8d865d550f1,0xdbe89965d550bdee8196,0x85d9509fee81985d950b,0x9dfe95985d9509fbe899,0x93619509df697985d950,0xafee819661d50cf761f,0xd9661d50afbe899661d5,0x60adfe959661d50af7e8,0x8d985d560afbe89985d5,0x570adfe95985d560af7e,0xe8998595709fee819859,0x95709f7e8d98595709fb,0xf69f98595709fe683985,0x5d570b5fe95865d57097,0x7be89965d570b7ee8196,0x261d65cfbe4b9061d65b,0xafbe898660175cfbe839,0x965d550fdee95965c150,0xbfee819661d50fdbe89,0x59661d50bfbe899661d5,0x50efee819661d50bdfe9,0x8d9661d50efbe899661d,0x570edfe959661d50ef7e],#[0xe899859570f9fe958659,0x9570bdfe959859570bfb,0xbe899859570dfee81985,0x59570df7e8d9859570df,0x5fe95865d570ddfe9598,0x661570f7be89965d570f,0xbfee819661570edfe958,0x9661570bfbe899661570,0xbdfe959661570bf7e8d,0x99561970bfee81956197,0x75bf7e8d9561970bfbe8,0x899660175efbe8986601,0x175bf7e8d9660175bfbe,0x2b00ac000bdfe959660,0x4292119079833414e07c,0xb12588803fe1d40d205e,0xf46a432717e0b5854c27,0xb124811808423ec1de0d,0x690b0655329414089b84,0x6a133b1940c405f52e51,0x9d60e827203849bc8dc0,0x67f63f49f70f7679f3bc,0x922010d285241da07d00,0x24900474a33516289f44,0x92263d2dc94d49b24912,0x804051837c1f0fc0f090,0xf14685f07c3427c2f00,0xe7180ff0fc1f03c21c,0x4b46d1f85e13c3f0bc02,0xd1b85e100bf07c3f0070,0x7d1f84e16c6f07c3f007,0xc9d1387e16c6f0bc3f00],#[0xa0db1d09f0fc0f0bc105,0x3bc191fc0f0fc2424903,0xf0a85f03c303c80700d2,0x4f03c3f04102451427c1,0xc0f0e0d21c61448ef0b0,0x7c0f0c6c3f47b1bc104f,0x3c24341723c1437c282,0xf03c3834903a10f07c3f,0xf0c8c420e24fc1b1b47,0x10250db1a0ef07c2613c,0xec341eb1b84f0bc0f0e,0x346f0747613c3f0bc01e,0x746e1018d1fc3f0bc02,0x617c1d1f84f0fc2f0087,0x5d1bc1e13c3f0bc02346,0x13437c1f03c3c24cd1d8,0x3c3251f6418fc380c32a,0x81f0310f436c6f07c2f0,0x3dc18741eb1bc2f03c32,0x24ec6f07c0f0cc87c0cc,0x3261f2580cc430fc35c2,0xf03110436c6f07c2f03c,0x48d1f84f0fc0f081a181,0xdc2d1c8bd17c1f03c3a2,0x1f86e13c1517c3f0bc01,0xd2346d17c1613c2f03c3,0x9d19c1f081bd17c0f0e1,0xc2d184be1345f07c0f0c,0xf45f0584f0fc2f006e1d,0x2187d17c1e13c3f0bc01,0xb1910847c1f0945f03c3,0xfb1a11f0984f07c0f0c8],#[0x1ee12c6f0bc0f0e10250,0x6c4f0fc0f08141e11c3c,0x15c4f0bc3f00122347e1,0x842c6f0bc0f0ccd1f86e,0x90e1fc3e8ec340c5201e,0x4405e0e30420104c2160,0x3f0db1b47181743ec643,0x11817442c6434405f10c,0xc1b18707c1d033c2087c,0xbc107450861f8740cf08,0x740cb1bc2f04687c0c30,0x450a4e030284609081f0,0x7450841f077c2f045139,0x10bc107440861ff08418,0x11514407fc2f041d121f,0x314508c1844200c8cb1a,0xfc361fd1454341f43c30,0x44c430fc361fd145c430,0xc0cb15090c1f4410d51,0x201311033090f1103309,0x30fc36c6d106a38c1030,0x5f10c3f0db1b441817c4,0x17436c644040]]
def g255H9 := limbs80 #[#[0x749a000000004100008,0xc800f200000000000,0xa700000500000,0x600001000f9003300000,0x3]]
set_option maxRecDepth 16000 in
def g255D10 := limbs80 #[#[0x7bf26c32a1d79755c150,0xbcbaac0a84fbe4987596,0xf32eb02a1ef97658150f,0xebb2eaa85fee5970542f,0xb30bb2a1afd865d950eb,0xc9b0ca85f7e4d865427f,0x2fc32a13ff9761950def,0xb70ea84ffe59875427fb,0xeb2ac1afd87595609fec,0x2eab05bfe5d65582dfb2,0xbb2c19fd875d560e7ebb,0xeab84ffe5587582dff2a,0x32e13fd96e1570cffc32,0xb2df7e4d805967fb2bc,0x2cb3fd97e0165d7ebb70,0xb2dfbe4987596dff20bb,0xcbbef9261d659ffc830e,0xacff65b805d67fb21c3a,0xb7ef9261975affc82ecb,0x4ff657805da7fb21c32e,0x3fd90e1576bf7c930abb,0xfe61970543ff30eb02a1,0x7d865d550ffccb2e0a87,0xf61976543efb2cbaaa1f,0xf985d950bfecc2eca87b,0xe59875437fb0ec32a17f,0x9661d50dfecb30ea85ff,0x6175583dfb2cbaac1bff,0x859570f7ec32cab86ff6,0x9755c2fff30b2ae17fd9,0x61570efecb2eab877f61,0x865c2fff2cc2ae1bfd86],#[0x1d65bffc830eb2dffe55,0x5d7bfaecc02ebbff906,0x975bffcb300baeff6198,0x5dbfdf24c32eb7ff9061,0x70ffecb30ea85ffe4185,0xc3ffb2cc2ae1ffd98595,0x5fffcab0cb87ff655865,0x505b8180001ffd966017,0xd054c24f10086cc2a610,0xa422b102077437e1a10b,0x974c305ca2c294dc9e44,0x81f3f19e54e8e6f93511,0xa7cd32693c48022810c8,0x4bbe5c12cad596a7d517,0x2366da88ced64fb0d97f,0x40fae7b03bddd64e5b70,0x7c72a2d510a85e41960,0x8453d49c34d0659f2669,0xb35d82eb5755da6cd1c2,0xb0257dfbc8dd56e336b9,0xf827188e0de0f0385c32,0x1e8d85c270787c024200,0x148751f85c3e0101505f,0xb1f83c3e070a1247130a,0xb85e1f0781c204941006,0x1f0781c20b904c639461,0x83c3e07081e44100ac7e,0xe0f0f81c244920dc2b1b,0x787c0e103080b9461a10,0x3e0f03840c230985a3f0,0x1b83c0e18646c2e128fc,0xc80103383c3e00706e3d],#[0x6201985c270787c2e031,0x3080661709c1e1f03854,0x89218d85c270f83c0e10,0x307c28328fc1e1f0384,0x5c1849009e1f068bc0e1,0xf0a123b1e8a0ce1f038,0x87c0e122480651781c3e,0xe0f0384171c2011a2f07,0xb87c1e004612391f8689,0x4c370f83c2e0314962f0,0x1787c0e0f091240328f8,0x45e0f0f85c006100e07d,0xe1387c0e0f0a8c461f09,0xf44e1f038215870c0cc3,0xe181f44e0f0f85c0070,0xd1f87c02a89c1e170f80,0x90e18190646b130bc2e0,0x1f0b80c4268fc3e17002,0x85c00a140ca3e170dc1e,0x70d0ec37100347c2f0f,0xb83c0061147e0f0387c2,0x1e1f0022461f0b44e1f0,0xb87c088140dc2b1385c,0xc2a3121e0d4461dc4a37,0x4460661f0ac4e0f0f81,0x7c00a4446a270b83c3e0,0x2f0787c2e00446a2f0b8,0x1ec7e0f0387c206c24ba,0xe0d1f81c30e901f0b840,0x785c0e1e141e4c3c12c2,0x1a3f03861d261a0928f0,0xf8384081710073098dc],#[0x8d24430d07318a3c2e07,0x920e04f068fc3e07082e,0xc8468fc1e1f03848d0b,0xe9617e0f0f81c228a347,0x47832134263f0781c30,0x1f83c3e07082f0d203e9,0x846307783c0e1f08c635,0x70f841f1e210f0607f0b,0x1c1e12242e48318dc1e0,0xf03841720220ea3f0f8,0x81c304d14a0ed1d13c3e,0xe1874a06138220fe0f0b,0xc70fe128d87a2f0b83c0,0x507920ce0f0387c22723,0x40b8804513c1e1703874,0x78449cc6e170387c1c20,0x1fc1a2f0387c24498218,0xe1f083e387d231086830,0x785c0e1c3c80631b83c0,0x1e0709880c222309e0b1,0x385c1620308c2d1f87c,0xc0e1f098c102e8f85e1f,0xf068872443e0f0bd1383,0x87a3a1a0c0831b85c0e1,0xf83c0e14402e40843e91,0x16270b81c38814c6a270,0xb801710141788c3a8dc,0xc4061111877108346e1f,0xc34a2561e8bc1e1f0384,0xa307032178843d8cc260,0xfc3c3a308584c10f8303,0x8cc5613043a444184c10],#[0x783222c5848a1f88832,0x42178843d84c10e9248]]
def g255H10 := limbs80 #[#[0x54510202102aa4405519,0x29079cb18b0012311803,0x140d2ac8666c8b9,0x92db18800d61a29c7800,0xad57000f0d4665caa6d2,0x5bf98317c8dcd291000c,0x1091692b400221377111,0xe927e74005a7e2b8f492,0x38ce84688736741292d9,0x48b81800b64a235ad28f,0x1400920006080039f000,0xc141184003c63bee1d64,0xa0a7179034015f4ff5]]
def g255D11 := limbs80 #[#[0x5d550ff970543fe58150,0x542ffe1950bfd86543df,0xefd65582ffe1d50bfd87,0x5d570bfd87583bf5d960,0x596ffe1970bff855c37f,0xbfd87597bf5d965bff80,0x5d975bff805d6ffe1d65,0x5daffe0176bff865d77f,0xffd86543ff5d950bff85,0x59570ffd75583ff61d50,0x597ff61970ffd855c3ff,0xffd805d7ff61d65ffd80,0x61576ffd805dbff61975,0x5f8500388250118003ff,0x20d28bf0a98980868770,0x94f13f9301169010f18e,0xd59c01ac993183974164,0x8252a3d229a182029e71,0x5c3c1c0c209229127fa6,0x1a1707030b0d1c9c70d8,0xc647c1c0c2c384243c37,0x71c270b070f0074b100d,0x6c0c3c1c20d1c3834321,0x1c43183f07030b0cb074,0x47c1c0c3c20d1c361611,0x3039170f03070824806,0x24a0c1147c1c3c2c0092,0x24443c5d1f17070f0b00,0xc7100fc684c1c0c2c345,0x3c20f1c1917070b030c3,0x7030f083870546c1c0c,0xc447c3c2c1c085281d13],#[0x2161b0f0b0304c0c110e,0x3c2c10e1c444038311f1,0x13070b030c4070447c0c,0x10c485c3c2c1c0462819,0xc111b070f03084071711,0x4470544c2c1c3c0111,0xc3c0c2173011170b0f07,0xc74911510d854684c147,0x30d2838350b1c2707030,0x2481f100fc647c1c0c2c,0xc3c234411d17070f030a,0x4e0c8f0e87468445c1c0,0x37191707030b0c3ca0f,0x1c509c1c2c0c30f207c4,0x38350824330f03047491,0x441147c3c2c0c10e0c28,0xc37191307030b0c40a10,0xec446c2c3c0c1102c7c3,0xf070308445c82117110,0x45c3c2c0c10c11283c27,0x100e44]]
def g255H11 := limbs80 #[#[0x800c002a00000f,0x77976ca1760200082800,0x196000e46000004a,0x4bc00000000000004c30,0x8f00000114800000,0xa8000000001b00038a00,0xc2000000005bf594c31c,0x329a000000001,0x734000ae800514,0x8740000000,0x59f83e90000000001080,0xe48125,0x80000000000000000000,0x2a00002820000dc2,0x663ea8006300,0x80038d544000005b7020,0x64400000e2427,0x9f14c000000000000000,0x51a63800f0f267cb2,0x9e054c000d776869f000,0xbd61c25c0018879,0xc580080a0000000025a0,0xc38d120829e000356001,0x44cd2,0x700001a700000,0x2b5000000005b90,0x0,0x78800]]
def g255D12 := limbs80 #[#[0x5ffacbff5c3feb07fd50,0xc19827c22803febb7fd7,0xe363c60a120c087089a5,0xc2810c98f160c3810848,0x343810a0923e3450e120,0x83858506043247478814,0x162070d0e14180490891,0x23]]
def g255H12 := limbs80 #[#[0x40000000000000000010,0x2030000000000e5,0xd5000000000000000,0x10d00000448000029000,0xd99600000000f740000,0x20800825c00026142,0xc622800644000000000,0x3300020400001ce00,0x1200000000000a1ddcd1,0x39700,0x29300362000000000000,0xd68000029f0030f00,0x0,0x37885e58000000000,0xc0000000000000000000,0x62,0x5b0000000]]
def g255D13 (j : Nat) := if j=0 then 0x71851020400c8ff else 0
def g255H13 := limbs80 #[#[0xbf000000004930000030,0x84000002]]
def g255L : Nat → Packing
  | 8 => (11,5,6,0,0,9,0,g255D8)
  | 9 => (70,4,6,0,0,13,0,g255D9)
  | 10 => (77,3,6,0,0,13,0,g255D10)
  | 11 => (35,2,6,0,0,12,0,g255D11)
  | 12 => (6,1,6,0,0,9,0,g255D12)
  | 13 => (1,0,6,0,0,0,0,g255D13)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 9 => lookupWord 2 41 2 8 4 0 g255H9
  | 10 => lookupWord 17 83 7 11 7 0 g255H10
  | 11 => lookupWord 19 193 3 11 7 0 g255H11
  | 12 => lookupWord 8 131 1 10 6 0 g255H12
  | 13 => lookupWord 1 17 0 7 3 0 g255H13
  | _ => fun _ => none
def g255 : Forest := ⟨255,13,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_0 : block g255 8 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P8_2 : block g255 8 2 9=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B8 : block g255 8 0 11=true := (@block_merge g255 8 0 2 9 g255P8_0 g255P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_0 : block g255 9 0 7=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_7 : block g255 9 7 33=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P9_40 : block g255 9 40 30=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B9 : block g255 9 0 70=true := (@block_merge g255 9 0 7 63 g255P9_0 (@block_merge g255 9 7 33 30 g255P9_7 g255P9_40))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_0 : block g255 10 0 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_3 : block g255 10 3 38=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_41 : block g255 10 41 30=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_71 : block g255 10 71 6=true := by
  apply cellsBlock (ar:=11) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B10 : block g255 10 0 77=true := (@block_merge g255 10 0 41 36 (@block_merge g255 10 0 3 38 g255P10_0 g255P10_3) (@block_merge g255 10 41 30 6 g255P10_41 g255P10_71))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_0 : block g255 11 0 22=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_22 : block g255 11 22 13=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B11 : block g255 11 0 35=true := (@block_merge g255 11 0 22 13 g255P11_0 g255P11_22)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 6=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 6=true := g255P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_0 : block g255 13 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B13 : block g255 13 0 1=true := g255P13_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255T : checkedTables g255 13 := by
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
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255G : graphValid g255 (boundsBefore K254) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 13 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=13) (i:=0) (before_sound K254 V254) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_34872

open PEqualNP.Outside.L_meta_34872 in
theorem PEqualNP.Outside.L_meta_34872 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), gates.length ≠ 15 → (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o width fit _ correct
  exact replaceShort g255R gates o width fit correct
