import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_35656.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_35656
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
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xfffffffefffffffeffff,0xfffafffffffffffeffee,0xfffeffeefefeaa00ffff,0xfffffffffffefffffffe,0xfffffffafffffffffffe,0xffeefffeffeefefeaa00]))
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
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7)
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
  (x 0 &&& x 3) ||| (x 0 &&& x 4) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 3 &&& x 6) ||| (x 5 &&& x 6) ||| (x 0 &&& x 7) ||| (x 2 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7)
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

theorem cut_root {u} {m cap : Nat} {prior : Nat → Nat} {ws : List Sig}
    (low : ∀ q, Lower u (varsX q) (graphGoal q) (prior q)) (ci : ColumnInfo)
    (ok : colCheck m ci prior = true)
    (cut : (decide ws.Nodup && poolCut u (subcube ci.1 ci.2.1) ci.2.2.2.2 cap 0 (varsX (rawMask m ci)) ws)=true) :
    Impossible u (graphGoal m) cap ws.toFinset := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cut
  exact poolCut_sound (col_sound ci prior low ok) [] rfl cut.1 cut.2

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 3, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 3, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 3, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[3,8]⟩,⟨.or,[0,2]⟩,⟨.or,[3,10]⟩,⟨.or,[3,5]⟩,⟨.or,[0,6]⟩,⟨.or,[5,6]⟩,⟨.or,[2,7]⟩,⟨.or,[8,15]⟩,⟨.and,[16,4]⟩,⟨.and,[7,11]⟩,⟨.and,[14,9]⟩,⟨.and,[13,12]⟩,⟨.or,[17,18]⟩,⟨.or,[21,19]⟩,⟨.or,[22,20]⟩], 23⟩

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

def lowRow (i : Fin 8) : Row := Fin.ofNat 512 (1 <<< ([3, 4, 4, 0, 0, 0, 0, 0] : List Nat).getD i.val 0)
def highRow (i : Fin 8) : Row := Fin.ofNat 512 ((1 <<< i.val) ||| (1 <<< ([3, 4, 4, 0, 0, 0, 0, 0] : List Nat).getD i.val 0))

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
def K41 := extendKnown [] 4 [(41,[]),(73,[101]),(97,[83,67,100]),(98,[16,83,67,100]),(104,[48,16,33,82,66,100]),(137,[117,101]),(145,[67,117,101]),(148,[32,16,67,117,101])]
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
def K27 := extendKnown K41 4 [(29,[33]),(53,[33,83]),(58,[16,48,32,66,82]),(85,[33,99,83]),(90,[16,48,32,66,98,82]),(165,[33,83,116,100]),(172,[48,33,16,81,116,100]),(184,[48,65,32,82,113,33,98]),(197,[33,99,116,83,84]),(204,[48,33,16,97,116,81,84]),(216,[48,65,32,98,113,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V27 : Known true K27 := extend_ok (m:=27) V41 low27 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfdf00fff81fc7e3ffb,0xe01fff03f8fc7ff7c03f])),(BitVec.ofNat 152 (word80 [0x45c09245142904808b,0x81248a28520901170249]))),((BitVec.ofNat 152 (word80 [0xe6a8703ffe007fc7cd,0x50e07ffc00ff8f9aa1c0])),(BitVec.ofNat 152 (word80 [0x96a9b6d618b228112d,0x536dac316450225aa6db]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfbb781ffffff8007f7,0x6f03ffffff000feede07])),(BitVec.ofNat 152 (word80 [0x235249820c0312204,0x6a49304180624408d492]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x64ffe3ffffffff80c,0x9ffc7ffffffff0193ff8])),(BitVec.ofNat 152 (word80 [0x249204100400400,0x4924082008008000924]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g43C : List ColumnInfo := [(2,0,41,0,4)]
def g43A : List (List Nat) := [[],[48]]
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
theorem g43G : graphValid g43 (boundsBefore K27) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low43 : Lower true (varsX 43) (graphGoal 43) 5 := lower_forest (g:=g43) (i:=0) (hints:=83) (before_sound K27 V27) g43G g43T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K43 := extendKnown K27 5 [(57,[48,65,33,80]),(113,[80,65,33,99]),(114,[80,65,32,99,33]),(141,[33,117,101]),(150,[32,115,67,84,101]),(156,[32,49,65,117,101]),(177,[64,81,33,115,32,99]),(209,[64,97,33,115,32,80,83]),(225,[80,113,33,99,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V27 low43 (by decide +kernel)
def g99Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe7d01c7fc0fc7cfe7,0xd01c7fc0fc7cfe7d01c7])),(BitVec.ofNat 152 (word80 [0x51d124928a290a051,0xd124928a290a051d1249]))),((BitVec.ofNat 152 (word80 [0x3f8b8e38fff007f3f8,0xb8e38fff007f3f8b8e38])),(BitVec.ofNat 152 (word80 [0x884b924930c3210884,0xb924930c3210884b9249]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x3fe7703ffffff803fe,0x7703ffffff803fe7703f])),(BitVec.ofNat 152 (word80 [0x100024924104020100,0x2492410402010002492]))),((BitVec.ofNat 152 (word80 [0xc018ffc0fffffffc01,0x8ffc0fffffffc018ffc0])),(BitVec.ofNat 152 (word80 [0x200049248208040200,0x4924820804020004924]))),(0x0,0x0),(0x0,0x0)]
def g99C : List ColumnInfo := [(1,0,98,0,4)]
def g99A : List (List Nat) := [[],[101],[16],[16,101]]
def g99D4 (j : Nat) := if j=0 then 0x1f else 0
def g99L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g99D4)
  | _ => emptyPacking
def g99I (_ _ : Nat) : Option (Nat × Nat) := none
def g99 : Forest := ⟨99,4,fun i => g99Y[i]?.getD (0,0),g99C,g99A,g99L,g99I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g99P4_0 : block g99 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g99B4 : block g99 4 0 1=true := g99P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g99T : checkedTables g99 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g99 0 0 0 = true)
  · exact (rfl : block g99 1 0 0 = true)
  · exact (rfl : block g99 2 0 0 = true)
  · exact (rfl : block g99 3 0 0 = true)
  · exact g99B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g99G : graphValid g99 (boundsBefore K43) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low99 : Lower true (varsX 99) (graphGoal 99) 5 := lower_forest (g:=g99) (i:=0) (hints:=85) (before_sound K43 V43) g99G g99T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K99 := extendKnown K43 5 [(106,[16,48,32]),(149,[33,84,118]),(153,[48,65,33,32,80,118]),(169,[80,113,33,50,99])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V99 : Known true K99 := extend_ok (m:=99) V43 low99 (by decide +kernel)
def g105Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xdf7ec03c3ffe0fbefd,0x80787ffc1f7dfb00f0ff])),(BitVec.ofNat 152 (word80 [0x820404444444210408,0x8888888420810111111]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1fbf43c3c3fff03f7e,0x878787ffe07efd0f0f0f])),(BitVec.ofNat 152 (word80 [0x40808888888420810,0x11111110841020222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xe03fbc03fc3fffc07f,0x7807f87fff80fef00ff0])),(BitVec.ofNat 152 (word80 [0x81011111110841020,0x22222221082040444444]))),((BitVec.ofNat 152 (word80 [0xffc03ffc003fffff80,0x7ff8007fffff00fff000])),(BitVec.ofNat 152 (word80 [0x102022222221082040,0x44444442104080888888]))),(0x0,0x0),(0x0,0x0)]
def g105C : List ColumnInfo := [(1,0,104,0,4),(8,0,97,0,4),(32,0,73,0,4),(64,0,41,0,4)]
def g105A : List (List Nat) := [[],[101],[83],[83,99],[99,83],[99],[48],[48,101],[48,80],[48,80,96],[48,96,80],[48,96],[80,48],[80,48,99],[80],[80,96],[80,99],[80,99,48],[96,48,83],[96,48],[96,80],[96],[96,83,48],[96,83]]
def g105D3 := limbs80 #[#[0x23ea6a1221e12148110,0x8028]]
def g105D4 := limbs80 #[#[0x2fd0910bd42443e48110,0x609085870]]
def g105H4 (j : Nat) := if j=0 then 0x20000200 else 0
def g105D5 (j : Nat) := if j=0 then 0xd1027d10 else 0
def g105H5 := limbs80 #[#[0x7c8400000800000001e2,0x10c02280000000088000,0x6]]
def g105D6 (j : Nat) := if j=0 then 0x3904f else 0
def g105H6 := limbs80 #[#[0x9000000000000000000,0xc0000400016800025000]]
def g105L : Nat → Packing
  | 3 => (2,3,2,0,0,5,0,g105D3)
  | 4 => (3,2,2,0,0,5,0,g105D4)
  | 5 => (1,1,2,0,0,0,0,g105D5)
  | 6 => (1,0,2,0,0,0,0,g105D6)
  | _ => emptyPacking
def g105I : Nat → Nat → Option (Nat × Nat)
  | 4 => lookupShort 1 11 0 3 1 0 g105H4
  | 5 => lookupShort 2 23 1 7 2 3 g105H5
  | 6 => lookupShort 1 23 0 7 0 5 g105H6
  | _ => fun _ => none
def g105 : Forest := ⟨105,6,fun i => g105Y[i]?.getD (0,0),g105C,g105A,g105L,g105I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105P3_0 : block g105 3 0 2=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g105B3 : block g105 3 0 2=true := g105P3_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105P4_0 : block g105 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g105B4 : block g105 4 0 3=true := g105P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105P5_0 : block g105 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g105B5 : block g105 5 0 1=true := g105P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105P6_0 : block g105 6 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g105B6 : block g105 6 0 1=true := g105P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105T : checkedTables g105 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g105 0 0 0 = true)
  · exact (rfl : block g105 1 0 0 = true)
  · exact (rfl : block g105 2 0 0 = true)
  · exact g105B3
  · exact g105B4
  · exact g105B5
  · exact g105B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g105G : graphValid g105 (boundsBefore K99) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low105 : Lower true (varsX 105) (graphGoal 105) 7 := lower_forest (g:=g105) (i:=0) (hints:=3) (before_sound K99 V99) g105G g105T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K105 := extendKnown K99 7 [(105,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V105 : Known true K105 := extend_ok (m:=105) V99 low105 (by decide +kernel)
def g61Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xf007ff0ffffff007ff,0xff87ffffd45c460f83ff])),(BitVec.ofNat 152 (word80 [0xa0500a201000a05014,0x1100082401806108421]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff8000ff87ffff801,0xfff87fc05373b2007c00])),(BitVec.ofNat 152 (word80 [0xc0622c40a122c46258,0x8a012108527132b5ad6b]))),((BitVec.ofNat 152 (word80 [0xfffffff0007ffffffe,0x7ffcafd11df0001f])),(BitVec.ofNat 152 (word80 [0x280b002c20b008060,0x2c220a00a541186318c6]))),((BitVec.ofNat 152 (word80 [0x7fffffff,0xffff80004d2fe8007fe0])),(BitVec.ofNat 152 (word80 [0xb04c08b044c090481,0x30004c100d06c94a5294]))),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x33aa61bff8000])),(BitVec.ofNat 152 (word80 [0xc07000c00700e0701,0xc04470211aa6018c6318]))),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g61C : List ColumnInfo := [(0,4,41,16,5),(4,0,57,0,5),(8,0,53,0,4),(16,4,41,0,4),(32,0,29,0,4)]
def g61A : List (List Nat) := [[],[83]]
def g61D4 (j : Nat) := if j=0 then 0x4fd5120 else 0
def g61D5 := limbs80 #[#[0x480e140fd42fe20fd20,0x4088]]
def g61H5 (j : Nat) := if j=0 then 0x0 else 0
def g61D6 (j : Nat) := if j=0 then 0x18989f else 0
def g61H6 := limbs80 #[#[0x20000000000,0x5620,0x501800000]]
def g61L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g61D4)
  | 5 => (3,1,3,0,0,5,0,g61D5)
  | 6 => (1,0,3,0,0,0,0,g61D6)
  | _ => emptyPacking
def g61I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g61H5
  | 6 => lookupShort 1 43 0 5 2 1 g61H6
  | _ => fun _ => none
def g61 : Forest := ⟨61,6,fun i => g61Y[i]?.getD (0,0),g61C,g61A,g61L,g61I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P4_0 : block g61 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B4 : block g61 4 0 1=true := g61P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P5_0 : block g61 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B5 : block g61 5 0 3=true := g61P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61P6_0 : block g61 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g61B6 : block g61 6 0 1=true := g61P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61T : checkedTables g61 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g61 0 0 0 = true)
  · exact (rfl : block g61 1 0 0 = true)
  · exact (rfl : block g61 2 0 0 = true)
  · exact (rfl : block g61 3 0 0 = true)
  · exact g61B4
  · exact g61B5
  · exact g61B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g61G : graphValid g61 (boundsBefore K105) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low61 : Lower true (varsX 61) (graphGoal 61) 7 := lower_forest (g:=g61) (i:=0) (hints:=1027) (before_sound K105 V105) g61G g61T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K61 := extendKnown K105 7 [(61,[]),(93,[101]),(117,[83,99]),(118,[16,83,99]),(182,[64,16,82,50,115,99]),(188,[112,16,82,50,67,97]),(214,[64,16,98,50,117]),(220,[112,16,98,50,67,84,81]),(229,[83,116,99]),(236,[48,16,81,116,97]),(242,[16,114,83,99,50]),(248,[48,16,66,81,114,97])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V61 : Known true K61 := extend_ok (m:=61) V105 low61 (by decide +kernel)
def g107Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xff0ff01fe3f8ffe0,0x3fc7f1ffd675000f00ff])),(BitVec.ofNat 152 (word80 [0xa0a20a14148120142,0x82902402163411111111]))),((BitVec.ofNat 152 (word80 [0xff000fffe003ff1fff,0xc007fe3f317a00f00f00])),(BitVec.ofNat 152 (word80 [0x2c2c42c18590a04583,0xb214084b17a33333333]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffc001fff,0xfff8003fede10f00f00f])),(BitVec.ofNat 152 (word80 [0x303083020600c48604,0xc01890829c122222222]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffff0000000001fff,0xffffffc01388f000fff0])),(BitVec.ofNat 152 (word80 [0x404004040801000808,0x10020010000044444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffffffe000,0x2816ffff0000])),(BitVec.ofNat 152 (word80 [0x808008081002001010,0x20040020000088888888]))),(0x0,0x0),(0x0,0x0)]
def g107C : List ColumnInfo := [(2,0,105,0,7)]
def g107A : List (List Nat) := [[],[101],[48],[48,101]]
def g107D7 (j : Nat) := if j=0 then 0x3f else 0
def g107L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g107D7)
  | _ => emptyPacking
def g107I (_ _ : Nat) : Option (Nat × Nat) := none
def g107 : Forest := ⟨107,7,fun i => g107Y[i]?.getD (0,0),g107C,g107A,g107L,g107I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107P7_0 : block g107 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g107B7 : block g107 7 0 1=true := g107P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107T : checkedTables g107 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g107 0 0 0 = true)
  · exact (rfl : block g107 1 0 0 = true)
  · exact (rfl : block g107 2 0 0 = true)
  · exact (rfl : block g107 3 0 0 = true)
  · exact (rfl : block g107 4 0 0 = true)
  · exact (rfl : block g107 5 0 0 = true)
  · exact (rfl : block g107 6 0 0 = true)
  · exact g107B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g107G : graphValid g107 (boundsBefore K61) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low107 : Lower true (varsX 107) (graphGoal 107) 8 := lower_forest (g:=g107) (i:=0) (hints:=83) (before_sound K61 V61) g107G g107T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K107 := extendKnown K61 8 [(233,[80,113,33,99,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V107 : Known true K107 := extend_ok (m:=107) V61 low107 (by decide +kernel)
def g121Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfc7fc07fffc7ffc07f,0xffc7ffffd119100f0fff])),(BitVec.ofNat 152 (word80 [0x80081010080008101,0x800100000001111111]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x7fff807ff87fff80,0x7ff87f87aaad60f0f00f])),(BitVec.ofNat 152 (word80 [0x5105020a050105020a,0x5010210228d02222222]))),((BitVec.ofNat 152 (word80 [0x7fffff80007fffff,0x80007ff87b48c00000f0])),(BitVec.ofNat 152 (word80 [0x6256142c561256244c,0x561254017b48ceeeeeee]))),((BitVec.ofNat 152 (word80 [0xff80000000007fffff,0xffff80000ff28f00ff00])),(BitVec.ofNat 152 (word80 [0x801818301824180810,0x180018220d7004444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffff800000,0x6446ffff0000])),(BitVec.ofNat 152 (word80 [0x6020406000603060,0x602460444002f8888888]))),(0x0,0x0),(0x0,0x0)]
def g121C : List ColumnInfo := [(16,0,105,0,7)]
def g121A : List (List Nat) := [[],[101],[83],[83,99],[99,83],[99]]
def g121D7 (j : Nat) := if j=0 then 0x3f else 0
def g121L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g121D7)
  | _ => emptyPacking
def g121I (_ _ : Nat) : Option (Nat × Nat) := none
def g121 : Forest := ⟨121,7,fun i => g121Y[i]?.getD (0,0),g121C,g121A,g121L,g121I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121P7_0 : block g121 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g121B7 : block g121 7 0 1=true := g121P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121T : checkedTables g121 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g121 0 0 0 = true)
  · exact (rfl : block g121 1 0 0 = true)
  · exact (rfl : block g121 2 0 0 = true)
  · exact (rfl : block g121 3 0 0 = true)
  · exact (rfl : block g121 4 0 0 = true)
  · exact (rfl : block g121 5 0 0 = true)
  · exact (rfl : block g121 6 0 0 = true)
  · exact g121B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g121G : graphValid g121 (boundsBefore K107) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low121 : Lower true (varsX 121) (graphGoal 121) 8 := lower_forest (g:=g121) (i:=0) (hints:=3) (before_sound K107 V107) g121G g121T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K121 := extendKnown K107 8 [(121,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V121 : Known true K121 := extend_ok (m:=121) V107 low121 (by decide +kernel)
def g122Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffc03ffff0fffc03f,0xfff0fffff9560600f0ff])),(BitVec.ofNat 152 (word80 [0x202828140220028281,0x40220020980602111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffc01fff0ffffc0,0x1fff0ff01cb5390f0f00])),(BitVec.ofNat 152 (word80 [0x40b0305814020b0305,0x81402042189511333333]))),((BitVec.ofNat 152 (word80 [0xffffffe0000ffffff,0xe0000fff23b56600000f])),(BitVec.ofNat 152 (word80 [0x8ac141615844ac2426,0x15844a8023b164eeeeee]))),((BitVec.ofNat 152 (word80 [0xf00000000000ffffff,0xfffff000134bf8f00ff0])),(BitVec.ofNat 152 (word80 [0x30181806088300808,0x6000304014868444444]))),((BitVec.ofNat 152 (word80 [0xffffffffffff000000,0xcea8c5fff000])),(BitVec.ofNat 152 (word80 [0xc0202018000c03030,0x18088c08462084888888]))),(0x0,0x0),(0x0,0x0)]
def g122C : List ColumnInfo := [(0,16,104,2,5),(8,0,114,0,5),(16,0,106,0,5),(2,16,104,0,4),(32,0,90,0,4),(64,0,58,0,4)]
def g122A : List (List Nat) := [[],[101]]
def g122D4 (j : Nat) := if j=0 then 0x5dd4543 else 0
def g122D5 (j : Nat) := if j=0 then 0x108404fd43 else 0
def g122H5 (j : Nat) := if j=0 then 0xc else 0
def g122D6 (j : Nat) := if j=0 then 0x2c458bf else 0
def g122H6 (j : Nat) := if j=0 then 0x1 else 0
def g122L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g122D4)
  | 5 => (1,1,3,0,0,0,0,g122D5)
  | 6 => (1,0,3,0,0,0,0,g122D6)
  | _ => emptyPacking
def g122I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g122H5
  | 6 => lookupShort 1 2 0 2 0 0 g122H6
  | _ => fun _ => none
def g122 : Forest := ⟨122,6,fun i => g122Y[i]?.getD (0,0),g122C,g122A,g122L,g122I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122P4_0 : block g122 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g122B4 : block g122 4 0 1=true := g122P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122P5_0 : block g122 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g122B5 : block g122 5 0 1=true := g122P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122P6_0 : block g122 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g122B6 : block g122 6 0 1=true := g122P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122T : checkedTables g122 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g122 0 0 0 = true)
  · exact (rfl : block g122 1 0 0 = true)
  · exact (rfl : block g122 2 0 0 = true)
  · exact (rfl : block g122 3 0 0 = true)
  · exact g122B4
  · exact g122B5
  · exact g122B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g122G : graphValid g122 (boundsBefore K121) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low122 : Lower true (varsX 122) (graphGoal 122) 7 := lower_forest (g:=g122) (i:=0) (hints:=17911872) (before_sound K121 V121) g122G g122T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K122 := extendKnown K121 7 [(173,[16,112,66,83,48,99]),(181,[16,50,84,118]),(205,[16,112,66,99,80]),(213,[16,50,100,84,117])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V122 : Known true K122 := extend_ok (m:=122) V121 low122 (by decide +kernel)
def g124Y : Array (Bits × Bits) := #[(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff003ffffc3ffc00ff,0xfff0fffc7a695700003f])),(BitVec.ofNat 152 (word80 [0x8a9288a10892294a42,0x90224880380957555555]))),((BitVec.ofNat 152 (word80 [0xffffc00fffffffff00,0x3fffffc289acf903ffc0])),(BitVec.ofNat 152 (word80 [0x2c0302c05000b00c0b,0x140010a002c990c30c3]))),((BitVec.ofNat 152 (word80 [0xfffffff0003fffffff,0xc000fffd77e88a00003f])),(BitVec.ofNat 152 (word80 [0x3024130a6124c2108c,0x2584920147e088aaaaaa]))),((BitVec.ofNat 152 (word80 [0x3fffffff,0xffff00012697f4fc0fc0])),(BitVec.ofNat 152 (word80 [0xc0381c038207006010,0x6001c1122836030c30c]))),((BitVec.ofNat 152 (word80 [0xffffffffffc0000000,0x39d530dfff000])),(BitVec.ofNat 152 (word80 [0xc0200c00380380e0,0x3808e0209d5004c30c30]))),(0x0,0x0),(0x0,0x0)]
def g124C : List ColumnInfo := [(0,4,104,16,5)]
def g124A : List (List Nat) := [[],[101],[83],[83,99],[99,83],[99],[66],[66,101],[66,83],[66,83,99],[66,99,83],[66,99]]
def g124D5 (j : Nat) := if j=0 then 0x3f else 0
def g124L : Nat → Packing
  | 5 => (1,0,1,0,0,0,0,g124D5)
  | _ => emptyPacking
def g124I (_ _ : Nat) : Option (Nat × Nat) := none
def g124 : Forest := ⟨124,5,fun i => g124Y[i]?.getD (0,0),g124C,g124A,g124L,g124I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124P5_0 : block g124 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g124B5 : block g124 5 0 1=true := g124P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124T : checkedTables g124 5 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g124 0 0 0 = true)
  · exact (rfl : block g124 1 0 0 = true)
  · exact (rfl : block g124 2 0 0 = true)
  · exact (rfl : block g124 3 0 0 = true)
  · exact (rfl : block g124 4 0 0 = true)
  · exact g124B5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g124G : graphValid g124 (boundsBefore K122) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low124 : Lower true (varsX 124) (graphGoal 124) 6 := lower_forest (g:=g124) (i:=0) (hints:=53629952) (before_sound K122 V122) g124G g124T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K124 := extendKnown K122 6 [(124,[]),(230,[49,116]),(244,[82,50,100,67,115])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V124 : Known true K124 := extend_ok (m:=124) V122 low124 (by decide +kernel)
def g157Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe1ff00ff87f87ffc0,0x7fff8fffd8b95000f0ff])),(BitVec.ofNat 152 (word80 [0x1440a0a05101100285,0x5012008488941111111]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x1ffff0007ff87fff,0x807ff1fc2b1e600f0f00])),(BitVec.ofNat 152 (word80 [0x5882c0c1620a010b06,0x160a0411291e43333333]))),((BitVec.ofNat 152 (word80 [0x1fffffff80007fff,0xff8001ff941fb0f0000f])),(BitVec.ofNat 152 (word80 [0x610b0505802c222c08,0x182c48a01416b6666666]))),((BitVec.ofNat 152 (word80 [0xffe000000000007fff,0xfffffe000be4bf000ff0])),(BitVec.ofNat 152 (word80 [0x800c06060430443010,0x203000c20260b4444444]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffffffff8000,0x6442cffff000])),(BitVec.ofNat 152 (word80 [0x1008080040004020,0x40400100000008888888]))),(0x0,0x0)]
def g157C : List ColumnInfo := [(1,0,156,0,5),(4,0,153,0,5),(8,0,149,0,5),(16,0,141,0,5)]
def g157A : List (List Nat) := [[],[64,50]]
def g157D6 (j : Nat) := if j=0 then 0x4e09f else 0
def g157L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g157D6)
  | _ => emptyPacking
def g157I (_ _ : Nat) : Option (Nat × Nat) := none
def g157 : Forest := ⟨157,6,fun i => g157Y[i]?.getD (0,0),g157C,g157A,g157L,g157I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g157P6_0 : block g157 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g157B6 : block g157 6 0 1=true := g157P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g157T : checkedTables g157 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g157 0 0 0 = true)
  · exact (rfl : block g157 1 0 0 = true)
  · exact (rfl : block g157 2 0 0 = true)
  · exact (rfl : block g157 3 0 0 = true)
  · exact (rfl : block g157 4 0 0 = true)
  · exact (rfl : block g157 5 0 0 = true)
  · exact g157B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g157G : graphValid g157 (boundsBefore K124) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low157 : Lower true (varsX 157) (graphGoal 157) 7 := lower_forest (g:=g157) (i:=0) (hints:=1027) (before_sound K124 V124) g157G g157T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K157 := extendKnown K124 7 [(157,[]),(185,[48,66,80,114,32]),(217,[48,66,96,114,82,80])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V157 : Known true K157 := extend_ok (m:=157) V124 low157 (by decide +kernel)
def g241Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe01ffffc7ffe01ff8,0xfffffffea4e401f07fff])),(BitVec.ofNat 152 (word80 [0x40402008000404010,0x1000800000002108421]))),(0x0,0x0),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfffe00fff87fffe000,0xff87fc3d463f7e00001f])),(BitVec.ofNat 152 (word80 [0xa8485415010a8082a2,0xa10908146254c6318c6]))),((BitVec.ofNat 152 (word80 [0xffffff00007fffffff,0x7ffc3db22800f83e0])),(BitVec.ofNat 152 (word80 [0x3010184612230908c0,0x4c22200b832294a5294a]))),((BitVec.ofNat 152 (word80 [0x7fffffff,0xfff800007f49800ffc00])),(BitVec.ofNat 152 (word80 [0xc1616098244c121300,0x9004c1107c49294a5294]))),((BitVec.ofNat 152 (word80 [0xffffffffff80000000,0x3289bfff00000])),(BitVec.ofNat 152 (word80 [0x18180e000701c1c04,0xe0470222289ab18c6318]))),(0x0,0x0)]
def g241C : List ColumnInfo := [(16,0,225,0,5),(32,0,209,0,5),(64,0,177,0,5),(128,0,113,0,5),(96,0,145,0,4),(144,0,97,0,4)]
def g241A : List (List Nat) := [[],[101],[84,118],[84,116,100],[100,84,117],[100,117],[116],[116,101]]
def g241D4 := limbs80 #[#[0x197d8d528425f6354910,0x31825d631412]]
def g241D5 := limbs80 #[#[0x403543eefbf3e1048510,0xa552ad507521548d2138,0x62a4f931001d414505d4,0x26020000cc62b33223b,0x808000140400023]]
def g241H5 (j : Nat) := if j=0 then 0x20012000008021a80 else 0
def g241D6 := limbs80 #[#[0x150e4480fd21fe10fd10,0x540885432]]
def g241H6 := limbs80 #[#[0x60004b8000006b004040,0x41840044806143f1408a,0x22c26349a90000000000]]
def g241D7 (j : Nat) := if j=0 then 0x1605f else 0
def g241H7 := limbs80 #[#[0xc5480000004,0xc4e40000000000,0xd8070000000002a00060,0x2000000004e00,0x16]]
def g241L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g241D4)
  | 5 => (10,2,3,262147,34,7,1029,g241D5)
  | 6 => (3,1,3,0,0,6,0,g241D6)
  | 7 => (1,0,3,0,0,0,0,g241D7)
  | _ => emptyPacking
def g241I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 11 0 6 2 2 g241H5
  | 6 => lookupShort 5 29 3 8 4 2 g241H6
  | 7 => lookupShort 3 47 1 7 2 3 g241H7
  | _ => fun _ => none
def g241 : Forest := ⟨241,7,fun i => g241Y[i]?.getD (0,0),g241C,g241A,g241L,g241I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g241P4_0 : block g241 4 0 3=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g241B4 : block g241 4 0 3=true := g241P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g241P5_0 : block g241 5 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g241P5_1 : block g241 5 1 9=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g241B5 : block g241 5 0 10=true := (@block_merge g241 5 0 1 9 g241P5_0 g241P5_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g241P6_0 : block g241 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g241B6 : block g241 6 0 3=true := g241P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g241P7_0 : block g241 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g241B7 : block g241 7 0 1=true := g241P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g241T : checkedTables g241 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g241 0 0 0 = true)
  · exact (rfl : block g241 1 0 0 = true)
  · exact (rfl : block g241 2 0 0 = true)
  · exact (rfl : block g241 3 0 0 = true)
  · exact g241B4
  · exact g241B5
  · exact g241B6
  · exact g241B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g241G : graphValid g241 (boundsBefore K157) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low241 : Lower true (varsX 241) (graphGoal 241) 8 := lower_forest (g:=g241) (i:=0) (hints:=4) (before_sound K157 V157) g241G g241T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K241 := extendKnown K157 8 [(241,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V241 : Known true K241 := extend_ok (m:=241) V157 low241 (by decide +kernel)
def g125Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffff83fffff622e8,0x4f4690003f80fe03fff])),(BitVec.ofNat 152 (word80 [0xa0010800040220a0,0x4044802040810204081]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffc1ffe02d488,0x4fcbc6000000001fc000])),(BitVec.ofNat 152 (word80 [0x92c48a00490822d088,0x47cb4456ad5ab56ad5ab]))),((BitVec.ofNat 152 (word80 [0xfff000001ffffbd84e,0x91211a01fc07f000007f])),(BitVec.ofNat 152 (word80 [0x3002c10805001404c,0x1121120c183060c18306]))),((BitVec.ofNat 152 (word80 [0xffffffffe0000804f6,0x691ab3000000001fff80])),(BitVec.ofNat 152 (word80 [0x240930001260480456,0x2810b3a952a54a952a54]))),((BitVec.ofNat 152 (word80 [0x91711,0xa28774fe0007ffe00000])),(BitVec.ofNat 152 (word80 [0x3801c0210380881601,0xa082243060c183060c18]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0xc00e00421c01048912,0x4a4001c183060c183060]))),(0x0,0x0),(0x0,0x0)]
def g125C : List ColumnInfo := [(0,4,105,16,8),(4,0,121,0,8),(8,0,117,0,7),(16,4,105,0,7),(32,0,93,0,7),(64,0,61,0,7),(1,0,124,0,6),(40,0,85,0,4),(72,0,53,0,4),(96,0,29,0,4)]
def g125A : List (List Nat) := [[],[101],[83],[83,99],[99,83],[99]]
def g125D4 (j : Nat) := if j=0 then 0x192975e115290120 else 0
def g125D5 := limbs80 #[#[0x50120549404814250120,0x48176551205514248372,0x54b6050952901201d564,0xcaf1bbaa7a8ef7255220,0x759413642f2baae2f5a,0x84685504b85026141f65,0xf7250e091965355d58b,0x32444006551d16481602,0x13562b54a54172c54a1,0x8000000000000040]]
def g125H5 (j : Nat) := if j=0 then 0x3200 else 0
def g125D6 := limbs80 #[#[0x59120551205092050120,0x5814254942d912090120,0xd9542d81429814259542,0xebdd7e7f1f5922055220,0x1faf5fab97beddebf3f7,0xe416a104aa8c1ba9d284,0x46ca10b2866e418a901e,0xa0a2ea91b2a42ca98a92,0x6ba8beca2eb28dec836a,0xa6db218cec42bb11eea2,0xaeaa3ba9aeea6a3a996e,0x38eeba2bb632c987b960,0xa950aed26b9496eae7b9,0x12000ae163b840aeb4e,0x5027936984ae4f210d04,0xb85b2cf61add549d4aa3,0x9c4c2471b8942a04f574,0x8fc3dfaeb6aae5469341,0x29cd154e2101700c1735,0xd810fa0989a871201242,0x4c8501008b0a2087b40a,0x2138155840000c840250,0x65865040001019413,0x348400000201d6100008,0x30100008069086c]]
def g125H6 := limbs80 #[#[0x950e154c3d20c02d0060,0x8000052f8200a384e002,0xe92030045a0200000291,0x1800003139c0061,0x5609aa00621a31d43,0x21a46006880128,0x1824580000]]
def g125D7 := limbs80 #[#[0x9403fffbeefe2050920,0x36045923640590542290,0x643550d400d951655549,0x3595e607581d54bd90d,0xfa2cec64290f0541a068,0x498c6a16f371b5186ae4,0xd70908149095c7388719,0x819201800a404450860,0xc6c1dcb047b011fc6057,0x33e023f5014482940848,0x84918821f3e033e01ba0,0x5660a1f]]
def g125H7 := limbs80 #[#[0xb8848280020809a21454,0x25460021041a00000386,0x17a2625092c4709350a2,0x228000000924000008,0xb08a4842a03e04800212,0xc800001a100000002803,0xcf021a2000000c300000,0x83c81d0621b4b843048e,0xe001a7c1fc4c00031a4f,0x8006454278700000008,0x10e95c0200343a084008,0x40d42da154331182e80c,0xda1a81512a0aa3693400,0x1a0000010500000225e1,0x606001a7c000005,0x48a00000102000824]]
def g125D8 := limbs80 #[#[0xc6909007f50bfc41fd20,0x14c70d68234c689ab414,0x1131ea4]]
def g125H8 := limbs80 #[#[0x48c001020,0x80000,0x41400002200000,0x888000000f0000,0x10000000000d08000000,0xd0000000000000000034,0xc2800000000000,0x0,0x1000000012100000c100,0x8b70e0028b8321,0x600000000000000,0x70000000000001030000,0x31000000000004904,0xc40400c1c00204000000,0xa00000000008080b0012,0x824000018e003250002]]
def g125D9 (j : Nat) := if j=0 then 0x1542317f else 0
def g125H9 := limbs80 #[#[0x4a000000b80460000000,0xa00000000000000,0x10800000000a20248000]]
def g125L : Nat → Packing
  | 4 => (1,5,4,0,0,0,0,g125D4)
  | 5 => (14,4,4,589833,68,7,1025,g125D5)
  | 6 => (39,3,4,851982,68,9,1041,g125D6)
  | 7 => (18,2,4,262147,34,9,1042,g125D7)
  | 8 => (3,1,4,0,0,7,0,g125D8)
  | 9 => (1,0,4,0,0,0,0,g125D9)
  | _ => emptyPacking
def g125I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 3 0 5 0 3 g125H5
  | 6 => lookupShort 8 53 5 9 4 3 g125H6
  | 7 => lookupShort 18 107 5 11 6 3 g125H7
  | 8 => lookupShort 8 127 2 10 5 3 g125H8
  | 9 => lookupShort 2 47 0 7 2 3 g125H9
  | _ => fun _ => none
def g125 : Forest := ⟨125,9,fun i => g125Y[i]?.getD (0,0),g125C,g125A,g125L,g125I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P4_0 : block g125 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B4 : block g125 4 0 1=true := g125P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P5_0 : block g125 5 0 14=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B5 : block g125 5 0 14=true := g125P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6_0 : block g125 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P6_3 : block g125 6 3 36=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B6 : block g125 6 0 39=true := (@block_merge g125 6 0 3 36 g125P6_0 g125P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7_0 : block g125 7 0 10=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125P7_10 : block g125 7 10 8=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g125B7 : block g125 7 0 18=true := (@block_merge g125 7 0 10 8 g125P7_0 g125P7_10)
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
  · exact g125B4
  · exact g125B5
  · exact g125B6
  · exact g125B7
  · exact g125B8
  · exact g125B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g125G : graphValid g125 (boundsBefore K241) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low125 : Lower true (varsX 125) (graphGoal 125) 10 := lower_forest (g:=g125) (i:=0) (hints:=1027) (before_sound K241 V241) g125G g125T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K125 := extendKnown K241 10 [(125,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V125 : Known true K125 := extend_ok (m:=125) V241 low125 (by decide +kernel)
def g189Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3fffffc1fffff622e,0xa02d1a40000fc0fc0fff])),(BitVec.ofNat 152 (word80 [0x28028008400040220a,0x20011201041041041041]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc003fffe0ffe02952,0xa662f48003f00003f000])),(BitVec.ofNat 152 (word80 [0x304b04500210822902,0xa462d40b2cb2cb2cb2cb]))),((BitVec.ofNat 152 (word80 [0xffffc00000ffffbd84,0x91d84280fc003f00003f])),(BitVec.ofNat 152 (word80 [0x400c01608405001884,0x81584086186186186186]))),((BitVec.ofNat 152 (word80 [0xffffffffff0000804d,0x6956a9bf00000003ffc0])),(BitVec.ofNat 152 (word80 [0x809009800026048044,0x9142994514514514514]))),((BitVec.ofNat 152 (word80 [0x9171,0x18b1dc4000003ffc0000])),(BitVec.ofNat 152 (word80 [0x2e02e0108b8088171,0x18a08c78e38e38e38e38]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0x4e93,0x4f80057fffffc0000000])),(BitVec.ofNat 152 (word80 [0x300300210c0104411,0x42800060820820820820]))),(0x0,0x0)]
def g189C : List ColumnInfo := [(1,0,188,0,7),(4,0,185,0,7),(8,0,181,0,7),(16,0,173,0,7),(32,0,157,0,7),(128,0,61,0,7),(0,4,41,144,6),(0,32,148,9,6),(1,32,148,8,5),(8,32,148,1,5),(12,0,177,0,5),(16,4,41,128,5),(20,0,169,0,5),(33,0,156,0,5),(36,0,153,0,5),(128,4,41,16,5),(132,0,57,0,5),(9,0,148,0,4),(9,32,148,0,4),(17,0,172,0,4),(24,0,165,0,4),(41,0,148,0,4),(52,0,137,0,4),(136,0,53,0,4),(144,0,41,0,4),(144,4,41,0,4),(148,0,41,0,4)]
def g189A : List (List Nat) := [[],[112,82,67]]
def g189D5 := limbs80 #[#[0x4c950483d8dc95254110,0x482da6153254120f4953,0xe0d5254120e696354950,0x54130cb764dc553482da,0xb6785b30603d254932,0x10]]
def g189D6 := limbs80 #[#[0x4c9204c520541104c110,0x54d20549205452054120,0x4c930d91205952058d20,0xd9530d89305953054130,0xe7f2fd89504c950d8132,0x76b99beddedf5f7dbddd,0x2aa07f9fafb7d3e7deee,0xbaa94a9116a905c9901,0x99123b9062b9062b900,0xbb2090b1918a9921b912,0x6ba8ceb28daa98cbb214,0x9b89c7b998eb1987ba8c,0x3b9a4fb9243baa02bb1c,0xfb9b11b1318a931e9930,0x2bab85baacdb2adaa92d,0x2b9c833b442b93c5b9b4,0x8291085e1b050002bac0,0x4c15cac5489c49a04f06,0xe7b2f8fc4a14fd7939da,0x66b2186be5c6d160abd3,0x507001912eaf1f7fb1d1,0xc667c46462130604010,0xc0215440361141108c,0xcbc927908fa11939123f,0xe0200008f08401bc220,0x4c058089e10e7684000,0x460c46910b826d0401c,0x80101404026020100008,0x5645591001a44788]]
def g189H6 := limbs80 #[#[0x2,0x500011540000,0xd800000000000,0xb1202a40020000000,0x2bcc0000]]
def g189D7 := limbs80 #[#[0xebf10541404c93048110,0x2a603fffbf7f3efdfb6f,0xd9094a98a5404aa05540,0x966d8832a4193203b100,0x28a9144c8baa05952cc9,0x7624699275410aca4563,0xa2613123b031d8a8eca8,0x642caa16250a92854cc2,0x8581c6c56162b0995854,0x25078164460e83006400,0x4c91e3fced368c72a09e,0x845fa771bf6a1905c152,0xb1eb9a8a8b9be5a8fe28,0x51004a062a4cc92baeda,0xc8445c08214bc48c903a,0xb8e121068cd22083f0e2,0x2500d3040645049a1c8c,0x21a810045fb890be644a,0x4185de4c068cad1a47,0xc383107062d421668c01,0x41446e1219e5c4273708,0x17e0188d7e782135fb80,0xbb5e42457f440d5f104c,0xc61fa18dfc3030c7d608,0x89263e01224b51642fd0,0x23700f3c431afc243bb9,0x27f464465c211bc]]
def g189H7 := limbs80 #[#[0x82804300,0x80000004300000000000,0x20e9528,0x6800000820000000,0x8000000000023196,0x73c,0xe00314004b800009e000,0x3301d0000000008,0x900063d440,0x8c8000000000000,0x33e12005732800d200,0x2c80400000010da91b00,0x858000000000000000,0xd30000000000068400,0x60c000000058,0xa0089b424a004d0,0x190090000000000,0x1460000000000,0xaf8000000000021,0x80000000000285910000,0x11c00000000000c6,0xa400]]
def g189D8 := limbs80 #[#[0xa814c290510620443ffd,0x978b80532a834c690d50,0x44527bf0665848bd2ea0,0x34cac1c70024cb09e580,0xe00ca0471429a9aa3089,0x43dcfc1dc0077df0067b,0xffde4023446a23fbc802,0x29df28884ec487f1284c,0x1fd054]]
def g189H8 := limbs80 #[#[0x3aa2360c008c2202000,0x480000006972c370d000,0x8000031656000000a00c,0x664000000535988,0xc000061800000e000000,0x389ece83f04000071,0xd0f2b400040800011f42,0xa785a9cdf007613583,0x20000bc48c1158a24c00,0x18015128107908a70801,0x330e918c6]]
def g189D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g189H9 := limbs80 #[#[0xa00000008c0000000000,0xf00000000900002,0x400000000000,0x4900000000000000000,0x40000000000,0x332e000,0xe0228,0x7100000000000000,0x50000014800000000000,0x0,0x0,0x0,0x3500e00000000000,0x8400000000230,0x21]]
def g189L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g189D5)
  | 6 => (38,3,5,1179667,85,9,1046,g189D6)
  | 7 => (34,2,5,589831,67,10,1067,g189D7)
  | 8 => (11,1,5,131073,16,8,1051,g189D8)
  | 9 => (1,0,5,0,0,0,0,g189D9)
  | _ => emptyPacking
def g189I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 2 59 1 6 3 1 g189H6
  | 7 => lookupShort 12 191 2 9 6 1 g189H7
  | 8 => lookupShort 13 89 5 9 6 1 g189H8
  | 9 => lookupShort 4 163 0 7 4 1 g189H9
  | _ => fun _ => none
def g189 : Forest := ⟨189,9,fun i => g189Y[i]?.getD (0,0),g189C,g189A,g189L,g189I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P5_0 : block g189 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B5 : block g189 5 0 7=true := g189P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P6_0 : block g189 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P6_1 : block g189 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P6_5 : block g189 6 5 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B6 : block g189 6 0 38=true := (@block_merge g189 6 0 1 37 g189P6_0 (@block_merge g189 6 1 4 33 g189P6_1 g189P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P7_0 : block g189 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P7_6 : block g189 7 6 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P7_23 : block g189 7 23 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B7 : block g189 7 0 34=true := (@block_merge g189 7 0 6 28 g189P7_0 (@block_merge g189 7 6 17 11 g189P7_6 g189P7_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P8_0 : block g189 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P8_2 : block g189 8 2 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B8 : block g189 8 0 11=true := (@block_merge g189 8 0 2 9 g189P8_0 g189P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P9_0 : block g189 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B9 : block g189 9 0 1=true := g189P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189T : checkedTables g189 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g189 0 0 0 = true)
  · exact (rfl : block g189 1 0 0 = true)
  · exact (rfl : block g189 2 0 0 = true)
  · exact (rfl : block g189 3 0 0 = true)
  · exact (rfl : block g189 4 0 0 = true)
  · exact g189B5
  · exact g189B6
  · exact g189B7
  · exact g189B8
  · exact g189B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189G : graphValid g189 (boundsBefore K125) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low189 : Lower true (varsX 189) (graphGoal 189) 10 := lower_forest (g:=g189) (i:=0) (hints:=1027) (before_sound K125 V125) g189G g189T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K189 := extendKnown K125 10 [(189,[]),(221,[101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V189 : Known true K189 := extend_ok (m:=189) V125 low189 (by decide +kernel)
def g237Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x3ffe0ffffffffaa28,0x822f324003f000fc0fff])),(BitVec.ofNat 152 (word80 [0x28014200400040a008,0x2031201041041041041]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfc0000ffe0ffe06550,0xc6727580fc0000000000])),(BitVec.ofNat 152 (word80 [0x305584128214826540,0x8272758f3cf3cf3cf3cf]))),((BitVec.ofNat 152 (word80 [0xffffff0000ffff3586,0xb1c842bf00003f03f03f])),(BitVec.ofNat 152 (word80 [0x400600030401001402,0xa0484002082082082082]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffff0000084d,0x6956a980000fc003ffc0])),(BitVec.ofNat 152 (word80 [0x811800440046040844,0x49042994514514514514]))),((BitVec.ofNat 152 (word80 [0x1171,0x18b1dc40000ffffc0000])),(BitVec.ofNat 152 (word80 [0x26008980898080131,0x10b08468a28a28a28a28]))),((BitVec.ofNat 152 (word80 [0xce93,0x4f80057ffff000000000])),(BitVec.ofNat 152 (word80 [0x38010e010e0100a91,0x4d800070c30c30c30c30]))),(0x0,0x0)]
def g237C : List ColumnInfo := [(0,4,105,128,8),(4,0,233,0,8),(1,0,236,0,7),(8,0,229,0,7),(32,0,205,0,7),(64,0,173,0,7),(128,4,105,0,7),(96,0,141,0,5),(33,0,204,0,4),(40,0,197,0,4),(65,0,172,0,4),(72,0,165,0,4)]
def g237A : List (List Nat) := [[],[101],[48],[48,101]]
def g237D5 := limbs80 #[#[0x4c12050930481324c120,0x4c07458d205d94348143,0xc9ee68df62501304c940,0xa0bb20ab20f8bb2e9b72,0x9c1c1b8b22ca197ba06b,0x2404008a1e2c25ca155b,0x810075a7467cd95a13,0x3014040002000]]
def g237D6 := limbs80 #[#[0xd8d2058d2050d204c120,0x5893050930501304c930,0xe7f2fd9130d893059130,0x7cbcfe6df6df5f7ebbdb,0x104286a1ba152641fafb,0xfb203ac817b185a8618a,0xc22bb0b2c629ba022e80,0xee84a3a116e84db190ce,0x23ec4b69928ae863ba12,0xba39ee6f2a1b36c88cb2,0x2b950ee502ba4b28725,0xcd45d289147a310f0500,0x371a2c95aaa92e8f421d,0x9e4d2531d87c09f4f272,0x80413b000bc38d669f47,0x674dae2038c3a3840ea0,0x28201a8375090023ce05,0x9180301ab0ad04683643,0x36100602017e047486ce,0x100a43a825b0ad040000,0x26c2808030]]
def g237H6 := limbs80 #[#[0xa90000000000c921c,0x6620000000000c340000,0x5,0x8200008475c100000,0x20a9a15c7c5004600880,0x6300009]]
def g237D7 := limbs80 #[#[0x858d260fffef7bf4c120,0x9164aa1cd8aa659409b1,0x2758ba85f636b1b50c6c,0x26914752e10c5615006b,0xc76226720873ddc0c657,0x35c050834ca8c7549522,0xcf6203bba018b860cc49,0x121ce8099db700efdc20,0x26bf4025570077005278,0x30626fc60afe081cbd25,0x23846e7812]]
def g237H7 := limbs80 #[#[0x6440000b0212002030,0xc290019a000000000,0x3358c80266000019000,0x0,0x90000000801100000810,0x8a00000000000000008,0xe000034c0115c644c120,0xd5006280000000031,0x1060022c009be280,0x209b487,0x260079d540000398010d,0x52000000009c39,0x142c008b8000010c3800,0x40000000ab000000001a,0x11d4]]
def g237D8 := limbs80 #[#[0x869a9007f50ffa61fd20,0x38d14566415878d68315,0x49c656]]
def g237H8 := limbs80 #[#[0x80081062c002800,0x2000000000000000130,0x319980124009e10,0xd8000340030c012000,0x26800440000,0x3380000000000,0x22a36491658c06d1c]]
def g237D9 (j : Nat) := if j=0 then 0x1543261bf else 0
def g237H9 := limbs80 #[#[0x2001124003d000940000,0x8800]]
def g237L : Nat → Packing
  | 5 => (11,4,4,458759,51,7,1027,g237D5)
  | 6 => (30,3,4,851979,68,9,1043,g237D6)
  | 7 => (15,2,4,262146,33,9,1046,g237D7)
  | 8 => (3,1,4,0,0,7,0,g237D8)
  | 9 => (1,0,4,0,0,0,0,g237D9)
  | _ => emptyPacking
def g237I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 4 53 3 8 4 2 g237H6
  | 7 => lookupShort 11 127 4 9 5 2 g237H7
  | 8 => lookupShort 6 67 3 8 4 2 g237H8
  | 9 => lookupShort 1 23 0 6 2 2 g237H9
  | _ => fun _ => none
def g237 : Forest := ⟨237,9,fun i => g237Y[i]?.getD (0,0),g237C,g237A,g237L,g237I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P5_0 : block g237 5 0 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B5 : block g237 5 0 11=true := g237P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_0 : block g237 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P6_3 : block g237 6 3 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B6 : block g237 6 0 30=true := (@block_merge g237 6 0 3 27 g237P6_0 g237P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_0 : block g237 7 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P7_9 : block g237 7 9 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B7 : block g237 7 0 15=true := (@block_merge g237 7 0 9 6 g237P7_0 g237P7_9)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P8_0 : block g237 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B8 : block g237 8 0 3=true := g237P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237P9_0 : block g237 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g237B9 : block g237 9 0 1=true := g237P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237T : checkedTables g237 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g237 0 0 0 = true)
  · exact (rfl : block g237 1 0 0 = true)
  · exact (rfl : block g237 2 0 0 = true)
  · exact (rfl : block g237 3 0 0 = true)
  · exact (rfl : block g237 4 0 0 = true)
  · exact g237B5
  · exact g237B6
  · exact g237B7
  · exact g237B8
  · exact g237B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g237G : graphValid g237 (boundsBefore K189) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low237 : Lower true (varsX 237) (graphGoal 237) 10 := lower_forest (g:=g237) (i:=0) (hints:=1795) (before_sound K189 V189) g237G g237T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K237 := extendKnown K189 10 [(237,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V237 : Known true K237 := extend_ok (m:=237) V189 low237 (by decide +kernel)
def g245Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xffffffffffc1f5a2e2,0x10bcc80003f80fffc07f])),(BitVec.ofNat 152 (word80 [0xa002000084002020,0x1014c802040810204081]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff07fffe0205a9,0xd5c3c301fc0000003f80])),(BitVec.ofNat 152 (word80 [0x14c0841049002204a1,0x9582c1162c58b162c58b]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xfff00007fffffb486c,0x8b211efe000000003fff])),(BitVec.ofNat 152 (word80 [0x210128209200090848,0x821162850a142850a14]))),((BitVec.ofNat 152 (word80 [0xfffffff800000894d4,0x691ab3000007f01fc000])),(BitVec.ofNat 152 (word80 [0x860430021c084090c4,0x690a134c993264c99326]))),((BitVec.ofNat 152 (word80 [0x91713,0xa28774000007ffe00000])),(BitVec.ofNat 152 (word80 [0x3809c044e010890713,0x828124b162c58b162c58]))),((BitVec.ofNat 152 (word80 [0x4e917,0x7e4005fffff800000000])),(BitVec.ofNat 152 (word80 [0xc00e0087002104c116,0x624000c183060c183060]))),(0x0,0x0)]
def g245C : List ColumnInfo := [(4,0,241,0,8),(16,0,229,0,7),(32,0,213,0,7),(64,0,181,0,7),(128,0,117,0,7),(0,4,97,144,6),(0,32,148,65,6),(0,64,148,33,6),(1,0,244,0,6),(1,32,148,64,5),(1,64,148,32,5),(16,4,97,128,5),(32,64,148,1,5),(96,0,149,0,5),(128,4,97,16,5),(33,0,148,0,4),(33,64,148,0,4),(144,0,97,0,4),(144,4,97,0,4)]
def g245A : List (List Nat) := [[],[101],[116],[116,101]]
def g245D5 := limbs80 #[#[0xdc5524c31bd977254120,0x7823d61b7154a30cb764,0x9035]]
def g245D6 := limbs80 #[#[0x54930595205492054120,0xe7f3d58a3054a30d8552,0x7ebb7dadeeef5f9fbede,0xdc816e4255200b848548,0x8d5d919ee2d36553b29a,0xea1c1dd70aed5962a7b,0x2dcbca28876625038220,0x22341c00a10253d2d0cf,0x42a0cc400094386cecc8,0x12d05c040140402806c0,0xab0802e216d0580d99]]
def g245H6 (j : Nat) := if j=0 then 0x6014 else 0
def g245D7 := limbs80 #[#[0x6be30881524c93048110,0x4022403fffbf7f3eefef,0x400ec30ac386c88ac364,0xca52ca5aa474a072a06a,0xca7aa056cad2c592cb56,0x803a873aa5baa4beca7a,0x5a2710c7a2f930661f0a,0x69acd26712886c05d0cf,0x5e30e1a08ac024967b0b,0x8e800c111490b1204220,0x5443618f089d3440b930,0x232fe912cf121804f740,0x7bc089500cbcc99299d,0x8262f0c1309e50453ee1,0x82329051e4888a8065e1,0x364c3702a8a784530847,0x98e0514d2]]
def g245H7 := limbs80 #[#[0xe6000600c700190e030,0xc00008d0000820043000,0x38a0000d7c5000000c88,0x41aa4480a40000490b2]]
def g245D8 := limbs80 #[#[0xa658c298620a40443ffd,0x5dd7d38dc905402a1d52,0x61120a18a4063289824,0x5000edb1063481cc0d00,0x3d720396814baf033e80,0x2f2a04c7ad304]]
def g245H8 := limbs80 #[#[0x1178e46000048,0x32600000000,0x90000000,0x0,0xc9820000000000000000,0x1148000000000000001,0x0,0x400000000000000000,0x0,0x30a0000000000,0x0,0x0,0x48800000000,0x39a00,0x70000000,0xc400001c000000,0x20c00a08000000000,0x0,0x40000024000000000000,0x20,0x4080000000000,0x3660000000000049,0xc50000000000000000,0x106,0x0,0x9000000f000000000000,0x2378c000000000005]]
def g245D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g245H9 := limbs80 #[#[0x70118004008400558003,0xba00000008800087ac00,0x1a800000032,0x388d0]]
def g245L : Nat → Packing
  | 5 => (3,4,5,0,0,5,0,g245D5)
  | 6 => (14,3,5,720903,67,8,1038,g245D6)
  | 7 => (21,2,5,524295,51,9,1055,g245D7)
  | 8 => (8,1,5,131073,16,8,1043,g245D8)
  | 9 => (1,0,5,0,0,0,0,g245D9)
  | _ => emptyPacking
def g245I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 5 0 4 2 0 g245H6
  | 7 => lookupShort 5 37 4 8 4 2 g245H7
  | 8 => lookupShort 7 241 2 9 5 2 g245H8
  | 9 => lookupShort 3 41 2 7 3 2 g245H9
  | _ => fun _ => none
def g245 : Forest := ⟨245,9,fun i => g245Y[i]?.getD (0,0),g245C,g245A,g245L,g245I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P5_0 : block g245 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g245B5 : block g245 5 0 3=true := g245P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P6_0 : block g245 6 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P6_2 : block g245 6 2 12=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g245B6 : block g245 6 0 14=true := (@block_merge g245 6 0 2 12 g245P6_0 g245P6_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P7_0 : block g245 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P7_6 : block g245 7 6 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P7_15 : block g245 7 15 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g245B7 : block g245 7 0 21=true := (@block_merge g245 7 0 6 15 g245P7_0 (@block_merge g245 7 6 9 6 g245P7_6 g245P7_15))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P8_0 : block g245 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245P8_1 : block g245 8 1 7=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g245B8 : block g245 8 0 8=true := (@block_merge g245 8 0 1 7 g245P8_0 g245P8_1)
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
  · exact g245B5
  · exact g245B6
  · exact g245B7
  · exact g245B8
  · exact g245B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g245G : graphValid g245 (boundsBefore K237) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low245 : Lower true (varsX 245) (graphGoal 245) 10 := lower_forest (g:=g245) (i:=0) (hints:=1028) (before_sound K237 V237) g245G g245T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K245 := extendKnown K237 10 [(245,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V245 : Known true K245 := extend_ok (m:=245) V237 low245 (by decide +kernel)
def g246Y : Array (Bits × Bits) := #[(0x0,0x0),((BitVec.ofNat 152 (word80 [0xffffffffff07c70a98,0xe261cb000000ffff00ff])),(BitVec.ofNat 152 (word80 [0xa2010080210030010,0xc021ca21212121212121]))),((BitVec.ofNat 152 (word80 [0xfff83ffff8189726,0xc6994600ff000000ff00])),(BitVec.ofNat 152 (word80 [0x4c0420812400889206,0x4619420b0b0b0b0b0b0b]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff00003fffffed2123,0x7c8439ff00000000ffff])),(BitVec.ofNat 152 (word80 [0x100941024800240121,0x30841114141414141414]))),((BitVec.ofNat 152 (word80 [0xffffffc000002252c1,0x25fb340000ff00ff0000])),(BitVec.ofNat 152 (word80 [0x604180107021004281,0x24da3446464646464646]))),((BitVec.ofNat 152 (word80 [0x245d5e,0xb16d00000ffff000000])),(BitVec.ofNat 152 (word80 [0x808e02238042241d4e,0xb040098989898989898]))),((BitVec.ofNat 152 (word80 [0x13a4dd,0x980e26ffff0000000000])),(BitVec.ofNat 152 (word80 [0xf0043c00841324d8,0x880224e0e0e0e0e0e0e0]))),(0x0,0x0)]
def g246C : List ColumnInfo := [(4,0,242,0,7),(32,0,214,0,7),(64,0,182,0,7),(128,0,118,0,7),(0,4,98,144,6),(0,32,148,66,6),(0,64,148,34,6),(0,128,98,20,6),(16,0,230,0,6),(2,32,148,64,5),(2,64,148,32,5),(4,128,98,16,5),(16,4,98,128,5),(16,128,98,4,5),(96,0,150,0,5),(132,0,114,0,5),(20,0,98,0,4),(34,0,148,0,4),(34,64,148,0,4)]
def g246A : List (List Nat) := [[],[101],[114],[114,101],[65,82,118],[65,82,114,98],[65,98,82,117],[65,98,117]]
def g246D5 (j : Nat) := if j=0 then 0x30fdd76448530 else 0
def g246D6 := limbs80 #[#[0x35fb2642986bf6448530,0x9faed90c61afd91514c,0x2801028c189438]]
def g246H6 (j : Nat) := if j=0 then 0xc else 0
def g246D7 := limbs80 #[#[0xdaf9f8c220841514c020,0xb143b214b080b2bffbfb,0x90d8a89990989096b156,0x14935210f008a1a8a8d9,0x58428484bbaa9d8c786,0x301046e3c0184201e1c6,0x1f8043a06390c0228c80,0xf90902f609ae48900f89,0x253f01b808ec0938c865,0x2ff4]]
def g246H7 := limbs80 #[#[0x6800008000000061,0x4000000,0x29c08c00000]]
def g246D8 := limbs80 #[#[0x3182611024010420887f,0x22eec0966a422000a8a6,0x38200709700519449959,0x700a400e78c4082a511a,0xa4aed8063d40203a021,0x6384aff6901cf3d3070f,0x17]]
def g246H8 := limbs80 #[#[0x800000001800a5000f1,0x32282e05000850200006,0x10022000610055b5009a,0x29a0e008200c33c]]
def g246D9 (j : Nat) := if j=0 then 0x1882013f else 0
def g246H9 := limbs80 #[#[0x22f46007868085d8010a,0x61001810020a4e88c180,0x291b700713400000,0x4b454c000003580000,0xc07a2f5400000000182,0x687]]
def g246L : Nat → Packing
  | 5 => (1,4,5,0,0,0,0,g246D5)
  | 6 => (4,3,5,0,0,6,0,g246D6)
  | 7 => (11,2,5,327686,51,8,1047,g246D7)
  | 8 => (9,1,5,65537,0,8,1044,g246D8)
  | 9 => (1,0,5,0,0,0,0,g246D9)
  | _ => emptyPacking
def g246I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 2 0 2 0 0 g246H6
  | 7 => lookupShort 1 29 0 7 2 3 g246H7
  | 8 => lookupShort 5 31 4 9 4 3 g246H8
  | 9 => lookupShort 6 43 4 9 4 3 g246H9
  | _ => fun _ => none
def g246 : Forest := ⟨246,9,fun i => g246Y[i]?.getD (0,0),g246C,g246A,g246L,g246I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P5_0 : block g246 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B5 : block g246 5 0 1=true := g246P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P6_0 : block g246 6 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B6 : block g246 6 0 4=true := g246P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P7_0 : block g246 7 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P7_3 : block g246 7 3 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P7_5 : block g246 7 5 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B7 : block g246 7 0 11=true := (@block_merge g246 7 0 3 8 g246P7_0 (@block_merge g246 7 3 2 6 g246P7_3 g246P7_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g246P8_0 : block g246 8 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g246B8 : block g246 8 0 9=true := g246P8_0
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
theorem g246G : graphValid g246 (boundsBefore K245) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low246 : Lower true (varsX 246) (graphGoal 246) 10 := lower_forest (g:=g246) (i:=0) (hints:=554763328) (before_sound K245 V245) g246G g246T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K246 := extendKnown K245 10 [(252,[49,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V246 : Known true K246 := extend_ok (m:=246) V245 low246 (by decide +kernel)
def g249Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfffffe1ffffff90e3,0x30102000fc003f03ffff])),(BitVec.ofNat 152 (word80 [0x200400400004000000,0x41041041041041]))),(0x0,0x0),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xf001fffe0ffe0ff408,0x8c0fb03f000fc0fc003f])),(BitVec.ofNat 152 (word80 [0x402802802008205000,0x8009b082082082082082]))),((BitVec.ofNat 152 (word80 [0xfffe00000ffff05296,0xdf85fc0000000000fc0])),(BitVec.ofNat 152 (word80 [0x81302b044150015286,0xcb8538e38e38e38e38e]))),((BitVec.ofNat 152 (word80 [0xfffffffff000002956,0xda22500003f000fff000])),(BitVec.ofNat 152 (word80 [0x4408c000460422152,0x58224514514514514514]))),((BitVec.ofNat 152 (word80 [0xfad,0x4669000003ffff000000])),(BitVec.ofNat 152 (word80 [0x98130088980840ead,0x6400a28a28a28a28a28]))),((BitVec.ofNat 152 (word80 [0x6651,0x63c4cffffc0000000000])),(BitVec.ofNat 152 (word80 [0xe01c0110e01082451,0x63440c30c30c30c30c30]))),(0x0,0x0)]
def g249C : List ColumnInfo := [(8,0,241,0,8),(16,0,233,0,8),(128,0,121,0,8),(1,0,248,0,7),(32,0,217,0,7),(64,0,185,0,7),(96,0,153,0,5),(33,0,216,0,4),(65,0,184,0,4)]
def g249A : List (List Nat) := [[],[101]]
def g249D6 := limbs80 #[#[0xe5c61a4e037994350130,0x5]]
def g249D7 := limbs80 #[#[0xf59130f750d30fe50130,0x3600ff59130bfd9130b,0x1881c3cb1570908ae8a6,0x481c6cb1c061f2c63c06,0x81c60d5c72c071]]
def g249H7 (j : Nat) := if j=0 then 0x1 else 0
def g249D8 := limbs80 #[#[0xa41ca301e903fa87fd30,0x10728c0c31e]]
def g249H8 := limbs80 #[#[0x400000000000000,0x9000000000000210,0x90800c]]
def g249D9 (j : Nat) := if j=0 then 0x5432101bf else 0
def g249H9 (j : Nat) := if j=0 then 0xad000c00000 else 0
def g249L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g249D6)
  | 7 => (5,2,4,0,0,8,0,g249D7)
  | 8 => (2,1,4,0,0,6,0,g249D8)
  | 9 => (1,0,4,0,0,0,0,g249D9)
  | _ => emptyPacking
def g249I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 2 0 0 g249H7
  | 8 => lookupShort 1 31 0 6 3 1 g249H8
  | 9 => lookupShort 1 17 0 4 1 1 g249H9
  | _ => fun _ => none
def g249 : Forest := ⟨249,9,fun i => g249Y[i]?.getD (0,0),g249C,g249A,g249L,g249I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P6_0 : block g249 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B6 : block g249 6 0 1=true := g249P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_0 : block g249 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P7_4 : block g249 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B7 : block g249 7 0 5=true := (@block_merge g249 7 0 4 1 g249P7_0 g249P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P8_0 : block g249 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B8 : block g249 8 0 2=true := g249P8_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249P9_0 : block g249 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g249B9 : block g249 9 0 1=true := g249P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249T : checkedTables g249 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g249 0 0 0 = true)
  · exact (rfl : block g249 1 0 0 = true)
  · exact (rfl : block g249 2 0 0 = true)
  · exact (rfl : block g249 3 0 0 = true)
  · exact (rfl : block g249 4 0 0 = true)
  · exact (rfl : block g249 5 0 0 = true)
  · exact g249B6
  · exact g249B7
  · exact g249B8
  · exact g249B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g249G : graphValid g249 (boundsBefore K246) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low249 : Lower true (varsX 249) (graphGoal 249) 10 := lower_forest (g:=g249) (i:=0) (hints:=3) (before_sound K246 V246) g249G g249T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K249 := extendKnown K246 10 [(249,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V249 : Known true K249 := extend_ok (m:=249) V246 low249 (by decide +kernel)
def g253Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0x7fc0000ff803fe,0xffffc0820501389cfe])),(BitVec.ofNat 152 (word80 [0x10080402010080402,0x1008040000400180c56]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff80000000000001,0xff0000010c2632f17b4d])),(BitVec.ofNat 152 (word80 [0x2b158ac562b158ac56,0x2b158ac1042432f1794c]))),((BitVec.ofNat 152 (word80 [0xff0000001ff007fc00,0x7fc211380cc6638e])),(BitVec.ofNat 152 (word80 [0x6030180c06030180c,0x6030180012004422388]))),((BitVec.ofNat 152 (word80 [1,0xffff800c61c0cf0783f1])),(BitVec.ofNat 152 (word80 [0x542a150a8542a150a8,0x542a15042140cd0682a1]))),((BitVec.ofNat 152 (word80 [0x3fe00007fffe,0x307e00f007fc00])),(BitVec.ofNat 152 (word80 [0x984c26130984c26130,0x984c26107e005005d000]))),((BitVec.ofNat 152 (word80 [0x3ffffff80000,0x3f8000fff80001])),(BitVec.ofNat 152 (word80 [0x60b0582c160b0582c1,0x60b0582f8000aba00001]))),((BitVec.ofNat 152 (word80 [0xffffffc00000000000,0x3fffff00000000])),(BitVec.ofNat 152 (word80 [0x80c06030180c060301,0x80c0603ada9300000000]))),(0x0,0x0)]
def g253C : List ColumnInfo := [(1,0,252,0,10),(4,0,249,0,10),(8,0,245,0,10),(16,0,237,0,10),(32,0,221,0,10),(64,0,189,0,10),(128,0,125,0,10),(0,4,105,144,9),(12,0,241,0,8),(16,4,105,128,8),(20,0,233,0,8),(128,4,105,16,8),(132,0,121,0,8),(0,16,104,133,7),(0,32,148,73,7),(0,64,148,41,7),(5,0,248,0,7),(17,0,236,0,7),(24,0,229,0,7),(33,0,220,0,7),(36,0,217,0,7),(40,0,213,0,7),(48,0,205,0,7),(65,0,188,0,7),(68,0,185,0,7),(72,0,181,0,7),(80,0,173,0,7),(96,0,157,0,7),(136,0,117,0,7),(144,0,105,0,7),(144,4,105,0,7),(148,0,105,0,7),(160,0,93,0,7),(192,0,61,0,7),(1,4,104,144,6),(1,16,104,132,6),(1,32,148,72,6),(1,64,148,40,6),(4,16,104,129,6),(8,4,97,144,6),(8,32,148,65,6),(8,64,148,33,6),(9,0,244,0,6),(32,4,73,144,6),(32,64,148,9,6),(64,4,41,144,6),(64,32,148,9,6),(128,16,104,5,6),(129,0,124,0,6),(9,32,148,64,5),(9,64,148,32,5),(33,64,148,8,5),(40,64,148,1,5),(65,32,148,8,5),(72,32,148,1,5),(97,0,156,0,5),(104,0,149,0,5),(112,0,141,0,5),(129,16,104,4,5),(41,0,148,0,4),(41,64,148,0,4),(49,0,204,0,4),(56,0,197,0,4),(73,32,148,0,4),(105,0,148,0,4),(108,0,145,0,4),(116,0,137,0,4),(145,0,104,0,4),(145,4,104,0,4),(152,0,97,0,4),(152,4,97,0,4),(168,0,85,0,4),(176,0,73,0,4),(176,4,73,0,4),(224,0,29,0,4)]
def g253A : List (List Nat) := [[],[101]]
def g253D6 := limbs80 #[#[0x54940483a158d4250120,0x48154e456350120e8563,0x58d32581205539158d42,0x58120e95744c96048174,0x5d39358960481745cd62,0xe0563481745cd6358120,0x4c0a55d38158d2069d54,0x58d425813058d5250960,0x509406a15458d604c198,0x551634c950503a158d52,0x50950501635494254140,0x50154e456354140e8563,0xe456354942e8563dc950,0xdc1426839158d5250954,0x6a39755373583a158d52,0x2b9359aacb4eca4db07b,0xabe45f0af2571ab8b573,0x275d1a4dcf4673339399,0x82ea67527791b68da66d,0xe141161414dd4145d41f,0x5d4555502fe540f65411,0xed4e8ed4cc658a9ed497,0xe9141ed1365d467ed504,0xec9e2ec9a3ed59855170,0xeca535526e6562bec60a,0x552b2552c0ecaf25d5c6,0x605040302010005ec28d,0xefeeedcc6b6a6928270,0xc9b9a191817161493929,0x308982c433000c09f7d9,0x1c08e026016e05,0x2000080800040000000],#[0x2c840000e040000016,0x5c88000250400000]]
set_option maxRecDepth 16000 in
def g253D7 := limbs80 #[#[0x549424c110551324c110,0x66142581105494258110,0x61162581106615458110,0x6118258110e096258110,0x55382581106518258110,0x65d544c520551424c520,0x5d1634c920255744c520,0x651764c920e55744c920,0x54931501205093150120,0x55132501205513150120,0x615325012058d3250120,0xe153250120dd13250120,0x5cd425012058d4250120,0x58d52501205d94250120,0x54961501205096150120,0x50d62501205516150120,0x64d62501205cd6250120,0x5516350120e4d6250120,0xe4d6450120e456350120,0x551635092065b7450120,0xa617650d20e456350920,0x58d32581205513258120,0xdd132581205d13258120,0x58d4258120e513258120,0x60d42581205cd4258120,0x50d6258120e0d4258120,0x5d162581205cd6258120,0x64d625812060d6258120,0xe4d6258120e0d6258120,0x5d163581205cd6358120,0xe4d64581206116358120,0x5d382581205d17358120],#[0x65d54585205514258520,0xe6143589202557458520,0x61183589205d17358920,0x65d5458d205d38358920,0x2557458d205d17358d20,0x5538158d20e557458d20,0xdd38158d205d38158d20,0xe1b745cd20e55745cd20,0x5db855d120e10855d120,0x613825d920611835d920,0x61983dd120613835d920,0x5515250930e49544c930,0x5db825513058d5250930,0x58932581305513258130,0x5494258130e513258130,0x661425813058d4258130,0x6615458130e0d4258130,0x611625813050d6258130,0xe0d625813064d6258130,0x61163581305516358130,0x58f725813058d8258130,0x59383581305538358130,0x5db805513264b8358130,0x549424c540e495458d32,0x551634c94065d624c940,0x58d52509405d5634c940,0x5093154140e456350940,0x5513254140dc93154140,0x58d32541405893254140,0x58d42541405494254140,0x55161541405096154140,0xe4d6254140dc96154140],#[0xe4563541405516354140,0xe45635494058f7254140,0x61d83589405494258540,0x5d78158d405538158d40,0xe45635c940dd78158d40,0x5516354942e4563dc940,0x5538158d42e456354942,0x6438158d425d78158d42,0xe45635c142dd78158d42,0xe4563dc14258d52dc142,0x651624c960e49544c960,0x58d5250960551634c960,0x61d6350960dcd5250960,0x61d7350960e1d6350960,0x663735096061f7350960,0xe614358960e1f7350960,0x61372589606118358960,0xe5d5458d6065d5458d60,0x55183dc96065d545cd60,0x66154dcd6065d54dcd60,0x5d182dcd60e5d54dcd60,0x65182dcd6061182dcd60,0x65d545cd62613825c162,0xe4954dc563e4154dc563,0xd97b96f87f55180dc563,0x9de9dc9be9bb9ba9b697,0x5da4f9fa9f99f89f39ea,0xbabea9fa7ea7da7ba5fa,0xb5eb5bb57afaaedaddad,0xb3b9eb9ab7cb7ab79b73,0x3bcebcbbcabbabb8bb6b,0xbeabe9be8be3bdcbdabd],#[0x7bc5fc3fbf8bf2bf0bec,0xccfacf9cedcddcdbc7dc,0xd7cd79d73d6dd5bd4fcf,0xe9dcedcddccdc9dbadb6,0x8eb6e6de5de5bdecdead,0xf4bf3af36ef2eeaebaeb,0xb8fb2faafa6f8bf6af4e,0xa200fe2fcafc8fc6fc3f,0x1d281e35500b1aa802cf,0xce881137440b4d84061,0xd42b4c5c29a2255fd08c,0xca043a54c0ad11ea2e94,0x548151d13b84699707b4,0xca03605501a42a91925,0x35e88256f4a10d7a207c,0x42ab0a216f7510b6ba88,0x822c7a51062d28855e14,0x751cb6ba8e5a5d44b22a,0x2d28e55e1472ab0a396f,0x5a5d47b22a83ac7a51c6,0x52b30a29977414caaa0a,0xc2d3796139acb09d6e14,0x961562d30b4de585a6b2,0xdcb0bbe6585df72c2af9,0x5bdd462daea319573187,0x626b2a31578518aac28c,0xc336d761962d38c4de54,0x541b6bd08db1e8c698f4,0xcb210a7e98818f523f91,0x4d5508aa30c43359421b,0x91f70a44f985229bba11,0xa491575249dba124e550],#[0x75237fc2923f614922ee,0xeba15df550ae6f444d69,0x2ce94b23b2c557f742bb,0xbefae65f1d962d8ecb16,0x85f7b742fbcaa17dfe0c,0xa6308fca97c7654bef30,0xecb18d5610c6f2c8629f,0xc7658caab08657964328,0xd2c6e8696174344fd499,0x86d518436b0ca1a58550,0x94378fca1c54610e23f2,0xfba1cc75d0e63aa8731d,0x57dd0eabae874b3a53f8,0xf93f44788fa53baeaa1d,0x81807a40bb2ba851de94,0x944203d220d95d502072,0x4c307415d8395f4a1b03,0x1ce943d07401eeb860e7,0xa222ea5133742898aa14,0xa4ef785287ac29444dd4,0xa04539d2a20e6810ecae,0x2ba2594680a4bf4a8c6b,0x51dd1309d4e964da74ba,0x32874a9940a54c31d2a6,0x88e6fa54826d2a693e95,0x864e81ca24b761d280f4,0x3d1a8cfe8945b32c9edf,0x1ce954d0740a6db96552,0x6efaa8b647a55423d2a9,0x6bb19965a69d12d5f691,0x845ebaaa2f6455176fac,0xccc2f46e557a332abd75],#[0xc665982eac8c11b985e8,0x923728ca97a96213d2af,0x8d15d54694fd131c6651,0xa8664bd13346e51a2930,0x4c2b3a5e899d2f50cc95,0x46e99b232c8d897a567a,0x852f4ad697a26b4ad335,0x8b10f765686bb2b0ee89,0xa259b3bb2bd95d95f0aa,0x4aa3b2a695d722a4ea4b,0xda551f9534af991527cb,0xdf12a8f391547855d13e,0x2f791637a97cb3bcb659,0xa18296aa3fcb655ed974,0x2bab7aae8a02d2a90487,0x2ee89c4e74ae1657584b,0xd2caeae6c3a1733dd139,0xae8f1857485baba425d5,0x848923d2c2ca5520de70,0x2c2c54255229df0b12f3,0x9368a209f450e67a2867,0x5dc50f2893a2964fd04a,0xb325ba099b2aa4c5c552,0xa59c23d2cd9668268af4,0xfd05091e967403533c47,0x12e8a94b741401da09f4,0x903b41461ba2a20fd051,0x1500ba2a625d15482e8a,0xa2a723d2d592e8aa8035,0x9c24894e81b45b40dc0b,0xd955248ff4324ef85917,0x2c6b4118e5859384aa49],#[0xb1ee5758f78aa47a9e82,0xa09027d04719e8235cee,0x7d15802e8ab4bf4b584d,0xd80001b415e0da2ae2,0xc1c20c805682240d4049,0x30cd06302de151093042,0xe44b824e11488103ba1b,0xc115a8aa453a29114289,0xc2c6062f11728b6459a2,0x33b1998cac64631b1898,0xe146f63721ae8d4c692,0xe3d71e38edc75a3a01c9,0x910a48404172070fdc7c,0x724af24911fc8bc43c21,0x9814249ce4d926513049,0xb0857c2ba15b0abe5522,0x2f01738b7c5af2cf9644,0xca2641315185cc065f0,0x33551a88d3469233d99a,0x1ce5a7063739b6cd9a6c,0xd83e31e8cf107743ae9d,0x1e10d28524182024fdc7,0x90e477a3791a28ba456a,0xa6092d895d4a9a52d250,0xc9cd4e026e13609a04c8,0x3a861420a004fc27ad3b,0x2a72530294948aa3551,0x65ab0d566aa554eaa415,0x630b105802be15e0ad85,0x5b9adad6b8b4459aac99,0x57acbc05d8ae89734b82,0x761b3099834bfc5f8afa],#[0x4996ec9c64831e98d4c4,0x30692b459a0ccf867433,0x6bdb32d8d6bbb565a96d,0xe3a7173861bf4de26e63,0x3a99d10e78733b971c94,0x6f2778dbc31de0ecf75b,0x13d7deaef4f7a3bcfde6,0x10ffe7fb3f95f92fa67c,0x35416a089034815c08e0,0x18d0b7851426a10f07a8,0x892c4562050f2872435e,0x62c91538a5c50e27712d,0xa8f5c77636919b8c6c5d,0xa24af248915486e4111f,0xb69544a6e51b28593bc9,0xc466132fb9724b5e5932,0x3669aacd3667932d98f4,0x4ed27473969c2cdf66df,0xb3fe9f74f767993c49de,0x8410d18db81a0ed05681,0x108eb8303118fd8a18e7,0x78509d011600e1eb84d8,0xc1e08d30d502604e00,0xe48438300020460500ef,0xde81e8ac8638411528,0x602028c8bd86d84d1e,0x500301b482b1e88b02f4,0x387d85182030d8242418,0x8770421bd8312828f013,0x128be8421318b08f4029,0xc1c305e8310488690221,0x390d10301db03582585],#[0x488271e61e701d03903f,0x98239b61310210ea0488,0x203c03204038f58e584,0x141f41e49f49ec04b86d,0xc02386840037195e02f8,0x1298b812811381084385,0x6a8b286b85c1288ef020,0x683806c0003ba0003d48,0xd22a31c687681315313,0x238221d184e039854115,0x58758198698320250311,0x520e41228d782e82781,0x5e05c0561500230000f0,0xf88b3c3ddc83780c8770,0xe2b1941c0af1080015f0,0x63f7d2d07cc1cf1d0b58,0xd1632001cd9c210c9f8e,0x961e18c801fd7c931983,0x633670ed8fb61df55a22,0xb660700014f0a1dfd7a4,0x3b48bd819d4b0a051d78,0x43643a83a83a824fe468,0x74c56436436436436436,0x54c0800000000000004,0xb60568280807dc104010,0xd085d0e4e0e2e0a02b41,0x400802010080409bd105,0x23b1035f9ca139fa0008,0x32e04020080839fca0c,0x679770010a0df5f032f3,0x5a0ad061e5dc084,0xbc7069c091d0a6c35610],#[0x1197f11dfa23f5c1ea58,0x822bcb45f383df218efd,0xba420c0000032ccd17b6,0x216bd3b0321909c44808,0x79b431b3e81062fed280,0xc2277d26427082dad68,0x9a0f47e43e8d895fb8c,0xde5c60842f124a60cc2e,0xc5386400683c44a7bd0e,0xcf04e05478288e059ff,0xd8048487c120fbf08a32,0x4e0599382170280803bf,0x4878334100004ba12702,0xb0d3810053a100ab0d58,0x2e07a962ed86ac247429,0x802dd0db02019611703,0x61005ba10000012fa2da,0x1b81016fa237022e043,0xda848e040006be891c08,0xbc6a3a4201ad2091ee82,0xb126d222f06450b50405,0xcc483321073e09ae840d,0x8193a1c79208d4f241cb,0x8bc44836038e066e86d,0x4642ae7c141e009471b,0x128b9e482fb26251ebc9,0x84c879ec82139a068e6f,0xa39ba15e21301eb58a4e,0xcfc20075d8eee840c0b3,0x90d90a3810021f830004,0x6c24325200000000590d,0x607dcb0a90ef8000293],#[0xbd498300801d7820a60f,0x87ae87489a23e2200805,0xc0fb82080334b14d054e,0xd20bce87b61ab0bcf069,0xde08000004b0201e743a,0xebb1c302a7d94503c17,0x855c0d6c31700083aa50,0x81022f168d5c0d3482ad,0xd6c2015b0e38195e0ab,0x2c28b0c3039c58ab618b,0x147026e062c2010c0e8e,0x782012c08068782013bc,0x35bc1000000a9e0cd069,0x116858e86c78]]
def g253H7 := limbs80 #[#[0xc03b84545e71c3082010,0xa201b1f624d340003130,0xc571400003c00539fd80,0x3672c0239b72601046f5,0x736b2a480003885b999,0x240ea3]]
set_option maxRecDepth 16000 in
def g253D8 := limbs80 #[#[0x4c11050930441324c110,0x441824c1105513044143,0x54942441544c91061130,0x58110509604418550910,0x44164581105896044154,0xe0960441845811060960,0x4c520509314838458110,0x483744c5205d13148154,0x59132481634c92055132,0x4c9205d932481744c920,0x4813150120e113248374,0x50d4048142501204c940,0x50120551404815250120,0x48163501205894048161,0x5cd40481715012059140,0x50920dd1404817650120,0x481735092058d4248154,0x5d94348374509205d942,0x551205d9544818750d20,0x4813258120a1d5448187,0x58d60481625812050960,0x581205cd604816458120,0x481845812060d6048174,0xe0d604838258120dd960,0x58520551614814258520,0x4814358920dd16148174,0x60d6248174589205cd62,0x58d20e0d624818458920,0x4817458d205cd6348154,0x5d9644838158d20dd163,0x5c520e0d644818759120,0x481745cd205517348174],#[0xe1173483745cd205d973,0x5d1205d974480855d120,0x481835d920e157448374,0xe0d76483825d92061176,0xdd1205db7448281dcd20,0x4c184dd92061b7448183,0xdd1324c1624c93055132,0x50930549424c3844c930,0x4c1765093058d424c154,0x5d9544c3855093061542,0x58130e09544c37655130,0x4c14358130509604c132,0x58d604c1625813055160,0x58130609604c16458130,0x4c38358130dc9604c184,0x5d1624c1645893050d62,0x58930611624c18358930,0x4c37458930a1d624c187,0x50f724c3835d93055163,0xdc93058f724c154dc930,0x4c58050931549424c584,0x619544c97655132e1542,0x55132e01544cb7655132,0x4c9545893250d624cb82,0x611624c9805893259162,0x5c132551634cb8058932,0x4c962dc132553704c954,0x50931501754854058f70,0x4c5405c931501524c540,0x503754c540dc93150175,0x58d32501624c94055132,0x50940dd532501754c940],#[0x5038250d4058d4250152,0x4c950501315414048550,0x5414050d505014254140,0x50162541405855050154,0xdc950501645414058d50,0x58540509615016354940,0x50172585405516150152,0xdd56150372585405d561,0x5894060d625014358940,0x5037358940a1d6250187,0x5d5635015458d40e0d62,0x59140e05635037558d40,0x501635c94061d6550383,0x58f72503835d940e1172,0x5494260f7650182dcd40,0x509645494258d5250954,0x5d5635095458d42dd553,0x59542e056350b7558d42,0x50b845c14258d7050b83,0x5915350d63dc14254b70,0x5d9546037650d80dc943,0x581624c9605513258383,0x54942583844c96058d32,0x509605cd425816350960,0x5838750960dcd4258187,0x50d62583875516061d54,0x589605d1625817358960,0x58372589606116258183,0x551635838358960dcd62,0x59160dcd635817458d60,0x581735c96058d7258383,0xdcd72581845c9605d172],#[0x5cd6059173581545cd60,0x58183dc9605537258174,0x5d37358164dcd6055373,0x509616137358182dcd60,0x58785509616014258552,0x5d5435896550d62e0954,0x50d6261d435898550d62,0x58b835516261d5458b87,0x50d705897559162e1d54,0x5c16260d70589735c162,0x58b835c162e097058984,0x5d173589645cd6255173,0xdcd6260f7058b835d162,0x58f80551636037358954,0x6037158d54dc563e0954,0x37c5f54942c4182dcd64,0x4fb9ef3be6fcbf8ff1ee,0x7adf57e9fcff9fd3f67e,0x6f6dabfd7eafb5f2bdd7,0x73ae5dbfb7d6f2dddbab,0xef75edbd77aaefddebb7,0xddfabf37defb5f4be77b,0x6fcbf93f1fdfebfb7f2f,0xdd5b7f5febbd759ff3ee,0xbbf37defadefbbf776ed,0xff9f73be75cdb97efedf,0xbb773edfdabaff4ee97c,0xf8ef17e1fbf77def7ddf,0x2f5febbd67abf55e9bd1,0x79eefdd7b8f6fedbd9fb,0xf3fe77cbf95f27e37bef,0xff97eefd9faff57e7fc5],#[0x2800ff9febfc7f6fe9fc,0xc900947260451ca00143,0xac80951ca809432a0251,0x5ca02f27040b34cb026e,0xd7240c34cb028d72c0d3,0xd4aa01cd72a0cbbc2030,0x77a861dd4aa4a44f2008,0xe9cba87917261e44ca07,0x79df0a1e76c287a76ea1,0x1e76c3079172a1e44ca8,0x81172c1e44cb079df0c,0xa216ec308edac823d6aa,0x20d4c32c34c0b18d262e,0xe6368eb98d8c32c35b6b,0xca0d9bf083631c98da3e,0x72a3096ba8aa32e63731,0x1ca9400f283224c81800,0x2c47201ca9919708580,0xb4b21d232c67b2ccb1cb,0xcf32ab0d6a92c0b32c74,0x23ccaac74aa6b198aa2d,0xc8f32cb23dc9ac8f724b,0xcb96baaaac2cab63dcb2,0x34a5aa8ddb2b224c1724,0xad43bcb348eb2cd23bc8,0xa00362a807acb2b7ebac,0x2a01e6aa007caa401eea,0xc900d7728045dca80573,0xaa4095dca8157724055d,0xcca8279b0809e6aa027c,0x7730095ccc025772a095,0xcfc202f3b080bceaa02d],#[0x613080dceb20373b280b,0xfcfcb03577280d85c203,0x2973280f84c203f3ac80,0xc5dcc02973300a5dc90,0x83977240ecfc28333b0a,0x4105dca83a170a0e84c2,0x10715f24065cca841732,0xc61de2a109b8a8422e2a,0xba0778ac81de2aa077aa,0x30c1d81c2876030a1de3,0x9cb075632c1d81c30760,0x8aec1ee2b987b8ac61e5,0xe2aa08d672623e2a188f,0xe030a23e2ca08f8ee823,0x44bcb07def0c1f81c288,0xa52b26294bc989577222,0x34cab20d16724284acb0,0xd72ac635cbbb0d16728,0xa35e2c20d78ee835e2aa,0x98db2a863659ca8d5632,0x636cac18db2ee636cab,0xba0db2aa836cac98db2f,0xf0836cac20db2ee836ca,0xc20fb2ac83ecaca0db2,0x12e637cbbb0f963283e8,0x37cb0e64eec39c5c18df,0x1072a3a37c98e24ac839,0x21dca84cdb263d59c90f,0x6242ec171dca948772a4,0x2b91bb064432c1b3fca8,0x11646ec4546cb0b95f22,0x483fca91a42c84533cb],#[0xa931aee84e6aba139672,0x2c5763c3154772a541dc,0xc91445b205106cb0cc1b,0xb2c5a91c913c1b2e5110,0x9c817646ec5e66bb16c7,0x12c8721dca9748f245d2,0xbcb21cf12c67353ca1cb,0xb170676c4a19d8db2c73,0xba2a19ecdf2876c4c99d,0xd0df2c79c4b19e64ac87,0x7753ca9d312ca7453c91,0x1f14b247cc4c21df12a8,0x47836cb1d54b287cc4b2,0xa19b0ac86637ca9e0df2,0x2c6820cb19d3f2465a1b,0xc92101f307fd8aa1a43b,0xb2c831bcb2081b308422,0xec92181f2c8a21cb21c6,0x6aa8aedaaa2b48324860,0xdaaa2d36aa8afdaaa2cf,0x57722b54bcb2c76acab1,0x623c92792f26b6daaa2d,0xa11f24a590bb29ae2c8a,0xc48ab23112722ab23c92,0xb088f24c206cc3106b2c,0x2cf0ccb3348b24c31dca,0xab25e2a8c969bb2b09f2,0x24ca68b2341aeeac96ab,0xc83981f24d106c933833,0x2a8e706cbb98232ce616,0x6c83b02f2aea17c83ab6,0xdf20f333c93c642e8f41],#[0x17c83b4bb24f923c940c,0xc2324fa16c83b84724ed,0x690b227362a90ad8aa22,0x4f0aca9370b2260cf2c9,0x9533c8254cb2c944fcaa,0x2484320924fc9264cf2a,0x2de0ccb37047248f10cb,0x335762a8d357c8b4c9f2,0xa8d914c8364732cd567c,0xbab69aeead96abab65e2,0x72d1170b246dc70d1b67,0x1c944c1b2f1408cb4502,0x1f24e107cb3804325151,0x27c94989f21266aaa49c,0x7daa80407c84a01b24e2,0xdf6ca037db080df6aa03,0x73db0a0ef6aa03fdf280,0x1ce9ba073a2a81cf4a90,0x872230a1cabba872aaea,0x822e8aa08bd2a42289c2,0x288aaeea22aaba88ba6e,0xc620f4bb076270a2288c,0xb9893d32623f4b988fd2,0xaea24e9ba093a2a824f0,0x9c2892230a24abba892a,0x872c27aabb09d832e248,0xf4aa0d1872628f5c90a1,0x7d2e635f5ba0d3d2e834,0xef4aa0fbd70635f4c18d,0xdf42a837f5ba0fbd2e83,0x39d0c20df46e837d0ba0,0xeeaaa839abba0e6aae8],#[0x83fd1bb0ee23083bd0b2,0xa04746ec3f88c20ff42c,0xea11a6ba84796e811e4a,0xba0496f2a115aca8469e,0xee8132b4b848ab2e129e,0xbca84e692a1343ca84e7,0x92a8402aca850af2a139,0xa7ba9029aea40e5ba103,0x67ae8415bca9016b2a40,0x29fba108ad2e412acb90,0xa6f2a429a4a9090f2a4,0x16ecaa058ab2a432bca9,0x569aec15edba05bb2e8,0xc18a6bb0620f0c1582c3,0x306a9aec1a83c30620b0,0x28195acb06a0f0c1a82c,0xaa0afb2e62ba7ca0669b,0xeea2ba6ba8af96e82be4,0xacb8ae0f0a2b82c28ae9,0x6f262d5bcb0b29aec2c5,0xa7ba1169ae8455bcc111,0xf32c847a6c21169aa845,0x982aa12736ec4782c211,0xbdb1302f83ba1260ae84,0x4e86ba13a1aa84e6d4c0,0x12e96e84ba4ba12e1ee8,0xe4a6cc392a7ae84aa4aa,0xa9327ee84c2b4b928ab2,0x2a4c9a4a931b30e4c43c,0xc9935b30e4d2bca9326f,0x70c546ccc134ab2a4da4,0x3c3154ab2c566dc3159b],#[0xaf2631a7c90c5b70c537,0xa7c916657264f94c993c,0xcaf2661a7c9184af2659,0x32bcb189b30c6283c918,0x71b726636cc998caf266,0x5ea6c217a56ec5f95bb1,0x17db7085c6cc21729f08,0x473f0aa1c9b7085f6cc2,0x21cfa2a873f1c19cfd2a,0x307361ca9cd832a73e8c,0xc21db42a87661cc1cd83,0x2c879aaaa1ef432876d0,0x1cb1e587287988c21e74,0x83307561c91d7c2a87cd,0x61c91eb430a7861cc1d5,0xbb2a86661ca9ea230a7a,0x5a5bb19692ec65ecca19,0xa7b2c6697fc3195fb0c6,0x6be0aa1ae9eec69a6bb1,0x1aa7aec6a7fc29adfb0a,0xc6e6dbb1b5b2ec6d9fbb,0x99b157266c6dbb1b9b2e,0x880c6b220157307da5c,0xcc1fe550e7e94c39f9fb,0x50e816cc3a04ab30842b,0x5c9215b30c88a4aa225b,0x57266f6dbb1c5b2ec715,0x2ac91c297266f2bc91bd,0xfa284b3abb92bba284ae,0xff0b1abfd2c4afabb92c,0xd3a2c6b061cb2bd832ca,0x9fe4a927eaac6b761c9a],#[0xa7d332a9f9fbaa7e7aea,0xaa14dca28772a8a04dca,0x9288ab2aa39eaa28d0f2,0xeab9e4a92e4ab24a42bc,0xcaae5332ab99fbaae67a,0xf2abc4dca2f372a8ba4d,0xdc92ecab2abe9eaa2f90,0x92a8a62ac92fcaf24bd4,0xa7baa9a9aeaa6e4ca29b,0xf82a8a7a74ba9a9b2ea6,0x57cc329696eaa7a4baa9,0xa5b70ca86cc32a1f70ca,0xabe4b1aa9b70ca96cc32,0xaadf30aab9fbaaae7aea,0xc0dcaa2e17f22b87dc2,0x2306fac8c12acc311373,0xec16cc3b0652ecc17cc,0xbab15b2eac57caa315b5,0x70acc7dc23317f22cc6d,0x6bab25b30acf9eaa33dd,0xab24c82bc931d3724c68,0xc6aa3973328e4ccaa390,0xdb50ee372c338d6f24e3,0x8c7b9ba29ee6e7ccb1b9,0xa1cb0ae8beba3a2faa8e,0xe973c3ba1cb0ee873c2b,0xba5cb0ce99eba3a6fac8,0x8ebbeb23adb70ee96cc3,0x3badb30eeb72c33ae7ae,0xaeb9eca3ae7aa8eb6dc,0x4c3adb330eb6dc2badb3,0x730efccc23d332a8f46d],#[0x4ba3d5cf08f094ba3c0e,0xcaa8f672c23c9cf08f59,0x94b23f1cf08fb94ba3ed,0xe52c8ff95c33f1b708fc,0xe5bc93f6570cff6dc23f,0x116f250343cabf98720f,0xf739c93df1aa8f96caa4,0xbe0e724f839cbbdce32e,0xf0038cb400e72af894ba,0xac04e725012bcbc00ab2,0x2b022bc9408e72b0194b,0xcb421b2e90872b2420af,0xf2f052acbc14e32d0573,0x9cac1a52eb0639c9418a,0xb309082bcac1caf25073,0x6cca421b2a9082bca421,0x4ab31052bc9415b72908,0x96cc2c24af25092bcc41,0x350f2a8c4dca230af2b0,0xc43cac2d37290b18c82,0x2716f249a18c84346321,0x8966cc326e92a89da6aa,0xb2596f289682c225b32c,0x2094ecc2a4e0aa898cdc,0xc2a556f30945acc2516f,0xf2a9782c2a5d6f2097cc,0xdbb245b2ec9155c82656,0xab20902bc823a0aec926,0x75c2b6df708db5fc8b6c,0x5b30ade9eaa37a9ac6dd,0x82bc835d3720d686bab6,0x6e9ae91bccb246cab20d],#[0x1bcdc346e0f091b82c24,0x46252c9182bcbc5e0aa9,0xd1973c3466570d186dc2,0xa471cac91c73c3470e72,0xa92143cac696f251a6cb,0xcbc41b70f0f73c3c39b2,0xb2f1d38cb47463211219,0x4bac78e7211e2bcbc74a,0xaf2b1f2bc847ce72b1e9,0x18cbc50af21226caa48c,0xaa321266cbac80e72716,0x818c8494632524a8c949,0xc00f00006ccaca1b3212,0xe2035805e809b00d6013,0x19102de054c09c011301,0x8125022a03fe07500dc0,0xa80c7817182b1051c09d,0x41407c40eec1cd837406,0x426c04ac0916119821d0,0xd016d42c385580a70142,0x6c90d3e19cc32106140b,0x43d4077e0ea01c743770,0x5a221442a082a0ffc1f5,0x99112d0251c48288d811,0xc52a8a251424277c4e10,0x962ca057f8ad6154e29f,0xc1117e02f205d10b6f16,0x69a8d1419b8328462f0,0x1e37c46ea8dad1b10358,0xea21cfe39907268e2e1c,0xc7b60f3c1e2c3bbc76a8,0x42400c7f38fcb1f6e3e4],#[0xae212e41b882a103520,0x889d1126220e43988651,0x2847a48e111a422f2455,0x2ce255e4a04933923c24,0xc9ce136b267c4c5c9779,0x80524ca3a144f283c4f5,0x5682a9454aca7b14d329,0x8b0a95f42ba45688ac31,0x265b7cb5c968c2cb058e,0x7c52f4e5e1cba9172c2e,0xc7718a430d06108bff1,0x86758ccb996a3296649,0xabb352469c8d2f1a4334,0x8dd69b7236846c5cd729,0xf27184e259c2137ee6f4,0xd3f3a467400e649cab38,0x8f171df83b827648eb89,0xca7c58f711eb43cf2797,0x5140588034fea1f963e,0x109aa10c417c8295045a,0x9688410efa1b142f0852,0x359464a8bb515ea28844,0x5212a40247be8ea51c52,0x62940526aa49548ea916,0x64a4c1c97692d2256c4a,0x93a5a70f4dbe9ac933f2,0xf6a12140827d44f549df,0x9545242a40147128af50,0x950d29f9539aa6794b9a,0xaeac7d57faad2550ea92,0xc55582eaf815d7ab8456,0x56afad2859e0b3216442],#[0x12b959708addb5b5cb5f,0xf6e5e7ebc3576daebf5d,0x5833b0346012bf5d7cea,0xdec5598a0b10a619ac29,0x249644ac7bd8e4319a62,0x197e32d66576ca55937b,0xcacef59c933696684cc8,0x4a068d2d0e1a0d340067,0x9ad6357a6a70d455a793,0x7eda99b3c364a6c4ad7c,0x7796e8adc8db7e36dd6d,0x5c3c38527040dfb9bd6b,0x46e461c8238dd7186e2a,0x9ad732ee61dcbbb94172,0x1d063a0473dee765ce1b,0xbee945d20ba337446e85,0xb257604eb45d54ba8a74,0x1de4bbac7718ed9dda53,0xf1a5e2bbc2f7814ef7,0xd2379f4f361e5e3c9c79,0x9eca3d737abaf529e9fb,0x90f8a9f0a3df47ba2f6d,0xed97d86fac9f483e6a7c,0x5f9d3f277e20fbe5f753,0x8afea5fc93f7b7ec8fd4,0x34803b0025ff6bfd97f,0xe03d406980bb013201e4,0x703b206ac0b7812f021,0x19782d7053609b411a82,0x212fc23a842b07ba0e44,0x4b0c0a17242cc85410a1,0x3b587530e321bac34a86],#[0x2217c40d87e90f8e1e64,0xe5134a25ec4a98903117,0x5968ae31542293450889,0xe30dc60f8be5174e2dbc,0x951aaa345466d8c93189,0x76c8e9d1cd6381c6ed8d,0xa40947ee8fa11e9e3c44,0xb922ce44a487690af20d,0x97792b124e248f48f891,0xa5164a0993d527464d0c,0x7d2aaa5494a7594b5290,0xb5396672c6a57a4ae095,0x25f34bcb976b2e665b7c,0x1531ca62acc389847300,0xd219a0b3382663cca899,0x26d3cd949ae135526a4c,0x9738a67084dec9ba936e,0xef19d8d3aa274ace6c9c,0xa7c4cf729eb73d0278ec,0x393ffe7f3cfd39f7b3e9,0xb6a13741ee82e5033a0,0x28b1d138a22943d286a5,0x3b48368f4d1c1a35f463,0x2a2a507499292ad23ea4,0x6998d321a6134b8e962d,0x954e669bb5351a6934d0,0x474a8cb511aa0f53f2a7,0x6a6fd4c9a96d527ea45d,0xc35522a9a5520aa1353d,0x5a6ab335622abcd569aa,0x2b0255edabbb571aadb5,0x515a22b325640ac47583],#[0x759ae715c52b7556c6ad,0xebffd7e6af795e76bbc5,0x1761cac2ed846b071608,0x914b1f9638ec6658adb1,0x6cf459bab32365aeca15,0x436a16d345a46b45b681,0xb29b6156be6d69dab9b5,0x2decdbb4b71f6daeda35,0x1371cee31dc32b8376fd,0xd03b9e1735ae5f5cabb9,0x6ed25d8cbad9754ae95d,0x877892f0addf5bbc176e,0xed4bd837a96f45de67bc,0x2fb95f4bbe4f7c3ef795,0x217ff6fef5fc7bf3b7e3,0xb1c13381ff02de034c0,0x3092e110c1f183ab0656,0x9786a30cbe17ec2db857,0x241c45b88470fb61e5c3,0x718662e1c57d8a5f133e,0x978efb1cee37fc6cd8cf,0x44dc865904f20063dcc7,0x725ae4a5c92791ef234e,0x9994db289e4f5c9cb933,0x5c5cb59966f2be6564ca,0xb31f6617cc1997e72f16,0x19b83365e6b6cd2599a,0x7bdcf1b9dc33a36727ce,0x3435e848d035a00b3efe,0x5fa45f479e8dbd151a21,0x9bdd32fa5f74b2e94cd2,0xf527ea2ad42ba7ab4e5e],#[0x7ab7755eea9dd51fa9c,0xbb4d737ae0b5abeb31d6,0xf626ec1bd807afa75e4e,0x61b417668ecb5d947b1b,0xe2cdbebb6f76c36d52da,0xf75feea3dd17b9d372e6,0x2fbe037b26f48de3bbbb,0x36c2581074e13c0831df,0x4683c01dc001961e70a0,0xe84d020d781d8383c0c0,0x3f060901468670207017,0x47e141280fe0410008e8,0x8781b582a3c06c4768a0,0xdc3013c008004798400e,0x902e21ba0bc3687304e0,0x82e088701990e70466c0,0xe0fa164591cb0be100ea,0xca12421850884798f181,0x5b8330100a27643187b0,0x1a412d1707042c1150a0,0x89c60044c0082ab13628,0x720481181509716e2609,0x827887c1508c4150148,0x21445b8010ec6d430158,0x89411515c893808a0001,0x1e02d1901b09d0242720,0x212a4440610030d82e8,0x408448902980562cc58,0xac1023b15626c170a925,0x2f01a875024104260440,0x4f19531dc2785837d12a,0x1760f20c1c03b20ec25],#[0xec38116c392408207802,0x76034070a80e46c8b69,0x6254040b60688d41a153,0x89180307f41c0342441c,0x50085026e82e1f42481,0x1e12c2488581a41e8362,0x33206421217a1d238167,0x10ab0908633d63308a25,0x5f0293326f67821a1f80,0x13022e0b8678642080ac,0xa074022bcc060793cc64,0xd9010045491d15047c41,0x1e49c8809fe3e2e144c1,0xa7dcf18d368e6e0b8995,0x20fe09a1a8aa12b1c70e,0x9c9c44183544120c2f62,0x40617e02cf8b7169e091,0x1040f41f103202121019,0x72268592fa3f81884839,0x4e2284a32e64c5221d41,0xc4190afb3104a094d2bd,0xe60210cfe328826a982d,0xa4a42adb2c8bae544b7e,0xab4eb20bf49072160c2a,0x9885778658211bc04193,0xa842542974c83203e124,0x57698617006e9f2951ff,0x95e80c70780374f94b68,0x393f8572006833bf9010,0x9450e007fa7b94d50a20,0x142f710b932801fe9ee5,0x570a17b885c9965f28ae],#[0x14282eabeb10010f2f94,0x50aeabe858010cae8e02,0xa00436f917e9155f4cd0,0x86c7d3a6120043e3e9d4,0x33fbf793421bedd924a2,0x7fc382002183dfee199b,0x739133d377dd0040087a,0x44d1ec9c62d0043b7bef,0xe36f5ec8019dbfb83266,0xdefd25a6858e3c10c019,0x474a028737dbb249450,0x24ce000d7f0a052b3fc,0x2674fe18c50933875b74,0xcc9fc32b0c4cf5adba01,0xf2f41999134317f7ce44,0xfe8d10066097a0e1066a,0x72ca289241d182004327,0x42e6685c9941cc04fe9f,0x811ceca142a6676f9651,0xf46eb6718669a6d28d47,0x286d595cd2162874ecc4,0xa9b5551b38a16cafa462,0x638f85424cda74ec1320,0x930a1e5b5271de92a029,0xef1b2b9ad8a1c00bf2da,0x6aae867142d95c9c450a,0x408ed1ddb48c57d443c2,0x27fdc225209134830334,0x4029f61fe9804a887727,0xc1c46a3001fe8437a074,0xe81b80b37153e6210a59,0xa7db84a660497d80b377],#[0x2c21394e5084af00e646,0xb265e343eada82cbacc,0x191214cdf5d30597325,0xfc211411e71d04453a5e,0xfb5346833c8fc21188fb,0xfd6541183b7229033775,0xbc041923969192b70907,0x565a465adc24ddeb6115,0xd0d1ffa9b810a5ff031f,0x2ca5d122c85d122c9978,0xc8b8686bfac35143f558,0x4a85afe4dc0cb5e01c,0xa73f70b5df20b253ff0,0x30e1c42fdc049ebda576,0x11ce912edeeb09452938,0xb18738994cfe71d000a5,0x11e9fc3c002153c0724c,0x98157b3560d0dba3fa70,0x15a29934dd89d8098a2,0xf804f04b5a13a2a3fcf8,0xb021719b825a5810e8ff,0x7b0c7d23184304223d34,0x1101f1f699960bb12f41,0x470fc602135f74e9d100,0x5e400c918fa03229d081,0xbe10c1088e0f7d43030f,0x8a6fa451285779aa3424,0x35658fe5000034cea230,0xebffa20065c7f51b0004,0x2e53e9104cc1fa2832a1,0x9f8d2b2400d20f8b8e14,0x6a1a8f01166b95011ba],#[0x8c5bc00d81ee94e11264,0x34d3e2b4010a19f8f3d4,0x2000045965a7ffa93010,0xa423480d2cff33737a81,0xe301939e1da2042f7c39,0x40001aa7e9f03a88901f,0xfed7c600090dfaf4fcc8,0x2094bffcdb9050900354,0x10b5f2400ca784487cf,0x8a6f7e90529a1b9ffa51,0x2fff4a20214299f1a048,0xc6081119e7912162cd0,0x10a87e88c6a402bff89,0x406677d2d40021a5e0c8,0x87f8efa2b2468aba7dba,0x87b3fb109ade4e1b410a,0x8e3f52522bf8ecdfa400,0x5dc14e65521d4758115,0xc7e46a3c010c2f877284,0x182043fa4d526bad5488,0x64dda24f7410c077ff43,0x57e3fe8d5e469d7d810,0x1682150e5ff446af2338,0xf7cc890c88215186ff74,0x55097ca76e006a60181f,0x340664431f2e48130041,0xc46522df530a3e7f4d36,0x95bfd7bf939983698a47,0xae24a9170a34838fd90,0x7fe144042800027ffea0,0x4449fb546100531cc23f,0xf5a02067278fee688c00],#[0x6544e39bb546c0a1d3f5,0xf2a00472a1dfdb02a710,0x697f839a5002c3b1e117,0x2c420c08807f37400808,0x6817c5fb0a88087f7f51,0x87b9f7804cdc3b89a40b,0x1c93c99955fc1e094840,0xe6edb5000870aff480ca,0x489ce81e26551c874547,0xb98048637fbf34ba0310,0xc488ee8e5f1b1268d7f1,0xfbae80034b3fe9d34132,0xd12ff0195d8104387f7b,0x4b6709d12df8358bb622,0xf0fb3c1660810eee6e0f,0xc4f2814a4e5dc8564b30,0x42a23cf44473e52998ea,0x6cccf8161e5ffe044389,0xc6294b5ef4e3252cf6c0,0x620ff27670445447457d,0x46ca43a3991d48d90144,0x51fb6766640a1d1cc8ea,0xf570d8cb58e94e68229a,0x9e02d25ebda645e40661,0xea60797af6952636e618,0x9b7eac886669e07d7050,0xf31990450c8d80c18405,0x22fafa202063de41516f,0x494bae8805fd8024085a,0xa9fd4b5b70e2fe40d6,0x7d42738499c2ff8914f1,0x8402c0a985ff9390142c],#[0x2a186a382156aa4479fb,0xe4949688b938814cf8a8,0xf9fa34d550aa44965f81,0x1b020153f30feb9a429b,0x11f4f360763a43cdf876,0xaf7a2060560a620fa259,0x7bcda23a20afe9ad02d4,0xfa39125933688e8a2239,0x6894a773dcbd8d01d4d4,0xa9b1a47ce4d12ef5c6a1,0xeadb69eea6c69ab6da7b,0xc09ea150c2f9965830a1,0xa1e567f8aaa148a8837f,0xbe4da2c286a68cccf8f0,0x3160aa0dfe5153091438,0x8f60fa880859bf335e05,0x61850ecd9f2f10b890a8,0xb9839072e082d7fed1f0,0xfca728010c2f90f60021,0x4102252205b38361429b,0x83cba441a7bcba417faf,0xf1e00664ffe8081942d8,0x2b7e9960cca77b209aa9,0x10b1192f832d7fe5353,0x214a1e5fa22a664757d1,0x8393fce782a4030f32a,0x5321f87d47cb3041915e,0xba02067da79a750c0f30,0x64c0a9aefc60b44601e0,0xfa0bea46bf417d494f63,0xe0013fc0efe90d0c4b5,0xfd2181745095cb1ec05d],#[0xbdebd8d01d4c2fd5ca06,0xfec142014bf7fa0bea48,0xd0be0c75ff86461033e1,0xf8042a5e346a32b331a8,0x4638587c30e06a901c4c,0x907fa34da5158707fa77,0x2c54c09724bf965c9048,0x29fc80431531de27430,0xce9dd0d8c38db7f61b48,0x84085efc818fbf206346,0xc0fc81910119c127bd1d,0xe87ce879fcdecb304a87,0xa24ba2896f3a2f7ce0bc,0xa7079c0800079fa89cf3,0xf54c98217d81b5c18d86,0x76383e2085a7213b08cf,0x23f56b086d73d3111187,0x2900fe114717e6048a42,0xe45189fbc451b1f8432,0x490bba084d5c327862b1,0x1095f8ceed6168e03181,0xc0424be2041c8c6c2de,0xb6e6e80421a5f241fbd,0x46809aeed28fcaabf23b,0x74233cc19213ac4a2338,0xb87f0684e60c9060fced,0xe10146e45d147fc60326,0x6aa0780d0bad9e03420d,0x42d372894e85ad9e0342,0x98bd64611991a24702a7,0x8d2c8d14b4829d91859e,0x382eba91a3ccf4c795f1],#[0x3f238297f2383f2382f2,0xc1b2189e0d6e080647e6,0xa8e270b5b0ee70668263,0x468a4e8d17427a20b952,0x34ea393a345865a34727,0x44112189051f0112182e,0x801894a3e022428bfa3d,0x1f154897d0f8aa4c9e18,0xb1920d185f65602912fa,0x551c8c0e13d85b1a1cd2,0x9e1ea6547f0f55084742,0x1afd04397ffe42090b9e,0xae45121c8a23218b2345,0xb3f74a8650f0c31f6188,0xa380c60520bf2e864ae1,0xa734317a82a26f9315a5,0x784051b917451ff180c9,0x973f64425539ce8894a3,0x20e5cfd91096d5de0885,0x9de4c907321f3a8f5c99,0xf204a4c281f921180980,0x809781908a07e483026,0x4e6a237b7989086053d9,0x9af0c83038ff42002a9b,0x50d361f4e7351d7e214c,0x9c79cb5183df7752a171,0x787587c638ca17a672d4,0x7da18c9a6975a8cd6023,0x1c094ddd5a9400b85d1d,0x84d06f7f8f665255e59d,0x296bcad83235f94551bb,0x448dc3491187f3e24083],#[0x28cf842efda0c95c3663,0x7da307f31985b11d123a,0x96d904f3c585a748ca3b,0x74f6442db64179e90194,0x20f5e8412135e0d0723,0x41e8830ede180a19ddf1,0x7e40c6de231939ee820,0x38ba51d9d28b0dc53252,0xee4946a7e9449584b64c,0x8252630160e3af88b20d,0xde7985854cf566463e44,0x5ab7a352161ab3220295,0x6169dc251af90825b17,0x65c602c1c1c60b15248c,0x65252e93f6bd143cd00b,0x94a9f8903274b62eab70,0x446174546a861b33eec0,0x1de98da3bd322bc546a8,0x2829744ae92f83829745,0x4be0e83f18c3f18bdbb8,0x1e3f4d7432160a5d12ba,0xba0e0e80ba0e11efeab5,0xf61ee8694e18d912b460,0x52065285f7cc25262e28,0x3355273f0e33aa152d0f,0xa40b0babf2a46ad8be2b,0x60bc304c3bb22f34328a,0x961284f12c247224f54c,0x51616841b23051484e06,0xf3a12c2d63bb8dd5a292,0xd48244e6a5a40000f3a1,0xa267c1d6e6b87a0eeb5],#[0xa87a1d08dd4a267e3cd7,0x381c5fe5d86267e3cd70,0x9053b2309a3d88cc8d12,0xa2f2382ea468ba91a296,0xee47b1f91c1647b12591,0x38334131e0c381adc100,0x2d6c2b9c193a34513831,0xf95245bcb68e4e8d1004,0xe1f951c5dd956522d701,0x4bf7aef3149d29d2d181,0x4243cdf044219f3ba265,0x55ed527a9c4884b51774,0x3bfe8642b9fd16a3820,0xe08053dc0690d72d846,0x30c62e882439145db0ba,0x1689cecc3cfdd2a1943c,0xc33e9f55150ecb0bce45,0x1423f7e590cd9f6bafa6,0xc8fa3c84885670c3b22,0xca49be8b51f3fc479091,0xe5eb349d97c635bf8f20,0xc8a297d8883aba0451cd,0x62d322e73a929c4883d3,0x9495df1c6443ec194755,0xa12162facc7a918fa4c0,0x477a64a2af9c0525a0e2,0x5f0d052e8adfa500542b,0xa4f6ee094e841f810c0e,0x50745eac72ea0acf0c1c,0x151e8d9922165d417b97,0x624426385107cf86d622,0xdb685b7e41079431fb0],#[0xb8175ef4ec3b79c143ab,0x2928f8013293d829b423,0xc7dbb830f03d8d2fd883,0x16b1d9463784051db682,0x28231121fa4199728cd1,0x408a54ba103839079bc9,0x2d426cd095c518f0d6ab,0xb093442a057f8332cba8,0x6335bf20c1a5fc1996da,0x5c3fa01876f7c8386ed,0x8184a79704174c0613c,0xe02c623421e2129f9f2d,0x4dc20e9cfe884208d0ab,0x3ee92c64896b4c82342f,0xe137a1b2fe519ea49a94,0x258ca2f2e673a179cfe0,0xd624339e070510a56ebd,0x9074f26ec908547ff471,0x223ea10c30b912a8e5b7,0xbb91b9f7f0f5225d0868,0xe81646776106ae29c212,0xc42a648d38518cd92368,0xa38342c6b0838861631,0x1761cc6df8d129972f25,0x4ed8d6d1f08ee1603de,0xad85431ada3c58ee11ef,0xa17fdc61291014706285,0x8faa04410a071fe85154,0x8af90f67886975e36349,0x30f6f37c57524df84051,0xc5b201ce80ac54b82460,0x562a417f905118586caf],#[0x4a27c544478fcc6932e2,0xfcdaada5261fcc32c19,0x120b5325c44b752136a6,0xcde4ce90b0b58e2f921f,0xdd76123f6220ff62308e,0x5723b129c4883d3c8a27,0xc6190c87d8328db61859,0x24fcc10149bd04313383,0x4cd85df1020c9faf43a1,0x2c8a4e9fc0bc3b7b4408,0x6a48a17278b2295ae05,0xd0625cec652295aea70,0xc959c315e21ebc1a0f5e,0x6129ba6030a1d008305,0x8229a9db7558453c3f42,0xf31aaa36ad8a0fe90932,0xdc30c8600affe1068aa6,0xfa0d154dafe186424bba,0x78a339a70384d4f446d6,0xdcb0c871b438b05058ea,0x1c5c952b31353199ff1f,0xaa8f6faa89ade31a70a3,0x12a962db815565a9aaf8,0x51e9838144aa5012ffad,0xa9b963616dd2651edd26,0x2cb1fcc09e3]]
def g253H8 := limbs80 #[#[0x2040e0a1c000e060301,0x2f13011b010d231103,0x1030600140508000000,0xf0b0d350131000510,0x3507000012060620034d,0x910050e0307098f0c59,0x140206021e010e00007b,0x2500040c060a49010107,0xb0803220916190f0004,0xe808d0ad000c15b70605,0xc658dfca300067c4,0xfd89ece3489a37cc400,0x63000000cf00ab088c1b,0xc4b66756ea46e00022b6,0x7a11ac5fc6a50a912d0,0x7c882c6c0000dc845227,0x2096802000e420afcb44,0x454e460000845110c012,0x98807d21cd8000e7e000,0x90ca00004451c0008208,0xc26000eb300041,0x4f50b43c890808000a59,0x8f6c2c43d458000c4ec,0x668c5dad62e800045e00,0x9f64551ee21805a6c4b8,0x68090c726e8aa8f8864c,0x8a18940cec4c812e8903,0x25000061ae088761b4f3,0x444b2e1c4183108e02e0,0xcaeca28fb010a250f580,0xbc81600000068d09b842,0x4dd41a0000d24bf0730],#[0xc6f8ba2afa3fcc200000,0x417000000a2608a893,0x3c520db00024000003f0,0x6198718f4c7bc5987d69,0xee2bec558f18d7eeea5a,0xcd162c604106a4c0004,0x11900000000089c00084,0xbb000cc328a000e76097,0x657250c92c,0x1371e6dd66000000000,0xfe66d107e6f653a87ec5,0xa432b166bac750a84fac,0x2b648540f00088f4d6c4,0x2a0004f246dc3e90f272,0x10100027b50de698a44,0xe2000cb23158a7c24c0,0x11d1b43a056c68913905,0x48c1844dc99014ce10,0xed52000006604988647,0xc01e6aac2dc5bc2f4e0,0x88c5ed342300046b0008,0x4e4c0a000430c2845090,0x9a429524104863000,0x43be7f4b1c0b4a08e70,0x45cc7fcc851884700,0x48c41d860909,0x769d90247407664a8a50,0xe1d4cc8ec80ee4d0008f,0xbd8f90e606751026b003,0xcbdcc949dcb0ce9cb3a,0xc2100d8d5925e1e80100,0x384ef8fff1b000000123],#[0xecac8830000000008814,0x4910de000e58c1f10090,0x54000ca6cb90000698b5,0xbe23000000c8be5bd15e,0x4cd0ea0004be5162f40e,0x79478c5385142b437833,0x9000a730004b7c22c578,0x514e130004c1434843c3,0x398068d3872d03000000,0x70004278954e54350cf6,0x1c4d04c6046000c5a87,0x4620808fc8daca947e,0xe660cb2ec000ae6eb90,0x8d951f00000091727,0x4d491d000]]
set_option maxRecDepth 16000 in
def g253D9 := limbs80 #[#[0x50d10509104c9104c110,0x59110589105811055110,0x4c9204c520dd110dc910,0x5512050d205092050120,0x58d20589205852058120,0x5d1205cd205c52059120,0xdd920dd120dcd205d920,0x5513050d30509304c930,0x5913058d305893058130,0xdc9305d9305d1305c930,0x50d3250931dd930dd130,0x5913258d325893255132,0xdc1325d9325d1325c132,0x4c54048540dd932dd132,0x5414050d40509404c940,0x585405514054d4054940,0x595405914058d4058940,0x5d9405d5405cd405c940,0xdd940dd540dcd40dc940,0x54942dd541dc941dc141,0x5914258d425514254d42,0x5d5425cd425c14259542,0xdd542dcd42dc1425d942,0x595435914354d43dd942,0xdc943dc1435d9435d543,0xdc1545d954dd943dd543,0x4c960dd954dcd54dc954,0x589605516050d6050960,0x5cd605c9605916058d60,0xdd160dcd60dc9605d160,0x5516250d625516150961,0x5d1625cd625c16259162],#[0x55163dd162dcd62dc162,0x5d5645c9645c164dc563,0xdd564dcd64dc964dc164,0x5531050f1050b104cb10,0xafe7f9f65f5931058b10,0xcfeffbfafdbeef7bbedf,0xebf7fdfb7ddef77dbf5f,0xeffbeef7bceefbaedfb6,0xfbbedfafeaf9fcff3bcb,0xfebf9fdff6fd7f4fcfef,0x264c803ffffbfdff3fb,0x831859015858816650c,0x458c800e145d65884205,0x20160211c5513dd550ed,0x8002614242608242610,0xd61002d55002d60802d5,0x16de0816d60816d50816,0xc06de1016d61016d550,0xa548088e100486100675,0xa25900a2550088e0c0a,0x18088618088e14088614,0x8610208e10199590188e,0xc86140e754c0c8e080c,0x18108e0c108e08108e14,0x95941c8e081c8e181086,0x308614248608248e141d,0x4a348e1230861232750e,0x2592362552348e0e36a5,0x34861a348e1634861636,0xa388e12419592408e1a,0x8e163886163a754e388e,0x3c861a3c8e0e3c8e0a3c],#[0x16459596448e0a448e1a,0xb58832b54832b4c8308e,0x32359032355032350c32,0x14311dd43115d4323dd0,0x9e18309618309e143096,0x42be0842b50842b4c840,0x90411dcc4115cc41a58c,0x550c2dadd8409e1041a5,0x2c76102e5dcc2e558c2e,0x182cfdd82cf5d82c7e10,0x1550347e0c347e182c76,0x34f5d4361dd036159036,0x18347e1434761434fdd4,0xfdcc48f5cc487e183476,0x487e10497590487e0c48,0x1c38261c38e5cc397dd8,0x261c4ce5cc4c8e044c2a,0x582e1058edcc582a1c4c,0x4650604648604642e18,0xd5d03c2618642610650a,0x50d5d0502a1c3c261c3c,0xd05c2a1c50261c50b5d8,0xc2145c2e0c5c4e145cdd,0x682e185c2e145cce145c,0x860261868261468260c,0x2e0c60fe0860bdd8607e,0x8026106c260c6c2e1060,0xc811dc881a5888284c8,0x558871a590828e0c8285,0x70661070edd070e5d072,0x1870edd870e5d8706e10,0xe50c9c6e0c906e187066],#[0x7826189c26109ce58c9c,0xd478e5d479f590786e08,0x6618786e1478661478ed,0x8cd5d08c261c7c6e1878,0x18942e14942e0894261c,0x2618a02614a02608a02e,0x98ee0c982e08986e0c98,0x8ec2610a42608a42e10,0x3590ee350ced1dc8ee35,0xe61548e45610e1f50ce2,0x14e4ddd4e4d5d4e45e0c,0xddd8e4d5d8e45e14e456,0x1e550f05e18e45618e4,0x15105e1110b5d9013591,0xd59120d55120260d204e,0xe85e08e8261920261520,0xd8e85e14e85614e9f54c,0x5e18e85618e8ddd8e8d5,0x24d591242609248e0504,0xcf85e08f82619242615,0x5e09085e18f85618f85e,0xc5e15093595085e0d08,0x918261d0cb5d90ccdd5,0x2609282e19182e0d182e,0x1c5e111c261928260d28,0x151cde111c2e0d1c2e09,0x26152c260d2c26092c2e,0xac3619ad558dad7589ac,0x1db03619b13591b02a1d,0xbdd1bc3e0dbd7dc9bc2a,0xd4260dd43e19c83e11bc,0x19b53591b42611d4b591],#[0x2609d95dcdc02a1db436,0xc42a1db83619b82611d8,0xd5c53dd1c43e0dc43e09,0x260ddc2609dc3e15c4bd,0x342615302609302615dc,0x9382601382615342601,0xe50cccf588cc6e0cc026,0xb42618cc2610cce58ccc,0xad7590b6550cb47e00,0xedd4ace5d4adf590ac6e,0xac6618ac6e14ac6614ac,0xd0bc261cb07e08b06e18,0x2e14c42e00c4261cbcd5,0xd02614d02600d02e18c4,0xd42e10c82e00c82618,0x4e15545e11542610d426,0x64d55164260d64f54964,0x913c261964261564d591,0x2601688e0548cdd54215,0x44261968261568d59168,0x14c5e19445619445e01,0xcdd5505e154d35954c5e,0x5c2e015c261d50b5d950,0xd6c26016c2e195c2e0d,0x2e0d602e016026196c26,0x70260d702601702e1560,0xe003e19f47e09f42615,0x3591e8261200b5920026,0xf03619ec261204260205,0x2083e15f0bdd5f03e01,0x260988261608260e0826,0x88261588d59188e54d88],#[0x918ce54d8c26018c2619,0xf5917426198c26158cd5,0x7ccdd57d3595785e0179,0x19802e09802e0180261d,0x2619902609902601902e,0x942e15842e09842e0184,0x52102615942609942601,0x26199c260d9c26099d05,0xa42619a0260da02601a0,0x1982619a42609a42601,0x2601a82e0d982e09982e,0x205e1214260da82609a8,0x1620b59620260e20260a,0xb59624260e2426022426,0x28260a28260228261624,0xe2c260a2c26022c2616,0xa6140a45500ac5480826,0x4ae0811255020ae1408,0x5022e6101ae5501ae550,0xe61242e55242e55232e5,0x32f5c432f58432f4c432,0xc42f5d832f5cc32f58c,0xf60c42fdcc42f5cc42f5,0x42f5d042f55042fe0c42,0x82afe1042f61042fdd0,0xc508452dd02925d02ac5,0x56c508552dd04525d046,0x902ec5502d2dd05525d0,0xc5d82ecdd02ec5d02ec5,0x36c5cc36c58c36cdd82e,0xcc4ac5cc4ac50c4ac5d8,0xc5d04ac5504ac60c4acd],#[0x3925d83ac6104acdd04a,0xd04d25d04e95cc4cae18,0x2dd05925d058a61c4d2d,0x58ae18592dd85925d859,0xd8652e10592590592550,0xae0c5125d83ca6186525,0x6925d868a60c6925d85c,0x1869260c69260468a618,0x260c60ae0c62ce086126,0x6d2e10612610612e0c61,0x882f50881260c6ca60c,0x955072f61082f55082f6,0x76958c76c54876959072,0x1474a614764590764550,0xa618752dd87525d874ae,0x86960c86950c84ae1874,0x10852dd08525d085b590,0xae10912a1c85261c84ae,0x8a95947925909d25509c,0xd87d25d87cae087e9550,0xae088cae187ca6187d2d,0x8d2dd48d25d48db5948c,0x84ecae1494ae0894ae14,0xf4c8eef584eef4c4eef4,0xda4550daf58ceef588ee,0xc8de4508dd2dd4d925d4,0x2dd4dd25d4de4550dd2d,0xfe4550fd2dc8fe4508fd,0x8ce2c588e12dd4fd25d4,0x25d4e24590e24550e295,0xe12dd8e125d8e12dd4e1,0xd02458ce4ae18e0a618],#[0x455100ae0d012dcd0245,0x12dd50125d502461102,0x94e9258d212a1d01261d,0xae18f525d8f64590f645,0x152dd50525d506455104,0xd1cae0d1cae0d0cae19,0xc549b0ae11adb591ad2e,0xb24551b12dcdb1b58db2,0x1db0ae15b0a615b245d1,0xb5cdbdb50dbcae1db0a6,0xbdb551bdb60dbdbdcdbd,0x8dc9b611bdbdd1bdb5d1,0xb591c92dcdc925cdc9b5,0xc8ae11c92dd1c925d1c9,0x11d525d1d5b591d5be19,0xae09b52611d52551d4a6,0xc1b551c0ae15b5b595b4,0x9d925d1cdb591cdb5d1,0xa611d925d1d9b591d8a6,0xb92611d92551d92609d8,0xd5c4ae1db8a61db8ae09,0x25d5d0ae09d1bdd5c5b5,0xdca609dcae15d12dd5d1,0x50aac548a8ae00a8a615,0xae01e0ae14a8a614aa45,0xe0a615e24551e2c549e0,0x10c0ae09e4ae01e4ae15,0xc600b52590cd2550ccae,0xba9594aec610b6c550b6,0xd8b125d8b0ae00b29550,0xae00bcae18b0a618b12d,0xbd2dd4bd25d4bdb594bc],#[0x8d3d258d64ae14c4ae14,0xae194125d942459142c5,0x592dd54925d54a455148,0xd60ae0d60ae0d50ae19,0xae0df525cdf6ce09f52e,0xf4ae11f525d1f5b591f4,0x1e9255201250e01be19,0x2dd5e9b595ea954de8ae,0xe8a61de8ae15e8a615e9,0x520525d1f9b591f8ae1d,0xa61decae0decae01ed25,0xfcae01fdb5d5f0ae1dec,0x9588ae15fd25d5fcae0d,0xae097cae017d25958d25,0x98ae0d98ae0a0cae020c,0xe1cae0e18ae0e152e0d,0xdd02b05d02b055028ae,0x4f0dd04705d047055047,0xd85b0dd04f05d04f0550,0x5d8770e0c63060c6305,0x7f055093061087055087,0xd4df05c8df0548df05d8,0x5d4ff05c8ff0548ff05,0x7058d13060d03058cf3,0xcdb305cdb30551af05d5,0x611cb05d1cb0551cb0d,0xdb0551cf0551d70e11cb,0x1e30600ab05d5d30551,0x5d8b30550c30601e706,0xf7050df705d54b058d57,0x11f70551f70e0df7060d,0x551fb05d5eb0e11f706],#[0xc40003060a0f06020f,0x41c035c027c01f0014c,0x82007300638054004a4,0xb680abc09e8096408c8,0xed40e3c0d9c0cf80c3c,0x1204117810e810400f98,0x14781418137c12f41258,0x170c1694160c15ac1514,0x1978192418c818201760,0x1b601b001aa01a5019c8,0x1df81d841cb41c641c08,0x20d420401fa01f381ea4,0x23782308226c21e42174,0x262c25b8251024a8240c,0x282827b8276027002698,0x2b242a1c29b429402894,0x2de02d602cec2c702b98,0x30f8307c2fd42f282e7c,0x3420337832a8322031b0,0x372c36c03630359034c4,0x3a18399c38fc385437cc,0x3db43cc03bfc3b343aa4,0x40e040343f8c3ee83e74,0x43c44344429c4224418c,0x474046b44618455444b4,0x4a9849e0495048b447e0,0x4e004d484cbc4c044b2c,0x508850104f804f084e8c,0x539c52e0522851b85134,0x56e4567055b4550c545c,0x59ec595c58d858245780,0x5d205c805bd45b1c5a94],#[0x60605fb05ef85e505da8,0x63bc62f0626861e8610c,0x676466b0661865546494,0x6acc6a10697c68c467f8,0x6e446da06cd86c386b78,0x7114708870106f7c6f08,0x7418736472d4724071b4,0x779076e87620759474d8,0x7ad47a08796478ac781c,0x7dd07d4c7cc87c287b74,0x80647fe47f687ef47e4c,0x836c82e8825081bc8114,0x87088670859084fc8404,0x8a4c89b08918887887b0,0x8d808cec8c2c8b808af4,0x905c8fb48f008e888e0c,0x93f49314927c91989104,0x9708963895ec954c948c,0x99e4997898e4983897b4,0x9cec9c749bdc9b089a78,0x9fe09f349e989e109d7c,0xa2c4a234a194a10ca07c,0xa608a554a4bca440a3a0,0xa93ca8a8a7fca754a6b8,0xac6cab98ab08aa64a9c4,0xaf54aeb4ae38adc0ad0c,0xb28cb1f0b144b0a4aff4,0xb5a8b4ccb438b3c0b344,0xb8b8b82cb764b6b4b648,0xbc30bb74babcba04b980,0xbf00be5cbdd8bd60bcb4,0xc238c1bcc118c040bf94],#[0xc54cc4b4c414c35cc2e4,0xc81cc77cc71cc678c5cc,0xcad8ca4cc9a4c92cc8a0,0xcde4cd64cca0cc20cb6c,0xd0f4d068cfc8cf2cce80,0xd448d3bcd2d4d218d184,0xd75cd6e4d644d5bcd528,0xda24d994d900d864d7d8,0xdd00dc84dbc8db3cdaac,0xe014df78ded8de30dda0,0xe318e284e1f4e144e0b0,0xe664e5b8e4d4e444e3bc,0xe96ce8b4e834e790e720,0xec78ebf0eb50eab0ea18,0xef60eec4ee44eda8ed20,0xf208f170f114f090efe4,0xf480f410f384f30cf278,0xf708f688f614f58cf504,0xf950f8e0f870f7e4f788,0xfc64fbe8fb14faa4fa04,0xff90fedcfe30fda8fcf4,0x28d01e1013500a10008,0x55904ad043903ad0321,0x86907c5072d06b105f9,0xb950ac10a2909850909,0xe850d7d0d050c850c05,0x124d118910ad0fd90f45,0x15fd1539145913ad1345,0x1945189517dd17291679,0x1d411c251ba91af11a25,0x20b5200d1f591e611dc1,0x2425236522c122352169],#[0x279d26dd2635257124cd,0x2ac929fd298128ad2809,0x2eb12dfd2d112c552b81,0x325d31a9311930012f79,0x362d354d348133bd3311,0x3a3d395d3891376936c5,0x3f313e4d3d493c053b09,0x427941f5415940e94019,0x4641454d44a543ed4349,0x496948c94835479d470d,0x4ce54c3d4b8d4ae54a11,0x50d94fd14f3d4e254d9d,0x5439535d52c1524d5185,0x57d956a95605557954d5,0x5ba15acd5a21593558ad,0x5f255e455dc15d055c4d,0x62c5625d617160b15ff5,0x6691660d654964296395,0x69d16911685167e96715,0x6d696c9d6bb96b156a65,0x718170a96fbd6f056e39,0x74bd743573a172d97239,0x7849778576f176297599,0x7bfd7b3d7aa579b57925,0x80417f1d7e297d917cd9,0x84bd839d83018219811d,0x883587a58725865585b5,0x8c5d8bad8afd8a258901,0x90798fcd8eb58de18d39,0x93d99331929d91e59121,0x972d969595bd94d99439,0x9ae199cd991d987597ed],#[0x9e319da19cf99c359b95,0xa1fda14da0d19ffd9f2d,0xa601a561a4c9a3b5a2e9,0xa949a87da7d5a74da6ad,0xac09ab39aae9aa6da9c5,0xafe5af19ae35ad59ac9d,0xb365b2c1b1edb171b0d9,0xb6f1b641b565b4d5b3f9,0xbabdba35b995b8e5b7f5,0xbd91bd09bc81bbf9bb71,0xc03dbfb9bf35beb1be2d,0xc371c2adc1f5c159c0d5,0xc6f9c681c599c4c9c435,0xcb35caadc9c5c891c7fd,0xcdf9cd81ccf1cc85cbc9,0xd1a9d115d00dcf39ce95,0xd5c9d4edd3b1d2c5d239,0xd851d7c9d751d6c9d641,0xdc69dbadda89d9cdd8f9,0xe059dfbddf01ddf1dd05,0xe305e259e209e15de0d9,0xe72de6a9e5e1e4bde3e1,0xeb45ea59e955e8a5e7b1,0xeea1ee11ed55ecbdebcd,0xf21df175f0a1efe5ef55,0xf539f485f3e9f34df29d,0xf891f7fdf755f671f5dd,0xfc5dfbb9faf1fa45f971,0xff49feb1fe0dfd61fcbd,0x2ce01fe015200adfff9,0x69e05da050a041e0376,0x9ca095a08ce081a075e],#[0xcaa0c060b620b020a8a,0x105a0f8e0eda0e260d32,0x13ca1342129211e210f2,0x167a161a156614f61496,0xc0031e0618de18121732,0x617020343ce0d840eb85,0x8c36a102f0d682e1032,0x3825a268b0b8280921e,0x6044060b0be180fc2686,0x8718960d1ea0d8607a85,0xa68162f0307005c1b04,0x49e82c33c040321513,0x848308449b01c2082411,0x60095408000fc1204c34,0x8011bc168042e134021f,0x112874550547015e088b,0x4051fa281b2708105841,0x61c4621c0201111a3307,0x20a9e81d098080628096,0xe5200dc2c07f80c3215,0x8811767a05c788e24a01,0xc7c1066f0a210891088d,0xec80274860e1070a912,0x43893464a14121781847,0xa2204264218641423c17,0x8358c62a100b4220669f,0x2c4580c9a069332d043,0xac2625d218748c83216,0x212443e0ec5427c4c9f,0x4761b1261a67e2362103,0x3d19470981ff9b361667,0x817e726656d7d9b0b336],#[0xd2203466d94bf9822034,0x7c0ccc1ece6c14014b97,0x801bfc4f6bfba06a0f9f,0x60689e28facbdf9ee81a,0x21ef079c48341f95b84f,0xa1a8bea8cb90f7d9f11f,0x4e19034327ff76834899,0xa43c67db6f80629a1df,0x330ffd8da591f1c50a71,0x50f41f1c0b33061f1c0b,0x240f886299cdc9c60821,0x932e0aa998203e218a67,0x95f21442e869e823a99,0xe22708c2c71ae68cacf0,0x90ace0a38461438558dd,0xc6b9a32870ab1a3938d3,0xa19a8710ba18fe9248b1,0x398f3f6e2d8466c798d4,0x78238a120ed0c634865d,0x66a0c36362f263a2f62e,0xfa26865d398fbf6e2d84,0x9bbe1ac80f8f318d64b0,0xf34f91d4cd9fe3e0aa99,0x346527c0257c85c706a0,0x835066f889c230bdc69f,0x1e4e34e42cdd0c51484f,0x142f71a7cd1949f06a0c,0xd878466c706a0f9f8842,0xa0c1f0141dbf23a0fbe6,0x58a0fe85a213c2a2a745,0xfcdb0f08cdf60828f5c,0xb2035fb829076fc8e83],#[0x128758508b5fedc0a142,0x289fdc045cbfe7b88c48,0x58a0669efdc045839d42,0x800218177e28a04307c2,0x361357fa07340cd0fea4,0x7c064cfd2d864019cfee,0xd070008129b1fe06654d,0x4212470efa781019c7ff,0x2476ff06e90080d03ff8,0xa2458f7f080655ffc095,0xe6f544235bfc400332e6,0xf6584142c7f9f682ccdc,0x8f1f2c401961e4414213,0x6fc0fb1a00095abef440,0xdc10206acfaf782a0b34,0xa597ec60400d19ffdda0,0x430f39f5c011e2d7508,0x860fbffbd40cd0f9410a,0x8d5e85ad03343fa92000,0x908b9a53688033ef0720,0xe09fe001d02040d539f3,0x1138e8c2094bff834048,0x9f1c3808d1efbc201987,0xff062c20688f4f880066,0xfcac46668e79588cf5cf,0x201198bfd394a046766,0x809387f416e01082647d,0x819cadf62932e1e46a4f,0x14218f26c829cffa9470,0x3c9482a40af949931d32,0xc3e381480127687c845e,0x1641266dea117736f508],#[0x3437f60cac20689f8e1e,0xafc070a824c7d7082100,0xfa28c40d0bfc070a8246,0xdb1c2ca0913c440450eb,0xff0c6a810c6fe6354085,0x4c26386033073f3609d1,0x1507be1b05184c70b282,0xfd218800ce7cffce224,0xaa7e7a20468f4f880066,0xd7f80e15048bf17e4320,0xf80e15049a1f8fe4b00a,0xb7d102567fdbe04066d5,0xf302125cd81a136bc7cf,0x2034a78d17e814068862,0x97f8d0208cf5f41a7980,0xf8781993f111ea240d0d,0xf5c0ccd89f1051068a02,0x1c93dfae781a011a61ab,0x44998c8c222448d79f46,0xcdc5cb400430efe63b84,0xafc0d491dbf6fc888019,0x201666afe9d079081a37,0x4991bb37e0c400d11fd2,0x2bf506426cc78242e75c,0xb97fde4d08e98fc04997,0x8cd597c714654f48784c,0x12b5f35002490cd9d6a2,0xfd34854819f4d6e02cf4,0x2c1251206893d77a08d5,0xebbd046d7269c1021b3f,0x34c7343347a4cac2c2c9,0xeda011a0bfa2542ccc1f],#[0x1c092b70167a0905e1f3,0x81956e02cf41227f029c,0x9f8b8450f14d032c7f76,0x126ec11475fa5b4a8330,0x460cce1fbb40ca0f0822,0xc823d7fa33740cdc50f8,0xcf609ebd19ba066dfa39,0xc42080d739c634823993,0x4b9cf866823e7e30494,0x3d213a066d5cf9cc4ce1,0xf2e962068497fa588199,0x72819abf9a32819c29e,0x438a043613d51d048cff,0xf3140866d2d860cb4fe,0xc90328e867b8e3024cbe,0xbf4d4326bd5820846ffc,0xecfc1c0124865d4e6114,0xdcbf2089b3443ab6080c,0xc3451d01221bff22c0ca,0x94680d2cfd02c0429be6,0x342beda7410b1fc4304,0x12307c09242c76a61681,0x821bbfcd2d642c1a23c3,0x74122beb240cbcfa1b82,0xe61159bd7860ca9789f6,0xd95a0821677da3a08f84,0x38a04297e5f3146881a6,0x8cf0ff4233072fac92fc,0x11d83e514655eb77c823,0x471ffe022f08e33de354,0xc32ed2c6a823aff28d50,0x8908d277d3aa09199e01],#[0x481ff680f3c42094bfd3,0x3332f7f464593be9d50,0x20aa7fcc6468c901f987,0xcfdfc3098198fe63e53,0x18638c62a824647ec194,0x208f3191a323ad7fe881,0x1976bdfed508eb8fe69,0x365e6e0e30841313ff10,0x18e318c8824e7fa01003,0x7a0909f5c49923d71264,0x990569c72e82ccc14632,0xce146327a091764d7e,0x8248f2c759048c6f0db0,0x42642f4c70c83bebcc40,0xe03503413a4bd0214be5,0x420f2f3f9a511ebffc57,0x826b0f1479d52a0930f8,0xed61d36ac6fb2b81f9a9,0xcb0cd12db565f49fd1a9,0xf2fcc2332dc34bf30a82,0xd8fb806842fb4d3ea00c,0x1947d62e45972ec20010,0x20479eb9ab1724337c62,0x26696fface00ccc17efa,0x7784fd0019bbed192c65,0xc80cb96454a183d3e932,0xce1e5f20802b3c57860,0x4421bfd13250b55e349c,0x2ad1d9cc64b3cc33bd28,0xbac295a3c5f79269f1e8,0x2cf907184666fc44328f,0xc236b93a44010c5cc443],#[0x2533438983e72167c838,0xe0e049dc616b45887a75,0xbb40cdb8c2d68a3bfe14,0xef6333787fdda066a0ff,0x2d3217098c546121bcb9,0x1f8678cb1e9cea0cbaf9,0x8ce81133e63e6148125a,0x1a2047138c232b97435e,0xd7956d819a1f8c745055,0x8eff007410a5efc0332,0x3cc611b1e5a6424ad0d1,0xe1886066e7d0c0c10b35,0x3d782520cadd8fea0cb5,0xa12bb5e7a832ee96a8c2,0xab47c7969909857ee931,0x4a06719e1fe846d3e8f8,0x1a11f4fa3e2ad1dbf091,0xc6b465fe188d08e339f1,0x8908cbdd21c0d093b4bc,0x971a12369798d68cbfd3,0xd3ca00cb3cfd10232f74,0x8019c7e5e6e2f00c099d,0x642e188621c0d1df3c88,0x2d68b3c4ab160492a7d2,0x4402407c9f8f000cfb8c,0x6a067d60560821575f8c,0x52b4618e3c468478ae70,0x96586518ea391a121573,0xcece050947727302158b,0xd1a2b726577ab21410a,0x4c7afc98084045d74041,0x68adc9935f25b0085afa],#[0x394950f89324ba620721,0x9d481365c2e9b64d3c82,0x147afd200426bf480109,0x7ace61167ace61164c49,0x4b264887d6e4cb5a658e,0x5b07c239067c2e9b64e9,0x4d185d36c99f8a1730cc,0xcb8f2d3211386f1e85f1,0x133e98e5000ce5b27ea4,0x3396d90e85567b4bf056,0x821583c7864cfa639400,0x800cf9e75cf86567a20e,0x4c2a72ed9c00674e5db3,0x9f4236f5d3e846659d42,0xae10ac8338199928f7ae,0x827bf0127a300eb819cb,0x1479ef423f7fcc064c38,0x7597315d1e3d5d43c0cf,0x98636bb1d0918f260210,0xf453424a90882f98a2c1,0x308a38e7308b85d36c8e,0x346d7235271816c838e7,0xb1cfc43cd89219f3ff4f,0x4f3202f91a03d3a746ca,0x921dde4cdae08854477f,0x7e041104244cbe0a8092,0xfb08421432ebe4890f68,0x9119fbffd19bf1229a21,0x8899a5da6142707e1fe3,0x432be8c7d64a183dbfc8,0xfb0d441d0ccfa0dc2c9,0x4f44d15f84fc62000ad3],#[0x91b97f527a2674fcb044,0x4b06e0500400d91e3d81,0xc3878866cf3c42652ff9,0x19ebffd8470066006ace,0x1f68a50033a7cfaad80,0xffc3c0c12b7f1f6d4609,0xfcb4466cf960c0ca94a,0xc408cdc0dedeac88d1dd,0x644686f7be9a23307fea,0x4337ff2c408ccd06f4f9,0x2a1501e6a2cbff013025,0x2e0ade1bb0034a3fc165,0x7efd75e2c024d7db6064,0xd890804a2b708c6a01a2,0x46a2b708c4a00d1bff57,0x9178d5242161bffd280e,0x5e195b9795527a268df8,0xfdd380370c02006c6e19,0xb73af8199e7d9f96918b,0xd14a267ccbc355b133b7,0x60695fe9676d40a4a7f2,0x47d521a213506839cc32,0x9f494cceec45e6042d40,0xf0e0de550e481111b4a5,0x52533577faf204204680,0x32ca521a5134b503fbc1,0x84de01e659482676a9b3,0x9ae3c348f4a017000c0,0x6b36416d7879965a9984,0xa6b14a8b4c289afff2f9,0xbd809abfa72879889a21,0xd71e6008d1fabf10998f],#[0xf6010e195e9d91c1e0a1,0x18c0cedd7e013d133f19,0x20d23c24c5c643594b0f,0xed66623c61a53288a069,0x7eb33208e17ab328244c,0xfe3acd90aa7e62420121,0xe405390fceb0c022690,0x10149ff3f20101505fff,0x232d7ae39580907fefe0,0xc0f9c64462109c07dd60,0x888806d9f2f11823caf7,0x5c79ae0219f0bd80798c,0x1fdc922f7c9aa36ec4d1,0xec9a125234843375e747,0x708350a864c747d1fbaf,0x4ea272cf8898e8d991fd,0xfd8a49e960952291b53c,0x80b2d493d2c12a55a6b,0x67b7d9a66340a8912d87,0x1f1a0700134f7bc1bea2,0x6928a3397963e262670e,0x16540fd0b0296ce1fa1,0xd3b6ff8feb418895df01,0xed220b4d18dfaf290280,0x2226a869ef9b4c2878ed,0x88d118673227f4ed2a32,0xb0389d4e4cd1ffbc4248,0x55a2bfd8b30f60952291,0x1656d93e132d661ec12a,0x11bc78dc52108d2dd07c,0x968cf4d8c931468dea75,0xcfde9004166cf4d24c23],#[0x23b7c5812cd1dbda043a,0x438dc3f327a3140946e2,0xcd27a058946e1c927a31,0xb9408b0dafca021a0821,0x223097cbf808b9b4ebe4,0x151c486b23f5a418712,0x608921f9fd20c52165fe,0x409490364c1d85577232,0x2143f218f9b8f234c1ed,0x517b2325ca921ec0edc5,0x5c9d69d3890f8364ba18,0x4ea90b1d30c7c9d791a4,0xcd85097e480ea90d7e07,0x7f1488858346750f62a,0x448c19d5ff3850382044,0xa102246e72478470ff8a,0x351290b0369bb7fdc320,0xa9808619156a4fa4bab0,0x1a9bede86920159035c5,0x3f7718668d7e4ff44839,0x27fd2de009011d5ab675,0x956cc07dae8682e27e26,0xca1eebe924440d35e982,0xc40d204e755e8c982956,0xf04e5414406cceff45c0,0x17e9f8c8082d1dd3ec9,0x1a48365b3a7e182065b3,0x30216df4d5406182c447,0xa5d6b96714e469b7dbe4,0x843073b8632a0e28548d,0x874f9fd08c19b1062662,0xb1e58226cf2ecf00d12e],#[0x3c7f2124703889e823a7,0x1a60c1c7ae11cc3cc937,0xd70562537f2ec192105,0x958248c9a9ef08ea7fcf,0x6a0cf26a7bc2348f1c78,0x35e8e3e0a14249748d2,0xe162484fff8f1a826a01,0xe493dfa28c30cdb1d47,0x468ff2af8199a73eb3e8,0x154f00002006b991eff2,0x40256f5c7f550102547f,0xc33ce9fb1459c573fe10,0xe68c9c04313577d180b6,0x2009bbfcff800201253f,0x3f2401217fffd2530fc4,0xf82400671c7c2408489c,0x7e48023e7fa010033774,0xe7da6143e570c02c0cf8,0xf621050dbf0201191e02,0x111a066d0fb5ca432d38,0x43c788602199bf87c43a,0xc83886021a79878e4003,0x9a2bf8c3f20302cd39f3,0x75234914d79e1953cf89,0x84446c2fc05899aa5f2b,0x466ce7fac09222348f3,0x1a7a91ae00cc1fe942,0x113535b508f55fe168b6,0xb610c086875f2d801181,0x55ffb41249040206bd7c,0x21810c5fff3160788c0d,0x2404e38e84650904ff5d],#[0x4fd84b7fe21860431fcf,0xdb347d84b6cd1f612d83,0x20b6e5a348595bb7f612,0xee3090b377184841d78c,0xa78c5a42f1879e292166,0x18a3f26c6161075e3080,0xac1da6143d63daf29acd,0x4408fdfdfb4204268869,0x9a46c1f1f58455282fdf,0xf3a718642fb6508d7e22,0x803324bf0e0eb840129a,0x20e247b04b8016dea753,0x297cba91ec1286d35e5f,0x19ebba0f82cd5d93e13,0xd45669e07a88ddbf8d10,0xfa401059a9bc8b64a8f8,0x3f98105a13d79483acc5,0xc429710f97009c5035be,0x29fca9f2106f494b948e,0x582d59f0251357f243a9,0x1c3e1227a0fa0016e178,0x959359a166692284424b,0x72624613afc90ea44f24,0x8869e7e881193c925649,0xffa04f583812a9a6016c,0xd08109b7be7801100340,0x35208403477ff4a24048,0x768884d5dd3e20019a3d,0x498fcabba426b6ce5f86,0x8442a72f5c3442678fd3,0x36216128a9979949fc93,0xa152ed0edf4991014323],#[0x690f1c99acd34fe5e2f0,0x2536c39312db5c46882c,0x818a692fd0c2c1898c39,0xbc432873b5c996381dfb,0xcf5e9c4fdba18006a0f2,0x2b0320281151f9168340,0xdff7496b81101a89875f,0xd024c952f356c9fd8c8d,0xa61110d39c61942477e5,0x3088865bea48ea407fd5,0x18210e6ff149d080fe5d,0xb8dcfe1afba468b3ba43,0x4366de11b23ded540514,0x169f044cd42cb0c38110,0xbbb30c9ff4cf4f9b4046,0x8c8b27fd32e04787e299,0xc3f14cc037b994189ea8,0x56cc288a60c4f542a423,0x9c3c7967e8a6847e8343,0x68a516887a61b3ce150c,0x137c31e713f55e1988ae,0x611e756267b45a356843,0x833f46266cc8ebf6eb30,0x3b1920e1abfb8ab7059c,0xb587486c08f4eb4b33b7,0x4b302d76e47241c38363,0x44e3476b0e90c908f4eb,0xba1856205a27ca0e088d,0xc3e2ae581ce261cdd69e,0xf096f46143f3dea265c4,0xba6c1b2b7e2f1560d9e9,0x3fa863d899c7bfc9138],#[0xb4c2858f6263dfe2c917,0x85699402b1c2b4ce2c1f,0xc8e037b3b419548924f,0x3061073d2185370839e9,0xfd1899b9460c34e60c3a,0x86e7b61671c21d08920c,0x92bb3d66986e55cb03a9,0xfd8d8944fa1c1eac8284,0x20950c3dfe4884df0c6c,0x513608a9a3d898e1fa34,0x18737f2318c47ca888b9,0x3e50b640c3f20e1e16c8,0x2a]]
set_option maxRecDepth 16000 in
def g253H9 := limbs80 #[#[0xca08509200b0053c1052,0x50000010000060400800,0x2c514d18718404408204,0x4304608a140000043100,0x40041540260200410,0x118300308000108d20,0x820e10c6344105000,0x702600e1040081000011,0x5408118014500040401,0x220f0841021c3007009,0xb04000c1830400c404b0,0x8724008008110b3834c,0x421880440510c1082440,0xe18128c04015a1000040,0x808412480900a008520,0x4104f080053000140543,0x10470003440061c10a22,0x1002c25813411401cf38,0x40326002001083040380,0x21820400030000442820,0x8294110d0c200214300,0x1861c708002,0x30fe0000000068000000,0x1c8f9900c162ff900e47,0x380002e30940003410a8,0x8f000000000000000017,0xd187126035ac3098f21,0x5400000000000a327272,0x436d1d9a14000000151d,0x2000000291e508000000,0x164da31d22fcd6badc26,0x191d3c64800000000009],#[0x7ea28c5279230f0daeb5,0x9528de0e2a9dd5b80004,0x625c0002bba23651c,0xaafc00049c918f570867,0xe00000022362610048c1,0xd4c6b600400183,0xee908800000000003700,0x23ee00036e00000002,0xb32000000339c0000000,0x80000019f8eaccbf60a1,0x1040c0e,0x525a4000000000000000,0x30b000000105af5,0x429577222000000516c0,0x5d625997d61d915ab219,0x7719c3600000039b8,0x122b00056d000144f,0x352980039b0000000000,0x8c26ad82d070b2000020,0x8a33ad94db1cc00006,0x5f8000000000256b47a0,0x13c884a8a5a,0x65dc00116e2d95610536,0x4128000000000000,0xf28de5ae000000000000,0x86000000000000026692,0x4a85b634c8d3e9104795,0x248000000432d122acc0,0xef6a7fb1580f84878000,0x15511c6d7f16e7143569,0xacec87cd3a9e3183c88a,0x8ce93b325931065d9c],#[0x6f405200,0x13ff85736ecab91da0,0x8028,0x23f8096d1f6370000,0x60f7cd961bf42f13899b,0x272f262462609e3a9a32,0x4d83618a2928e1f24e4c,0x689e39f11511e4a741,0x1a00529286a8b2668930,0xf5a29f30799251b0591,0xc1cc3280002510000a69,0x49551255d8503b0a,0x542ecae991860a03f400,0x18da138001504c2221,0x8232c15f08670001c580,0xb2240f69ec0168110f2b,0x117e8060bda4a4001,0x2a9e316ca8c00128d000,0x7623e2ca97c000277018,0x27da29e00093,0xb636ce19a30800005fc0,0x61b628a0006,0x4480000000b0246fe680,0x2add4190000000000000,0xee714520000d56c84a6a,0x9c000000ca802bd6389e,0x6a18045ad18b492c35c9,0x920001854d9a80031651,0x4012ea800000000025c5,0x8635e2dd9c0950000286,0xae00002a49aec0004d5,0xb8001c6a9c700001dd3e],#[0x9a21cbd000007132bd8,0x161894d000167a4,0x52810400000000009540,0x137a00090c0000,0xd9842aced1b5,0xf0000000000185000000,0xc0011c9b88542149605,0x83f2c02f737905300056,0x11411681709300010,0x47a9fa1818120000000,0x800304731e00064dc001,0x1d6b6530000000000ec3,0x29ac001d6acea800000,0x58a00000030619cb00,0x0,0x1d332900000000000d70,0x3,0x3bfe0000006894d1c000,0x6b402cc000000000,0xad150,0xb848280005b600000000,0x18400800000009504666,0x97400063670c9aa004d3,0xbaef33ed6f4d20ab642b,0x19c40000a9c0000ff8d3,0x43bf054de6000000000,0x4b013c7e000160316c00,0x904028e5223a0db80005,0x92eae1c0c800250e0004,0xce90002c640002bc8000,0x52100003e5adf,0x2000767e9d9a8f000155],#[0x10a,0x7cc0000430f1780,0x84c8a680000,0x81fcdb0000c86000e768,0x687a9bc2c44468001661,0x5e214809e2108117000,0xa083163bcaa000000000,0x137432ac9,0x3980032982ce0e695d00,0x4ed24d83c1370446ad97,0xd364622116cd462f8003,0x33712e80e8f7040001e6,0x46f8eb612351d637be9a,0x32119d843acb355c519,0xd968c2c00198b0a880,0xd5e1000066c80015660,0xd3c8000001ad172e2,0x23d2000e368000000,0xf2e4000000038083d000,0x22fa00000000005d,0xb35fe88080004a400000,0x874430c1c00003148400,0x505a8b04e10b40001139,0xc55c0a40001970000000,0x8a4000000,0x5155ebe7bf9c78000000,0xa9500000000012f,0x16d3180008af1f5f8900,0x1a900023831e78,0x65480019c80000,0x20b00008b3a96fb02,0xc42a313ec9000105d000],#[0x400005d44a740682f8c6,0x50b312d8800000000086,0xe54b9917291d10f80001,0xc611c3896800264e0002,0xb4556b4b850e20000001,0xb5ec8179588b978d01af,0x2aaaaf8c36bc,0x1b1000000026ecd3c00,0xae4acba8e2ba00004700,0x9e569a44ac5d24e0998,0x4c3d32f59e4ba11295ea,0x230000080389f00033cf,0x55600033628e40af,0x68001582000000000000,0x118100009bc0002c602,0x52701aa00093980000,0x480008f1800006e0310,0x8abbcc510c9910000002,0x80018320000001354a74,0xfa6b206f615283ccce81,0x9ad35b2c0004a6525fa0,0x63d1a7188e2f03c99024,0x84216f00010111,0xc3980002c40b00000,0x61585600004810003a8a,0x131a64710ed0f9e64000,0x57b9565e04b86412400,0x1043461dc7120020000,0x7336425b23017d63c0,0x470a800002815b1ba220,0x6e4aa20000edf5050002,0x2438e6800047b0000db8],#[0x198000000013000,0xd5eaf0230000180000,0xb152184b1c99abed4f80,0xa931549b0a43003221ae,0x1190002bdcba80000000,0x2c0e523e03ae58000028,0xa0000006060207aca074,0xf000000000000072905a,0xad13450001a8a43,0x7380000000000006a580,0x5128488da24411fd8b40,0x75d34b8710000002,0x39d000000074c08c98e3,0xf6386509305ead8af800,0x7000000000029c2110dc,0xf44026424e3ac700061,0x366a2525730,0x8213d3586c1f89e0000,0x1a400199576c0003579,0xc3d5b815e3b070cc,0x1f258000000000000000,0x3179a75ab,0x22d8000000ced61c00,0x477aed00000000000000,0x5908001202969e224,0x1a40aaa8914001af3,0xec3e8002058000512031,0xfd1ddab76c800011a490,0x116f5,0xc75459e0c000000114a0,0x2644460002c820005431,0xd2000000000000000000],#[0xf65a000267b58a2ba425,0x961471d4000ebd800000,0xd8000711e1a13fa000c9,0x64eb0020e5c70a029fa0,0x9dd0000c9733a57c1,0x2c400000023f63ec,0xe54200056a0000d678f2,0x8fd800153800066aac7,0x13d4000335000000000,0x220004864001578f2800,0x6dae7a390f0,0x4463c200009888,0x800000000000076172de,0x4000840c41a5bb11406e,0xe6b3c0008f10fcc8242e,0xd3,0x16d15800,0x4274520000c674e55de0,0x11680000003,0x55e80006d1,0x500035901f4000000000,0x74fa5c31e097,0xf98b0caa54ad0d158980,0x669437def92fda900008,0x83bd27800000004f5154,0x800000097800044fc000,0xe9ed00000031b00008df,0x94a30d00000025c,0x85e0000000000a310f,0x62bb0900060cc0,0x9020007580000441ab60,0x35ca82e000000741f],#[0x800000033f5ac80010da,0xf00000034fe00000021c,0x2542c00000000013bd30,0x4c56ec0010f600069,0xca8ef976f40000,0x9d072b80004a3d2da6e8,0x2054000000d2d4cbc001,0xe973a4a00023de046d7c,0x1cb57581d46e616,0x4d5c4cd100000012f400,0x15b60d7042e4,0xde5aa657e00000000100,0xcc000000000cab3a0aa8,0x10e15cd2e00014d599b,0xc1fec9a981422497000,0x131845d800000000,0x6840019f42d600,0x31a2b60210006989c000,0x4bb0000dd6f408,0x8000000000d696038000,0x224bc26efe,0x8fc000000000000000,0xcb8c4c105a94e00,0x9982e99618120a480000,0xa5f1be2dd0000000a399,0x85c00008bc0000bcd5ce,0xc41600000000030b6000,0x157de704e230740ed97e,0xac00000019a48753bf50,0x20d8b164f60986a00044,0x904313063c0e0a6056b0,0x1e2cd661ed318000d236],#[0x4b2c000000c50598645c,0xfad6000000213e000c01,0x32ada7d000000124,0x9499cadf6cdc00024800,0x254c001ac263302a52,0x32c000842800083e0000,0x34b2afe52e0000000117,0x7df78b300027c5cf1ce5,0x44c38000000000c15c19,0x3c94000236000146b0f,0xb79c62800000000000,0x95d24200049d00000000,0x8c70007568d2a000673c,0x8f50678001072,0x89daf3f9b4000000000,0x574c001c21000296000,0x6a8cc90d157113731000,0x4f6da4000cac00031,0x80e00000019e59470eb0,0x6c140000009068003,0x1cfedc30000708000000]]
set_option maxRecDepth 16000 in
def g253D10 := limbs80 #[#[0x505404c9314c12148110,0x59163589615815450d42,0xfbfcfdfdfdfbfbfdf710,0x1b8b9960032600ffffb,0x80ea101d3200ee801dc8,0x900eaa01d4303ee40758,0x58a0ea141d3283ee8075,0x85002eb241d5483a8707,0x155882aa1055320c2c01,0xc11dd022ba0477308ae6,0xe4344c870b00c77608ae,0xee8315d068b18d14318e,0x1a8468540c3bb0c57618,0x31aa861dccc6a1987723,0x630aec61dd4c2ba98d64,0x73592c6b1dc964b12c77,0x77238ee071dd164b22c7,0x51432aac451dc0a3ba9c,0x1457628ee8515d0a8b19,0xa2077342aa481dc103bb,0xbb2077540aea8359106a,0x4b23477368ee0d1dd902,0x28a9a477248ee091dd1a,0x922bb2477548aea93591,0xd943b9a877250ee0a1dd,0xdcde3b93c77078eeca15,0x955012a100775792caf1,0x195c432b0865410ca621,0x6195cc32b1865430cee2,0xe8195d032b2065540cee,0xac43950873bb065760ce,0xcae83959072aa0e5721c],#[0x34aa2694c4d2909a5761,0x234aa4694c8d2b89a561,0x7334ac66954cd2b91a56,0x5325caec695d4d2b29a5,0xe5435cee4b95c972a12e,0x2e5745caa8b9dcd72b9a,0x91e55424a844955053ba,0xaa165702caa8c950992a,0x2b8225762cae859590b2,0x12b9a256344aa6895c51,0xdb2b83657644aea89595,0xc132ba365546cae6d950,0x5d932baa65654cae4995,0x95c952b8aa57054aa8e9,0xf95c9f2b83e57654ae6a,0xb603400f00025757cae6,0xa204841f60cb05081f80,0x43a1f00e3068c31815c0,0x1798b5855e290131090c,0x48063d51ce0da868c321,0x27a935895047a22810b,0x84bd85d12d015e0a8c52,0x323819b5cd5868532d18,0x11d0347f23df9e44eda7,0x929482a3791628894332,0x28753ce9be4cb25c129a,0x8b2957d2b19534a7b523,0x3310982ebe45e02e0d6a,0x9ad2267eb36195ec8563,0x2c38a9c18dda6dab5f9a,0xed6f46790bbbdd70e867,0x837411a030fdd7db3e25],#[0x22b1129882439616708b,0xf92a48a24011e28d5c61,0xaa6f133b98acb8e54d27,0xa6a3d516e85f3ff9e94e,0x706b2f56ba99d4229994,0x6c1b4fd9e6c9161bafad,0xdeeef23763ba25c8ade7,0xd8bec4b61ab08781fbf6,0x675f33d95dc9b642b1b,0x1bae6d556a034b3a2ed0,0xcefab75db8adb26ce76,0xabdd2ee79730f927c57e,0xf3cf90fc2dde8edc7613,0x60f0b81f8cfbd7d9dea9,0x98003c85412130d8480,0x89104102d021f857048b,0x381212046130b0da1804,0x5c054187c74281e600,0xb040120b03a04642f18a,0x5808501c9b8340c1a231,0x29c0c8d066060d084823,0xe3c9289c450e428285c0,0x10589e041008c372247,0x4a80c711c89430308c45,0x474b27e2a0a850c11107,0x23b3da0a7e433130e62c,0xbe8c00ffc891848e3c71,0x44927bcf2402267006ce,0x246cfc900899978e7dbc,0x3d715324be1b83003ff2,0xce00ff2351ae0d132f8b,0x9fbfb7889247754e8044],#[0xc913e40991aba7402266,0xaa7e889234f83f5c54,0xe02012aed700501fcca1,0xb800536cf72002a1e644,0x4026ef194bb61009670f,0x33fc4c882c5f4069f4c0,0xeedc00298fffbc800a6c,0x1071600951ff76e00151,0xf8204f4ff8ffc10150f9,0x3e10923e9e3430a0492f,0xe042413dbcb6cc885b3e,0x2455fcfa3e10924cd634,0x4b9c7f9e2a488250f86,0xbfe5000903faf8f99200,0x3ca5c0246e78aaa0485f,0x46841257f5a91041257f,0x5cfcc6a4c88209bbc7f2,0xfdf9165c82b5fd491047,0xc000091978f8c0180128,0x8491978c7c0000933af,0xfe1c00048dff84248dbf,0xd9d4668fa707278104a1,0x189be734608747096618,0x90b809e31242e6f10047,0xb6772dc8c493b1980350,0x64f80848b77e4cdcadb0,0x189187f5c46d40c495bf,0xb220953c77c70009194f,0x943f43ae18092bd7f3bc,0xbfe4496824cfcca59104,0x823aff7ef852ca441366,0x22ff9ce4aabc160fbac8],#[0x8c31de8008fbfeea5801,0x412275c03c0049c378c4,0x8c288fdb5e6146f915f6,0xc5695f68703d0907ef19,0x3f77a21eb85b9487a325,0x1d0121697bed2a08480f,0xc675bc89387db5230f62,0x98b0935a571ce95344d5,0x73f701055a8262f1fa5c,0x353f8289fff022ad4124,0x9d35da91af9d3270515f,0x3fcc7d7050bcaec2d504,0x153250ff239e80f1124b,0x22c89fedc044cd167a13,0xee84927bfb3408998be1,0xc78614053f47451fe2a7,0xf9016d78166d02268bf0,0x441282d3ac4424563ad6,0xc149535b052bcffeea78,0x15eff7cf088245cff260,0x9d1fe1f5e0a2bcf76e00,0xea0492b785f809c80900,0x110bb682f900485df9c1,0xf395089255ff17fe15e7,0x2d084d17e5ea43852bfa,0x899ebcf6950489a0be76,0xa44ceaf476211b1fc004,0x402768c77a368f14fca0,0xfbff288246f8f04d5392,0x441277f0a728d8001352,0x24adfd31c821217c7c81,0x6376367c291af67be2b5],#[0xf1ee48824cfc79445412,0xbfc8989cef270f8285af,0x800012affa9bce1002c3,0x4a06a30d792008ebf08f,0x40842660f0e45a109a37,0x482c2ffb25e7120b03ff,0x198f3ce0b0a2ff3ced20,0xcd5e9eba018cf5a7102f,0x18cf1c03dccadebe9398,0x511d3c06018cf1d3c060,0x1e9453a8084eaf83ff20,0x267ff594702c14973fd0,0x1ea209c21346ee6c54a1,0x70cb9d1669e47c922093,0xf7b487497bfa6ab04240,0x50498e1c4df85207af1c,0x14aaff86b24489f8f659,0x529631de8008f78c9d7c,0xbc06fc49135fff876028,0xaf7f89e8089d5904d1fe,0x51aed26bf86218289881,0xa963eaa0e7275267e901,0xd1a8c6933ffde241c681,0xac54a52888eb568eb9aa,0x47137a0c6553485e82fc,0x7fc3a548939eb8642a8b,0xad04a4fa7864200c1a55,0x385214d1d98485f8e102,0x9e849111d5ab47ae2667,0x9f8306]]
set_option maxRecDepth 16000 in
def g253H10 := limbs80 #[#[0x22c180000018c020c406,0x40300060818006000000,0x4f070200000000008702,0x3102a002820214005042,0x810e00205043c00b141c,0x30c10200102c60008208,0x1103c3020c18f0,0x100423400a1030205,0x4400040400206200040,0xc083080c102040828502,0x2050e08000081c0820a0,0x860054d8000147010e00,0x3a10081008070118081,0x18300300020e4438,0x2102821200000180149e,0x2c60002587860c040040,0x43870e1400506144000a,0x20174204070004102000,0x83103408e0a513840e00,0x16e1450c000c305100c0,0x8482094c00383040418,0x6021d04200810024181,0x100025c1c8000200b030,0xcb3e02154810ba40b510,0x8cb60000000000000070,0x18001a1f87f53538de55,0x40000480a12203f08720,0x9ac000000e10aba34a00,0xd62c8b4b080000e60,0x8001350e2f4f7e260000,0x6000e65f9d8000dce2e7,0x10c001201c15c72c48],#[0xaed52ac54e00000,0x240c2a00e1a4098018dc,0x3f2000c3c8c715380158,0xa6600030fb4a494d1759,0x8024000d96ec0c27a000,0x800001ff02e90800062b,0x3014000000000257d62,0x888978002d33a7da5980,0xa1ec5a00000000035baa,0x292d910447e2b1d78063,0x113e245909a400000,0x322fa468000000000000,0x6a513e623ec420a96c0,0x4383a425a5c2cd200000,0x45000347400019600031,0x43a00095900000000007,0x900000358997c0005731,0x8b97176a4f00038660cb,0xe4000062600000069c,0x34ab99357d855728116,0xf1000000000008c00000,0xbfb483aded4ca4634601,0x2ed2fc48c6d8a5dbe05b,0x366000782a4afcce,0x600000069d250f995000,0xa83180d095ed2b,0xd4000c46eb44000a7300,0x18f798fd3d2c7ec,0x27d7f80023b94640,0x78a40018868048000,0x800000008a27573d51eb,0xd00027f44cdaf706d023],#[0x1071c4b000237000158,0x6a0b3a51c1874fc06280,0xa3c00114190e7b825e7a,0x16b2a88bc8000c674,0x15de,0x1a7ed7a0ac5516000c35,0x481c15615844bcae800,0x8e3b2207640012cbaa,0x8595fb494511817c26c0,0x40c29f00018108,0x88501450bf9b80002520,0x23469228e160a0000000,0x0,0xb0001a5b2ad10d400000,0xd2000000000000050ce2,0xa062fd2b700058754474,0x1b597ea8b34880000f03,0x82cb580e5316ccc1e9bd,0xbd60267b7cf950a0f8ee,0x3bafe63cd3279044,0x18b400,0x78e8bd88ff0b08b500,0x7e0bc80000000000,0x73d31a59454fb62cc,0xc000730a27a658000000,0x4af2310001a62438d08,0x7b308000d030000e2200,0xc58001a3f929a4,0x3f4db5000000301c0,0x8835c7a9620000000,0x613d04400059202b4000,0x18670f400001e9689000],#[0xd784b5c6000000659000,0xfeea2a1c000000083ca3,0x3c000000013a20977702,0x1f8000650254c0006ffe,0x604c0000008326676,0x14bb14614ddaf12e8000,0xb0004a40000000724800,0x10c206ae08d4b821,0x8a000655d24000000000,0x13a6df100066f0000a,0x4168c692a400031d0000,0x20e13d14a17c638603d,0xe00048627fa42e000d93,0x88b05c46eb14f0e94b55,0x26000f1c8c0720444c50,0xf90000db282a80280022,0x18f9dee668002492000c,0x7b320f00a05952817,0x206a0000006630000000,0x8d370530000000000000,0x452d61134800124900,0xdc499253c14e00017700,0x830001d3c0000000000a,0x545c31469400193b273a,0xd8001e74998ca1242a,0x29ac00057ac001138000,0x38000000000923f04719,0x200000077d25a0000ce,0x38662400000000000030,0x1ab003680033ca0004,0x67a39e36e1c5b0e0000,0x250200000055e1879aec],#[0x77a80008af422e65,0x5400000000026c400000,0xc1cd929dc00024d988ba,0x948992c61a7c9cb86660,0x9076b1800090786fb,0x27021b089d00073a0000,0x989200060b00011f0590,0x2a66126c000ccbe2293a,0x460008b462e71bdb0f04,0xe8e9b000197847c46a81,0xb80004,0x63e44510d08998000,0x400000091980033a05e0,0x7aee800135c000000473,0x64d360e80000ca590fe5,0x3f346cb0904aa0a30330,0x381ddd86fd56c40001,0x6904b32c640000000000,0x140629f884b481573,0xa456000314b0d78f1044,0x3247000000000000025a,0xf6000d4f17ca4109b495,0x5424de22400082644973,0x63d91080e5b4b01e0001,0x5928000001931000691a,0x260014a832,0x18bd8001dc287cd2ca4a,0xfe2ea000d1a000047122,0xc50006be43ea00044829,0x1a12c0b1b1a1485,0x465c4a92e00000000000,0x80000012cf000238225b],#[0xd0cdf7a97360820008be,0x2bc325618b800351,0x794986d8411153d4f00,0x158001e0386808d00008,0xb2100000000005de5,0xd73ea8f35e0bb00024b8,0xa45da22c2ac5c52c4000,0x994e8c6e1dc51c95a089,0x67b1e1264c8ec0955da0,0xf350a000000082d8efc2,0x1baa044dfa3b03c4c,0x52313aa0dcb284e5638,0xe0cc00185825b8000000,0x51fff6c0000001cce024,0xa0001a9b8bc887a02c0b,0x3516501002240008420a,0x129591ecb816,0xbcbcbbd1200000012f10,0x43cd007d77235e1c8,0x4242289d340002c2beda,0x51676c2000003090834d,0x2849a4f0cca74800127,0x186a06412805df4100,0x69d3751e6925e9001900,0x1150a160004,0x2b4c0000ed28a86e5394,0x8400003d4c00015b,0xd80000002a4277289c00,0xc9a5e10f460c0002d82f,0x8010f904d566000625a1,0x80dcdf782120a8249,0xf4f25ac0006188d5e3ec],#[0x23d2b270000000000000,0x912bc53616e000e7a800,0x894c01770ec298c61282,0x8d575e0f74e1a32338a3,0x65000062fdcea,0xcaa1751adb30a6927460,0x42b114f05c,0xc0ea00066400000000ae,0x5225d9ac5e00054670e,0xb600000000000000f500,0xce65bc00115dc9e00035,0x51010002ab5d067148,0x7a3800000006ca0f9,0x3620b28d7d4303b949e3,0x78cc6a7bbfe1a000000,0xe400070235c00e7c6000,0xfa1d23db53972f69,0xc2d4e36cbb7a07b15780,0x41772771c9bc400028d4,0x6bc00002bd9460002656,0xa85c220000001621aa9,0xc0000cf8000767000000,0x8905e33d64640000c620,0x34f53,0x18ef858cad46180000,0x81e2e00008e5172246c,0xd91d24e00046040001a2,0x634c00026751a9a5,0x80435853d6480020f400,0x59ef30000001929d61a6,0xcfb8c115700,0x370000b7d9399660],#[0x80010229270000000000,0xa0000002648a3b26ff12,0x102d8e5ecf600000022d,0xbe0004a580000011c9f1,0xea18052600000066395,0x558000ca200000002918,0xb4911724c53de54b,0x1c6ee8b2951284000,0x5668001336000128800,0xa4000000000000000000,0x1687b0000000aa90004b,0xc6800000042300000011,0x9a4d6b,0x80024db050000662b594,0x46a300000000008aa426,0x13b570b50c4cb92d,0xd675000023c00000000,0x1dc800015000023,0x661c340bd0b898342650,0xcafb49800012325faa18,0x34f112ad30a3f4304000,0x8d21654294db124784c5,0x3a3ad306ce3000116a18,0xd747d46f73e9882d6d7c,0x7f000190d0000001bb28,0x94e0000c8cd3571cd7e2,0x2a6000023c15d80021a3,0xaa5a8f7517d17599f802,0x40001b13a36b2880dd0e,0x54000af4ca842c7668f4,0x101c2726a869cd845b8e,0x1156000447d0c22bf9],#[0x87300000000000000000,0x2b926ac000000389b814,0x6a0000000000000000,0xc0db80000000002dcc00,0xe969c629a5000cc00002,0x87268000b37647783b0,0x9392c720a4760000004,0x261c10340196bbc754ed,0x40009322cc95900f7f2d,0x135b5fc000315584655,0x8ed800000000000,0x2ba0c52b200000000000,0xc37e11c2e6000c,0x43ac000000247aa5c,0x31e4d330ddd1dd504000,0x199e00071f,0x1a2ad733a5a07600,0x5eb97e5c311500000,0x95e090cab7680011ac0,0x4e7c544abe0002fbd,0x1aecce58870002ace0f6,0x62883358008e7,0x117e000000116400,0xec000825000303594300,0x55800000105b00047e25,0x5eb86621f85a546e8739,0x656941a3150f3e705,0x13983405f000360b5d0,0xf00028e4000512000000,0x3b36d877d24206dac632,0x972800322fa0b0b92c,0x4fa4bf29609653700000],#[0x106c5792]]
def g253D11 := limbs80 #[#[0xa0530a4144188110fffd,0x542a65586a0d31a43582,0x320c802b2554ac750eb1,0x22f570b1956933b9708c,0x848285e86bb2973a94c6,0x2010486830b09008180,0xc0a0813111f1e060307,0xf7d80620051b161c1512,0x809332821c601eec804c,0x4133f24043ec6604bbd8,0x2004c6680f7f40098fc2,0xa5ff91cc12ff5b44137f,0x7f007bf431014de68420,0x5f9c120292fc8528a4f]]
def g253H11 := limbs80 #[#[0x43580082480181140141,0x904d00004204200226f0,0x44000c00e0011401010c,0x8d5000c6196041122ec2,0x9371d8b28b1852401,0xc5ddc2378b785913000,0x82d4004020019b72980,0x8eb2f746e7f9f49609f5,0x151c1380fd3f1021c928,0xb76544d5bf33a63c32c1,0x96001a95485ad8376725,0xc0648006570005f1406,0x80033ab770000c353800,0x5045914e1ab000000cc,0x35aa0c8582a5a37aadd6,0x2770018565922d00003c,0xfa6c0031c800001ae400,0xdc000000004d80000048,0x2278409600a039c368,0x72a4270018df3893d000,0x8a1600003140a5b1315a,0xbc3ea2f02a23cc42cd0,0x1a283d09100063605d,0x20000000000000000000,0x594ef79440000051,0x6adefeea800629cfc0,0x800747c3103124000a08,0x225618005090011f290,0x90834000000009859185,0x8ad1c000024000000564,0xe5c00070000000000001,0xa800000284000000018c],#[0x97c3a935234a9c4a1122,0x971e32d045c1ca1b494,0x18f800000cb85cc0023d,0x9149c7f2201640042a00,0x10f9a4005780012,0xa8d000003b126a0011ec,0x3001d2bc531651199a1d,0x68aa0000000000000028,0x52000000000474,0xe4e000e9d8fc00424000,0x3000001aa8004ae02810,0x157a330f609c439398,0xc3400000658001299110,0x446f4769540000034272,0x1e4a03a7d3,0x249f0600000000b400,0x1144000ab403709974,0x3430f2cbf1a0001d000,0x6144f32ab1001c380000,0x737d5e8404f77d6,0x40042f00000318a174be,0xb2180000011ac9d00121,0x1339050259b4948c9c]]
def g253D12 (j : Nat) := if j=0 then 0x305080c101003ff else 0
def g253H12 := limbs80 #[#[0x80007480420000001022,0x80000000000000058068,0x52a3c658800047,0x44b700002180006805,0x21000000630280668000,0x67400000006416,0x0,0x4080000000]]
def g253L : Nat → Packing
  | 6 => (29,6,7,1638424,85,8,1033,g253D6)
  | 7 => (294,5,7,6684849,120,13,1197,g253D7)
  | 8 => (824,4,7,8126762,121,15,1349,g253D8)
  | 9 => (820,3,7,3211410,104,16,1227,g253D9)
  | 10 => (186,2,7,655377,69,13,1127,g253D10)
  | 11 => (18,1,7,131073,16,9,1054,g253D11)
  | 12 => (1,0,7,0,0,0,0,g253D12)
  | _ => emptyPacking
def g253I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 9 47 6 8 5 1 g253H7
  | 8 => lookupShort 93 461 8 12 9 1 g253H8
  | 9 => lookupShort 276 1777 6 13 10 1 g253H9
  | 10 => lookupShort 274 1627 7 13 10 1 g253H10
  | 11 => lookupShort 61 367 6 11 8 1 g253H11
  | 12 => lookupShort 5 89 3 8 5 1 g253H12
  | _ => fun _ => none
def g253 : Forest := ⟨253,12,fun i => g253Y[i]?.getD (0,0),g253C,g253A,g253L,g253I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P6_0 : block g253 6 0 29=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B6 : block g253 6 0 29=true := g253P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P7_0 : block g253 7 0 18=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P7_18 : block g253 7 18 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P7_114 : block g253 7 114 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P7_210 : block g253 7 210 84=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B7 : block g253 7 0 294=true := (@block_merge g253 7 0 114 180 (@block_merge g253 7 0 18 96 g253P7_0 g253P7_18) (@block_merge g253 7 114 96 84 g253P7_114 g253P7_210))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_0 : block g253 8 0 76=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_76 : block g253 8 76 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_172 : block g253 8 172 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_268 : block g253 8 268 70=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_338 : block g253 8 338 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_434 : block g253 8 434 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_530 : block g253 8 530 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_626 : block g253 8 626 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_722 : block g253 8 722 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P8_818 : block g253 8 818 6=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B8 : block g253 8 0 824=true := (@block_merge g253 8 0 434 390 (@block_merge g253 8 0 172 262 (@block_merge g253 8 0 76 96 g253P8_0 g253P8_76) (@block_merge g253 8 172 96 166 g253P8_172 (@block_merge g253 8 268 70 96 g253P8_268 g253P8_338))) (@block_merge g253 8 434 192 198 (@block_merge g253 8 434 96 96 g253P8_434 g253P8_530) (@block_merge g253 8 626 96 102 g253P8_626 (@block_merge g253 8 722 96 6 g253P8_722 g253P8_818))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_0 : block g253 9 0 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_11 : block g253 9 11 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_107 : block g253 9 107 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_203 : block g253 9 203 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_299 : block g253 9 299 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_395 : block g253 9 395 50=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_445 : block g253 9 445 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_541 : block g253 9 541 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_637 : block g253 9 637 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_733 : block g253 9 733 32=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_765 : block g253 9 765 55=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B9 : block g253 9 0 820=true := (@block_merge g253 9 0 395 425 (@block_merge g253 9 0 107 288 (@block_merge g253 9 0 11 96 g253P9_0 g253P9_11) (@block_merge g253 9 107 96 192 g253P9_107 (@block_merge g253 9 203 96 96 g253P9_203 g253P9_299))) (@block_merge g253 9 395 242 183 (@block_merge g253 9 395 50 192 g253P9_395 (@block_merge g253 9 445 96 96 g253P9_445 g253P9_541)) (@block_merge g253 9 637 96 87 g253P9_637 (@block_merge g253 9 733 32 55 g253P9_733 g253P9_765))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P10_0 : block g253 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P10_3 : block g253 10 3 95=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P10_98 : block g253 10 98 88=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B10 : block g253 10 0 186=true := (@block_merge g253 10 0 3 183 g253P10_0 (@block_merge g253 10 3 95 88 g253P10_3 g253P10_98))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P11_0 : block g253 11 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P11_2 : block g253 11 2 16=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B11 : block g253 11 0 18=true := (@block_merge g253 11 0 2 16 g253P11_0 g253P11_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P12_0 : block g253 12 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g253B12 : block g253 12 0 1=true := g253P12_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253T : checkedTables g253 12 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g253 0 0 0 = true)
  · exact (rfl : block g253 1 0 0 = true)
  · exact (rfl : block g253 2 0 0 = true)
  · exact (rfl : block g253 3 0 0 = true)
  · exact (rfl : block g253 4 0 0 = true)
  · exact (rfl : block g253 5 0 0 = true)
  · exact g253B6
  · exact g253B7
  · exact g253B8
  · exact g253B9
  · exact g253B10
  · exact g253B11
  · exact g253B12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253G : graphValid g253 (boundsBefore K249) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low253 : Lower true (varsX 253) (graphGoal 253) 13 := lower_forest (g:=g253) (i:=0) (hints:=1027) (before_sound K249 V249) g253G g253T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K253 := extendKnown K249 13 [(253,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V253 : Known true K253 := extend_ok (m:=253) V249 low253 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 13 sevenInputs.toFinset := by
  change Impossible true (graphGoal 255) 13 sevenInputs.toFinset
  exact cut_root (m:=255) (before_sound K253 V253) (2, 0, 253, 0, 13) (by decide +kernel) (by decide +kernel)

noncomputable def freshPrice : List Gate → List Sig → Nat
  | [], _ => 0
  | g :: gs, w => by
    classical
    exact (if Repr true (w.map (nrm true)) (gv w g) then 0 else 1) +
      freshPrice gs (w ++ [gv w g])

theorem extractFresh {T} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ (execute gs w).map (nrm true)) :
    ∃ k S, k ≤ freshPrice gs w ∧ Live true T k S ∧ ∀ a ∈ S, a ∈ w.map (nrm true) := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, by simp [freshPrice], Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha])) hout
    have gate := gate_rep true w g (legal g (by simp)) (by simp)
    let price : Nat := if Repr true (w.map (nrm true)) (gv w g) then 0 else 1
    have choice : represented (w.map (nrm true)) (nrm true (gv w g)) ∨
        (price=1 ∧ witness true (w.map (nrm true)) (nrm true (gv w g))) := by
      by_cases h : Repr true (w.map (nrm true)) (gv w g)
      · exact Or.inl h
      · exact Or.inr ⟨by simp [price,h], (gate.resolve_left h).2⟩
    rw [List.map_append] at hs
    obtain ⟨k',S',step,run,sub⟩ := pull_gate ht choice hs
    refine ⟨k',S',?_,run,sub⟩
    change k' ≤ price + freshPrice gs (w ++ [gv w g])
    omega

def chartBank (same : Bool) : List Sig := List.ofFn (fun i : Fin 8 =>
  if i.val = 1 then (if same then inputs.getD 0 zero else zero) else inputs.getD i.val zero)

def chartInput (same : Bool) (r : Row) (i : Fin 8) : Bool :=
  bit r ((chartBank same).getD i.val zero)

theorem chartList (same : Bool) (r : Row) :
    (chartBank same).map (bit r) = List.ofFn (chartInput same r) := by
  unfold chartInput chartBank
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [List.getD_eq_getElem?_getD,i.isLt]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chartTruth : ∀ (b : Bool) (r : Row), target (chartInput b r) = bit r (graphGoal 253) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem chartRaw : ∀ b : Bool, ((chartBank b).map (nrm true)).all
    (fun a => decide (a = zero ∨ a ∈ varsX 253)) = true := by decide +kernel

theorem bothChartPrices (C : Circuit) (fit : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x) (b : Bool) :
    13 ≤ freshPrice C.gates (chartBank b) := by
  classical
  let T := graphGoal 253
  have hp : proper T := by decide +kernel
  have eq : (execute C.gates (chartBank b)).getD C.output zero = T := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    change bit r ((execute C.gates (chartBank b)).getD C.output zero) = bit r (graphGoal 253)
    rw [← b_read,execute_bits _ _ _ (fun g hg => (fit g hg).1),chartList]
    exact (correct (chartInput b r)).trans (chartTruth b r)
  have rep := get_rep (u:=true) (execute C.gates (chartBank b)) C.output
  rw [eq] at rep
  unfold Repr at rep
  have base : bit 0 T = false := by decide +kernel
  rw [nrm_id base] at rep
  obtain ⟨k,S,hk,run,hs⟩ := extractFresh C.gates (chartBank b) fit hp (rep.resolve_right (fun e => e hp))
  have rr := list_run run S.toList S.nodup_toList (by simp)
  have sup : supply true ((varsX 253).map observe) (S.toList.map observe) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have raw := List.all_eq_true.mp (chartRaw b) a (hs a (Finset.mem_toList.mp ha))
    rcases of_decide_eq_true raw with h | h
    · subst a
      exact Or.inr (Or.inl ⟨false,funext bit_zero⟩)
    · exact Or.inl (List.mem_map_of_mem h)
  obtain ⟨q,w,r,hit,price⟩ := contraction (observe_proper hp) rr ((varsX 253).map observe) Reach.start sup
  have lower := low253 q w r hit
  omega
end PEqualNP.Outside.L_meta_35656

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_35656 in
theorem PEqualNP.Outside.L_meta_35656 (C : Circuit) (fit : FanInTwo C)
    (correct : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x) (b : Bool) :
    13 ≤ freshPrice C.gates (chartBank b) := bothChartPrices C fit correct b
