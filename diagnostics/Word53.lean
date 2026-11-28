import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_52624.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_52624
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
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xffffffffffffffffffff,0xfefefffffffefffffefe,0xfffeffeefefaeca0ffff,0xffffffffffffffffffff,0xfffffefefffffffeffff,0xfefefffeffeefefaeca0]))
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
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


abbrev Bits := BitVec 53
abbrev Signals := Bits × Bits
abbrev Decor := Sig × Signals

def ofRows {n : Nat} (r : Fin n → Row) (v : Sig) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => bit (r i) v))).cast List.length_ofFn
theorem ofRows_bit {n : Nat} (r : Fin n → Row) (v : Sig) (i : Fin n) :
    (ofRows r v).getLsbD i.val = bit (r i) v := by
  simp only [ofRows,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [i.isLt]
def pairSig (r s : Fin 53 → Row) (a : Sig) : Signals := (ofRows r a,ofRows s a)
def properPairs (T : Sig) (r s : Fin 53 → Row) :=
  ∀ i, bit (r i) T = true ∧ bit (s i) T = false
theorem pair_sep {T r s} (h : properPairs T r s) : Sep T 53 r s (pairSig r s) := by
  exact ⟨h,fun a i => ⟨ofRows_bit _ _ _,ofRows_bit _ _ _⟩⟩
def faithful (r s : Fin 53 → Row) (x : Decor) := x.2 = pairSig r s x.1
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

def asRow (cols : Nat → Bits) (i : Fin 53) : Row :=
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
theorem asRow_bit (cols : Nat → Bits) (i : Fin 53) (j : Fin 9) :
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
  (x 0 &&& x 2) ||| (x 1 &&& x 3) ||| (x 0 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 2 &&& x 7) ||| (x 4 &&& x 7) ||| (x 5 &&& x 7) ||| (x 6 &&& x 7)
theorem bit_vertex (m : Nat) (v : Nat → Bits) (i : Fin 53) (j : Fin 9) :
    bit (asRow v i) (vertex m j.val) =
    ((if m.testBit j.val then v j.val else 0) : Bits).getLsbD i.val := by
  by_cases hh : m.testBit j.val = true
  · simpa [vertex,hh] using asRow_bit v i j
  · simp [vertex,hh,bit_zero]
theorem bit_liftGoal (m : Nat) (v : Nat → Bits) (i : Fin 53) :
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
    if (rs ||| column d z.2) != BitVec.allOnes 53 then true else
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
  have be : ((restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 53) = false := by
    simpa using sep
  change (if (restCov (coverage (!u) ws) (column (!u) a.2) (column (!u) b.2) ka kb ||| column (!u) z.2) != BitVec.allOnes 53 then true else if !properB z.1 || ws.any (fun v => v.1==z.1) then true else _) = true at test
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
theorem chart_bit (m : Nat) (v : Nat → Bits) (i : Fin 53) :
    bit (asRow v i) (chartGoal m) = (chartSamples m v).getLsbD i.val := by
  exact bit_liftGoal m v i
theorem chart_pairs {m : Nat} {p q : Nat → Bits}
    (hp : chartSamples m p = BitVec.allOnes 53) (hq : chartSamples m q = 0) :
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

private def sixWordsP0 : Array Nat := #[44127031068939,18713189552148,158898757832724,22063515501573,44127031001098,44127031003146,145691733197829,158898759938100,45127372513314,18713191657524,57385863414789,41811607363617,176482353815586,147364723654785,145157076910209,158885872734225,158415842476164,141858491891844,141910032253972,150680488804482,141910032285840,176094196531722,55057487831073,18713189548052,145221502402704,143082576183456,18777865715973,37555731497739,6118181962001,6118181962772,142457623806996,176482354078758,57385863546375,22011774570513,158898757828628,6116310253953,142457625912372,141978752811168,143625855959586,176094196597515,145691733329415,20985512591879,41811607388289,6064569319809,6116310254724,5583525642513,54100213629189,22546430886917,145756160795700,57334122483729,22608984671364,147497869672608,45127372776486,48542324492298,176482354868274,158402957377665,5570590409748,22546430890001,176478058782753,176068426367106,22011774566417,193738190389380,41386917233025,37426379104296]
private def sixWordsP1 : Array Nat := #[45127373566002,61788204959754,20920836296724,6051634087044,39045606416544,20920836292628,45127372537986,57390158413953,158402957377541,158415842476037,55070372757633,7859892912417,18777865715717,19310449787265,19245773619344,15449207087264,143018167370772,158490735939604,158885872865811,141858491891732,142526344331553,5570592515124,38071135371906,142406083412229,145756158690324,142406083543815,8272216064385,167237839388802,160610604122241,12683197809282,160743750140064,7791172518419,158898757832709,144083318743080,54100213760775,147364723654689,36852967277319,7791172419728,54445153194004,36844377351206,40905873555729,24219421442579,150680488804386,141910032285716,20985512592135,44127031266318,153991958921346,176064131334273,57334122615315,11141180819496,38530202476584,55602957000864,48542324755470,57338417479809,158885872734213,14353984159904,22063515500549,38564562763920,145691733196805,21105773379873,160610604122145,36904507671315,30898397610114,54100213661828]
private def sixWordsP2 : Array Nat := #[36844378140722,36356916019344,176542484267281,55057487855745,55199733383553,24352573620609,24404314554753,28695087554720,180543850283281,36456220067342,36456220856858,180543850315920,54632797700481,142457623806225,142457623937811,21518096531841,57248424592903,18713189683734,42357076533408,61788206012442,20920836428310]
private def sixWords : Array (Array Nat) := #[sixWordsP0,sixWordsP1,sixWordsP2]
private def sixMenuStartsP0 : Array Nat := #[0,1,17,35,81,97,113,129,145,162,193,209,225,241,257,273,289,305,321,337,353,369,385,401,417,433,449,465,481,497,513,529,545,562,596,659,705,721,737,754,786,818,851,898,929,947,999,1106,1138,1174,1271,1382,1473,1489,1505,1521,1538,1572,1633,1649,1665,1682,1715,1764]
private def sixMenuStartsP1 : Array Nat := #[1826,1859,1906,1938,1969,1986,2018,2050,2086,2181,2258,2290,2322,2354,2385,2402,2434,2465,2483,2532,2594,2625,2642,2673,2693,2775,2883,2933,3015,3121,3138,3170,3201,3222,3314,3347,3394,3426,3458,3490,3523,3570,3602,3636,3699,3747,3795,3842,3874,3907,3955,4001,4018,4049,4067,4114,4149,4229,4307,4355,4402,4433,4449,4465]
private def sixMenuStartsP2 : Array Nat := #[4482,4513,4529,4545,4561,4579,4625,4641,4657,4673,4689,4705,4721,4737,4753,4769,4785,4801,4818,4849,4865,4882,4913,4931,4978,5009,5025,5042,5073,5089,5105,5121,5138,5170,5202,5234,5265,5286,5381,5463,5572,5635,5683,5730,5763,5810,5845,5923,5970,6003,6050,6085,6165,6246,6338,6370,6404,6467,6514,6548,6613,6692,6756,6818]
private def sixMenuStartsP3 : Array Nat := #[6850,6885,6961,6980,7042,7074,7107,7156,7220,7283,7330,7362,7394,7426,7459,7507,7555,7601,7618,7652,7721,7858,7894,7987,8034,8066,8099,8148,8210,8242,8274,8307,8354,8386,8418,8449,8467,8514,8547,8596,8658,8693,8772,8834,8866,8897,8915,8965,9046,9139,9188,9253,9332,9394,9430,9525,9602,9636,9700,9764,9827,9874,9906,9938]
private def sixMenuStartsP4 : Array Nat := #[9972,10036,10099,10146,10179,10226,10259,10309,10385,10404,10467,10517,10594,10629,10709,10788,10851,10899,10949,11027,11077,11155,11208,11331,11380,11442,11476,11539,11590,11682,11713,11732,11796,11858,11892,11958,12054,12146,12181,12263,12372,12437,12515,12562,12598,12692,12757,12834,12868,12933,13011,13061,13138,13171,13225,13365,13446,13538,13571,13620,13681,13697,13714,13746]
private def sixMenuStartsP5 : Array Nat := #[13783]
private def sixMenuStarts : Array (Array Nat) := #[sixMenuStartsP0,sixMenuStartsP1,sixMenuStartsP2,sixMenuStartsP3,sixMenuStartsP4,sixMenuStartsP5]
private def sixMenuWordsP0 : Array Nat := #[1,4,23,34,69,23,41,69,39,70,0,8,42,27,43,6,44,96,28,29,36,45,3,72,73,46,47,120,122,11,0,127,81,5,106,22,83,2,16,18,71,0,8,71,2,18,16,8,18,0,18,23,34,1,41,95,1,41,56,35,43,44,6,12]
private def sixMenuWordsP1 : Array Nat := #[35,43,44,96,118,12,59,12,25,3,28,29,45,72,73,3,8,28,29,45,72,73,1,26,30,36,74,79,74,8,30,26,31,36,3,7,10,48,21,60,121,0,98,75,80,123,99,100,124,125,8,126,0,11,70,18,80,9,98,101,34,69,0,100]
private def sixMenuWordsP2 : Array Nat := #[0,99,46,81,102,103,104,128,7,46,81,102,104,7,103,27,32,2,21,0,11,34,5,129,5,101,130,23,34,105,40,42,82,131,79,135,97,5,18,136,3,11,22,47,57,1,2,3,7,27,42,106,7,10,49,2,7,9,10,48,0,1,3,47]
private def sixMenuWordsP3 : Array Nat := #[57,83,107,15,15,21,1,21,76,1,3,47,57,83,107,39,70,2,71,117,0,23,71,95,41,42,28,44,4,28,44,29,35,26,29,4,29,35,74,4,26,29,31,36,46,36,46,79,35,47,3,28,4,35,47,3,4,28,119,21,36,80,27,39]
private def sixMenuWordsP4 : Array Nat := #[70,45,57,4,8,45,57,132,0,1,42,133,134,0,23,40,0,30,42,36,46,137,9,19,7,37,84,13,25,86,1,41,63,37,17,87,77,14,24,88,33,50,10,78,75,7,9,58,20,0,111,61,5,53,65,1,66,7,55,0,58,93,38,113]
private def sixMenuWordsP5 : Array Nat := #[114,22,67,91,145,17,22,2,22,12,1,2,9,19,37,84,2,9,16,61,85,1,7,9,61,85,108,138,2,9,61,139,0,8,37,0,8,62,62,140,2,13,25,2,16,11,25,27,39,86,0,8,11,0,27,0,13,19,17,20,12,17,20,87]
private def sixMenuWordsP6 : Array Nat := #[141,1,20,26,30,77,1,12,20,26,30,77,0,12,14,24,3,24,33,50,1,3,33,3,26,3,6,14,17,6,12,14,24,88,1,3,6,33,3,6,7,48,6,87,12,38,3,7,10,21,48,59,7,10,25,38,48,51,6,10,6,9,10,0]
private def sixMenuWordsP7 : Array Nat := #[2,52,64,89,90,142,143,8,19,75,9,52,8,89,8,90,0,53,0,9,109,11,22,27,0,19,27,109,0,19,0,19,20,27,0,1,11,17,19,32,52,64,144,0,32,0,2,17,20,52,64,11,22,75,11,22,0,22,0,5,11,0,5,11]
private def sixMenuWordsP8 : Array Nat := #[37,0,84,1,9,0,110,0,5,19,0,85,17,61,7,17,91,9,91,110,64,108,5,9,32,5,9,19,32,7,32,2,10,31,49,54,2,7,10,49,7,31,32,112,52,2,5,66,0,1,32,52,64,11,22,32,66,111,112,5,7,32,11,37]
private def sixMenuWordsP9 : Array Nat := #[52,53,2,15,16,18,55,6,14,15,43,13,92,2,8,15,16,18,55,6,8,14,15,43,8,12,8,13,40,89,0,8,13,90,13,40,82,92,0,1,40,5,13,5,8,5,40,5,8,40,62,5,8,13,62,0,8,14,8,14,1,31,54,1]
private def sixMenuWordsP10 : Array Nat := #[7,14,22,33,1,2,3,16,24,22,6,11,15,22,6,16,50,1,3,11,13,93,1,56,0,14,33,56,67,0,1,2,3,7,0,12,25,38,2,3,88,2,17,67,0,6,15,17,20,6,7,15,2,6,7,9,48,0,19,93,1,2,3,7]
private def sixMenuWordsP11 : Array Nat := #[13,19,21,39,59,86,114,1,7,10,49,1,76,14,33,56,67,5,12,37,2,7,25,37,38,58,2,7,68,10,15,54,68,10,15,68,115,54,115,6,15,17,20,1,10,31,49,54,68,1,10,49,51,68,94,31,51,2,10,31,51,54,2,7]
private def sixMenuWordsP12 : Array Nat := #[9,10,51,94,146,7,10,25,49,2,7,9,10,25,5,9,31,54,94,0,13,25,37,39,41,3,6,20,24,3,4,6,20,24,4,78,10,12,38,51,7,10,21,38,51,0,11,19,1,2,3,14,55,6,23,6,18,30,0,1,2,3,4,8]
private def sixMenuWordsP13 : Array Nat := #[13,14,55,4,6,8,13,23,4,6,8,13,18,30,4,60,2,12,38,2,7,21,38,63,116,0,5,9,147,2,5,53,65,66,116,148]
private def sixMenuWords : Array (Array Nat) := #[sixMenuWordsP0,sixMenuWordsP1,sixMenuWordsP2,sixMenuWordsP3,sixMenuWordsP4,sixMenuWordsP5,sixMenuWordsP6,sixMenuWordsP7,sixMenuWordsP8,sixMenuWordsP9,sixMenuWordsP10,sixMenuWordsP11,sixMenuWordsP12,sixMenuWordsP13]
private def sixMenuAtP0 : Array Nat := #[0,0,0,0,1,2,0,0,2,0,0,0,3,0,0,0,0,2,0,0,0,4,0,5,0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,6,0,0,0,0,7,8,0,0,0,9,10,0,0,11,0,0,0,0,0,12,13,14,15,0]
private def sixMenuAtP1 : Array Nat := #[0,16,0,0,17,18,0,19,20,21,22,0,0,0,23,24,0,20,0,0,25,0,26,27,0,28,29,30,0,0,31,0,0,0,0,0,0,0,0,0,0,32,0,1,0,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP2 : Array Nat := #[0,0,0,0,0,0,34,35,36,0,0,0,37,38,39,40,0,0,0,41,0,42,43,0,0,0,0,0,44,0,0,1,28,0,1,0,0,0,0,0,45,46,2,47,0,45,0,48,0,49,50,2,51,9,52,49,0,53,54,0,1,55,56,0]
private def sixMenuAtP3 : Array Nat := #[0,0,57,2,2,2,2,2,2,2,0,0,58,0,0,58,0,0,0,0,0,0,0,0,59,60,13,0,0,0,0,28,28,61,62,63,0,28,0,64,65,36,28,66,38,67,68,69,70,71,72,73,74,0,11,0,0,75,36,0,0,76,0,0]
private def sixMenuAtP4 : Array Nat := #[0,0,77,31,1,0,0,0,0,0,0,0,78,0,31,79,80,0,0,0,81,0,0,0,0,82,0,0,83,2,2,84,41,0,85,0,0,0,0,0,0,0,0,86,0,0,41,82,0,0,0,87,0,0,0,0,0,0,0,0,0,0,0,88]
private def sixMenuAtP5 : Array Nat := #[89,90,91,2,2,92,2,2,2,2,2,2,0,0,0,0,0,0,58,93,93,94,0,0,0,95,0,0,96,96,97,0,0,96,10,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,7,0,98]
private def sixMenuAtP6 : Array Nat := #[0,0,0,0,0,99,78,37,28,0,100,28,37,101,102,0,0,103,0,104,0,0,103,105,106,0,107,108,85,0,105,106,109,110,0,111,112,0,0,113,52,114,115,2,0,0,111,18,116,112,0,6,117,28,118,0,119,0,120,121,122,123,0,119]
private def sixMenuAtP7 : Array Nat := #[124,124,0,0,0,2,0,0,0,0,0,0,0,0,58,58,0,0,0,0,0,0,0,0,0,0,0,0,125,126,0,126,127,0,128,129,0,0,0,0,0,0,0,53,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,130,0,131]
private def sixMenuAtP8 : Array Nat := #[0,0,0,7,27,11,132,133,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,130,28,134,0,28,0,28,0,0,0,28,0,28,0,0,0,0,135,136,0,0,0,54,0,1,55,137,0,0,0,0,2,0,0,0,0,0,0,0,0]
private def sixMenuAtP9 : Array Nat := #[0,0,0,0,0,138,13,139,140,0,0,0,0,0,0,0,0,0,0,141,20,142,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,20,0,0,13,0,0,20,143,0,0,0,0,0,0,0,0,0,144,0,13,13,13,20,0,0,13]
private def sixMenuAtP10 : Array Nat := #[0,145,0,28,28,0,36,0,146,0,27,147,28,28,0,0,0,148,149,0,150,148,0,0,0,0,36,0,31,0,31,0,151,147,0,152,28,0,0,0,2,153,0,0,0,0,0,0,0,0,36,138,0,0,0,0,37,154,38,0,4,0,93,155]
private def sixMenuAtP11 : Array Nat := #[31,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP12 : Array Nat := #[0,0,0,0,0,156,2,2,0,28,157,0,0,158,0,127,28,158,0,0,0,0,0,58,0,159,0,0,0,0,0,0,0,0,44,0,0,0,1,0,0,0,0,0,0,160,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0]
private def sixMenuAtP13 : Array Nat := #[0,20,0,0,0,0,0,0,0,0,93,0,161,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,93,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,162,163,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP14 : Array Nat := #[0,0,151,31,31,0,0,164,0,147,0,0,0,0,165,166,167,168,169,0,170,170,171,0,0,172,173,174,0,28,0,0,175,176,0,0,177,28,36,36,0,0,0,0,0,0,0,0,0,0,28,38,28,28,0,0,0,0,0,178,179,47,178,0]
private def sixMenuAtP15 : Array Nat := #[48,180,181,182,180,0,164,183,184,185,186,187,0,0,0,0,20,188,184,189,186,190,187,191,192,47,0,20,20,193,0,0,194,0,183,0,48,184,185,186,187,0,0,0,0,20,20,195,196,197,198,0,0,0,0,0,0,126,199,200,0,201,202,203]
private def sixMenuAtP16 : Array Nat := #[204,0,126,28,28,0,28,0,28,205,0,28,0,0,206,207,208,0,209,127,210,211,212,213,214,215,216,31,217,0,0,218,219,220,36,36,1,221,222,223,31,224,77,38,225,226,227,0,0,228,229,230,231,232,233,234,235,0,151,236,237,238,239,240]
private def sixMenuAtP17 : Array Nat := #[241,242,0,0,243,244,245,246,247,248,9,249,250,251,0,0,252,0,0,0,253,0,243,0,254,0,255,256,0,0,253,257,253,258,244,0,259,260,261,235,0,31,251,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262,263,264,265,266,267]
private def sixMenuAtP18 : Array Nat := #[268,269,270,271,263,272,273,274,266,275,276,0,277,0,1,278,279,0,0,0,0,0,0,0,0,280,91,268,0,281,282,263,0,0,0,283,284,36,285,0,0,0,0,0,286,0,287,288,289,0,0,0,273,0,290,266,0,291,292,153,0,293,1,0]
private def sixMenuAtP19 : Array Nat := #[0,0,294,261,295,0,296,297,298,153,0,299,0,0,300,5,301,144,302,2,303,0,301,144,304,305,306,307,308,309,310,311,312,307,308,309,59,2,2,313,2,0,0,314,315,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP20 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP21 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,316,0,0,0,0,0,316,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,317,126,28,318,28,319,320,0,0,0,1,0,0,0,0,0,0,0,0,0,152,0,0]
private def sixMenuAtP22 : Array Nat := #[0,0,0,0,0,0,0,264,0,0,316,316,0,0,0,0,0,0,0,0,0,31,0,0,0,0,0,0,0,0,0,0,0,147,0,151,31,0,0,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAtP23 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def sixMenuAt : Array (Array Nat) := #[sixMenuAtP0,sixMenuAtP1,sixMenuAtP2,sixMenuAtP3,sixMenuAtP4,sixMenuAtP5,sixMenuAtP6,sixMenuAtP7,sixMenuAtP8,sixMenuAtP9,sixMenuAtP10,sixMenuAtP11,sixMenuAtP12,sixMenuAtP13,sixMenuAtP14,sixMenuAtP15,sixMenuAtP16,sixMenuAtP17,sixMenuAtP18,sixMenuAtP19,sixMenuAtP20,sixMenuAtP21,sixMenuAtP22,sixMenuAtP23]
private def atSix (v : Array (Array Nat)) (i : Nat) : Nat := ((v[i/64]?).getD #[])[i%64]?.getD 0
private def sixOffset : Nat → Nat → Nat
  | 191, 6 => 0
  | 191, 7 => 1
  | 191, 8 => 43
  | 191, 9 => 465
  | 191, 10 => 1263
  | 191, 11 => 1449
  | 191, 12 => 1467
  | 255, 10 => 1468
  | 255, 11 => 1478
  | 255, 12 => 1509
  | 255, 13 => 1529
  | 255, 14 => 1535
  | _, _ => 1536
private def inlineMenu (m k i : Nat) : List Nat :=
  let off := sixOffset m k
  if off < 1536 then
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
  (chartSamples g.mask (fun j => (g.samples j).1) == BitVec.allOnes 53) &&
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
def lanePlace (v : Nat) (upper : Nat) := 2^54*upper+v
def combineLanes {α : Type} (f : α → Bits) : List α → Nat
  | [] => 0
  | x::xs => lanePlace (f x).toNat (combineLanes f xs)
def units : Nat → Nat
  | 0 => 0
  | n+1 => lanePlace 1 (units n)
theorem laneSmall (x : Bits) : x.toNat < 2^54 :=
  lt_trans x.isLt (by decide +kernel)
theorem place_and (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u &&& lanePlace b.toNat v = lanePlace (a &&& b).toNat (u &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_and,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<54 <;> simp only [h,ite_true,ite_false,BitVec.toNat_and,Nat.testBit_and]
theorem place_or (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ||| lanePlace b.toNat v = lanePlace (a ||| b).toNat (u ||| v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_or,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<54 <;> simp only [h,ite_true,ite_false,BitVec.toNat_or,Nat.testBit_or]
theorem place_xor (a b : Bits) (u v : Nat) :
    lanePlace a.toNat u ^^^ lanePlace b.toNat v = lanePlace (a ^^^ b).toNat (u ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [lanePlace,Nat.testBit_xor,Nat.testBit_two_pow_mul_add _ (laneSmall _)]
  by_cases h : i<54 <;> simp only [h,ite_true,ite_false,BitVec.toNat_xor,Nat.testBit_xor]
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
def fullMarks (r packed : Nat) := ((packed+r) >>> 53) &&& r
theorem unit_bit (n i : Nat) (hi : i<n) : (units n).testBit (54*i) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [units,lanePlace,Nat.testBit_two_pow_mul_add _ (by decide +kernel : 1 < 2^54)]
    cases i with
    | zero => simp
    | succ i =>
      have di : 54*(i+1)-54=54*i := by omega
      have ge : ¬54*(i+1)<54 := by omega
      simp only [ge,ite_false,di]
      exact ih _ (by omega)
set_option maxRecDepth 8192 in
theorem guardBit (a : Bits) : (a.toNat+1).testBit 53 = (a==BitVec.allOnes 53) := by
  by_cases h : a=BitVec.allOnes 53
  · subst a
    decide +kernel
  · have lim := a.isLt
    have ne : a.toNat ≠ 2^53-1 := by
      intro eq
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.toNat_allOnes] using eq
    have lt : a.toNat+1<2^53 := by omega
    rw [Nat.testBit_eq_false_of_lt lt]
    exact (beq_eq_false_iff_ne.mpr h).symm

set_option maxRecDepth 8192 in
theorem mark_at {α} (f : α → Bits) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (fullMarks (units xs.length) (combineLanes f xs)).testBit (54*i) =
      (f xs[i]==BitVec.allOnes 53) := by
  simp only [fullMarks,Nat.testBit_and,Nat.testBit_shiftRight,unit_bit _ _ hi,Bool.and_true]
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [combineLanes,List.length_cons,units,lanePlace]
    have sum (u v x : Nat) : 2^54*u+x+(2^54*v+1)=2^54*(u+v)+(x+1) := by omega
    rw [sum,Nat.testBit_two_pow_mul_add _ (show (f a).toNat+1<2^54 from by have := (f a).isLt; omega)]
    have hi' : i < xs.length+1 := hi
    cases i with
    | zero => simpa using guardBit (f a)
    | succ i =>
      have ge : ¬54*(i+1)+53<54 := by omega
      have di : 54*(i+1)+53-54=54*i+53 := by omega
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
    ((mask &&& 1 == 0) || f x) && onMarks f (mask >>> 54) xs
theorem marked_ok {α} (f : α → Bool) (mask : Nat) (xs : List α) (i : Nat) (hi : i<xs.length)
    (bitOn : mask.testBit (54*i)=true) (ok : onMarks f mask xs=true) : f xs[i]=true := by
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
      apply ih (mask:=mask >>> 54) (i:=i) (by simpa using hi) _ ok.2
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
      if len>k then true else if combField xs[q] (!u) ka kb op i j != BitVec.allOnes 53 then true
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
    by_cases hit : combField xs[q] (!u) ka kb op i j = BitVec.allOnes 53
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

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def smallCircuit : Circuit := ⟨[⟨.or,[0,7]⟩,⟨.or,[0,4]⟩,⟨.or,[2,4]⟩,⟨.or,[1,5]⟩,⟨.or,[5,6]⟩,⟨.or,[1,8]⟩,⟨.or,[2,7]⟩,⟨.or,[3,7]⟩,⟨.or,[6,8]⟩,⟨.and,[15,11]⟩,⟨.and,[13,12]⟩,⟨.and,[14,9]⟩,⟨.and,[16,10]⟩,⟨.or,[17,18]⟩,⟨.or,[21,19]⟩,⟨.or,[22,20]⟩], 23⟩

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
def g21Y : Array (Bits × Bits) := #[(0xf3cf3cf3cf3cf,0x5145145145145),(0x0,0x0),(0x13cf3cf3cf3cf3,0x12492492492492),(0x0,0x0),(0x1cf3cf3cf3cf3c,0x8a28a28a28a28),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
theorem g21G : graphValid g21 (boundsBefore []) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low21 : Lower true (varsX 21) (graphGoal 21) 4 := lower_forest (g:=g21) (i:=0) (hints:=2) (before_sound [] baseKnown) g21G g21T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K21 := extendKnown [] 4 [(21,[]),(42,[16,50,84]),(69,[100,84]),(81,[66,50,99,83]),(84,[32,16,65,49,99,83]),(133,[116,84,101]),(145,[66,50,115,83,101]),(148,[32,16,65,49,115,83,101]),(161,[82,50,116,100]),(162,[16,82,50,116,100]),(193,[98,50,116,83,84]),(196,[32,16,97,49,116,83,84]),(208,[64,16,98,49,115,82,83])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V21 : Known true K21 := extend_ok (m:=21) baseKnown low21 (by decide +kernel)
def g39Y : Array (Bits × Bits) := #[(0xef77bbddeef77,0x8d46a351a8d46),(0x11c8e472391c8e,0x1cce673399cce6),(0x4b2592c964b25,0x142a150a8542a1),(0x0,0x0),(0x0,0x0),(0x1b4da6d369b4da,0x30180c0603018),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K39 := extendKnown K21 4 [(39,[]),(45,[80,33,49]),(51,[66,50]),(57,[49,66]),(75,[16,50,101]),(78,[16,32,48,101]),(90,[96,49,66,16,81]),(102,[16,32,80,48,67,100]),(139,[16,50,117,101]),(142,[16,32,48,117,101]),(154,[112,49,66,16,81,101]),(172,[80,33,49,16,65,116,100]),(184,[112,49,66,16,33,98])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V39 : Known true K39 := extend_ok (m:=39) V21 low39 (by decide +kernel)
def g43Y : Array (Bits × Bits) := #[(0x0,0x1fffffffffffff),(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x0),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K43 := extendKnown K39 5 [(43,[]),(53,[80,33,67]),(71,[16,50,101]),(101,[80,33,99,67]),(106,[96,49,32,81,66]),(135,[16,50,117,101]),(147,[16,67,117,101]),(150,[16,32,67,117,101]),(166,[32,83,67,116,100]),(169,[48,16,33,114,66,100]),(178,[64,32,83,115,99]),(180,[80,33,16,67,49,115,99]),(228,[80,33,16,99,65,116])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V43 : Known true K43 := extend_ok (m:=43) V39 low43 (by decide +kernel)
def g85Y : Array (Bits × Bits) := #[(0xf0cf0cf0cf0cf,0x5045045045045),(0x0,0x0),(0x13333333333333,0x12112112112112),(0x0,0x0),(0x1cc3cc3cc3cc3c,0x8428428428428),(0x0,0x0),(0xfc0fc0fc0fc0,0xa80a80a80a80),(0x0,0x0),(0x0,0x0)]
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
def g163Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g163C : List ColumnInfo := [(1,0,162,0,4)]
def g163A : List (List Nat) := [[],[117],[16],[16,117]]
def g163D4 (j : Nat) := if j=0 then 0x1f else 0
def g163L : Nat → Packing
  | 4 => (1,0,1,0,0,0,0,g163D4)
  | _ => emptyPacking
def g163I (_ _ : Nat) : Option (Nat × Nat) := none
def g163 : Forest := ⟨163,4,fun i => g163Y[i]?.getD (0,0),g163C,g163A,g163L,g163I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g163P4_0 : block g163 4 0 1=true := by
  apply cellsBlock (ar:=4) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g163B4 : block g163 4 0 1=true := g163P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g163T : checkedTables g163 4 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g163 0 0 0 = true)
  · exact (rfl : block g163 1 0 0 = true)
  · exact (rfl : block g163 2 0 0 = true)
  · exact (rfl : block g163 3 0 0 = true)
  · exact g163B4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g163G : graphValid g163 (boundsBefore K85) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low163 : Lower true (varsX 163) (graphGoal 163) 5 := lower_forest (g:=g163) (i:=0) (hints:=85) (before_sound K85 V85) g163G g163T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K163 := extendKnown K85 5 [(163,[]),(165,[32,81,16]),(170,[48,113,32,81]),(198,[16,32,101]),(225,[80,97,33,50,67]),(226,[80,97,32,50,67,65])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V163 : Known true K163 := extend_ok (m:=163) V85 low163 (by decide +kernel)
def g31Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
theorem g31G : graphValid g31 (boundsBefore K163) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low31 : Lower true (varsX 31) (graphGoal 31) 6 := lower_forest (g:=g31) (i:=0) (hints:=4146) (before_sound K163 V163) g31G g31T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K31 := extendKnown K163 6 [(31,[]),(62,[16,32,48,64,80])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V31 : Known true K31 := extend_ok (m:=31) V163 low31 (by decide +kernel)
def g47Y : Array (Bits × Bits) := #[(0x166a566a566a56,0x12425242524252),(0xb9b2b9b2b9b2b,0x1b0a3b0a3b0a3b),(0x3ac03ac03ac0,0x838a838a838a8),(0xa258a258a258a,0x218021802180),(0x0,0x0),(0x15d4b5d4b5d4b5,0x4140414041404),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K47 := extendKnown K31 7 [(47,[]),(55,[80,33,67]),(59,[66]),(61,[80,33,49,65]),(79,[16,50,101]),(91,[16,50,66,101]),(94,[16,32,48,64,101]),(109,[80,33,49,97,65]),(110,[96,49,81,64]),(121,[80,65,50,98]),(143,[16,50,117,101]),(155,[16,50,66,117,101]),(158,[16,32,48,64,117,101]),(188,[80,33,49,65,16,113,97])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V47 : Known true K47 := extend_ok (m:=47) V31 low47 (by decide +kernel)
def g87Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K87 := extendKnown K47 8 [(87,[]),(117,[32,81,64,49,96]),(151,[118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V87 : Known true K87 := extend_ok (m:=87) V47 low87 (by decide +kernel)
def g103Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K103 := extendKnown K87 6 [(103,[]),(107,[16,50,101])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V103 : Known true K103 := extend_ok (m:=103) V87 low103 (by decide +kernel)
def g167Y : Array (Bits × Bits) := #[(0x33198cc663319,0x100804020100),(0x4c26130984c26,0x180c06030180c),(0x9f4fa7d3e9f4f,0x1e0f0783c1e0f),(0x0,0x0),(0x0,0x0),(0x10e8743a1d0e87,0x6030180c0603),(0x0,0x0),(0x1e0f0783c1e0f0,0x1e0f0783c1e0f0),(0x0,0x0)]
def g167C : List ColumnInfo := [(1,0,166,0,5),(2,0,165,0,5),(4,0,163,0,5),(32,0,135,0,5)]
def g167A : List (List Nat) := [[],[80,33]]
def g167D6 (j : Nat) := if j=0 then 0x5a09f else 0
def g167L : Nat → Packing
  | 6 => (1,0,2,0,0,0,0,g167D6)
  | _ => emptyPacking
def g167I (_ _ : Nat) : Option (Nat × Nat) := none
def g167 : Forest := ⟨167,6,fun i => g167Y[i]?.getD (0,0),g167C,g167A,g167L,g167I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167P6_0 : block g167 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g167B6 : block g167 6 0 1=true := g167P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167T : checkedTables g167 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g167 0 0 0 = true)
  · exact (rfl : block g167 1 0 0 = true)
  · exact (rfl : block g167 2 0 0 = true)
  · exact (rfl : block g167 3 0 0 = true)
  · exact (rfl : block g167 4 0 0 = true)
  · exact (rfl : block g167 5 0 0 = true)
  · exact g167B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g167G : graphValid g167 (boundsBefore K103) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low167 : Lower true (varsX 167) (graphGoal 167) 7 := lower_forest (g:=g167) (i:=0) (hints:=82) (before_sound K103 V103) g167G g167T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K167 := extendKnown K103 7 [(167,[]),(171,[16,50,117]),(179,[66,50]),(230,[16,32,80,48,67,100]),(234,[112,49,98,16,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V167 : Known true K167 := extend_ok (m:=167) V103 low167 (by decide +kernel)
def g173Y : Array (Bits × Bits) := #[(0x18ef1de3bc778e,0x182b0560ac1582),(0x0,0x0),(0x6b0d61ac3586b,0x290520a414829),(0xe51ca394728e5,0xe41c8390720e4),(0x0,0x0),(0x1392724e49c939,0x901202404809),(0x0,0x0),(0xd4da9b536a6d4,0x544a89512a254),(0x0,0x0)]
def g173C : List ColumnInfo := [(0,8,133,32,5),(4,0,169,0,5),(8,0,165,0,5),(1,0,172,0,4),(32,8,133,0,4),(128,0,45,0,4)]
def g173A : List (List Nat) := [[],[112]]
def g173D4 (j : Nat) := if j=0 then 0x5dd4540 else 0
def g173D5 (j : Nat) := if j=0 then 0x840c4fd40 else 0
def g173H5 (j : Nat) := if j=0 then 0x0 else 0
def g173D6 (j : Nat) := if j=0 then 0x2a660bf else 0
def g173H6 (j : Nat) := if j=0 then 0x2 else 0
def g173L : Nat → Packing
  | 4 => (1,2,3,0,0,0,0,g173D4)
  | 5 => (1,1,3,0,0,0,0,g173D5)
  | 6 => (1,0,3,0,0,0,0,g173D6)
  | _ => emptyPacking
def g173I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 2 0 2 0 0 g173H5
  | 6 => lookupShort 1 2 0 2 0 0 g173H6
  | _ => fun _ => none
def g173 : Forest := ⟨173,6,fun i => g173Y[i]?.getD (0,0),g173C,g173A,g173L,g173I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P4_0 : block g173 4 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B4 : block g173 4 0 1=true := g173P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P5_0 : block g173 5 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B5 : block g173 5 0 1=true := g173P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173P6_0 : block g173 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g173B6 : block g173 6 0 1=true := g173P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173T : checkedTables g173 6 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g173 0 0 0 = true)
  · exact (rfl : block g173 1 0 0 = true)
  · exact (rfl : block g173 2 0 0 = true)
  · exact (rfl : block g173 3 0 0 = true)
  · exact g173B4
  · exact g173B5
  · exact g173B6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g173G : graphValid g173 (boundsBefore K167) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low173 : Lower true (varsX 173) (graphGoal 173) 7 := lower_forest (g:=g173) (i:=0) (hints:=20482) (before_sound K167 V167) g173G g173T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K173 := extendKnown K167 7 [(173,[]),(174,[16,50,117]),(185,[66]),(186,[16,50,66,117]),(203,[96,33,16,81]),(233,[98,66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V173 : Known true K173 := extend_ok (m:=173) V167 low173 (by decide +kernel)
def g181Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x0),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g181C : List ColumnInfo := [(32,0,149,0,7)]
def g181A : List (List Nat) := [[],[66],[112],[112,66]]
def g181D7 (j : Nat) := if j=0 then 0x3f else 0
def g181L : Nat → Packing
  | 7 => (1,0,1,0,0,0,0,g181D7)
  | _ => emptyPacking
def g181I (_ _ : Nat) : Option (Nat × Nat) := none
def g181 : Forest := ⟨181,7,fun i => g181Y[i]?.getD (0,0),g181C,g181A,g181L,g181I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181P7_0 : block g181 7 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g181B7 : block g181 7 0 1=true := g181P7_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181T : checkedTables g181 7 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g181 0 0 0 = true)
  · exact (rfl : block g181 1 0 0 = true)
  · exact (rfl : block g181 2 0 0 = true)
  · exact (rfl : block g181 3 0 0 = true)
  · exact (rfl : block g181 4 0 0 = true)
  · exact (rfl : block g181 5 0 0 = true)
  · exact (rfl : block g181 6 0 0 = true)
  · exact g181B7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g181G : graphValid g181 (boundsBefore K173) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low181 : Lower true (varsX 181) (graphGoal 181) 8 := lower_forest (g:=g181) (i:=0) (hints:=2) (before_sound K173 V173) g181G g181T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K181 := extendKnown K173 8 [(181,[]),(199,[96,49,32,65,33,81]),(229,[100])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V181 : Known true K181 := extend_ok (m:=181) V173 low181 (by decide +kernel)
def g182Y : Array (Bits × Bits) := #[(0x0,0x0),(0x1fb02fec0bfb02,0x19b0866c219b08),(0xde8437a10de84,0xcaa032a80caa0),(0x0,0x0),(0x13d984f6613d98,0x135084d4213508),(0x1e4e179385e4e1,0x64a11928464a1),(0x0,0x0),(0x37f80dfe037f,0x56001580056),(0x0,0x0)]
def g182C : List ColumnInfo := [(2,0,180,0,5),(4,0,178,0,5),(16,0,166,0,5),(32,0,150,0,5),(20,0,162,0,4),(34,0,148,0,4)]
def g182A : List (List Nat) := [[],[66],[33,84],[33,81,65],[65,33,82],[65,82],[81],[81,66]]
def g182D4 := limbs80 #[#[0x9bd89544426d6215110,0x31826f625474]]
def g182D5 := limbs80 #[#[0x3537f77bf5f4050110,0x5f405d50654155045435,0x66ad0941001546b535d4,0xc08026058462b33e3bb,0xa0201642000001201]]
def g182H5 (j : Nat) := if j=0 then 0x39870002e00 else 0
def g182D6 := limbs80 #[#[0x540a0380ff40fd40fd10,0x2150c8543]]
def g182H6 := limbs80 #[#[0x480000d300000000001b,0x8100870091195400e1,0xd700008000c489838602,0x85]]
def g182D7 (j : Nat) := if j=0 then 0x1605f else 0
def g182H7 := limbs80 #[#[0x189401130e,0x402c80040000058e8009,0x50000000002]]
def g182L : Nat → Packing
  | 4 => (3,3,3,0,0,4,0,g182D4)
  | 5 => (10,2,3,262147,34,7,1030,g182D5)
  | 6 => (3,1,3,0,0,6,0,g182D6)
  | 7 => (1,0,3,0,0,0,0,g182D7)
  | _ => emptyPacking
def g182I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 1 7 0 6 2 2 g182H5
  | 6 => lookupShort 4 29 4 8 4 2 g182H6
  | 7 => lookupShort 3 31 1 7 2 3 g182H7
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
theorem g182G : graphValid g182 (boundsBefore K181) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low182 : Lower true (varsX 182) (graphGoal 182) 8 := lower_forest (g:=g182) (i:=0) (hints:=269616208) (before_sound K181 V181) g182G g182T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K182 := extendKnown K181 8 [(182,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V182 : Known true K182 := extend_ok (m:=182) V181 low182 (by decide +kernel)
def g213Y : Array (Bits × Bits) := #[(0x1c0c33e5c0c33e,0x41160004116),(0x0,0x0),(0x430ccd8430ccd,0x104490010449),(0x0,0x0),(0x8c30f1e8c30f1,0x410a0c0410a0),(0x0,0x0),(0x1303f023303f02,0x102a000102a00),(0x3fc003c3fc003,0x2a800002a8000),(0x0,0x0)]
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
theorem g213G : graphValid g213 (boundsBefore K182) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low213 : Lower true (varsX 213) (graphGoal 213) 10 := lower_forest (g:=g213) (i:=0) (hints:=2) (before_sound K182 V182) g213G g213T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K213 := extendKnown K182 10 [(213,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V213 : Known true K213 := extend_ok (m:=213) V182 low213 (by decide +kernel)
def g227Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K227 := extendKnown K213 6 [(227,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V227 : Known true K227 := extend_ok (m:=227) V213 low227 (by decide +kernel)
def g63Y : Array (Bits × Bits) := #[(0x15bf4f49d15bf4,0x5894308405894),(0x1d00999f2bd009,0x140b819d2340b8),(0xa878df316a878,0xa1688c312a168),(0xd40702452d407,0x9007020509007),(0x1200f03485200f,0x10003034850003),(0x27822caec2782,0x27400428c2740),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
theorem g63G : graphValid g63 (boundsBefore K227) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low63 : Lower true (varsX 63) (graphGoal 63) 10 := lower_forest (g:=g63) (i:=0) (hints:=4146) (before_sound K227 V227) g63G g63T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K63 := extendKnown K227 10 [(63,[]),(126,[16,32,48,64,80,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V63 : Known true K63 := extend_ok (m:=63) V227 low63 (by decide +kernel)
def g95Y : Array (Bits × Bits) := #[(0xdd023892b7408,0x9d06180027418),(0x1ba9cde8f6ea73,0xa81c5e8f2a071),(0x21a070e488681,0x20a84084882a1),(0x1d681074475a04,0x156e3014055b8c),(0x6e41052a1b904,0x4211042a10844),(0x0,0x0),(0x7fc959001ff,0x40815000102),(0x0,0x0),(0x0,0x0)]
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
def K95 := extendKnown K63 10 [(95,[]),(125,[32,81,64,96]),(159,[118])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V95 : Known true K95 := extend_ok (m:=95) V63 low95 (by decide +kernel)
def g111Y : Array (Bits × Bits) := #[(0x624c498931262,0x4008010020040),(0x12c2584b09612c,0x12024048090120),(0xb99732e65ccb9,0xb81702e05c0b8),(0xc8d91b23646c8,0xc8d91b23646c8),(0x0,0x0),(0x19732e65ccb997,0x1702e05c0b817),(0x57caf95f2be57,0x7c0f81f03e07),(0x0,0x0),(0x0,0x0)]
def g111C : List ColumnInfo := [(1,0,110,0,7),(2,0,109,0,7),(32,0,79,0,7),(64,0,47,0,7),(0,4,42,65,6),(4,0,107,0,6)]
def g111A : List (List Nat) := [[],[16,50,101],[80,97,50],[96,81]]
def g111D8 (j : Nat) := if j=0 then 0x2c4581bf else 0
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
def g119Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
def K119 := extendKnown K111 9 [(119,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V119 : Known true K119 := extend_ok (m:=119) V111 low119 (by decide +kernel)
def g175Y : Array (Bits × Bits) := #[(0xfe70db82981fc,0x64308802994c8),(0xba0a2bc4c01,0x22b80a0341c45),(0x1eaf12c53603d,0x9a8b12c506935),(0x101809506ae203,0x14c009504ae298),(0x0,0x0),(0x1e112e4dd413c2,0x910260c800122),(0x0,0x0),(0x4d2d702bc00,0x10044053020200),(0x0,0x0)]
def g175C : List ColumnInfo := [(1,0,174,0,7),(2,0,173,0,7),(4,0,171,0,7),(8,0,167,0,7),(32,0,143,0,7),(128,0,47,0,7),(0,4,42,129,6),(0,8,133,34,6),(1,4,42,128,5),(2,8,133,32,5),(5,0,170,0,5),(9,0,166,0,5),(12,0,163,0,5),(32,8,133,2,5),(40,0,135,0,5),(128,4,42,1,5),(132,0,43,0,5),(3,0,172,0,4),(13,0,162,0,4),(14,0,161,0,4),(33,0,142,0,4),(34,0,133,0,4),(34,8,133,0,4),(42,0,133,0,4),(129,0,42,0,4),(129,4,42,0,4),(130,0,45,0,4),(133,0,42,0,4)]
def g175A : List (List Nat) := [[],[16,50,117]]
def g175D5 := limbs80 #[#[0x55140443cc5515150110,0x443cc5514154110e3965,0x5536154140e396455150,0x50550f1b80551535038e,0xb678523060333dcf62,0x50400]]
def g175D6 := limbs80 #[#[0x59110551105411050110,0x545405414050520d9110,0x59540585405514054d40,0x5514254d42d9540d8540,0xd8154d89505515050550,0xc7e1efb77afbf5de7f3b,0xaa8efe7bbd7eaef73f9d,0x2e92855112aa1b14203,0x36ca065941caa03d510,0x40daa81f50427ba80d75,0x7610aec245904db20596,0xb61316e6515d483ba8c7,0x4575622a8cd50954aa1d,0xb47715b6e0b3dc17db82,0x845543952a905d8a02b8,0x50005719eee2fd5c5f7b,0xd3c9c0c458270f854180,0x4f576b6da0c55d2a12c8,0x6bf53a5d0653218cc460,0xf377db5d6e97318bc1db,0x630604140703051619eb,0x11a22201c5c6c0a7a302,0x90ec23700c021b150da1,0x8601b0890100a7508bc8,0x602c05784218d0802270,0x15c88e0400b382102,0x6f014a08020200e68800,0x8020001341381000f108,0x381202788]]
def g175H6 := limbs80 #[#[0x4a902b54000004080,0x3359482d]]
def g175D7 := limbs80 #[#[0x90954549505094048110,0xfffefbf7f3efebdfbfbb,0xaa3594daaa6c36286a12,0x20ea10854042801653e6,0x876150a821d900ac81e4,0xeca856548aa2694d32a6,0x500ec19f6163b0b25520,0xa95854aa2a54132b2095,0x2b06950eca87254192b2,0x8611303f0d016002760d,0x518400e632cba2bc8e1d,0x1cf6c99b609685253c4c,0xe97a166492231846057b,0xe5c8962866ecb6ac8ac,0x46c440c20d1631a8e206,0x9228e1e913a52b080850,0xc2134284a98f1934125,0xe0240407134a333f80a1,0x23bbf08366798c87848,0x31bfa1085e2120299113,0x8083f444dba80881f809,0x129a7a04c07a3a919c04,0xd45332759307b06339e8,0x71491880ce7184a35c8,0xc0a48d3fc0088dcb18e7,0x559a635e36344bc08c7e,0x1de0c57811c74c]]
def g175H7 := limbs80 #[#[0xcc5800060400000210c8,0x220049034009d6446f40,0x11bf9ac2c311347c3a88,0x728c001308003920645c,0x24be6000808fb513d958,0x61c0000000a100228000,0x20c0000128008,0x91b9a0000207284fc789,0x590001600422320031]]
def g175D8 := limbs80 #[#[0xa814c29051048450bffb,0x938980554aa550a99550,0x6c70f1e65d51c436aa9f,0x220ca036c9e4c9104210,0x67900d00a9a060ea169,0xf88494f1c240e35097c8,0xec4444b86a04ef3e8024,0x17e680280bec88e003]]
def g175H8 := limbs80 #[#[0x1d8e6389a38b00131811,0xc6149e000b35b37190e4,0x9070ea6492200d9d9a6,0xda13080001d1478093a0,0x919345812240dc6401b,0xa252000475820c00e300,0x7800000042000000f,0x44728598c0021400,0x1cb0020594d0006552e]]
def g175D9 (j : Nat) := if j=0 then 0xa4188201bf else 0
def g175H9 := limbs80 #[#[0xd000d00242,0xc600880000000000,0x8e0000001abb00040,0x7800000669200000d000,0x6400000000,0xc1cc2800000000ea0000]]
def g175L : Nat → Packing
  | 5 => (7,4,5,0,0,6,0,g175D5)
  | 6 => (38,3,5,1048596,69,9,1047,g175D6)
  | 7 => (34,2,5,655368,67,10,1065,g175D7)
  | 8 => (11,1,5,131073,16,8,1049,g175D8)
  | 9 => (1,0,5,0,0,0,0,g175D9)
  | _ => emptyPacking
def g175I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 2 17 4 6 3 1 g175H6
  | 7 => lookupShort 12 71 6 9 6 1 g175H7
  | 8 => lookupShort 13 73 5 9 6 1 g175H8
  | 9 => lookupShort 4 71 1 7 4 1 g175H9
  | _ => fun _ => none
def g175 : Forest := ⟨175,9,fun i => g175Y[i]?.getD (0,0),g175C,g175A,g175L,g175I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P5_0 : block g175 5 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B5 : block g175 5 0 7=true := g175P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_0 : block g175 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_1 : block g175 6 1 4=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P6_5 : block g175 6 5 33=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B6 : block g175 6 0 38=true := (@block_merge g175 6 0 1 37 g175P6_0 (@block_merge g175 6 1 4 33 g175P6_1 g175P6_5))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_0 : block g175 7 0 6=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_6 : block g175 7 6 17=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P7_23 : block g175 7 23 11=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B7 : block g175 7 0 34=true := (@block_merge g175 7 0 6 28 g175P7_0 (@block_merge g175 7 6 17 11 g175P7_6 g175P7_23))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_0 : block g175 8 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P8_2 : block g175 8 2 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B8 : block g175 8 0 11=true := (@block_merge g175 8 0 2 9 g175P8_0 g175P8_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175P9_0 : block g175 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g175B9 : block g175 9 0 1=true := g175P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175T : checkedTables g175 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g175 0 0 0 = true)
  · exact (rfl : block g175 1 0 0 = true)
  · exact (rfl : block g175 2 0 0 = true)
  · exact (rfl : block g175 3 0 0 = true)
  · exact (rfl : block g175 4 0 0 = true)
  · exact g175B5
  · exact g175B6
  · exact g175B7
  · exact g175B8
  · exact g175B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g175G : graphValid g175 (boundsBefore K119) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low175 : Lower true (varsX 175) (graphGoal 175) 10 := lower_forest (g:=g175) (i:=0) (hints:=4146) (before_sound K119 V119) g175G g175T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K175 := extendKnown K119 10 [(175,[]),(187,[16,50,66,117]),(238,[96,81,64])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V175 : Known true K175 := extend_ok (m:=175) V119 low175 (by decide +kernel)
def g183Y : Array (Bits × Bits) := #[(0xc0c418188303,0x400008000),(0xd3179a62f34c5,0x43058860b10c1),(0x18921b12436248,0x18900b12016240),(0x0,0x0),(0x33454668a8cd1,0x32050640a0c81),(0x1f682bed057da0,0x1b402368046d00),(0x0,0x0),(0x120f8241f0483e,0xf8001f0003e),(0x0,0x0)]
def g183C : List ColumnInfo := [(1,0,182,0,8),(2,0,181,0,8),(32,0,151,0,8),(4,0,179,0,7),(16,0,167,0,7),(128,0,55,0,7),(20,0,163,0,5),(132,0,51,0,4),(144,0,39,0,4)]
def g183A : List (List Nat) := [[],[66]]
def g183D6 := limbs80 #[#[0xe5c5243e0374d5354932,0x5]]
def g183D7 := limbs80 #[#[0xf54d52bf59532fb54932,0x42a00ff58d52bfd8d52d,0xcb0187572c70186ae8a5,0x481c5cb15308c81c81b1,0x81c60d4c72c071]]
def g183H7 (j : Nat) := if j=0 then 0x3 else 0
def g183D8 := limbs80 #[#[0xa3946061a403faa5fd32,0x1e851c6501c]]
def g183H8 := limbs80 #[#[0x100000000c0028d00440,0x20000]]
def g183D9 (j : Nat) := if j=0 then 0x5431201bf else 0
def g183H9 (j : Nat) := if j=0 then 0x5000000c00f else 0
def g183L : Nat → Packing
  | 6 => (1,3,4,0,0,0,0,g183D6)
  | 7 => (5,2,4,0,0,8,0,g183D7)
  | 8 => (2,1,4,0,0,6,0,g183D8)
  | 9 => (1,0,4,0,0,0,0,g183D9)
  | _ => emptyPacking
def g183I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 2 0 0 g183H7
  | 8 => lookupShort 1 17 0 6 3 1 g183H8
  | 9 => lookupShort 1 11 0 4 1 1 g183H9
  | _ => fun _ => none
def g183 : Forest := ⟨183,9,fun i => g183Y[i]?.getD (0,0),g183C,g183A,g183L,g183I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P6_0 : block g183 6 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B6 : block g183 6 0 1=true := g183P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_0 : block g183 7 0 4=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P7_4 : block g183 7 4 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B7 : block g183 7 0 5=true := (@block_merge g183 7 0 4 1 g183P7_0 g183P7_4)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g183P8_0 : block g183 8 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g183B8 : block g183 8 0 2=true := g183P8_0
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
  · exact (rfl : block g183 4 0 0 = true)
  · exact (rfl : block g183 5 0 0 = true)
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
def K183 := extendKnown K175 10 [(183,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V183 : Known true K183 := extend_ok (m:=183) V175 low183 (by decide +kernel)
def g189Y : Array (Bits × Bits) := #[(0x40fb7698103ed,0x4322880010c),(0x0,0x0),(0x1810d726260435,0x1851c404061471),(0x80008b4da0002,0x83c8820da0f22),(0x15200a828d4802,0x5a20082096880),(0x1ec364975fb0d9,0x16c3449705b0d1),(0x0,0x0),(0x3fc484860ff12,0x80840600202),(0x0,0x0)]
def g189C : List ColumnInfo := [(0,8,149,32,8),(8,0,181,0,8),(1,0,188,0,7),(4,0,185,0,7),(16,0,173,0,7),(32,8,149,0,7),(128,0,61,0,7),(20,0,169,0,5),(5,0,184,0,4),(17,0,172,0,4),(132,0,57,0,4),(144,0,45,0,4)]
def g189A : List (List Nat) := [[],[66],[112],[112,66]]
def g189D5 := limbs80 #[#[0x5411054530441314c110,0x4417654d105455044131,0xe735ccd6f4b723ddc565,0xa994c28db28cb28f53b4,0xb9bbb1b2c2aea9a8ba9e,0xd4a13244480639d1c0c9,0x20410095a7467cc,0x3014040000]]
def g189D6 := limbs80 #[#[0x54510541104c5104c110,0xd8d105951058d1054d10,0xd8550585504c550d9510,0xdcdf6f76f7ebedde7f37,0x6d0a8952621fcfafd3bd,0x2624fb283aca18a8806e,0x93ec64eb194aa659b896,0xba8b6ca2cb28daa629b9,0xc2bab8eeaa2bb236c666,0xe6ca39b36e2c5b9b1ee2,0x96e7433b48ae703b9b2e,0x2590c723112044002b9d,0xad51a651c813a9a4bc53,0x17037c3c1cad86631170,0x80210138d3273258ec56,0x530201b6347083d60dd7,0x80803808cf02b58131,0xb01da0ea0ca0b01a4200,0xc584c840350690a0280,0x85f91800020200c04018,0x37821]]
def g189H6 := limbs80 #[#[0x4a0700008000c800a,0x60067000000000000410,0x440000360000e,0x90006890000c36011000,0xc500000014d082d]]
def g189D7 := limbs80 #[#[0xa541260fffefdbf54110,0x33650b28d8c2c6551298,0xf587a63d656b1b54c6c,0x24cfa65288e45415007b,0xc75224f107ab95a8c254,0x83c040862634ca1d45a2,0x56f40327601e180bd26d,0x9f20129d803bfb203300,0x8420f30898f2048eb203,0x481c3cc69327025b08e7,0x6de60af9]]
def g189H7 := limbs80 #[#[0x1c000060271040430860,0x8c000086f1c1283c343d,0x4518001149800000092c,0x4b8000015620003a948,0xa682c08018400441160,0x800008c0000007cb4680,0x93dde8a0612400500079,0x5a9b75a7125a48c,0x1ab00d0c0000]]
def g189D8 := limbs80 #[#[0x479aa407f4c7faa1fd10,0x38d1a4cc2a8d145a8315,0x3b4655]]
def g189H8 := limbs80 #[#[0x149,0x78000000000000000000,0x12b,0x1740204021803390800,0x90010230,0x22c0000008800000000,0x31e84,0x20f621444,0x158012534480320,0x12c80000000003c400]]
def g189D9 (j : Nat) := if j=0 then 0x1643251bf else 0
def g189H9 := limbs80 #[#[0xa00000022024000030,0x2103c0]]
def g189L : Nat → Packing
  | 5 => (11,4,4,524294,51,7,1027,g189D5)
  | 6 => (30,3,4,851980,68,9,1041,g189D6)
  | 7 => (15,2,4,262146,33,9,1046,g189D7)
  | 8 => (3,1,4,0,0,7,0,g189D8)
  | 9 => (1,0,4,0,0,0,0,g189D9)
  | _ => emptyPacking
def g189I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 4 53 1 8 4 2 g189H6
  | 7 => lookupShort 11 71 5 9 5 2 g189H7
  | 8 => lookupShort 6 97 3 8 4 2 g189H8
  | 9 => lookupShort 1 17 0 6 2 2 g189H9
  | _ => fun _ => none
def g189 : Forest := ⟨189,9,fun i => g189Y[i]?.getD (0,0),g189C,g189A,g189L,g189I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P5_0 : block g189 5 0 11=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B5 : block g189 5 0 11=true := g189P5_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P6_0 : block g189 6 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P6_3 : block g189 6 3 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B6 : block g189 6 0 30=true := (@block_merge g189 6 0 3 27 g189P6_0 g189P6_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P7_0 : block g189 7 0 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P7_9 : block g189 7 9 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B7 : block g189 7 0 15=true := (@block_merge g189 7 0 9 6 g189P7_0 g189P7_9)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g189P8_0 : block g189 8 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g189B8 : block g189 8 0 3=true := g189P8_0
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
theorem g189G : graphValid g189 (boundsBefore K183) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low189 : Lower true (varsX 189) (graphGoal 189) 10 := lower_forest (g:=g189) (i:=0) (hints:=20482) (before_sound K183 V183) g189G g189T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K189 := extendKnown K183 10 [(189,[]),(207,[96,65,32,33,81]),(237,[100]),(249,[66,98])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V189 : Known true K189 := extend_ok (m:=189) V183 low189 (by decide +kernel)
def g190Y : Array (Bits × Bits) := #[(0x0,0x0),(0x3dc38ab87b871,0x19c1088833821),(0xf3b841d1e7708,0xf28141d1e5028),(0x4218ef148431d,0x421ec614843d8),(0x15574244aaae84,0x57424080ae84),(0xaee035655dc06,0xa420316148406),(0x0,0x0),(0x1800f528f001ea,0x1000a820600150),(0x0,0x0)]
def g190C : List ColumnInfo := [(8,0,182,0,8),(2,0,188,0,7),(4,0,186,0,7),(16,0,174,0,7),(32,0,158,0,7),(0,4,42,144,6),(0,8,148,34,6),(0,16,42,132,6),(128,0,62,0,6),(2,8,148,32,5),(4,16,42,128,5),(20,0,170,0,5),(32,8,148,2,5),(128,4,42,16,5),(128,16,42,4,5),(34,0,148,0,4),(34,8,148,0,4),(132,0,42,0,4),(132,16,42,0,4)]
def g190A : List (List Nat) := [[],[66],[81],[81,66]]
def g190D5 := limbs80 #[#[0xd8b5150333dcf6254540,0x1832edd370595408ed87,0x1004003]]
def g190D6 := limbs80 #[#[0x5954054540541404c540,0x5835155150d8940d4540,0xeeef73b7dbbbf5de7f3b,0x6211ba1855082eb59543,0xd136286b842dcd26c493,0xee9df70c7b865dc18ae,0x3a33ad251e98940e8900,0xa25103047008514bc742,0x83800260e05187e3e2c0,0x368534132100803a420c,0xc0402014f211c0aac2]]
def g190H6 (j : Nat) := if j=0 then 0xa01c0 else 0
def g190D7 := limbs80 #[#[0xfbbb7d47505455050110,0x46a923b11fffefbdfdbb,0x15b202b151b1b2b146a9,0x29aa28aa2aa924b29ca8,0x9ea89e9894b054b245b2,0x83400fb22eb22eaa2fa8,0xb4184aa479f8d04d1c0b,0xd2e5af760a349e330173,0x90e1440ec70700d21b7,0x40c8110f480c14a858a0,0x4a8c88b08863c5c98464,0x8967a486013e602879ca,0x9f904570829b5e0a1fec,0xd1073f044ae019f3d030,0x97e5d127700cf9e818fd,0x81cad271be6c8b3d9b22,0x2c229e109d01]]
def g190H7 := limbs80 #[#[0xce0200002a00304c23,0x1d98a00000001930e00,0x15845416901b08065699,0x10d31]]
def g190D8 := limbs80 #[#[0xa63d42a8540a2054bffb,0x1fd99490cac5c03a8d51,0x4429084288e9018cd826,0xb803bd99060d22c70081,0x9b019f5014003a6d9041,0x1a6a070eda133f]]
def g190H8 := limbs80 #[#[0x60087e052012b410020,0x332985006c4014b00003,0x22401b0a15061193004,0x981210018bc563a8e004,0xc88001a0603d3801c]]
def g190D9 (j : Nat) := if j=0 then 0x41882017f else 0
def g190H9 := limbs80 #[#[0x1cc000000330000020,0x3700d2000009e0228,0x8c062,0x83880720000028000670,0x21000220001]]
def g190L : Nat → Packing
  | 5 => (3,4,5,0,0,4,0,g190D5)
  | 6 => (14,3,5,589832,67,8,1039,g190D6)
  | 7 => (21,2,5,524294,51,9,1056,g190D7)
  | 8 => (8,1,5,131073,16,8,1043,g190D8)
  | 9 => (1,0,5,0,0,0,0,g190D9)
  | _ => emptyPacking
def g190I : Nat → Nat → Option (Nat × Nat)
  | 6 => lookupShort 1 5 0 4 2 0 g190H6
  | 7 => lookupShort 5 29 5 8 4 2 g190H7
  | 8 => lookupShort 7 41 4 9 5 2 g190H8
  | 9 => lookupShort 3 59 2 7 3 2 g190H9
  | _ => fun _ => none
def g190 : Forest := ⟨190,9,fun i => g190Y[i]?.getD (0,0),g190C,g190A,g190L,g190I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g190P5_0 : block g190 5 0 3=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g190B5 : block g190 5 0 3=true := g190P5_0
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
theorem g190G : graphValid g190 (boundsBefore K189) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low190 : Lower true (varsX 190) (graphGoal 190) 10 := lower_forest (g:=g190) (i:=0) (hints:=269620272) (before_sound K189 V189) g190G g190T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K190 := extendKnown K189 10 [(190,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V190 : Known true K190 := extend_ok (m:=190) V189 low190 (by decide +kernel)
def g215Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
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
theorem g215G : graphValid g215 (boundsBefore K190) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low215 : Lower true (varsX 215) (graphGoal 215) 11 := lower_forest (g:=g215) (i:=0) (hints:=98) (before_sound K190 V190) g215G g215T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K215 := extendKnown K190 11 [(245,[32,81,64,49,96])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V215 : Known true K215 := extend_ok (m:=215) V190 low215 (by decide +kernel)
def g231Y : Array (Bits × Bits) := #[(0x11fe1240011f,0x202410400202),(0xee24e6d00ee2,0x1602462d01602),(0x3004ba37c3004,0x142c3a334142c),(0x0,0x0),(0x0,0x0),(0xc0792dc3cc079,0x140fd28c2d40fd),(0x1008300d8f0083,0x140d100c0940d1),(0x1ff0052823ff00,0xa90000002a900),(0x0,0x0)]
def g231C : List ColumnInfo := [(2,0,229,0,8),(32,0,199,0,8),(1,0,230,0,7),(34,0,197,0,7),(64,0,167,0,7),(4,0,227,0,6),(128,0,103,0,6),(3,0,228,0,5),(5,0,226,0,5),(6,0,225,0,5),(33,0,198,0,5),(65,0,166,0,5),(66,0,165,0,5),(68,0,163,0,5),(96,0,135,0,5),(130,0,101,0,5),(160,0,71,0,5),(35,0,196,0,4),(69,0,162,0,4),(98,0,133,0,4),(129,0,102,0,4),(192,0,39,0,4)]
def g231A : List (List Nat) := [[],[96,81]]
def g231D4 := limbs80 #[#[0xa0221393985954350110,0x7550d40442b232f32a86,0x89caac8a1aa088760e49,0x822171194a154354110b,0x750d50442b2728c3a86a,0x81c6564cb0c05646528,0x5282000014a094a]]
def g231D5 := limbs80 #[#[0x50110551404414350110,0x44265501105d54044165,0x995434417050d1059543,0x54110549504414354110,0x44164541105895044154,0xdd95244176549105d150,0x551105d9544416455110,0x4437359510dd95444265,0x5db5244265c811059720,0xb727c9e6759b576d5110,0xe3778dd364be2f4bb2e5,0xa212ba83e4f63d4f33c4,0x3d90c158fc1d51c155aa,0x285cb286332822b2806c,0x390cc210dc208fc189d3,0xa209c2ae0b1257c10c6c,0x2a1ec2a22ba222b2222a,0x2b1cb229543a14c3a1f4,0x2383c1b87c0391c1349c,0x2994ba983c1dc6c03c1c,0x2c0ac21cec01c3c394fc,0x1c45c1447c0448c0498b,0x2c2503c1e06c04c3c,0x2b12c803416090381406,0xac5026114803b1b8cc5e,0x2f0f83bf1e8e36db2d76,0xa6c359a6512792f93c7e,0x3eaf4799c8e270379b8d,0x80660a042e0909848254,0x19082800a5400c0168,0xc050159080000000,0x116a0801a4480a020000],#[0x908001d08026108bc8ae,0xb0800065840000000002,0x1010000000000000000e]]
def g231H5 := limbs80 #[#[0x800000034cd,0x980000,0x1d0003800000,0x2500000000008001b00,0xc6c000]]
def g231D6 := limbs80 #[#[0x549105411050d1050110,0x59510591105891055110,0xd5110d4910c811099510,0x54140595205492054120,0xeeb3b591505495059540,0x76b9dbedeeeefd7dbe5e,0xfafd3ddedf6793bdddee,0x9a2a4972860fe7ebf3f8,0x25aa421aea07aa801aea,0x25ea825aa82928625ea4,0xb92e011ae0a1ee031ee8,0xf52a4c1ae080ee671ae0,0xbcca9baca906e504aa8,0x2bac42baa42bcca0baca,0x3bae82bac82baa82bae4,0xa26ec322ec3aac43bee0,0x19aca126ea53aca522ec,0x482c84bae049aec19cca,0xb26ec422ec464ca462ca,0x726ea63aca622ecb62ca,0x822e4826e879ee6726e4,0xf46e0eb6e0db2a4c22e8,0x26ee112ee1136e508aa8,0xb1784b1002d0640016e5,0x2358c32c4a42608b1dc6,0xd5fd6b565414a51a414f,0xb819f2781d26f9b06858,0xa367c9a65a94a438ba1,0xcc5305bf6efb7ac8ac6a,0x4e1f76d9355d0f37ca31,0xffcbe5f5fcaef3aee879,0x88490943c50981f844bf],#[0xc30202708b4b98418000,0x290c142e0b823d1e0e1,0x126a8e1104c453d0b130,0x88047d80800ef911df1,0x7811a0100110093b0860,0xeb1bf40491238457e808,0xb16d60226d60222904cc,0x8c911c4925245612499e,0xc4436e188b611c443348,0x2e45a3e430f8c5d18639,0x93ab14ad0a0f219b2200,0x53e429ac50c231b1d798,0xa826c8ac840239100564,0x6821b23a858ad910d685,0x303b412d86981da0ad05,0x1b419a0d]]
def g231H6 := limbs80 #[#[0xa200220000010a5512,0x38000000000,0x9a5800000040f0a00000,0x75d08a98,0x90005822e0,0x356000029c0,0x153c3a7f3000d180,0x628000000,0x4300001474f002ac00,0xc5800c2000000000,0x12c12000011a00518,0x463f2a002a8000000d08,0x400080a40052800009d5,0x10c000021a0000001039,0x21200ce6480126005500,0x66f32000004400000100,0x354000000001ce00]]
def g231D7 := limbs80 #[#[0xc8252549505012044052,0xcfbf5dfdbbfbebdd4b50,0xd50175005f201fffefdf,0x84f526058405600550c5,0xd5061541858863521854,0x29540a26518594616418,0x5032595d952725949952,0xb6244d49115242594e5,0x8a115282d91135444551,0x2582496562d814964825,0x5a59129544a58929524,0xc490c42205000ad81696,0x4dc32cba284901fc6d16,0x5715794b4fd32499103d,0x5e4761cb6ddab679915f,0x657926358a21682dfe7c,0x1003862980961a367f9a,0x857475a152a42b086a61,0x15c03bcc23442c78c12,0xd608b7022d608179c4a5,0xa7014f9a04a9c054e02a,0xe05b96184d7cd0254e02,0xe810f9028022010010ed,0x3002201000afe00a0087,0xa0110088040044023f00,0x1da456ca488045a81401,0xd62876914f6c881e9]]
def g231H7 := limbs80 #[#[0x5529f66001000d44a3,0x13099003cc00c880000,0x9c00000000000428,0x46d3abd006080000000,0xbf4001080044a4000000,0x21e20480000d7e54005,0x6940,0x0,0x2f8000000000018100,0x1a4,0x879700000000049e1400,0xda000000000002,0xe68,0x3060008e000000000000,0x190000001b7836505ca,0x17000960027800000000,0x3280,0x94,0x9f0000074000000063ce,0x54e5a00000000001,0x0,0x22000001c8,0x1c81580000bbd,0x6000003e6d0e00003300,0x80000000000000000021,0x27,0x30e008d0016a0000,0x914980000c68000600,0xad0000000]]
def g231D8 := limbs80 #[#[0xea1542a0720a40443ffd,0x72b1d1100ea594aa9452,0x34248682184756956493,0x84028021981445001c8,0xc0280238807002bc00c0,0x10]]
def g231H8 := limbs80 #[#[0xec71400008c20411a4,0x359920a08009bed01410,0x9b14222b000000005d7c,0x3438018900750ae9d001,0x52500000005032c00a14,0x932831c000000001299,0x525a413801b8c80e2300,0x61dce004f148c4a5a2a3,0xfb840188118030197cb,0xc1800a284cc5114c00,0x18f00c4420]]
def g231D9 (j : Nat) := if j=0 then 0x2082013f else 0
def g231H9 := limbs80 #[#[0x8c00000a0075a0038,0x414e4920,0x88001d03420180000,0x0,0x1280000000052]]
def g231L : Nat → Packing
  | 4 => (7,5,5,0,0,6,0,g231D4)
  | 5 => (45,4,5,1179673,85,9,1040,g231D5)
  | 6 => (63,3,5,1572883,85,10,1059,g231D6)
  | 7 => (40,2,5,720906,68,10,1048,g231D7)
  | 8 => (10,1,5,131073,16,8,1035,g231D8)
  | 9 => (1,0,5,0,0,0,0,g231D9)
  | _ => emptyPacking
def g231I : Nat → Nat → Option (Nat × Nat)
  | 5 => lookupShort 2 59 1 6 3 1 g231H5
  | 6 => lookupShort 14 149 2 9 6 1 g231H6
  | 7 => lookupShort 18 271 2 9 6 1 g231H7
  | 8 => lookupShort 15 83 6 9 6 1 g231H8
  | 9 => lookupShort 3 59 2 7 4 1 g231H9
  | _ => fun _ => none
def g231 : Forest := ⟨231,9,fun i => g231Y[i]?.getD (0,0),g231C,g231A,g231L,g231I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P4_0 : block g231 4 0 7=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B4 : block g231 4 0 7=true := g231P4_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P5_0 : block g231 5 0 2=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P5_2 : block g231 5 2 43=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B5 : block g231 5 0 45=true := (@block_merge g231 5 0 2 43 g231P5_0 g231P5_2)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_0 : block g231 6 0 1=true := by
  apply cellsBlock (ar:=5) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_1 : block g231 6 1 19=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P6_20 : block g231 6 20 43=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B6 : block g231 6 0 63=true := (@block_merge g231 6 0 1 62 g231P6_0 (@block_merge g231 6 1 19 43 g231P6_1 g231P6_20))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_0 : block g231 7 0 7=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_7 : block g231 7 7 27=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P7_34 : block g231 7 34 6=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B7 : block g231 7 0 40=true := (@block_merge g231 7 0 7 33 g231P7_0 (@block_merge g231 7 7 27 6 g231P7_7 g231P7_34))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P8_0 : block g231 8 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P8_1 : block g231 8 1 9=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B8 : block g231 8 0 10=true := (@block_merge g231 8 0 1 9 g231P8_0 g231P8_1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231P9_0 : block g231 9 0 1=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g231B9 : block g231 9 0 1=true := g231P9_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231T : checkedTables g231 9 := by
  intro k hk
  interval_cases k
  · exact (rfl : block g231 0 0 0 = true)
  · exact (rfl : block g231 1 0 0 = true)
  · exact (rfl : block g231 2 0 0 = true)
  · exact (rfl : block g231 3 0 0 = true)
  · exact g231B4
  · exact g231B5
  · exact g231B6
  · exact g231B7
  · exact g231B8
  · exact g231B9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g231G : graphValid g231 (boundsBefore K215) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low231 : Lower true (varsX 231) (graphGoal 231) 10 := lower_forest (g:=g231) (i:=0) (hints:=82) (before_sound K215 V215) g231G g231T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K231 := extendKnown K215 10 [(231,[]),(243,[66,50])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V231 : Known true K231 := extend_ok (m:=231) V215 low231 (by decide +kernel)
def g235Y : Array (Bits × Bits) := #[(0x135e26bc4d789a,0x1306260c4c1898),(0xd241a48349069,0x4040808101020),(0x0,0x0),(0x59acb35966b2c,0x39ac7358e6b1c),(0x0,0x0),(0xe581cb039607,0x6100c2018403),(0x10eb61d6c3ad87,0xe901d203a407),(0xa11d423a84750,0x810d021a04340),(0x0,0x0)]
def g235C : List ColumnInfo := [(1,0,234,0,7),(2,0,233,0,7),(32,0,203,0,7),(64,0,171,0,7),(0,8,193,34,6),(8,0,227,0,6)]
def g235A : List (List Nat) := [[],[96,81]]
def g235D7 := limbs80 #[#[0x9156e2a45d03dca5ed52,0x4b8a]]
def g235D8 (j : Nat) := if j=0 then 0x2c6111bf else 0
def g235H8 (j : Nat) := if j=0 then 0x1c else 0
def g235L : Nat → Packing
  | 7 => (2,1,3,0,0,5,0,g235D7)
  | 8 => (1,0,3,0,0,0,0,g235D8)
  | _ => emptyPacking
def g235I : Nat → Nat → Option (Nat × Nat)
  | 8 => lookupShort 1 2 0 3 1 0 g235H8
  | _ => fun _ => none
def g235 : Forest := ⟨235,8,fun i => g235Y[i]?.getD (0,0),g235C,g235A,g235L,g235I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g235P7_0 : block g235 7 0 2=true := by
  apply cellsBlock (ar:=6) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g235B7 : block g235 7 0 2=true := g235P7_0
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
  · exact (rfl : block g235 5 0 0 = true)
  · exact (rfl : block g235 6 0 0 = true)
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
def g127Y : Array (Bits × Bits) := #[(0x120e4241c84839,0xc4001880031),(0x1cac53958a72b1,0x18a843150862a1),(0xe4129c8253904,0xec029d8053b00),(0xc369186d230da,0x456108ac21158),(0x11511e2a23c544,0x1031160622c0c4),(0x291ec523d8a47,0x201ac40358806),(0x10aa42154842a,0x102802050040a),(0x0,0x0),(0x0,0x0)]
def g127C : List ColumnInfo := [(1,0,126,0,10),(2,0,125,0,10),(32,0,95,0,10),(64,0,63,0,10),(0,8,85,34,9),(4,0,123,0,9),(8,0,119,0,9),(16,0,111,0,9),(0,4,42,81,7),(36,0,91,0,7)]
def g127A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g127D9 := limbs80 #[#[0x31f003af21aa5d750d52,0x897c56c331c9897531c3,0x9]]
def g127D10 := limbs80 #[#[0xff50bde43f750f7d52,0x721ac24269184c8ed497,0xc27220e68ce1218e48c2,0x2da878]]
def g127H10 (j : Nat) := if j=0 then 0x18 else 0
def g127D11 (j : Nat) := if j=0 then 0xaec8640247f else 0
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
theorem g127G : graphValid g127 (boundsBefore K235) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low127 : Lower true (varsX 127) (graphGoal 127) 12 := lower_forest (g:=g127) (i:=0) (hints:=4146) (before_sound K235 V235) g127G g127T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K127 := extendKnown K235 12 [(127,[])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V127 : Known true K127 := extend_ok (m:=127) V235 low127 (by decide +kernel)
def g191Y : Array (Bits × Bits) := #[(0x3482466337e,0x1400420113a),(0x44f0c1b84f9f,0x40d040a80f0f),(0x4188319c18ce6,0x4088119c084c4),(0x99f041e01f0f9,0x99f040c01f0f0),(0x11e007e001ff01,0x10c006e0016a01),(0x1e0007fffe0000,0x160003b3540000),(0x0,0x0),(0x1ffff800000000,0x9362800000000),(0x0,0x0)]
def g191C : List ColumnInfo := [(1,0,190,0,10),(2,0,189,0,10),(4,0,187,0,10),(8,0,183,0,10),(16,0,175,0,10),(32,0,159,0,10),(128,0,63,0,10),(0,8,149,34,9),(2,8,149,32,8),(9,0,182,0,8),(10,0,181,0,8),(32,8,149,2,8),(40,0,151,0,8),(0,2,21,168,7),(0,4,42,145,7),(0,16,42,133,7),(3,0,188,0,7),(5,0,186,0,7),(6,0,185,0,7),(12,0,179,0,7),(17,0,174,0,7),(18,0,173,0,7),(20,0,171,0,7),(24,0,167,0,7),(33,0,158,0,7),(34,0,149,0,7),(34,8,149,0,7),(36,0,155,0,7),(42,0,149,0,7),(48,0,143,0,7),(130,0,61,0,7),(132,0,59,0,7),(136,0,55,0,7),(144,0,47,0,7),(1,4,42,144,6),(1,16,42,132,6),(4,16,42,129,6),(8,2,21,160,6),(16,4,42,129,6),(32,2,21,136,6),(128,2,21,40,6),(128,4,42,17,6),(128,8,21,34,6),(128,16,42,5,6),(129,0,62,0,6),(160,0,31,0,6),(3,8,148,32,5),(5,16,42,128,5),(11,0,180,0,5),(13,0,178,0,5),(17,4,42,128,5),(21,0,170,0,5),(22,0,169,0,5),(28,0,163,0,5),(40,2,21,128,5),(41,0,150,0,5),(44,0,147,0,5),(129,4,42,16,5),(129,16,42,4,5),(132,16,42,1,5),(136,2,21,32,5),(144,4,42,1,5),(148,0,43,0,5),(160,2,21,8,5),(29,0,162,0,4),(30,0,161,0,4),(35,0,148,0,4),(35,8,148,0,4),(37,0,154,0,4),(38,8,145,0,4),(43,0,148,0,4),(46,0,145,0,4),(50,8,133,0,4),(52,0,139,0,4),(133,0,42,0,4),(133,16,42,0,4),(134,0,57,0,4),(145,4,42,0,4),(149,0,42,0,4),(162,0,21,0,4),(162,8,21,0,4),(168,2,21,0,4)]
def g191A : List (List Nat) := [[],[66]]
def g191D6 := limbs80 #[#[0x7f88595425855150120,0x2c056004cd]]
def g191D7 := limbs80 #[#[0x589425411058b8050910,0x50951581105894254510,0xe0951581106095158110,0xe4142585105977258110,0x58931501205977258510,0x509515012058d4250120,0x58951501205855150120,0x54d62501205096150120,0x5db83545205096154520,0x54d42581205093158120,0x58951581205095158120,0x61562581206055158120,0x65d6558d205898158120,0x65d6558d42213825d920,0x60b7158150e518258150,0x6496558d50e0b7158150,0xdcd6250951e416558d50,0x64965585516416558551,0x6b36b27a676438154960,0xd1dcbac9ec6bbbab9db9,0xaade2db4db2d96d8ed1e,0x9fa2f9cf99f23f1eebae,0xea6546fe8fcafb8faafa,0xfe4cb82c80259521cb18,0xe9116f26ad9652acb19c,0x4a05acae1995683d2320,0x213acb22162907d03ec6,0x4aaca1e164045d037359,0xc2c84dd640aab28b5594,0x2c86e9652eab299b508c,0xc4b61644b0b21f8594ec,0x89c585630b22955956ca],#[0xf4965768b2a05e857c2c,0x4160009d2464e8a292ca,0x4cc2f4a120873160440b,0xd76565404b114400ec37,0x63b886107c9d56f1a961,0xeedb62beab6a1a0a6495,0xf9ae1f71d7742cc725c2,0x66810280a802e0b60c12,0xe410d0430680fc129,0x2e10608c032680f30038,0x84760466980266b6280a,0x80ec07a65986943c834,0xb008e6a81162ec081076,0xc8135c2c0f6e1b61413,0xa386bc1521320a23fa08,0x980b8178240b20882584,0x85bc09c084a485381380,0xe43ac12c0126846c448,0xbc188236b1805763dc6d,0x201beb8454c08015d590,0x98adc0ee10a9c09720c3,0x8d5c209bf158c7a10e3f,0xa6cbb842002feb206785,0x1321e4c896b91200017,0xe19b1f698823c9364aff,0x46f0ec99128200dc306d,0x181983ed3159087f2066,0x83dcd07de1d93243860a,0x16c621800af83acb1590,0x165622cac4af24]]
def g191H7 (j : Nat) := if j=0 then 0x4 else 0
set_option maxRecDepth 16000 in
def g191D8 := limbs80 #[#[0x50910615424416250910,0x4412154110e014244186,0x58550441525411050950,0x54110595504416254110,0x44162545105095144186,0x48560441655491059551,0x58110545604414258110,0x44165581105896044152,0xe0960443725811060960,0x58510549614414258510,0x44372585105c96144165,0xe09764418758910e0961,0x4c5205093148165dc910,0x48131501205d93148162,0x54940481515012050940,0x50120589404816150120,0x4815350920dd14148163,0x50951481645092058d42,0x54520589514816154520,0x48383545205d95148165,0x5d953481655492058d52,0x581204c5604838155120,0x48152581205456048142,0x59560481625812054d60,0x58120605604817458120,0x4837458120dc56048185,0x549614814258520e0960,0x58520595614816358520,0x481645892054d6248185,0xdd1634817458d2059563,0x5952061d654818759120,0x4855250521e097648287],#[0x55161485525852158941,0x58521595614856358521,0x4855458921e016148774,0x58b7048561dc12159162,0x5093061b7548586dc121,0x4c56250931619424c162,0x59162509535894260162,0x595425956350b8058942,0x50a875954261d6550981,0x58b7050b815d542e0565,0xdc5425977050963dc142,0x54186485505852154162,0x58d42541625095061d21,0x50950e05425418750950,0x54176549505895254387,0x54960541425815048560,0x58150595605416258150,0x54181581505c96054171,0xdc960543715815060960,0x58550e09605438158150,0x54171585505956154142,0xe0961543725855061d61,0x5895061d625438758550,0x5416558d50e1d6254381,0x58d72543805955060965,0x5d9505d972541655c950,0x543805d9506097654181,0x59542545625095158f72,0x58551e01425477350951,0x54780585515956154542,0xe0162547735895160162,0x59551609655458059551],#[0x5495458952e057654781,0xdd1635496558d52e0562,0xdc152e057654b8159552,0x58180dc55258b7154963,0x58942581424c56058921,0x54560509515828750960,0x58171545605955158162,0x5955258372545605c951,0x589605d5625838154960,0x58375595606096558372,0x59571581625c560e0165,0x5c9605cd72581725c560,0x58582dd560a0f7158384,0xe0142585755096159542,0x54961e01525856554961,0x58582595616016558784,0xe0970587815c161e0565,0x5d561e0172585635c961,0x58982dc16154b7058781,0x6016558d81dd562e0970,0x59563e016558d8259563,0xf9bf2fe3fc7e8f71bf82,0xbf4fe9bcfe9fb3ee7bce,0x67acbd7eafb5eebbd6fa,0xedfdbeb7b6eedd5b7b3f,0xd5f6bdd7aaefddebbb76,0x6bcbf8feff5fdbf97eef,0xd3fa7b4ee7dcf79df37e,0xdaf75debad6fad757eab,0x5f7f6fbdf5bdb79eded7,0x9d737e6bcaf8ff1ee3bc,0xf6aebfd7b9ff3ee7bcef],#[0x9f2fe5bc9f8befddf7b9,0x53e7fcf79df39e6fcd79,0xeebdc7b6f6becfd5faaf,0xbec7caf93efbdefbcf77,0x5feafc5f7beefdcfb7f6,0x6507d6a9027fcff5fe7f,0x2b288e35883e12ec1365,0xc15d83612ea291d7213b,0x7a0aea3515631c8ab18d,0xa4bc66325e2b19280e50,0x76259cbb12a0e5495032,0x4aa13a0e5895032c4b3b,0x475890db30c53796429d,0xf2baca785d963abcb21d,0x87d1f743e8eba1f17658,0x753e8eba9f17e50f9b70,0x8bb17425d4fcbf2a7d1f,0x8be593a22e8994d65358,0x4c0728a207925080baa6,0x4fec1658884b2c32a211,0x928184b2c394659febac,0x6cb65d4e425202cb3a53,0xe9551522ac6bc0394cc1,0x622ae8b1596556bab22a,0xb4911745d82baacc5dd1,0x647288b237b458f597ac,0x9bab3c45d59d92c8d111,0x40596c81720d70175698,0x7e9f255d0165afa4b256,0x40e979404dcaa0213e57,0x62063cca82a5e481f72a,0x9bb034c5d818f7280db1],#[0x1e65819d70c0ce986069,0x45d72a147b950a3dcb03,0x424699610c8b10866588,0x821334cb095b5944b22c,0x5ba89ca5d44cd7282793,0x926545a52ca2c6b95139,0x612f20176f851443ca0a,0xa39696519c2b18c25e40,0x620312ca8e91654724ac,0x4cb018a6540de2c606f5,0xae40085720037d64001,0x81430c40a5852086bb07,0x44dc9422406ca8f83660,0x6328e4a11422e4c9b928,0x4b292f258c9792a64b89,0xe4588ef22c47389652ae,0xeb22c4836d653b45c99d,0xa7d91833ec8a99f64594,0x654046caa2e459517230,0xdca11e4648fe52ca8929,0xda594c0732a56af852b1,0xd162e868ef833177c197,0xc68b3763458bb1a2cdd0,0x6547c0b1a30ee50cc3b2,0x6baa4c6dd12232e89161,0xc65953877286f81652d8,0x36332e9b81924d8cb2a7,0xca23b945157ba1c46a5d,0x955310caa98c65948672,0x8b13e8ae418efac8c441,0x4a58a1adacb056d657dc,0x20f72b08eb8584b6b2c2],#[0xcfd6d657ec8b13f5b596,0x9480c9c140645ca00d32,0x3ca429ae5a0edacb066b,0xdb64606dacb136d65854,0xcedf25036d9281b7c8c0,0xb1817957507cbba5a595,0x978f14c847c35963ad2c,0xacac805e5636d723160d,0xdf591d81b2ef21595790,0xec5320f42b9078aab2bb,0xb2533907c3dc83e1ce45,0x949115c8488365e482b2,0x3c34c555965c5321261b,0x55e4a52ab2528a386996,0x71d70b387b909574c14b,0x9364b909b1bcacd4ce16,0x65bc31cadab7e16d4772,0x5c8ddace0ef9af077569,0x31e171e1eeb8e3b94c8b,0x1bac5802990c006cadc,0x17e0d97c008cb6031597,0x90c130cae1186470adf2,0x6bae533597295f09926b,0xdbdd714d3258ae582c55,0x7e4acabc5591c435c861,0xab6e1655b07cab010e55,0x645c92b2ad5a5955d76e,0xeb23203e418646eabb7d,0xda64a8ed321476965a2b,0x82fac93d3f739e59b9d0,0x74e3d96a059c3502c61a,0x90aa59c253465929966e],#[0x6b2edb558f5c8b215675,0xb161735aac79e0f95dc8,0x66d723a0c565d262b2e8,0x1aa5795d36bc26c3558f,0x657012c86d1964b54cb2,0xccbb4df591989720e319,0xce59ac9720d71a97698,0xd16ac5680d906e18cb36,0x15b2164b307cb5a29596,0x94aeabc85755642b8432,0xcaee83642c6af295d55,0xb5e0b7dab05be0f90de1,0x85ab05c35795df2dc96f,0x9c0d584e02dc8701664b,0x94e22cc87116e5381af0,0xb282f558817b2840e59,0x706181b83080d477605e,0x47b284229f920ad0b204,0xa27a16510edc108f6608,0x9517d0b28be859457430,0x1bb05ef5942fa2c4169d,0x765849baac4499d640ca,0xa742ca51c16526eab113,0x277a16439eaa11cf554c,0x6541d0b21df5508efb30,0xb21ef554ce9fb0a83a1,0xa7e450b47227fa1913fd,0xc1272447956422e6b210,0x863b5652fe6b217f4508,0x654649c919efe44cb2ac,0xac89b73590b137229595,0x24e48df2ac897b79136d],#[0x2b42c509478286a2c143,0x5799562b63fc8be5c596,0x65bdb8b2dce558ae73ac,0xaa9dbcb5d71ae2cb7d71,0x9be4706e7237f7191bfc,0xa127254bbf919f49c932,0x1a09b91ce3fca549fe4a,0x94d437c969dc65342e32,0xec8584d5d5b66aead46f,0x2d807e00f8000f953dd3,0xe01e206a816404d80f40,0x83380b9029c09c822607,0x4ae121043610303b40df,0x7c18b85ce16c855413d8,0x1f1079a1d387101b006,0x25008e822b887c212881,0x9a8a4028589e826b096e,0xc0bb62da8b282b88aa22,0xce632f8ca03170c2a2f,0xe1637b0dd63660d50344,0x663d28f063b20e723910,0x4426907040e8ffc3ed8f,0x472918e45e115e44610c,0xcd92f84ac12724921202,0x3941c4fa93ca4e513744,0x958054e94ee52a146e51,0x682591161257695ac565,0x685d497005b816ca5ad1,0x861a983c60997ce5e697,0x663195264a18fe635189,0xbe1ad26a59a6668599ee,0xf9c9670d9bbc6dc9b346],#[0x9e607869dca7621d3c73,0x5e80c1fd87dc1f1c7af,0xe486da186852a0fa82c2,0x68c122da8ac227a88621,0x953a4e6927242a8f5237,0xc226d89ab266a97da58e,0x3a81c9fa27aa9d9a73a9,0x296ea4ba906a352894a1,0xa82a94aa18a81a9f4a69,0xf6af5ab74aca2ae4aaaa,0xeb40ace6b26ac7eb0fab,0xbb22e80b942ddab6dad6,0x22b046bf92fa2bd82f1a,0x7b17ac51b0fac35b0a0c,0xb2caca6b264c8bb1dec6,0x43ad01b3ccce4b35ccbe,0x6ed4934ead2fb4a8d1cb,0xcdb13672d92b5f8d6a35,0xe1337f4df3b7a8dd4b70,0x67b948e43b8f2e373896,0xfbb28eb63a9ee8fb9f4e,0xbc30efebbe0ef2bbb4ed,0xd44f3ebcd0f283c76f12,0x84f963e0ef7d3dc0f643,0x2fdb3f3cfc43edafafbe,0x2f407b0114012ff1bf8,0xb6426b081c1bd059c111,0xd44a911344010e4c3470,0x45d3167458315b453113,0x7311bc4699199463b181,0x7d21047f91f147811d1c,0xf270c983254c90f22b48],#[0x2c6cae12a84a7d293c9f,0xe4c012f3cbb52e0cb5b,0x1cd5d3474cc5323cc5d3,0xce8b3904e07374cdb936,0xff13e6cf4f3c54efb3b2,0x87454d10742dd06740ac,0xd4ba5291497d21d47651,0x52454554fcd3ab4d9d32,0x8255c3561554554454e5,0x457035b0d67b593d6235,0x586f60a580f5fd57a95d,0x993657592d64058d562c,0xb6b25a91698da0d672d,0x76fd5bc36e75b636d25b,0x7525d11738dc8b714dc1,0xba5ead7955e197735d75,0x7601d7fadfb37da5f377,0x618184e6105834609181,0x2e18aa6277893e229875,0x3f0a1e0c2884d0978cae,0xe00e0821840b040e4270,0xe17c2702b06063c0f85,0x44d39a03d06b0d03205,0x148060200b4cd418f05c,0x384094863416830360f4,0xa8040ae4d086a340448d,0x7607002104341058d69,0x6120029ae341140fd9a7,0x342036e07a0508b86a01,0x203b04400009044c0480,0x4c21ba1580304623a2b0,0x13d40ac508f605600130],#[0xd06cc218213e09c12c99,0x114cd8640d8444b02f24,0x8cb8011a02c0cf0b21d4,0x209222e041611253ea5a,0xe0740f08c01ab0a05802,0x19670410be43d8401083,0x8e1110705547e88f047,0xe85a1b0920cd85e18e0a,0xa8093f2098ca1223c88,0x98208170b08e838a195,0x28e714103109f81b02e,0xc342301d01405499802,0xa4c558b63947101830e1,0x43409b0e80b0a18b4084,0xe2fc1c08004c0685e667,0x963fe198b31460d45945,0x390478e20b613a300789,0x4189392324582e8c084c,0x1c438b01187b45885e0d,0x11946925a4343421ec6,0xa541f63240106f012134,0x4290358092832c644c00,0xc88a82d0c81c46cc2a16,0x7c1c70a51826c4911f22,0xc459cb83c4696ac05090,0x5e5a5e234bd40284023b,0x557114702bde236ff243,0x8702b55c474d52c64084,0x670042d7669d0336bba0,0x6751c644f9d260ca2f0f,0x406629e125bf03084043,0x4fe55706529e1247f0c4],#[0xb824404303ff10488086,0x6effc70c4406778099fb,0x50b2a3f492347f0c4406,0x880859e26408c0e29b98,0xaaf82440429790915f04,0x555c422089e113442f48,0x4c76fc0c21010d163d24,0xc7c7704d1cf13204680e,0xe179101c1045e424c0e4,0x8d4fe0002127ae631157,0x2264cf98e0899b657da4,0x442330d20c03e04c91f2,0x92e282843829a842fe5a,0xc4c8f68a581496566c10,0x31c7426397141202afce,0xe101470e9e5422219bc0,0x4880852c89deaf00846b,0x3808e32cfa22784627f0,0x42cb8a081c105231e113,0xd0227d0dc1094fcb71b0,0xa115fc120f8fa00a3404,0x91cef819547886afa300,0x72641c59f08b57955054,0x10f88b72a1229f1107e3,0x58064bc22d6d141cd9f1,0x9e89080854ede028cb1e,0xb8131902204df88d1996,0x5fd2322af8110bed0192,0xd4a7c444090147e918f3,0xc18ca3e6c680a0e9b170,0x53190237dad89408624f,0x70417df011469aa58c3c],#[0x3c5c9028c5c1042e0822,0x8085b608297836688404,0xa4fc14a32f0263878374,0xaf82151cdf829470d20,0xb07220639448057a54a9,0x408702be0fc8c58601be,0x942aa5ea08477fd099c9,0x51019d2b9f4acb2fd33e,0xa143f0c49f15c196b9d4,0x152cc682ffd3a48043f3,0xaff6418041d0e069c123,0x2a51e40881d4b3c380cf,0x198063f80149c5ce82f,0x6d30634ff501923d672f,0x37e444cfbef0220f2044,0x8a0b1c1056145e0e3f88,0xf886073e317c10c5445b,0x201e835cfc4303df9da4,0xb0652d2001cff0cdd462,0x82f8427fb039ed18878b,0x188847929e3ed1887b03,0x1d326382121f9248b635,0xe90c23e4c7df40c63f92,0xc70b2d2b0fbefba06553,0x76dcd7265d6b141e7f40,0x4d608269783193c60042,0xde4042abc428317ac808,0x7e30a2e4a5460100c383,0xd28aa377c4099298a097,0xc5e8003423b780810aba,0x8447f910484bc222fca,0x2263f08a0292c224797c],#[0xc408487fee230b30a1ec,0xd10464210a22306227f4,0xa0268f870956e4c68ff,0xcb15f2881989f670301,0xf0013426bd001949b1e1,0xb0640a32fc42650e9f83,0x6417e4e42a167c42e702,0x88513f808a38c989358a,0xef441e25e48327c1a08,0xd54a029a0f128a0f128b,0x1d5d7028dbbd03249859,0x37f389115f4283043f64,0x5f8a0d1e0824053ebc91,0xa0e7e083ebf08805203,0x8b1e8c18850bae5c9c05,0x7e2132d53fe69499a3c9,0xc4f060a96ef80c052279,0x7de22252cf0439e08737,0x1e1100a4b3fe18152004,0x63214b57779267808815,0xc45255eeca190a59b03d,0x8303cfee8215a6dbf81,0x39314bcff642090b6fc4,0xc44408811bcc2832be03,0xd0435f410da04cf00a0e,0xfa1e1a90187059e84c63,0x4c79e84c6035f790d271,0xa0861e3f2226570157e8,0x64f1560de02e3ca151af,0xdb58a110159e2512f848,0x41d7d898dcd8ea42a487,0x33ea533cba85b613c6f1],#[0xda0866eff2db410cdda6,0x8933a602cf4ddd277f96,0x1f97f07ec6c1a1cc0020,0xa30ba4043002da296711,0x748007fadd452ce1dccc,0x48096287919c34984277,0x211471fa9c326dc2434b,0x7f98c9e2ac1b4088121f,0x697141cb8a09abd83202,0x57b80058637ccccd114a,0x318bdd911096fc408340,0xdfd014626405dd495fa1,0x453ec41c4305342c0610,0xeb20211adf18f99bd608,0x287063c868583c4028c5,0x547197e04c93e2109c4a,0x912d820b17000b0ea9d8,0x6f90507abba446816aee,0x52f91e083d1c0614f884,0xd21e4e10161d9fa0a241,0x64afd098da051e70639a,0xc030dde505410adf5c2,0x5eb8c051b4093ac18f37,0x9278d555b2955f558ce8,0xbe9485d3c03a8c1be1cc,0x781585e6afbdce85e714,0x6c9fa0ce8557a5a0c80a,0xe63f7568b42070ee1acb,0xe180cb56f7ac01d4b1f0,0x905cbc508407e3841963,0xe9f50073842980136ba2,0x51009e0c7a30b415e851],#[0xc208f31061aa5f307069,0xa89682111f19d9552f40,0x30ccf0988a920d2a2834,0x91d4b4c5d35ca1457988,0x15a0ddc56b9d49b7c2b8,0x48fe93d845b1b97948b4,0x5bdd12be504af94145e8,0x3aae128f4568c04f9c1e,0x69ac58d0fe51ca952d32,0xed62129929270947a2b4,0xb0a13b13dfad28d6832e,0x2da0e1063684a5e0eee4,0x79c398f4fdc6063a979e,0x1b530b52abe505705f54,0xa78e1cc827ebca95241f,0x49d86d0b215fd8270852,0x88110bf392c200aff09d,0xb61f4b8d8e61bfa8e9ea,0x76c3623092999c1d0c45,0xfcc62709ed6cc1fb5b30,0x7b15542b3c1ec5550ba,0x6a40f44859826e6c4cf,0x2fc30e18f73bd0baf80b,0x2]]
def g191H8 := limbs80 #[#[0x1ebc70c400104090331b,0x75098870bea24ae84078,0xc5683120009031101e4e,0xd5844427000000000,0x2c002a803cb910000042,0x8e2a0001c1400000044f,0x82660c980fe503767548,0x15343a055e46a3e48e60,0x1db182c090]]
set_option maxRecDepth 16000 in
def g191D9 := limbs80 #[#[0x54510541105091048510,0x58910585105811054910,0x5d9105d5105c91059510,0x4c520dd910dd510dc910,0x54520509205052050120,0x581205512054d2054920,0x5912058d205892058520,0x5d5205d1205c52059520,0xdd120dc52098d205d920,0x5492150521dd920dd520,0x58d21589215852155121,0x5d5215d1215952159121,0xdd121dc12198d215d921,0x5893050930dd921dd521,0xdd132dc1325893150931,0x58d425894254d42dd932,0x98d425d9425d54259542,0xdd942dd542dc542dc142,0x58150549505095048550,0x5955058d505895058550,0xdc5505d9505c9505c550,0x5855150951dd950dc950,0xdcd515d9515955158951,0x5915258d525895255152,0x5d9525d1525c15259552,0xdd152dc552dc15298d52,0x509604c56048560dd952,0x59560589605496054560,0xdc5605d5605c9605c560,0x5496150961dd560dc960,0x5d5615c9615c16159561,0x54d62dd561dc961dc161],#[0xdc1625d5625c5625c162,0x59563dd562dd162dc562,0x5c5655c165dc963dc163,0xdc965dc565dc1655c965,0xbeef7bbedfafe7f9de6f,0xdef77dbf5fcfeffbfafd,0xeaf9fe7b9de5f7fdfb7d,0xf5fbfefbbdeefbaedfb5,0xfcfeffafeaf7fdef77db,0xff7fcfeffafe7f7fdbf5,0x217914210616306ffffe,0xd654e55654b038420696,0xe05865b5165576163294,0x102b921024d655e5d643,0x57602896502895202b96,0x52786022586024776024,0x205bb8105b95105b9210,0x56505477205457205756,0x2785054775054575057,0x300a16300ad6200ad520,0x18400437400417400a26,0x2385002185002384002,0x60021860043760041760,0x37603417603856503238,0x64372064172062186034,0x50641750671650623820,0x98701278001238506437,0x73d72070987043d72040,0x4093a630939630909870,0x9630c0b86090b85090b8,0xc09850c09840c3a630c3,0x7082d760831750809860],#[0xb860a0b820a0b8708098,0xb23810b09860d09820d0,0x20e0b850b0b820b43810,0x16210b1521009850e098,0x457610a66310a56310b,0x217b1421747711747761,0x57417756417b38217b15,0x77565172784174774174,0x31337741147751745751,0xd62223d52226563181b8,0x20984223a63223963223,0x3129d631209862209852,0xf85121d85129564129e6,0x21d86123f76123d76121,0x4149e63149d63141f861,0xd76148165141f8414815,0x91f86141d86143f76143,0x4193f74193d74196d641,0xf85193f75193d75191f8,0xa65651a3b741a39741a1,0x4213974213b751a39751,0x774163b75213975213b7,0xb2d761b0987163175163,0x61e0b851e0b811e09871,0x986230985230981230b8,0xf0b871c09871c31751c0,0x1240b861f0b841f0b811,0xf8220098624098424098,0x3f82200b81201784201,0x5200b842037842034842,0x985250984250981250b8,0xb89524b27814b47714b0],#[0x2488b854b47724b75624,0x1655309825359654c815,0xa81624a1185490986533,0x44a33744a7e634a7d634,0x1864a33764a31764a138,0x439635409815413864a1,0x6543165540984543a635,0x7805213824f8b804f098,0x20b81524780521385522,0x2550981553385520b825,0xb836c0a87696d6269098,0x31983730a876c59656c1,0x5733a837339837309827,0xd866b6d626b0985732d6,0xd59656d6d626d0a876b0,0x46e6f726e0a876d0d866,0x784710f856e0f846e2f7,0xf0985740984740981741,0x725b756f0f826f77806,0x14132098275098175278,0x23d62323d52324161324,0x5320984323a633239633,0xd6226ad5226098632098,0x6417626a26326a16326a,0x429ad522923802943762,0x16529238429437429417,0x78154274375294175297,0x6273f76273d762781652,0xd742a6d642a1f86271d8,0xa3f752a3d752a3f742a3,0x4313b742b39742b1f852,0x987283774283b7431397],#[0xe0b852e0b802e09872c0,0x6330985330980330b862,0xb872d09872d31752d098,0x40b862f0b842f0b802f0,0x3009863409843409803,0x980350b85300b84300b8,0x62380570985350984350,0x5a8781593b73583b735,0x381790b825a43815a0b8,0xc2d657c09827c6563792,0x37a59657765637609857,0x9857d09847d09807d656,0xe09807e23817b7381780,0x3b09863a09843a09827,0x9843c09803c09863b098,0x43963443d62440981440,0x450986440985443a634,0xa63453963453d6245098,0xe1f803e0986450985453,0x53f65653f3f753e3d753,0xb75433975433b753f397,0x10b87400987403175403,0x460b86410b81410b804,0xb8042098646098146098,0x70980470b85420b81420,0x26509816509854709814,0x154653a63653963653d6,0x60986653165650984653,0x5660984663d626609806,0xf815d1f805d098666316,0xe3f745d6d645d81545d1,0x4647d54643b745e7d545],#[0xf825f33765c31765c3b7,0x73165670981670980671,0x46083826013806009866,0xb81630b80631f8263138,0x80980680b84633f82630,0x4801f828009846809816,0x984832d6483098183178,0x40984840980840985830,0x58509818509808509858,0x981860980861f8282098,0x90980890982880984860,0x48919808919828809848,0x58287678087658087198,0xd09818d13858a6782876,0x8f09828e09808e09828,0x1420209848f09818f098,0x5c18602c18202c16202c,0x205c18205c15205c1420,0xd5400c38505c18505c38,0x6bd4206bd6203bd4203b,0x301a96301b56201bd520,0x985014b7501497501aa6,0x14b76014976012b85012,0x404b562042b860129860,0xb84044b74044974048d5,0x44b76044976048d65042,0x4077964072b860429860,0xb85074b75074975072b8,0xb2b820b49650c2b84092,0x110c15110c131104b820,0x16510c16310c15310c16,0x7c18117c15117c13117c],#[0x20fc18517c18317c1531,0xb740f49740fb5620fb54,0x1b552114b760f49760f4,0x213bd61132b851149751,0xb7413497413b56213b54,0x34b76134976138d65134,0x418b55218b5421829861,0x975187965184b7418497,0x22b851d2b85184b75184,0x319b56512b56312b5531,0x976154b7415497415b55,0x64b741a49741a4b76154,0x11c49652349651e2b811,0xa871c49871cb5821c2b8,0x6b562364b811f2b811f4,0x14b2b843779643729863,0x3814bc1814bc1714bc12,0xbc1824bc1724bc1424bc,0x248bd6148bd4148c3824,0x984484b74488d5448b56,0x84976488d65482b84482,0x7482b86482986484b764,0xd524cbd714c2b8748298,0xc29874c2b824c4b724c8,0x5504972508d52502b874,0x962534942534976508d6,0x9a96349b562492b81494,0x6494976498d6549aa634,0x987492b86492986494b7,0xd8d764a8d744a2b87492,0x44d79644db5724d2b814,0xb81512b874d29874d2b8],#[0x1497451aa6351a963512,0x6514976518d65512b845,0xd824f8f814f8d814f2b8,0x22b8152c380528f824f8,0x1524981528f85522b825,0x965694b82524982524b8,0xc4b726a79626a2b85697,0x76c4b726c79626cbd716,0xb7270497270796270298,0x4b75704975707965704,0x5734975737965732b857,0x9536e2b816d79656b298,0x149737179756e79736e7,0x37429817449757179657,0x98574497574796574497,0x44983744953744981742,0x26f7b816f79816f49857,0xb8172c380727b826f798,0x24954324981752981752,0x28b5542abd542949653,0x976288d65289964282b8,0xc2b86282986284b76284,0x638b562384965334b752,0xb84397964392b8039298,0x6b562562b8056bd42572,0x6562986564976568d655,0xb84587964582b80582b8,0xc2b82798d82598d80592,0x5762b807649527c49427,0xb85762985764b7576796,0x74b74778d54772b80772,0x782b847a2b807a2b847],#[0x96344495344798278798,0xd49763db5533e4965444,0x40ab803f2b803f4b763,0xa87404987402b81402b8,0x62b81614b81412b81414,0x608d80602b816249646,0xd84608f81608d81608f8,0x34b81632b81638f84608,0x47f79647f2b858149538,0xb718a49718a2b81824b7,0xa2b828a4b728a49728a4,0x28d29828d49728d8f858,0x9728e29808e49728b498,0xc49828e49808e29828e4,0x48c4b748c49748c2b808,0x5650129848f29808f2b8,0x3c5760fc5640fc57501c,0x518c57613c57413c5641,0x5811cc57615c56415c58,0xac5426ac5424cc7811cc,0x26cc5426cc7726ac5726,0x55371c5536bc7726cc57,0x6c58056c58039c55374c,0x576c58458c58058c5865,0x78140c58140c5763dc57,0x188000c5747fc55380c,0x6046407a00cc013e019c,0x103c007080ca0162027,0x16502a20500097811302,0x20dc81a7032c06240ba4,0x4008480fe41ec83c1075,0x26384a8091211c422c84],#[0x155c29d851809fc1388,0xfe0bb417002d3058b0ae,0x35186810cd218e030805,0xa1d5039987130dca1b14,0xeb0fa21ee43d087920ef,0x4200835103020043fb07,0x82304452088010d2214c,0x9812d8256449a890611e,0x5138a0b13de27384d509,0xc2b605558a7e14ac292c,0xa616fc2db05a38b2615f,0x6298c2c18162f9c5e18b,0xa33f86730cc4194431cc,0xb81b4236586c58d631a5,0x7238e221bfc37cc6ea8d,0x3bc87688eab1d1c39b0,0xa71f203dbc7a98f3a1e3,0x8209028200c3fb47e38f,0xe43c086610ae210e4198,0xa0232045888a41129221,0x90c920223d6472c8d811,0xe4ad494e927c24a848d8,0x50265a4c4897f92e1258,0x9f493d227664e849bb93,0xa520ca31144628465014,0x512a6a542ca7314c0295,0xaec95b22b2e55fcab615,0xa59fcb3396492c2057c4,0x472e425bf4b6916c32d2,0xbee97c02f425dfcbb217,0x861a4c29983630205fdc,0xf331b462fcc54989230f],#[0xcbe9959328064a8c8898,0xe685ccfb99d933626664,0xd4357a6aacd491a61346,0xdae1b34364a6c20d769a,0xc7028df41bcd375c6e08,0xc3393c71fce321c49384,0xeb79d503a5873e4e6d1c,0xe77b4eeb1db83b527628,0x773cc6793cf1d1e203c1,0xf849eea3d987aa4f441e,0xc7e38fbb1f5b3e827c9c,0x43404c8028ff31fc93f4,0x56a09e411e820102fa0,0xc84b508920f641bc82f1,0xac432a86090b62161428,0x10a21fc43d087550de21,0x28a25133a250447e88a1,0x1045e68b3d15fa2b0454,0x1c8a37546bc8cf919023,0x90811f923c847608e71,0xf649bc933124da47748a,0x2dea5874abe94dd28da4,0x99d132626354c3a97d1,0x1b4e189bf137526c64d3,0x3c3a7744eb69d0d399a7,0x6a0613fc27dd4f929e99,0x935106a1a5429a843506,0x4a7293b5210a39145e28,0x2a7a94e2a99952faa585,0x8054d0a9315182a1553f,0x582aaed55a6ab0554e2a,0xaaddd5b12b4b5666ac61],#[0x305800af895e42baa571,0x65e2ca2590ab185628ac,0xab5bd6a72d2b5a00b37d,0x205c04b7916e22da85b0,0x74c2e855cdcb93d71bae,0x2bc897832ee85da4bacd,0xd25f58be397bb2f585e8,0x835b0506056c03d7fe2f,0x8c3c586f30b96144c21d,0x946302c5898a13126621,0x8feb1e763a4c6fd8d4b1,0x2caf594fb2766490c89d,0x8466d8cd2d99e330a65d,0xa27343267fccf519cdb3,0xcd4d1a8134ca6920d215,0xd6beed70dad335646a9,0xb79b6c26cfcd979b1fb6,0x8df09bceb7716e7adc49,0x5c7084e0adc08b7ee6fb,0xc69b8ba7142e221c38b8,0xce671cbeb95d724ae409,0x68744ce809cf3b9cc736,0xd9a3b0375b4eae1d49ba,0xaf065df4bbbf772ced99,0x979d2f2d1e48bc6e787,0xeef3da67ad6f541e96bd,0x6fc29f673e927cb6f851,0xa7fceff21fd4bf7c7e7,0x5940a080e7015e01dc0,0x505c20a7c11f81ef035a,0x49843f08160f441c5832,0x18942e3856d0a26132c2],#[0x70e561bcc35a86950ce2,0x67888d104e1f7c3d2876,0x2a0451a89e512fa249c4,0xf17aa2e445af8b1915ae,0x898cdf196631ec61c8bf,0x3a0c7258dfd1b4e35546,0xd209e3f2c7b38f111d5a,0x891c52336452c873908,0x4e2c99892d724fe48f49,0xd2a325294a2c93f52792,0x59965f2c425734abc954,0x61a4bff97b92ee65c8cb,0xd34166734cb599013146,0xe89b8936666c04d5f9a5,0x753ce889cc938da7004d,0x33d5a798cf079db53b02,0x8fa0b740967fbcfbe9f1,0x8a2d12ba1f5437685cd0,0x747968ddd1b0a2fd4596,0xcaa55d49fa924522da41,0x9cd537aa6a34c7e974d2,0x1509aa0953f2a7bb4f12,0xdfa99f52cea44546aa8b,0xaae553eaa4f543aa7cd4,0x557f6af055c7ab4d5606,0xddad6159feb27d634ac3,0xbe6d796aee35ceab8756,0xb635ec555883b0836012,0xd3b3476626caed937b21,0xd3e5a5db461680ecf4d9,0xf6c06d73dad1b55f6a6a,0xcfb7596e12dad5b39b63],#[0xe505c88b8cb70b6dfc5b,0x975a6ea1dd17b9d372da,0xf8bb9776eaed05d8fbaf,0xf66deabbcf9791ef0b5d,0x97d6af955f17bddf7b7a,0x36c0277f7afdd5f97bf0,0x64e0aec12181db02de0,0x5869b0c2e163c25d8413,0x75c4cb8917112e1f3c39,0x19b6311c5d18af3149e2,0x390931fd63cfc7418da7,0x26c9f5931b24d6475c89,0x31065ebcb6f96132a5e5,0xd9c0b36b66a6cced9943,0x12cfd99f033c9e768ce6,0x82e13831444d12f422e8,0x9a6089ac6a1a14282c03,0x326683fe051ae170213a,0x830d8430f41810184068,0x2503839860416141b09a,0x81c04100181e0368460c,0x2703c124600361a85802,0x42191f04580117050bc,0x9f07e02c0c000a029012,0x80a190008c0244484088,0x9c8259c01c16607040af,0x8c84687471020ec3ea02,0x844106a2a064244a841,0x60b50420c092783a270,0x1d080244858720a1c47b,0x192868c87c4f87896c2c,0x8b40d0b1131ce1a08070],#[0xa86e8b0d00583480459,0xb055080cc46c2001247,0xec1c8782d1b83a16120,0x210c49ba591911c99051,0x89031148bd8a41c350f0,0x8ec5a9f80417c442a498,0x152288f4a6140b842658,0xa44813620920df09276,0x2c866073052f4c88880e,0x444b4727c00221c94430,0x3a2c101106fa7caa85e0,0x191d3afb48a8cce8fd33,0x15215bf40219971fdd8,0xf408876f4d2a10cde725,0x45a87ef14501a05fde34,0xf0a238710951977cce2,0x4460ffd6c485e4269d8e,0x804485d8ff051197c1e1,0xf5402242cfde1445d7ea,0x84d1fd851183f026337,0x9bf02b0800408887e6c4,0x85ff0a22f78131e65931,0x18ebc0919321b4781233,0x8132569a31e5393197c8,0xa324dc9071b7c099236f,0x4fd88821286e483bbc82,0xcf00a0eba68c73720946,0xe700a0ed924836780506,0xa0112158b055e7701447,0x8131f76eff40091a35fa,0x29bfca4508afe2914277,0x8b98dbe8012340ff80a2],#[0x8106167ee0288c3e3c28,0xf7f131de223724153078,0x219022050c9241f78131,0x4409d88810574d1916fc,0xddac20a6177ac21e185,0x16bf21fe80123413f00a,0x400a35748d700246862c,0xb9c5e5b0221813b16fbf,0xf0c4084dd7f014469f10,0x288d0fa450659e40c9a,0x2860faeb02466205bafe,0xbdfec2c1010c8fb71b12,0x6eb706970666e0da6c19,0xe109bca8ba0cc3da1e04,0xca2617a45cfe44940669,0xc08ddf8a280cc9cfcba0,0xdc08c5ff145019b7d29,0xb532652e5ea81b20d03d,0x886ef1063acad6c196b2,0xebcbb44003403c83fc04,0x512024044f3032490a1f,0x4ccdfa3255f6028cae0,0xd1ae3fb065cf17550664,0x96468ed6c1977fd29c08,0xa2e832effd29c08d1db5,0xfd1741973e4494066af,0xe9c8508ef8c5069e5263,0xd850b9fdc44ca5c418f9,0xb6f4d265c76141aba85,0x4e046dfed0f0236d7691,0x6972046afb4a280cdbe9,0x884fbe82113acb9c997],#[0x67838e1123908832ec4f,0x20e610af88a3f7f68800,0xa2238544ee4941098ee8,0x9b93e5264a2f883215c0,0x2128f68781183cb13c41,0xf441b2436b2c95cb151f,0xed0f0230ee7a444e4c59,0xfd94d850a6e8ee10a157,0x71063b792490910b10b,0xbe0108ccdfa3217b6932,0xcdde5140652f7106487d,0x9450199b83127f2c8a8c,0x72ca2ccd4e28b06852f7,0xc98877bc226d0f022879,0x7024661dcf488ab70889,0x1a6ee67d136f0022774d,0x99f9093224bfc46160b4,0x7f17400a4c1f487abc08,0xa2366bd0302467bc4530,0xaa48b90f2b20336ebf80,0x427bd9a8509de689907b,0x97fad12cd758114ded00,0xd5245ce1c9889992f548,0x43c30a8813b12cf88717,0x1449fc54895fd126f58,0x78431f00a207f804c83e,0xd226ebf80a230f805134,0x7d75812336af0220fd0,0xb41082d56c5085a70932,0x4004340bb3f00110a0d1,0x8319d8475e90636ffa2f,0xe4117de2041d7a418f9b],#[0x19b3f91250199c026f8,0x2842f830651667cf9125,0x2cbea89977ec922abf6a,0xd21317e5140652f71064,0x6850f6b60c86bc9098c7,0x48a1e0469f20898f1488,0xcbd021963fdb88102034,0xe064cfc80c85c7c09903,0x630632f9c4191c0277a7,0xfc098f7485f76681523,0x374841e0c445ec4ce282,0xa8ecc0e81522bf800a1,0x74df3a32527f20648bc0,0x30f984c96e20418ba450,0x93f14a084ef20634e326,0xc244f3c1002a4a7ec141,0x509e7405471db0264dfb,0xf115e22bc45788a1f144,0xfd044ef2063d7b298a12,0x9d044ae9a31fb86283de,0x84ee167462738689014f,0x3c189b831778418cf08b,0x485bd610c8bd88ef1288,0xf131ebe680509bf410f7,0x7a37087845788af1177,0xfc0990f0882ba68c9af,0x6ca322df84387e342840,0x219bbf498c3c1888167,0x21800c9d5fae86afd69d,0xc96fd502198537c08f22,0x3f6f4ea810cf1d6e810c,0x1f6f02465cf206388588],#[0xcc4faf20110a3f43489,0xb2bbcd59301105fd6e81,0x3c09991f9f0258841444,0x42177ac21a70931969ca,0x21a1bc3d021941f92dc,0x7c428ee7024660ad69d5,0xc67844d59f457888f08a,0xf8108dc18bbc20c7dfc4,0xc22117b141e2980a4f60,0x850fd720d5c1f021077b,0x85ee7241ddb9453685b8,0x4cbdc1983b7ca280cdb8,0xdcc85021d348e5e59534,0x3fc04189b43d3086efc7,0x2b7e1fb7203333e0e41b,0x197b88325c2297653804,0x8b985590bdc419253724,0xf9450194b985590ef128,0x12adc22436b2c95cb147,0x24c7dfa4c63bde111b83,0xfd9832618544ce2828c,0x4e12645d74910b4e5064,0x9e492113afe23af899cb,0x80151b7b6d81329e1100,0x5088c9e492125e028383,0x41092e6b3ba8a1b167f8,0x22e30862f02a08417e0d,0x770a12eec028d18bd904,0x10c93e1264aae5c19254,0x8431c6bc08bdfa4c7bd6,0xc01080f60a0e6521ef5,0x904a32d3849933c263e6],#[0x849937ac21c7b4b264eb,0x198b4e5064efd2632d3,0xc9893f9640d6666af945,0x9123fca280cb18fc84c9,0x43a7b41070fb41063b9e,0x22272629fed0f0236fd0,0x842f71064b760a0c773d,0x813b16adf008417b440,0x4ce28204ec4e70d1338a,0x810ca9efefb043339c34,0x98285ef497a53899f25e,0x7ba043381e101476ff19,0xb2760868d68e01423078,0x858f5f4005097889bf86,0x6fbf19b10ad5bf410d38,0xccd91688f92530819f83,0xe414069aefc3254e3f4e,0xa85a902022481074cfda,0x68545c5c1e4080881737,0x63e71020e3f4db02000,0x60aff0eba7d25131ab23,0x785d3afe49a0d0b39344,0xcbcfd3a9984043d464c,0xac80c8b879580848e998,0x97db645e68f13e56d6a8,0x7fd334ce6693eb908a50,0xd8c0430465efebe60343,0xb0f0638ebb6203303957,0x247c2207e15c0659f10a,0x21ef090c3eb263cbf487,0x2630f813187c098e4fd,0xfc22650fa7cd3880ce1f],#[0x2421bb60f06406244572,0x3e6fd18eaf84051e3fa8,0xa467805066e4920c4ef4,0x7e04860151e8a1a37430,0x7b46cb16e0da6c19c00c,0xea834067accb6c194bd4,0x4641a5ddd88331fd0f51,0x60e3e133190686b57e6d,0x525d347010cd0ef7f1d6,0x14ba185227fac806a934,0x17c2184c2606c521fb44,0x3a7b0f5a7053cc2d23b,0x9f2280520bbb4d420728,0x191306fe1135fa721427,0x2fb45cc6917dc3cba132,0xb038a5321dca06a0fe21,0x6ad31e9f5884b8c38b31,0x9323190c894fc5bc84d1,0x4f8a532152ca06b161fc,0x342d18d89e5d27523568,0x77afdc84419c32ce0bf3,0x5a4cbdc8441955972142,0xa4c81fadf668a0680fef,0x87ef2d18ce11d20c811c,0x9a084ef9ada3653388c3,0x640df0f3afb59c08e4e1,0x3fa6a11da7d3509004d0,0x28d527730e9ec2556841,0x14b071c226a1a6a136f7,0x19132ed67022e5f81050,0x522684aea9d3463457da,0x66afe8bca400cf91f5b4],#[0x5484be223388cb45e540,0x474f5014273f204183d3,0xd5b028e987d264a3e805,0xc30658ff95a04000d033,0x1ca4919e236c9a0cf960,0x676fe8d8252d06853f55,0xa1a1d362208588eb2e20,0xc9943dcbc4ca6f0c4d00,0x9be2c1293b2e4c61c748,0x427c0995bb604c9b1843,0x47964c737d21f7c59320,0xccf1486e28517c65142,0x256dd0a926617fced011,0x7d3402468df52184413b,0x71810ec1a17d0219fbb2,0x79fc54e0898b599927fc,0xe235244868cdf864c19a,0xd3233572f354a50ad18f,0x22abec5066d93a197fc4,0xb63010c2f05808493211,0x6021b82f9b63010c0ff1,0x5d610dbf62832705f36c,0x1bdb19981d1c92ea4087,0x6897bc17fe2cda40690d,0x65b3f639492347843bfd,0xcfddf849921a31d2408,0xede1a77e2034169df840,0xd83e51420ba95e224287,0x60e0ea481108f74f8a13,0xc7aa2a91340f39811498,0xe11339bfd06e0450a1fb,0x42023edc9a946aff24f1],#[0x4cab3fe4f8a02495fed7,0xbe3812338f80510bd6d8,0x1a75781127afa9491a99,0xf847024670ff4e285009,0x73ca94918fd3c780a338,0x1f3f1670fc098d3e04c,0x880a23a6b9fe1d0cc194,0x3034f7c07bd0a82694bf,0x3fd4200246aeff09e851,0x598342ffb7b898091dd9,0xf54c0fee010e9970fcb5,0xff8e002357ffe6100530,0xa7e97f101449d384051c,0xf9031c65e4832af1a089,0xdd0c40b5fe8561880874,0x548caf970a142c3c0c5b,0xc81d901a26fbc226aec7,0x64f7fd004260860ff8e,0x1483203439f980a32cf2,0x242be9ea0b3010e1fb7f,0x8886b70480845fb1c408,0x461f021c76c18f0487e0,0x75e0602496bc0593f629,0x919cff21026a788e47f,0xc7308459e40c94ddfc0,0xfa086b2f8446714127c6,0x32c1a5ce0a904f142a3d,0x941078dbd22844f9ed81,0x263dbe405187ec81935,0xf0744d4170cab38a0cbf,0x112be1a8a0744d4170fc,0xb860540f0f505c3f2c0e],#[0xb64820d09288661ba1a0,0xb688e969c6c759a42a3,0xac5e68b0345274457a41,0x23a73625b62f6e0ce179,0x67f026690a98ee5a369a,0xd722980d2a0e2e7e7348,0x988cdc95b0714b3e7e95,0x91418d7fba601a407c92,0xe784c76c5cbf15810d8e,0x99fbecf6c8bccf587831,0x75144fae422f709cf597,0x31c7db380cace28213f2,0x106478015187d64c79e1,0xfe702c472f4a6232db88,0xfe842e10d9988e2e166b,0xc4862ce219fec09010a6,0x2053db4a7012ab4e30d4,0x709f0907a61136f728d5,0x5c3b463463fcdbe83408,0xc0acccdae8bca80ce495,0x98f7485a610f4c219683,0xfbfcb54004cfba422fc0,0xf5fffd46c686703cc0a8,0xe169019edcdc5ec61910,0xa42dd214a0fb0508df3f,0xdd68b7c47278f90d14bb,0x8f58baaa5a86cf517af5,0xac6140471a7431a8f6f8,0x2b0509dff8eb2c00268d,0x3bdf904a87fea5246b7f,0x83d82838fcf0990bfc26,0x20c122bff937a6c400b4],#[0xcb1c803c82801699df1e,0x6865ef820432c7d6184,0x3880d11ee3c002670ff4,0xe2032b21ec14207fb1f0,0x699ccdc79c0519711c7e,0x28616bb65ee1799ebf49,0x3c68cee9e5e32c307d8,0xebd30b00164417cb0f51,0x54a190d9c6a1ca0f1a11,0xd2f196ceec288ca507dc,0x66b42822f24c6b4337e6,0x2d88747c06889286370f,0x5cc6c5bd3167033f75dd,0xcd5e54b29910199dff16,0x2990fa2bad556165285e,0xb3c9e9405d0f8ff27de0,0x8afba1421a047fdf99d5,0x4ae86d031d3afce87f00,0x684628324ae86c734bf2,0x695f47e68cf974afa3de,0x947d0d45789193a1a3b9,0x5a1411792635a191e9b5,0x413c0d023bbe87971fb3,0x121cfbd7aeeb]]
set_option maxRecDepth 16000 in
def g191H9 := limbs80 #[#[0x400010403422400021c0,0xd0021010c50c00830,0x1031430800400450410c,0x508c00914100724b001,0x1060007440080442030,0xc01870c23c2a4110308,0x500010e44d1c0080280,0x20400451871800041440,0x8514408144920204d18,0xc017218900b18300a0c5,0x4fb8233c0040216f0470,0x222446e930131e452b1,0x33ded800015dae3c0,0x4db08400328c00334800,0x4c0c3dfd4140020a7046,0x352d99bc64d99e0c0036,0xdf80015b91171b5e3400,0x78000384001304000001,0x40038600000000000035,0xde51dc6890c400000184,0xb1152067adf4ae32c8f0,0xb1ad037dc06604a360e1,0x4e96682c400000000208,0x7498d368000000001d6e,0x14de2050600000030,0xdd42e834d5cc002db40e,0x138001393357288001,0x10940000015c06380000,0xe7800005400000257c00,0x5c5b4003a62080000002,0x610002220002e5454dd,0x5ad09800144c00059400],#[0x1258285aa700004a4000,0xf14b4e74b9909303d2d2,0xdec36c00116c29b48210,0x11573a46513d34cc000,0x527445420adc707326c0,0xd200000000034bc0031e,0xe1a9565a474003038001,0xc003600000590003b749,0x42000200d51c00000031,0x13ca5e947e,0x12edc5c0f50ec97f6840,0x31954fc00002907c11,0x23280012a33660b7174,0x161930f59c0012aa1fc0,0x125d35000,0xd400297000000103c000,0x326b10967c002231a,0x9bb6052e0003278003c9,0xde00800000206c000000,0x194c0000000031c1e22d,0x3ae6663320f13dbc3400,0x4319cd00003427380000,0x136047b5202141923,0x6911a695c00022c00000,0x129d3fa487b1a,0x0,0x1ca67000345c8404d000,0xc000000000000199982,0x36303b80013fc0024,0x2dc00000000000000000,0x2c8c002b98001,0xe280000011c65100],#[0x5fe2e40014440014c800,0x880004ee0cdb0bc465f7,0x34b4000003d063f75421,0x8a3290000000003e5c00,0x9218c15c0000003b3358,0xc00240a3721640021478,0x42dd281608640031e,0x2df3314000000b9c000,0xd1780000022ace481580,0x3100021f000318235c08,0x2553,0x4003dce05d3e324d5d40,0xe09de39b54ab31a8cac0,0xe82da38f12a1cd5742f0,0x5f00000003990141420,0x9c2d24484d40034f000,0x182400023bc0035e2032,0xd725bc0000002c00004,0xb2d49c00000000,0x5a058000000000000534,0x2365c43e59512,0x528000000003040d4d5b,0x455880a95a0000dae0cb,0x13940000006,0x6d7c48800128400000,0xe800059a1bc9384f4001,0x80014280021844680003,0x53b1d0e5000000127fdc,0x3450649bcd547873402,0xb1b800206800368d63c0,0x1d80000002500002811f,0x634002464000000],#[0x56fe1b3b40000018240,0xe054592ff11f48f0fde8,0x1f4003694d64001,0x1498c18dd9a2704d9540,0xdddd00000025dc00,0x58000000090000000000,0x80025f80005728bd655e,0xdb855c0010ac00000167,0x500023c6a2f614000000,0x15e5cfc003d095840000,0x26400000102034738b5d,0x18430e4f21e62b100003,0x312701f1212720d713e2,0x248001aa800000000000,0x5c0030112b6561cbcd7a,0x8c7338472168e256,0x5ab4c31e23753cc53,0xc80000011a8003323680,0x439cdf4000000e6d62d2,0x2620ba56400000000367,0x20f80000bf41317c000,0x1a200e561d5ee3780000,0x1bf800000000255400,0x405e3a53e526e919c7,0x22f43d793c0000,0xd380022d54624e000000,0xc000000002490002244,0xc118000003e331d6d1a2,0x96e2955580d337c1a32b,0x414c000d58001548002,0x4000623e7c0006080005,0x2254003b25170a9043],#[0x24b0000,0x12fa66d4975a650f58c0,0xdb4c400000251400000,0x1fba3b14003500d1c626,0xcaf0003440002b723ee4,0x50abc800188c000000db,0x28000958000000000a5e,0x8003db1b2ab3e1340022,0x518002a7ac1764204,0x3a2b8001ca8000003b8c,0x22012,0x240000030b000000000,0x343b30b5c8,0xa02f8c38a53371e93240,0x1da00000000023f1d8,0x20a1104000000000000,0xb3aaa8000107800212c0,0x23f56ac3d3a233c00001,0x22cd99043d2a4]]
set_option maxRecDepth 16000 in
def g191D10 := limbs80 #[#[0x541424c9314c12148110,0xddd6558d625856054951,0xffffbfbfbfbf7f7fb7bf,0x85400965d258ec3738,0x572075841d5107484216,0x405750598c156301dc80,0x580614011dd8057601dd,0x16588595216508477118,0x7511dd045741598c5563,0xe16071dd8457611dd445,0x8dd56371dc9d15271dc5,0x1dc68776715d9d165759,0x21dd68d65a1dca8d62a,0x962265489d6127504877,0x48774215d096632558c9,0x5860776215d88775215d,0xb1dcac770b15da116587,0x7651dd1477051dd6cd65,0x956366589877161dc187,0xd9857661dd585756598d,0x558e596291dc6477091d,0x69459647749455256639,0xd64c1dc70770c1dda457,0x34772d1dc34775c1dd30,0xdcb8771e1dc39772d5dc,0x95c8256209548254201,0x41194c46576095d42565,0x6543195c465611954465,0x906554195cc65631954c,0x95d86575195946574195,0x179585e52179588e5423,0x576795c9e56279509e57],#[0x6a571a9546a531a9486a,0x5caa552a950aa532a9dc,0xa9dcea573a954ea772a9,0x6429550a57029dd6a575,0x2576295d4a565295d0a5,0xc2e5628950a256249509,0x95d6e572b954ae542b95,0x36954da571695c1a5645,0x576695d5a565695cda56,0xa6574995926571995c26,0x5cf2553c95c72570c95d,0xe9dc3a570e95d72574c9,0x9dcba572e9dc7a571,0x838c17408c02f810c04a,0x1e60dd06402da13b087,0x70b9057a28f13388dc43,0x2e3ec1df8e546c633f18,0x8593a097848223010e08,0xba25b32c815b0a9452a2,0x3651a9ccf064c30a97e0,0xcf6a7873af1ce4e246f3,0x6448a1c909a8243f91f4,0x912fe96149ba4351ce8c,0x69520a8893fe9e34e426,0xde5698b1c577aaf5526a,0xc56622b0797febdf5dba,0xb4a9a12ce0664327d8ec,0xae0f6f8b731b54d7c6ac,0x3bbadd78e98734b92dc5,0xfcfe27dbbe61ef6f5679,0x8443ae19d09182b40b1f,0x3df1c68ce45ce2b11328],#[0x973caae50526391cc872,0x28193ee9d94e0269d31f,0x8a79535e96f48aa2dd0c,0x3abf15ccad2d5faa9b52,0xfbb6adac6cf9655b1ad8,0xfdaf77788bae5cc6e336,0x909c70e2ff11384ec16d,0x67d73999a5cbbe543251,0x1aebd62eab7505a52d16,0x3ef47761b80dadecab62,0xdfcc2e4f71db8a7c2be0,0xb050225a1b064d806139,0x87c361208a09091a4d06,0xc0060201ec08590651c2,0x8620200390404c060c06,0x1c3f82a042807100850b,0x741b181e904a09c09800,0x805c8615848c84c08438,0x9010bc511c1d40c72038,0x7161b0121089460f89c2,0x478250cc793f074f2287,0x428150b8911016274944,0xdf870993f09780cb1f4b,0x13a9c89c484903c48450,0xff0c9612457c22128c0d,0x41390049dffba6140489,0x5391b7f50700b424b9fc,0x20033d47e08800ce38f3,0x8dbbf14270a02507afda,0x475fe236c9004a9b3890,0x262bbd90854a9ff1d930,0x6fe4f1c308fbf7690052],#[0x3fd6c2285faf6264b925,0x700892575ff84d0124a3,0x32c59dc503300868dccd,0xa4845587d96e470b7c36,0x24009260c7d9408e1f3e,0x8fabe3bd862903e3c7e1,0x9801449dc4846d8af260,0xbff12008c3ef6a7231e6,0x122fe120279fbf2008c,0xbf6012efc9084c3d7902,0x94bf8e1a52492b81e2a6,0x41e7fd602743e6b86700,0x2a3e5fa44465fd99e812,0x5233effb6a511f6ffd04,0x89a7bfd692d448af0c85,0xb4182a597ffa226bffa8,0xad1207d7ee09c8e3f84a,0x25b2512e2cd742368cc2,0x7130471fe502234ffe17,0x7130495f1e3c4c11d7f1,0xc7ad4e465ee6811b6eb1,0x4648b8908bb88b8908e3,0x67f5a22b605961650b7a,0xe8d820959f5575b8bd1d,0xcd70089247188260649c,0x92a57be3c98ea2481ffc,0x3a7e31ace4c9173ced9d,0x1071481f354a3102c019,0x455ce846c3c6444658ed,0xff40132a0187e3050224,0xbe784e471ffd1042241f,0x1a3ff8760252fd440e3e],#[0x1c3f49608a0346f8a811,0x39fde74332a55b7e7281,0x211628f3940903ec0772,0x51df12114328e1641df1,0x8d3c4451df212447e2c4,0xc9e2109ceb893be87890,0xca004a5f8fbc66802924,0xbe277bd71e0864f9eec,0xff182c48482779604e74,0x9f1a0819e3414fd8134,0x8b3ae820262f9fa59249,0xaff35e8f400009377afc,0x3698cf9db6a64a653913,0xb788c8bbbe0182467820,0x3ec9524923d7d281648e,0xfe90022bb77c36bb150f,0xffa1ac28a8ed4e44e733,0xc1ffc011123e1e96246b,0x89004a9ff9f2b004c824,0x770e981dc0681cfebf4b,0xe81804587dcfa1c0c316,0xeffff1a002801259e7fd,0x80cebf514048f7e49013,0x629f1f56940494f81937,0x641f5796463fa10fa201,0x5131ffc4419492575bc4,0xafff0802a4928f3e4d84,0xdf22cb019b2fd70caa3,0x156fca86bfd4bd2109,0x4705d1ebe2da996e4ff5,0x11203f186884088d3bf8,0xbb2265bfd5a6d1f57834],#[0xe1fd5114919e976496fd,0x6bd23cc0d215fad2462c,0x25e728c3491c0096b887,0x611a7211f4e3f3c1e4b8,0x65412973f37815a00aa6,0x2122dda279285ffac466,0xd39652bfc6d1172fc931,0xae0a485eef5d0a8f61f0,0xa98ce7bcbc818a67fc49,0xfbfe4573800492cb96d4,0xfef781600a4efe32c0a8,0x1229764957ff8d4da23e,0xd24dbf8c3b44711fc341,0xb74479fd7f08842a490e,0x688d1fc4caa340d13bea,0x461fe6710088592f57ae,0x84618c5d9a04995fc0f4,0x242308f926242428d67c,0x1c463ccf82070958f81e,0x4e338]]
set_option maxRecDepth 16000 in
def g191H10 := limbs80 #[#[0x608810621c000582000,0x20080804040f80c04,0xe1100800380005800,0x443000028d00023000,0x6400090000012030,0x21a078000401000040c0,0xc0200050f40a0b000280,0x97402000701802000e80,0x301c0004020183e1100,0x8000003040000007,0x261a070000a200281800,0x926d00828320202008,0x7054200b188000806098,0x701810560d0381006012,0xc03090081e0700000900,0x4e0040402000000202c0,0xb384e4f0080c522d0102,0x2080028000003404000b,0x40706016041700c3a1c,0x16142d80808050d26824,0x1c40530588002311d920,0xf8652e180185c0017000,0x40201442024500c04330,0x80c0400dba024882c000,0x802010d82c172b000680,0x2d05c0404a8034081780,0x278940724010f42e3902,0x100f81056380c824963c,0x2711181806100199804,0x213008140a2a0080c,0x7c1146238000000c5005,0x214cdc2647f0e750c2],#[0x65ecc5063c58c0000000,0x64c22cfee072aebcbc0f,0x7f0e000617dde6919102,0x3067cc0843d032db26bc,0x143b00018222a4d51b4,0xe2237d4814b458000000,0x63800051a5b700000000,0xc661149067e63efe4765,0xa0c8ade81806cc05d0c8,0x456c8280e496bafb436,0xe38830c9d104c7400000,0x707be0f35f48994e858,0x53811a00003980003,0xcf03501b340001fa0900,0x8001bb8000f75800130c,0xa21460500000018d2383,0x204b104c000c3d08de06,0x3aca9895c312b484ce7,0x36800363686290bc6242,0x59c68d0004861cbe0001,0x44477c19ac24157313a3,0x81983c2892090a95c4,0x30cd8a004f4260249573,0x29162000631673612f12,0xc946933faedb930f1,0x8f15181b057c13815ec0,0x12ff3b0bb3142198f50d,0xb4ea52d2baa64e2173c5,0x8a7611f438b9ebd49830,0x9abc00009d5474e7c189,0xb00002d98000000ae30a,0x5a5a8de8f5621632c5],#[0x7b007c63250f2c98e10,0x344dc2f1e5b10945a539,0x92d92150dd66202dc18c,0xccf36768514000d0f301,0x24449458002679c8ec20,0x9e8074551c812c030664,0x45c3b6852d32d70e0356,0x6ec64e89c92f68d09362,0xe55c001e1ec0c7c10000,0x2bc40f60a4000939c8d,0xf09715860008a382a800,0x2201495dd04e60c97997,0x1ce955d4c000125e237c,0x4e70b0a49510f5,0x49602b6a0e0000000,0x0,0xe6327900016deb19c99,0xdc000000000000000000,0xe4000623338c000434c9,0x9cc0000000000000001d,0x56f91c224e0001118,0x8952549046862e2df1fc,0xa38c74211d29a000463,0xb0000000956000000000,0x78d42135011161c0d700,0x5f221bf52c4321,0x160eae80000568a50,0xc0928a90260000006c10,0x20fbc1f4d60000be68b0,0xc84511415c3db4cf4831,0xba82cebc338996f29e1f,0x8a83f0002ce600000062],#[0x33eb04a2900047c80014,0x49491e39e8cd18,0xba0000e97af97c48000,0xc31e616d18921000,0xb54276000000635400,0x8e000b6fa4a80709e500,0x39281f3d34640d9,0x16a4486ac000183e0,0x5b3aed8ba9904,0x800000000063ab0228b9,0x32dbe4fd301f11000542,0xc6f62ece6e40010c,0x8fa800152000000000,0xa980010ab00000021000,0x831afaa9180000000002,0x6270000000453f6b8000,0x81a60000000a0400031d,0xa0a6b3a2a8f87e80000e,0x10dd610483655d8a853,0x2081d4000000b4400000,0x475c58900b5040,0x4338000,0xc5c1a6901fe898458000,0xb944c2c90698a2633f71,0x4c0011d807b437157e30,0xd1784234eb47200043,0x154000000c242a17cee0,0x928019261d26e07ff514,0x81600001c30bb69bc1da,0x122d0002ad10b4d0c17d,0xae57000195ed8423e000,0xf8462fcce0c2184],#[0x7e01649cc0000a4e9e40,0x568eac8000c7a4,0x9a81240009a100043c0,0x1999cc6e5f34b2e20,0xb46502e2380000c51a29,0x530c49c9a,0x1f0006c240ef31502e00,0x1a7195480000010,0xa3f23a00020840001758,0xc9885eae79000327b096,0xb2a04d4ab5d425e05895,0xfe77400000066da6f746,0xde0830a66034116270cd,0x8f2b1c0008ced43e0872,0x200094fa7c0009948,0x427f36f10586c0000,0xc1b600057884d0000000,0x6571213e48fe85000044,0x93e8003355d2,0x1191d8a0953b266d4f80,0x21de2b8743f4940009,0x84e4f7037baae06c0000,0x800313c9810ac64180f8,0xd29407df09522b2a5d04,0x580004210b6909ca7a56,0x31270be36c0000f,0x2800825a58c2000416c0,0x487a30482217400022b5,0x14983fece98af25fa067,0x944e9484e9ca46b7290e,0xb588c8cd39e946cb2f2c,0x2c2da0000b898bc4f701],#[0xf0da931102cccd1299,0xac611f91058a464ee020,0x236c8a01ce3deada8d6e,0x800348ba1ac9ef67933b,0x412e92144754b4000ceb,0x3b0c640697fce4054429,0xba94bc4a6944045d3d93,0x2a8e2489de0c83bc54,0x454c5e85eb8b213a0,0x43b0214000cea0c04,0xc126a4f55380035e84d4,0x656eb0a4000a08000540,0x8c43b98441d698fc639f,0x5e93f800051d22200023,0x8feb0715900057ea20fa,0xc0bf5d092233dacd3175,0x8000510000d8d4b9d000,0x40008dac1aa23e000cca,0x37690f1944a31800224,0x829e0421800081a5dd00,0x1c887c0000000001bbf1,0xc0000cde6ba608aa3d0,0x4f667a83170019226208,0x1bfa000164693453202f,0x326c8be004aab,0xa436909152f800082f05,0xc7000000012c1c98a5,0x39fd61a5303580000000,0x29721825e32fc0008dc4,0x6f9a6c2ee18b564abbd,0xa9cccd92c5c001d27000,0x6814ddfe8ac000000303],#[0x97e912612c3f4030cd98,0x1be2e856f10285980023,0x2e01ca026aae69388980,0x613a03e28ae0d50343e4,0xd3f2a05c86a5050112d3,0xe6c841c65679c74aae1b,0xa30f2e7bd05f34740fc5,0xe5f6238d0345197ec56a,0x27635f0c046b026c2248,0x8842ff0b313fcaf7716c,0xbbe73bf4228ffd3f8047,0x6000d196bbd0ed977aff,0x7800097aacfd7570a096,0xe3142d7f98a056baa250,0x37217a4ac8b5d5f4c608,0x3626ee492b83f5a9a3c5,0xadf6a626328a9c080002,0x91a8a0290ce0a80f7e17,0x60b32470422a812c5e15,0xa2af57abe888,0x8e918a681cde000b3380,0x7d3b978d1a3be709830e,0x9d673d465b6261a5b6ec,0x8b7102adab0001306de9,0x20fa0b0c0edbcee62eef,0xe784a38a000005bae639,0x7c8d903300001e693cd0,0x3306722bb6000f1cb112,0x5086372f4abf50068172,0x444d6fed525c9e45a95e,0x35076a3a5f60283da000,0xd2f4144d60782c672f91],#[0xaacd727e4afaa6e5cb28,0xa152de77123084a4497b,0xaa83f78249579421cd1a,0xe8a65c28ea3ee2f34c12,0x48b88c3aad8b915dd1c8,0x8ee4e0800822dabd61e,0xd4887039ad677821c30d,0x9217427a6b6d04ba490c,0x6215c3c2096cd3cb155,0x8b6a95b87cb933e39730,0x8b1a2d0000e49309a4cc,0xaa82b0a41b77c51359d2,0x9d68009fcac82d93c2c0,0xe50da30cb82eaaf377d0,0x50000000331dd1200038,0x85b5f926b2c48c175979,0x27f84c800086e07a4,0x46443f11389495915176,0x12d000642d24d4738d7,0xa5f400088748040a235,0x1968e4]]
def g191D11 := limbs80 #[#[0xa8530a4144131963fff7,0x542a65586a8d31a43582,0x2908002b2d63aa758aa9,0x2ef86fb094a8e3917886,0x801a84dd6ab1569a4ca2,0x81090001020306838682,0x1e0a121811101c050785,0xf7360630060c1f1b0416,0x20f9019c17704be3c810,0x9dff990102e5821def10,0x3ffd90087eb0045f3000,0x79c900507f8ecb093403,0xc01aff90009ef8583053,0x1fe401c]]
def g191H11 := limbs80 #[#[0xc6399c0400001380e1,0x380c1084622b83068401,0x8021790637c822001ab,0x6b85015241842900040,0x999db5821c8790400000,0x1c7b8c6089306c484,0xe06000001ee400298000,0x702e96d4df202b70d79f,0x81000002b78006501d42,0xb4eaf4ac0025cc,0x2800000c6600321000,0xcd90e5b0870d400289e1,0xe80001a99a98008dd5,0x4b933e99088279,0x28b918fb080000196a44,0x17424572ad001296b285,0xa192500052d0bc0076c0,0x90ac3b16a16130581ea8,0xb203d9198e,0x900011851681b0000000,0x4085a80061f001818004,0xa1148d000000003d8671,0xd40003f7314580000011,0xcf0000e80000015e0004,0x8dead24e8008545c9,0x463cf40020900189dc9,0xc4000001130d20000000,0xe23b1800a5321d8e5178,0x7b7000453ac8006218f3,0x641c2921749a1a0bfa8,0x4f92aa8c000000011f80,0x18b00066d0018e6562],#[0x697cd8625c5232,0xc33d8001149994900000,0x1f000001c4512a5d663d,0x29f4a02e33bdab506002,0x5560000005e001e4400,0x21b0000f52a80000,0xe760b000000000000000,0xbc322068a0024e000001,0x900080083b3e0a001e23,0x13000000000000008099,0x129c25c22122000006,0xa0000041213400000034,0xcea78004935e52306a0a,0x158544a25ea0bc2380f1,0x57e83168034775ed6965,0xd440000002800013442,0x6050000002b80,0x61192980e0e8000,0xc3d9c00055048e,0x375520000065311e00,0x8b962000000000010640,0xf000000000000000006,0x9c80028200082154520,0x6fe0000000000,0x4df050016525207d0000,0x4b300019732000000000,0x66b13]]
def g191D12 (j : Nat) := if j=0 then 0x305080c101003ff else 0
def g191H12 := limbs80 #[#[0x168a0112068ccf010000,0x1111a000001199e0000,0x145600005c00000000c6,0x1c00000200018e01a201,0x1da0001,0x80000000000040000,0x20]]
def g191L : Nat → Packing
  | 6 => (1,6,7,0,0,0,0,g191D6)
  | 7 => (42,5,7,1835045,86,10,1097,g191D7)
  | 8 => (422,4,7,7799011,120,14,1292,g191D8)
  | 9 => (798,3,7,3276944,104,15,1232,g191D9)
  | 10 => (186,2,7,655375,68,13,1123,g191D10)
  | 11 => (18,1,7,131073,16,9,1052,g191D11)
  | 12 => (1,0,7,0,0,0,0,g191D12)
  | _ => emptyPacking
def g191I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 1 2 0 2 0 0 g191H7
  | 8 => lookupShort 13 67 6 9 6 1 g191H8
  | 9 => lookupShort 141 907 6 12 9 1 g191H9
  | 10 => lookupShort 266 1319 9 13 10 1 g191H10
  | 11 => lookupShort 61 397 5 11 8 1 g191H11
  | 12 => lookupShort 5 59 5 8 5 1 g191H12
  | _ => fun _ => none
def g191 : Forest := ⟨191,12,fun i => g191Y[i]?.getD (0,0),g191C,g191A,g191L,g191I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P6_0 : block g191 6 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B6 : block g191 6 0 1=true := g191P6_0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P7_0 : block g191 7 0 18=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P7_18 : block g191 7 18 24=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B7 : block g191 7 0 42=true := (@block_merge g191 7 0 18 24 g191P7_0 g191P7_18)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_0 : block g191 8 0 76=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_76 : block g191 8 76 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_172 : block g191 8 172 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_268 : block g191 8 268 70=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P8_338 : block g191 8 338 84=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B8 : block g191 8 0 422=true := (@block_merge g191 8 0 172 250 (@block_merge g191 8 0 76 96 g191P8_0 g191P8_76) (@block_merge g191 8 172 96 154 g191P8_172 (@block_merge g191 8 268 70 84 g191P8_268 g191P8_338)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_0 : block g191 9 0 11=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_11 : block g191 9 11 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_107 : block g191 9 107 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_203 : block g191 9 203 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_299 : block g191 9 299 96=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_395 : block g191 9 395 50=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_445 : block g191 9 445 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_541 : block g191 9 541 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_637 : block g191 9 637 96=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_733 : block g191 9 733 32=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P9_765 : block g191 9 765 33=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B9 : block g191 9 0 798=true := (@block_merge g191 9 0 395 403 (@block_merge g191 9 0 107 288 (@block_merge g191 9 0 11 96 g191P9_0 g191P9_11) (@block_merge g191 9 107 96 192 g191P9_107 (@block_merge g191 9 203 96 96 g191P9_203 g191P9_299))) (@block_merge g191 9 395 242 161 (@block_merge g191 9 395 50 192 g191P9_395 (@block_merge g191 9 445 96 96 g191P9_445 g191P9_541)) (@block_merge g191 9 637 96 65 g191P9_637 (@block_merge g191 9 733 32 33 g191P9_733 g191P9_765))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_0 : block g191 10 0 3=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_3 : block g191 10 3 95=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P10_98 : block g191 10 98 88=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=4)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B10 : block g191 10 0 186=true := (@block_merge g191 10 0 3 183 g191P10_0 (@block_merge g191 10 3 95 88 g191P10_3 g191P10_98))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P11_0 : block g191 11 0 2=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g191P11_2 : block g191 11 2 16=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g191B11 : block g191 11 0 18=true := (@block_merge g191 11 0 2 16 g191P11_0 g191P11_2)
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
def K191 := extendKnown K127 13 [(191,[]),(254,[96,81])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V191 : Known true K191 := extend_ok (m:=191) V127 low191 (by decide +kernel)
def g239Y : Array (Bits × Bits) := #[(0x873110e6221cc,0x8420108402108),(0x1003860070c00e,0x3000060000c),(0x13a90a75214ea4,0x13a90275204ea4),(0x1b8c4b71896e31,0x1aec0b5d816bb0),(0x0,0x0),(0x714c0e2981c53,0x110c022180443),(0x894e1129c2253,0x14c002980053),(0x44a3c89479128,0x4003c80079000),(0x0,0x0)]
def g239C : List ColumnInfo := [(1,0,238,0,10),(2,0,237,0,10),(8,0,231,0,10),(32,0,207,0,10),(64,0,175,0,10),(0,8,197,34,9),(4,0,235,0,9),(128,0,111,0,9)]
def g239A : List (List Nat) := [[],[96,81]]
def g239D10 := limbs80 #[#[0x775c89b1bc0ff58bdd63,0x19f2ea60]]
def g239D11 (j : Nat) := if j=0 then 0x3788863ff else 0
def g239H11 (j : Nat) := if j=0 then 0x15 else 0
def g239L : Nat → Packing
  | 10 => (2,1,3,0,0,5,0,g239D10)
  | 11 => (1,0,3,0,0,0,0,g239D11)
  | _ => emptyPacking
def g239I : Nat → Nat → Option (Nat × Nat)
  | 11 => lookupShort 1 2 0 3 1 0 g239H11
  | _ => fun _ => none
def g239 : Forest := ⟨239,11,fun i => g239Y[i]?.getD (0,0),g239C,g239A,g239L,g239I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_0 : block g239 10 0 1=true := by
  apply cellsBlock (ar:=7) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239P10_1 : block g239 10 1 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g239B10 : block g239 10 0 2=true := (@block_merge g239 10 0 1 1 g239P10_0 g239P10_1)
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
  · exact g239B10
  · exact g239B11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g239G : graphValid g239 (boundsBefore K191) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem low239 : Lower true (varsX 239) (graphGoal 239) 12 := lower_forest (g:=g239) (i:=0) (hints:=4146) (before_sound K191 V191) g239G g239T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def K239 := extendKnown K191 12 [(239,[]),(251,[66])]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem V239 : Known true K239 := extend_ok (m:=239) V191 low239 (by decide +kernel)
def g247Y : Array (Bits × Bits) := #[(0x1fffffffffffff,0x1fffffffffffff),(0x0,0x1fffffffffffff),(0x1fffffffffffff,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0),(0x0,0x0)]
def g247C : List ColumnInfo := [(2,0,245,0,11)]
def g247A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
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
def g255Y : Array (Bits × Bits) := #[(0xa83a000c61507,0xa80a000421501),(0x1e4ec09301fc9d,0x1a4aa09100f495),(0x1659241c186cb2,0x145904140828b2),(0x4b0c000018961,0x4a04024410940),(0x192208e039f244,0x12208a011c244),(0x13d0f003e027a,0x1150d003c022a),(0x1c01000200380,0x200000),(0x1fffc00000,0x524a800000),(0x0,0x0)]
def g255C : List ColumnInfo := [(1,0,254,0,13),(64,0,191,0,13),(0,8,213,34,12),(4,0,251,0,12),(8,0,247,0,12),(16,0,239,0,12),(128,0,127,0,12),(2,8,213,32,11),(10,0,245,0,11),(6,0,249,0,10),(12,0,243,0,10),(18,0,237,0,10),(24,0,231,0,10),(34,8,213,0,10),(42,0,213,0,10),(130,0,125,0,10),(20,0,235,0,9),(132,0,123,0,9),(144,0,111,0,9),(0,4,42,209,8),(22,0,233,0,7),(128,16,42,69,7),(134,0,121,0,7),(146,0,109,0,7),(65,4,42,144,6),(129,4,42,80,6),(144,4,42,65,6),(148,0,107,0,6),(69,16,42,128,5),(81,4,42,128,5),(104,2,21,128,5),(133,16,42,64,5),(145,4,42,64,5),(149,0,106,0,5),(193,4,42,16,5),(212,0,43,0,5)]
def g255A : List (List Nat) := [[],[66],[96,81],[96,81,66]]
def g255D10 := limbs80 #[#[0x5c9215d1724857250521,0x48597611216617448594,0x5c981509915c94265187,0x79af3f6fe6bf572e0542,0x7486c20c5d03de7dafda,0x2a3a145d099e84b3422d,0x850341800aba355d1c74,0x3c105814d5c2ac9b7e6,0x36180658dd341c07810f,0xe464638d0481142e09c,0x801761ec50890903c21c,0x4983ff88201ecc22cd0,0xed026138d0efe38903f2,0xd21b6e045fc90e98465f,0x178]]
def g255D11 := limbs80 #[#[0x5d1215c9215c52150521,0x605425c94261d2161121,0x50971e1d42e054261d42,0xe1172e05726117260572,0xfdefb5effdfbbeeffcff,0x10b902ae8dff7fdff9ef,0x3064c2132e846c209b0e,0x32f24b948728a1cba03,0xa10323e0ca7032341c8c,0x8ca2a32e88cc1d32272c,0x2c8c3bcae4e8cc5d3236,0xae989c8c232303c8c4b2,0xd02304e000f23a8c263,0x2bea1244859ea6616847,0x49d15414f439ed7b2ec1,0x6798d5f57459f5b52339,0x371a140b70781c2ed1a9,0x30468c120b874214d04b,0x30c310441c0583f06c56,0xa1561079088d10c2e1a2,0xf11090fc3e1c85e240f9,0x81a8650100643545c293,0xcbc39813807fe2702902,0xa03fbbe60289ecf0011,0xe0c00296ca409bffd464,0x850114fc012de404b7ff,0x1775e9c023dfb2c0987f,0x92affc0022ddd812bf50,0xf3d6049c7e80bb463a69,0x1771b39111e71b39111c,0x34947c5daa88fbe56e5,0xbe2601959b04b8f692df],#[0xbc6491788433c3e7049c,0x39d984a1f28464]]
def g255H11 := limbs80 #[#[0x59c641000740028,0x500000000290000000,0x9c300b9280013a20,0xa1000000c400c80,0xc20000000]]
def g255D12 := limbs80 #[#[0xfeff7dfeff5c97150921,0xc20d7222e24504ffffd,0xea9cd4b9ad724702861c,0x74070995d31c0e387430,0xac27581eb0ed605aa155,0x320a62206c1443907400,0x6d9945e55a4f5223f0dd,0x461011c0c18ce177d9d9,0xf0b8545124d8d83cd09,0x1b13c40448161488c6c5,0x8f89058a4e0a060d070e,0xe38f008a5fbd0264c43,0x2653ed8091bda812fd90,0xcd6c063fee000a2e7ee0,0x8098ffc48002a5e32008,0x4cffcce0227e4008a7f8,0xe0a011effca9027bce80,0x40ffec802d5bba81227,0x17cbe108015b9eec]]
def g255H12 := limbs80 #[#[0x9801211d100d04387040,0x24998e3156281ce91850,0x3800158a1c73013662d8,0xb55492dd000300000007,0x900493f800000035200c,0x60047000019700001b48,0x7170a0019001cf880039,0xc1a1a00eb00389d747e4,0x42174a0083cc3b68401,0x2100408b8585e57b3600,0xa28f468b3]]
def g255D13 := limbs80 #[#[0x2ffae3ff487ef39fdd73,0xb1d2e6018003feb97fd4,0x823868b0c3408234682,0x88d16041123478b0c34,0xe0419a445870208f1a3,0x9143038106690402c618,0x118]]
def g255H13 := limbs80 #[#[0x18f000000dc4,0x4600000,0x14300000,0x58000000c1002a400470,0x872800000002,0x84000000000000000,0x0,0x0,0x403840000000000000,0x0,0x0,0x628000000000,0x1b80105468000000000,0x48000000000000,0x4800000000004000,0x570000003004100,0x444000050c2c00000000,0x88000000000,0x4f4929b8b93]]
def g255D14 (j : Nat) := if j=0 then 0x106143001347ff else 0
def g255H14 := limbs80 #[#[0x40002501e80000000041,0x110000019800000000a,0x2dd400000000000000,0x1800000000000,0x48000000000]]
def g255L : Nat → Packing
  | 10 => (10,4,6,458761,52,8,1053,g255D10)
  | 11 => (31,3,6,720912,68,10,1075,g255D11)
  | 12 => (20,2,6,393220,50,10,1061,g255D12)
  | 13 => (6,1,6,0,0,9,0,g255D13)
  | 14 => (1,0,6,0,0,0,0,g255D14)
  | _ => emptyPacking
def g255I : Nat → Nat → Option (Nat × Nat)
  | 11 => lookupShort 4 43 3 8 4 2 g255H11
  | 12 => lookupShort 15 83 6 9 5 2 g255H12
  | 13 => lookupShort 8 173 0 9 5 2 g255H13
  | 14 => lookupShort 2 59 0 7 3 2 g255H14
  | _ => fun _ => none
def g255 : Forest := ⟨255,14,fun i => g255Y[i]?.getD (0,0),g255C,g255A,g255L,g255I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_0 : block g255 10 0 3=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P10_3 : block g255 10 3 7=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B10 : block g255 10 0 10=true := (@block_merge g255 10 0 3 7 g255P10_0 g255P10_3)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_0 : block g255 11 0 1=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_1 : block g255 11 1 14=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P11_15 : block g255 11 15 16=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=2)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B11 : block g255 11 0 31=true := (@block_merge g255 11 0 1 30 g255P11_0 (@block_merge g255 11 1 14 16 g255P11_1 g255P11_15))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_0 : block g255 12 0 14=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=1)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P12_14 : block g255 12 14 6=true := by
  apply cellsBlock (ar:=10) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B12 : block g255 12 0 20=true := (@block_merge g255 12 0 14 6 g255P12_0 g255P12_14)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_0 : block g255 13 0 2=true := by
  apply cellsBlock (ar:=8) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255P13_2 : block g255 13 2 4=true := by
  apply cellsBlock (ar:=9) (rows:=0) (d:=0)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
theorem g255B13 : block g255 13 0 6=true := (@block_merge g255 13 0 2 4 g255P13_0 g255P13_2)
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
  · exact (rfl : block g255 8 0 0 = true)
  · exact (rfl : block g255 9 0 0 = true)
  · exact g255B10
  · exact g255B11
  · exact g255B12
  · exact g255B13
  · exact g255B14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255G : graphValid g255 (boundsBefore K247) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g255R : Impossible true graph 14 sevenInputs.toFinset := by
  rw [show graph = targetOf g255 by decide +kernel]
  exact root_index (g:=g255) (top:=14) (i:=0) (before_sound K247 V247) g255G g255T (by decide) (by decide +kernel)

end PEqualNP.Outside.L_meta_52624

open PEqualNP.Outside.L_meta_52624 in
theorem PEqualNP.Outside.L_meta_52624 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit _ correct
  exact replaceShort g255R gates o fit correct
