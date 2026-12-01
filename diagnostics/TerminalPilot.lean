import PEqualNP.Defs

-- The two-mode live-state and cofactor checker follows L_meta_1674 and L_meta_670.
-- The graph, restrictions and all search certificates below are for L_meta_121814.

-- Shared forest and cofactor certificates from L_meta_1674 and PR 11111 for L_meta_1677.
-- The original credit line is retained below. The two root certificates here cover the unpinned graph.

-- The checker and the bound certificates are adapted from PEqualNP/Outside/L_meta_1667.lean (Apache-2.0).
-- Two modes: u=false are monotone runs (AND, OR); u=true are runs up to complement, where negation is free.
namespace PEqualNP.Outside.L_meta_121814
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
def graph : Sig := (BitVec.ofNat 512 (word80 [0xffffffff,0xfffffffffffffffeffff,0xffeefffffffefffffefe,0xfffefffefefcaa00ffff,0xfffffffffffffffffffe,0xffffffeefffffffeffff,0xfefefffefffefefcaa00]))
def sample (r : Row) (j : Fin 9) := bit r (inputs.getD j.val zero)
def edge (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 6 && x 7)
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
  (x 0 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 6 &&& x 7)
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
  (x 0 &&& x 3) ||| (x 1 &&& x 4) ||| (x 2 &&& x 4) ||| (x 0 &&& x 5) ||| (x 1 &&& x 5) ||| (x 2 &&& x 5) ||| (x 3 &&& x 5) ||| (x 0 &&& x 6) ||| (x 1 &&& x 6) ||| (x 2 &&& x 6) ||| (x 4 &&& x 6) ||| (x 0 &&& x 7) ||| (x 1 &&& x 7) ||| (x 3 &&& x 7) ||| (x 4 &&& x 7) ||| (x 6 &&& x 7)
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
    let r := (data 0 >>> (64*j)) &&& ((1 <<< 64)-1)
    if r=0 then nodeVerified g k (start+j) else polarWord (targetOf g) (stateSet g k (start+j)) k r)
theorem polarBlock {g k start n data} (mode : g.mode=true)
    (ok : polarSeries g k start n data=true) : CutRow g k start n := by
  intro j lo hi
  have h := List.all_eq_true.mp ok (j-start) (List.mem_range.mpr (by omega))
  have e : start+(j-start)=j := by omega
  dsimp only at h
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



def g253Y : Array (Bits × Bits) := #[((BitVec.ofNat 152 (word80 [0xfe00007fc0000ff803,0xfe000881f04866324fbd])),(BitVec.ofNat 152 (word80 [0xa05028140a0502814,0xa000080900822124795]))),(0x0,0x0),((BitVec.ofNat 152 (word80 [0xff80001ff007fc,0x103319c081b84bb1f2])),(BitVec.ofNat 152 (word80 [0x68341a0d068341a0d,0x6101219c000a80a90f2]))),((BitVec.ofNat 152 (word80 [0x3fe0000003,0xfe20c41e0331c18c3e3d])),(BitVec.ofNat 152 (word80 [0x542a150a8542a150a8,0x5420040a0131c08c3828]))),((BitVec.ofNat 152 (word80 [0x1ff000000000007fc,0x307e00c3e01f03fc2])),(BitVec.ofNat 152 (word80 [0x381c0e070381c0e070,0x380104a0041a01f02d00]))),((BitVec.ofNat 152 (word80 [0x3ffffff800,0x1c3f8000fc001ffc000])),(BitVec.ofNat 152 (word80 [0xa150a8542a150a8542,0xa1c3a8000ec001610000]))),((BitVec.ofNat 152 (word80 [0x1ffffffc000000000,0x1fc00000ffffe000000])),(BitVec.ofNat 152 (word80 [0xc06030180c06030180,0xc0a400000be554000000]))),((BitVec.ofNat 152 (word80 [0xfe0000000000000000,0x1fffffff00000000003])),(BitVec.ofNat 152 (word80 [0x180c06030180c0603,0x11afb55200000000000]))),(0x0,0x0)]
def g253C : List ColumnInfo := [(1,0,252,0,10),(4,0,249,0,10),(8,0,245,0,10),(16,0,237,0,10),(32,0,221,0,10),(64,0,189,0,10),(128,0,125,0,9),(0,4,137,112,7),(0,8,84,161,7),(0,16,41,196,7),(0,32,208,13,7),(5,0,248,0,7),(9,0,244,0,7),(12,0,241,0,7),(17,0,236,0,7),(20,0,233,0,7),(33,0,220,0,7),(36,0,217,0,7),(40,0,213,0,7),(48,0,205,0,7),(65,0,188,0,7),(68,0,185,0,7),(72,0,181,0,7),(80,0,173,0,7),(96,0,157,0,7),(129,0,124,0,7),(132,0,121,0,7),(160,0,93,0,7),(192,0,61,0,7),(1,8,84,160,6),(1,32,208,12,6),(4,16,41,192,6),(4,32,208,9,6),(8,32,208,5,6),(16,4,137,96,6),(24,0,229,0,6),(32,4,137,80,6),(32,8,84,129,6),(64,4,137,48,6),(64,16,41,132,6),(128,8,84,33,6),(128,16,41,68,6),(136,0,117,0,6),(144,0,109,0,6),(5,32,208,8,5),(9,32,208,4,5),(12,32,208,1,5),(28,0,225,0,5),(33,8,84,128,5),(37,0,216,0,5),(41,0,212,0,5),(44,0,209,0,5),(48,4,137,64,5),(52,0,201,0,5),(56,0,197,0,5),(68,16,41,128,5),(80,4,137,32,5),(84,0,169,0,5),(96,4,137,16,5),(100,0,153,0,5),(129,8,84,32,5),(132,16,41,64,5),(137,0,116,0,5),(148,0,105,0,5),(160,8,84,1,5),(168,0,85,0,5),(192,16,41,4,5),(208,0,45,0,5),(13,0,208,0,4),(13,32,208,0,4),(25,0,228,0,4),(45,0,208,0,4),(49,0,204,0,4),(60,0,193,0,4),(69,0,184,0,4),(73,0,180,0,4),(81,0,172,0,4),(97,0,156,0,4),(112,4,137,0,4),(116,0,137,0,4),(140,0,113,0,4),(145,0,108,0,4),(161,0,84,0,4),(161,8,84,0,4),(164,0,89,0,4),(169,0,84,0,4),(193,0,60,0,4),(196,0,41,0,4),(196,16,41,0,4),(212,0,41,0,4)]
def g253A : List (List Nat) := [[],[96,82,67]]
def g253D6 := limbs80 #[#[0x41fc054d425453150120,0x543f04b2ac6a9a84a02,0x2c0a85479b7e59655056,0x8458150e4d302b2f24c2,0x9308b02a1d1a5cd65e49,0x79261160543a35b9acbc,0x123cc2460c072698359]]
def g253D7 := limbs80 #[#[0x59151501105095150110,0x59521541106578650510,0x59541541105514154110,0xd894154110a194154110,0x59562541105956154110,0x64565541105d96554110,0x64b6354510e416254510,0x5db8058910e416258510,0x657865d110e598759510,0x59553dc91058d53dc910,0x595524c520e4553dc910,0x549614c520e15524c520,0xdd9614c520595614c520,0x54531501205093150120,0x54d42501205853150120,0x595425012058d4250120,0x58551501205095150120,0x509615012058d5350120,0xe177450d2054d6250120,0xdd96154520d8d6154520,0x6436354520e4d8654520,0x595635492064b6354520,0x5453158120e1b7654d20,0x585315812054d3158120,0x59531581205893158120,0x54d4258120d953158120,0x58951581205855158120,0x59553581205955258120,0x54d625812050d6258120,0x595625812058d6258120,0x615625812060d6258120,0x64965581205d56558120],#[0x64b64581205898158120,0x59552585206576458120,0xe5975585205d56558520,0x5d56558d206436458920,0xe598759520e498759120,0xe41865093065a8759520,0x58d425413058f8050930,0xdd952541305954254130,0x5d965541305956354130,0x65942581305914258130,0xe496458130e516258130,0x5977258130e498458130,0xe49764c54059563dc930,0xe497658540e497654540,0xe498759540e497658d40,0x65a8759540e598759540,0x60f72d89406577659540,0x5952158150e55874c550,0x58932581505953158150,0x59541581505953258150,0xe594158150d894158150,0x65942581505914258150,0x59561581505914358150,0xdcd62581505c96258150,0x59571581505d16458150,0x5957258150e597158150,0xe597358150e597258150,0x5958158150e597458150,0x5958258150e558158150,0xe5583581505958358150,0x6576258150e498458150,0x59772581506576458150],#[0xe4d87585505937358150,0xe418758950e558758550,0xe19765c950e19765c550,0xe41825d950e4d815d950,0xe59874c560e55874c560,0x65b874c560e17754c560,0xe1965505606196550560,0xe15655c5605978058960,0xe15655cd60e49745c560,0x597825d160e49745cd60,0xf9fc97e97d5d7825d160,0xb3eb3daf6adbabea7ba3,0x6fc5fc3fbeabdcbbab9e,0xdcd7cbec9fc7ec7bc77c,0xd1ecfccfacf6cf3cdecd,0x73d5bd57d3ed3dd3bd1f,0xed9ed9bd9ad7cd7ad79d,0xdecdeaddcdccdbcdbada,0x9be5be3ee3de1fe17df2,0xaedaed9ebaeb6eb5e9ee,0xf39f35f2ef1ef1df17ee,0xb2faaf9cf9af99f96f3a,0x4fe8fe2fd4fccfcafb8f,0xac1d6555cef2c9ebb960,0x86e02ca24a1657c66c2,0xaa63549421ca0a98dd25,0xc3932396b191d2508868,0xda2b18eb0e548e5aca46,0x16c75948a5aca3d39651,0x88ca62a66135622f9ab1,0x34ad02fa5389ab11a0b6,0xc7960055cb33aa6599c5],#[0x418d283afaa40d8f2c02,0x82afe58167d0c093d860,0x82252c41031a5065f54,0xb241709760994d1044a6,0x5d650284c90542608297,0xc4fbb06275d8317aa618,0x8702e8034e70c1871860,0x9851b2ca1eb5650e5ab1,0x2a4203d651168c309806,0xc3932060cb0d3065468f,0xd1bd08eb0e5881832c40,0xeb065875ff0c3afd861,0x84786f4c3a35a61d61cb,0xf463e37a11f1bd28f0de,0xb1963078c3124b590906,0x8dba98465d4c1672c60,0x980b694c1672a60b1953,0x94b9673060b1983017d2,0x32c6b09753192a918c75,0xb393359ac09aace58d56,0x78c1a02ce60d563306a,0x19ace5501e30a80b3934,0x8cda4b426cb1963396b2,0xb4a7531533a17d09d496,0x2fa13992a99d8be94e85,0x959ca1cbce10e6630672,0x9e0be84f05f50722da83,0x8cf45f427a2fa53c78c2,0x2a684b1534192d11b8be,0x9913e58c99fac644fd5,0x77bc28bc85945e13267d,0x8cc454c660aea3117761],#[0x1854434a32d785196ac2,0xeec2cdd76167cb00b386,0x5532775c1930669859b,0x833c1951ae0ca5af064f,0x1419508a0d2c05069402,0xd8a08ee85045742832b1,0x30688e3834323bb14115,0xa7912b4098a2b4e0d11a,0x706d096106589562a68c,0xa48e6052492a690d3814,0xd93a3aca9a79534a3ca9,0x304a31d84508ec128425,0x87755387baa942611461,0x636c0ab21dd5550eeaa8,0xab265d55962caacc9535,0x9531daca986d85564dba,0xac2b295515934a9a587e,0x4b865924c32c92e15652,0xa24c32d12e0d692ac2b4,0xb09f5956cfac6b64b865,0x95709702b813a56108d2,0x2c6c079616025c2ae1f5,0x8d535d24c0ae9f58574f,0xf3ca9af1260d74fac6ba,0x322aaa58d572ec679535,0x619d572ecea9976785b9,0x2e2da05a76955cc33aa6,0x2ba27184b938aa65db65,0x254a9392ae51c612e8e2,0x3bb9609dd52a8e485727,0x91e152c4f0ab947772c2,0xee6d4ab976659cbb2aa5],#[0x19736e8cb8b721dcdae1,0x354ba3eaa5c5f50f28df,0xba15605d212e6e6ab917,0xde61346ff09a17f42b9,0xae4eaa9527557cbb6396,0xe5847a13d1402a551d50,0x54b23daa589ed5728f4,0xbe215cdd952e2fd0d737,0xc988db06f89b737c36c0,0x2c1044572812ca9408f5,0xd9308526b8c1b454a10c,0x644a9430ee461473230a,0x4311612188f050c45828,0x4a289f030e4d818723c2,0xae5105162883090440f6,0x5520891eba4414592207,0xad04685e8230aa4116,0xc812e0e4093072095519,0x823c970b204985903eb2,0x703249b809272a9c7394,0x4985923eb2c92454e489,0x328ca48b948244970b24,0x4e8e50274328e1539,0x584103782981d81200a0,0x6886485b05505004b84,0x9388f08908307d076072,0xc8b50b10ad0a50a109c0,0xdc0d80d40d00cc0c80b,0xf80f40f00ec0e80e40e0,0x411010c1081041000fc0,0x12c12812412011c11811,0x4814414013c138134130],#[0x416015c15815415014c1,0x17c17817417016c16816,0x9819419018c188184180,0x41b01ac1a81a41a019c1,0x1cc1c81c41c01bc1b81b,0xe81e41e01dc1d81d41d0,0x42001fc1f81f41f01ec1,0x21c21821421020c20820,0x3823423022c228224220,0x425024c24824424023c2,0x26c26826426025c25825,0x8828428027c278274270,0x42a029c29829429028c2,0x2bc2b82b42b02ac2a82a,0xd82d42d02cc2c82c42c0,0x42f02ec2e82e42e02dc2,0x30c3083043002fc2f82f,0x2832432031c318314310,0x434033c33833433032c3,0x35c35835435034c34834,0x7837437036c368364360,0x439038c38838438037c3,0x3ac3a83a43a039c39839,0xc83c43c03bc3b83b43b0,0x43e03dc3d83d43d03cc3,0x3fc3f83f43f03ec3e83e,0x1841441040c408404400,0x443042c42842442041c4,0x44c44844444043c43843,0x6846446045c458454450,0x448047c47847447046c4,0x49c49849449048c48848],#[0xb84b44b04ac4a84a44a0,0x44d04cc4c84c44c04bc4,0x4ec4e84e44e04dc4d84d,0x85045004fc4f84f44f0,0x1d2051c51851451050c5,0x1c1cc2f016c100a2c0cc,0xc81e40c405a83b01300,0x3f800ce74114e7818840,0xc04c840c4382ec220c81,0x2a1c2c122c2a91015,0x900be928f210fd82502d,0x840209d8802ffc940bfc,0x5762004e4c564280804c,0x80c02643283283ec0800,0x6307020000564600809f,0x674]]
def g253H7 (j : Nat) := if j=0 then 0xa40031d858808c0024 else 0
private def g253D8Page0 : Array Nat := #[0x4c110485304416548510,0x441514c1105093044141,0x61932441634c11058530,0x4c910e0532441874c910,0x44142501104854044387,0x58d40441615011054540,0x50110595404416450110,0x441545051050d4144362,0x59541441635051058941,0x50510d89414418550510,0x44175509105cd4244386,0x4c950441215411061d42,0x54110509504414154110,0x44161541105515044152,0x59150441635411058950,0x541105d9504416554110,0x441845411060d5044182,0xd8950442865411061950,0x54110d91504436354110,0x44153545105095144376,0xd8d51441645451058951,0x5491058d524416254910,0x44186549105cd5244165,0xdd9534416354d1061d52,0x5851061d544438154d10,0x44162585105496144132,0xe0961443725851059561,0x5891058d624415358910,0x44176589105d56244165,0xdd562443745891061d62,0x58d10e01624437658910,0x4437458d1061d6344174]
private def g253D8Page1 : Array Nat := #[0xe05634437658d10dd563,0x5911061d644417559110,0x44181595105d96544374,0xdd965442875951061d65,0x5c91059572441635c910,0x441655d110e097344384,0xe0975440865d510e1974,0xd8910e0976443865d510,0x44183d89105d76244174,0x60b6344175d8d10dd362,0xdc91060b6544175d9110,0x44165dc91058f7244153,0x60b7544185dd11061772,0x4c5205093148185dd910,0x481534c5205493148151,0x59531481624c52058531,0x4c5205d531481744c520,0x481864c5206153148176,0xd9531482864c5209d931,0x4c520dd531483744c520,0x483864c520e153148376,0x5454048142501204c540,0x50120585404815350120,0x481655012058d4048162,0x595424816350920dc540,0x50d20dd1434816550d20,0x4814254520e194348385,0x58d51481625452058551,0x545205d1514817354520,0x48276545206195148176,0xdd1514836354520a1951,0x54520e0d514837654520]
private def g253D8Page2 : Array Nat := #[0x481655492058d5248386,0xdd9534818754d205d953,0x581204c5604838154d20,0x48143581205096048141,0x54d60481525812054560,0x58120589604816158120,0x48181581205956048163,0xd9160481855812060d60,0x58520509614836558120,0x481625852054d6148152,0x5d161481655852058d61,0x5852060d614817558520,0x4836558520d8d6148185,0xe0d614837658520dd161,0x5892050d624838558520,0x483645892058d6248153,0x5d1634816558d20e0162,0x58d20d95634817658d20,0x4838158d20dd96348374,0x5d5654818759120e1563,0x5952061d654818259520,0x4838359520e056548287,0xe1573483815cd2054d71,0x5d520e0575481655d120,0x481809d920e017648383,0x61676481839d92060a76,0xd85206036148163d8520,0x48184d852060f6148182,0xddb6148187d852061761,0xd91206076348180d8d20,0x48152dc52060f6548183,0x6077648165dd12059771]
private def g253D8Page3 : Array Nat := #[0x58521591424853250521,0x48780585215096148532,0x61b7048563dc12158770,0x50530585214c186dd521,0x4c1645093058d424c372,0x619424c1765093059542,0x50930dd9424c37550930,0x4c13254130485504c380,0x50d504c1425413050550,0x54130589504c15254130,0x4c16554130591504c163,0x611504c1825413060550,0x54530dc5504c18654130,0x4c37654930dc9514c142,0x509604c141581304c960,0x58130549604c14358130,0x4c1645813058d604c162,0x611604c1825813060560,0x58130d89604c18558130,0x4c37258130d95604c364,0x591624c3725853050961,0x58930dd1624c36458930,0x4c38458d30e09634c384,0xe01764c3825913061d64,0xd8530e11764c3825d930,0x4c180d8930dd3614c180,0x58f724c142dc530dd362,0xdc930607724c165dc930,0x4c185dd130597744c185,0x5d9424c765dd13061b74,0x58931589614c54258531,0x4c78458931e01624c576]
private def g253D8Page4 : Array Nat := #[0xe15644c78059131e1562,0x1d932587704c5829d931,0x4c962dc1321d9624c976,0x5093150186dc53261b70,0x4c54058531501514c540,0x503624c5405d93150164,0xdd931503754c540dc931,0x50940dc932503854c540,0x50132545405954250163,0xd8951501765454058551,0x58540dd9515037254540,0x501645854058d6150142,0xdc961501765854059561,0x58d40591635037658540,0x5037658d405d96350165,0x5d9655038558d40e0563,0x5954060d655018159540,0x502875954061d6550184,0xe1973503855cd40dd965,0x9d940e1975503835d540,0x50372d894060f6250183,0x5977150187d954061f63,0xdc9405977250163dc940,0x507874c9416177650185,0x58f7050776589415d962,0x48550d8b7050586dc141,0x54183485505d92154161,0xe1d21541874855061921,0x4c55058931541614c550,0x543724c55061d3154176,0xe0931543764c550dd131,0x4c95058932543874c550]
private def g253D8Page5 : Array Nat := #[0x541874c9506193254176,0xe1d32543864c950dd932,0x50550619415417650550,0x54362505509d94154187,0xe1d415438650550dd941,0x581504c5605412158150,0x54142581505056054132,0x58960541615815050d60,0x58150591605416358150,0x54173581505c96054171,0x6096054181581505d160,0x58150611605418358150,0x5437258150d916054362,0xe0d605438158150dcd60,0x58550591615416258550,0x543635855061d6154171,0xdd1615437258550d9161,0x58950e1d615438258550,0x54187589505d96254172,0xe05625437658950dcd62,0x5c550e1d625438358950,0x541745c5505cd7154172,0xe0971542765c5505d971,0x5c9505cd72543845c550,0x543865c950e057254176,0xe0576541825d95060576,0xd855061e76543825d950,0x54185d85506036154163,0x6036254374d855061f61,0xdc55061f6254185d8950,0x54362dc55061b7154162,0x5952158181dc950d8f71]
private def g253D8Page6 : Array Nat := #[0x4c560585315837248560,0x581724c5605913158162,0x61d31581844c5605d131,0x4c560dc931583654c560,0x583844c560dd53158374,0x58d41581624c960e1d31,0x505605cd415816550560,0x58187505606194158175,0xe0d415837250560d8941,0x50560e19415838550560,0x5818650d605914358387,0xe1d435838150d6061d43,0x5896058d625814358960,0x58380589605d56258173,0xe05635838058d6059163,0x5c560589715817559160,0x581725c5605957158164,0x5d571581745c5605cd71,0x5c960e1171583835c560,0x581645cd605d57258173,0x5d573581745cd6059573,0x5cd60e0573583805cd60,0x581755d160e157358384,0x6177258143dc960e0974,0x4c9616137558185dd160,0x587805896158d6258780,0x6137058582dc16159370,0xdd56258f7058b8158d62,0xfd7350b6060f7558981,0xe6fcbf8ff1ee3bc6f8bf,0x7d5fa7f3fe7f4fd9ef3b,0x9fb3d5febf57daf75deb]
private def g253D8Page7 : Array Nat := #[0xbbd6fedf5bbb756bed5d,0x77eafbdf6bdf7baf55df,0xdf37e5fc7f7fafedfcbf,0x57e9fd3d9ff3f67dcf79,0x6dddb7aff5f6bbd75adf,0x6ddfbbb76eebdd5b7f6f,0x57c7f8f6fedfbbef7bef,0xcff9f73de77ceb9bf2fe,0xfb7f6aebfd7baef5beab,0xd797f2ddfbbef7cef7dd,0xa9f4de7fcf79df39e6fc,0xf65ec7d7faef5beb3d57,0xdef7ddfbaf6fedbdafb4,0x6fed7d8fabf53e97ccf7,0xf57e8fc9f87ef7ddfb9f,0x7f5fe9fcff87eefdbfb3,0x143a6400ffcff5fe7fb,0x5b72c602bc2a60240a86,0x342c8073b2a806c12840,0xb2a8103d2a40f2b2e406,0xae61a23aec1430aca123,0x281e817280e817280428,0x42c80f2a298172826817,0x4a817283b81f262e8272,0x71eb0c470ff2a472b284,0xff2c470fb2c471ef0c4,0x3ac8599ab0c4933ac849,0xb2c5b2faca5b0cb2c59b,0x85ca66e65ca62e65c8c,0xa5ca62ea5c8cf285c9af,0x5d8cb245f8cf2a5ca66e,0x70cb206a0cb246023aea]
private def g253D8Page8 : Array Nat := #[0x17287f827246f0072c5,0x3aec8e2eaca8d3baa48a,0x7249eb2ac89436ac492a,0x24c702724c6a4ac8c602,0xae60ab2ae518acae7027,0x208ab2ae598acae7a3ac,0x1b62c681402868002725,0xbb28ad8cb20adb32c88,0xd6ec00c4ac60080730ad,0x7240144a64011372c00a,0x24031372c0144ac60113,0xc06c22c806c228406917,0x8422c80742284071372,0xf3eaca0f1072a082070a,0x3eaa4101372c0f2d6ec0,0x372c103eaca101372410,0xaca1213724123eaa4121,0xe6113dac4113daa40fbe,0xc112a2ec112a6e6112a2,0x128ef2c110eb2c112a6e,0x831aca130eb2a1785f30,0xeb2a188eb2a1831aca1,0xa2ec140ef24143eb2214,0x7200a8eb2a172a6ec142,0x2c0c1ff0c0a1ff0c0993,0x61a137201a8532a0d057,0x211d70c1a29eec1a3cac,0x31372022312ca21b7ac6,0x8932a23272ca23272c62,0x5f20038532c048532a23,0x72a1d927201c02b2c050,0x2a2885f201e242ec1d07]
private def g253D8Page9 : Array Nat := #[0x3597eec2897aec2885b,0x3915aca3115f083002f3,0xa82b303a14b0c3a09722,0xaf2ca1f0532c2002f2c3,0x5f20379570a2a976ec2b,0xf2c2082b2a3182f30370,0x2a3282f303807b2a2d02,0xa2f8772a2d82f2c3b02b,0x3882f2c2e86f2c2e8732,0x7c1a844682b2a3485f20,0x41aa64741a8448c1a844,0x92c458c1aca4741ac647,0x2c45c392c45ab92c4593,0xc65cb92ca59b92c45e39,0x65cb92865cb92ca5cb92,0x5bb930a5cb93065cb92a,0xeb93245d8db2a5fb1aca,0xa76ec4e9cf0a3da76ec3,0x6eec61302ca6104f2651,0xb2a6706f2c64242ea632,0xc7e292ca7e1baca7886,0xa5582b307e9530a7e96b,0x4c87b2a4c95f0a4cb02c,0xc242ea6b14f0c5787b2c,0x86b2c7106f2c709baca7,0xa2a490bdaa48982b2c74,0x2ec8c3dac48c117288a2,0xc8c1db0c8c2a6ec8c2a,0x88d117248d117248b9df,0x948db2c93b52c8939172,0x50db2c94b1aca94b92c4,0xdf28953828695382c69]
private def g253D8Page10 : Array Nat := #[0xdb28988df2a9527eea95,0x2c89589b2a9a27aca9a0,0xea960df24961172895b8,0x4978db24990df2a9627e,0x848db28998db24999272,0x125ac69b1670691b7ac6,0x212c68902b30a19bac8a,0x5b2c8905b2a89202c889,0xb209c14f0c9205f20878,0x2ca482b30a29bac8a20d,0xaa41630aa3a5acaa382f,0xa502b30a414b0ca41530,0x584b2a9e04b2a9d82f2c,0x2b30a594b0ca59530aa,0x2f2ca602b30a714b0ca7,0xb2aa082b2aa002f2aa68,0xc8b688f24b1b4ac8b082,0xaba256eaba08f24b734a,0xb496f0ab488f24bb0c72,0x916b0ac616b06c608b2a,0x88f24bf88f24bd82f2cc,0x6f2cc188f24c18732ac2,0xacadcb1acadc06b2cc20,0xcae131acadf31acaddb1,0xae331acae30df2ce131a,0xde31acadd392c4dd0ef2,0xfb1acadf8db2cde352c8,0xdf28dfa7ee6dfb92e4d,0xdf2ce1b1acae18db28e5,0xf2ce2352c8deb1acae38,0x2ae431acae427ac8e68d,0x4e5b52e8e08df24e08ef]
private def g253D8Page11 : Array Nat := #[0xe492724e48df2ce28db2,0xf05f20cf02f2eceb1aca,0x82b2ed385b20d384728c,0x2f2ed883b2ad403f2ad1,0xb2eec05b20ec02b2edb0,0x26e98b32aea8b32aea02,0xaf903b2aec83f2ae984f,0xf314f0cf282b30fb1930,0x482b30fe82b30fe14f0c,0x2f2ed594f0cd696f0ed,0x2b2cd78372cd605f20d6,0xb2af002b2eef83b2aef8,0x20f085f20ee02b2ef003,0x6f682f2cff14f0cf505b,0x9f20f70772af68872,0x383f2b039570b0588b2b,0x85f21098332d068372d0,0x970b1588f251705b210c,0xacb120d72b071b70b071,0x2b0d99f0b0d8df21109b,0x9130372d0e85f210e0c7,0x1e9970b1a88f251b1bac,0x3a72c68296aeb1e9b2cb,0x1f70a80976ea8202f2a8,0x4ac8a8272c8ac82f2084,0xf2b2302b2cca02f2acc3,0xc72102f2b2386f2b2282,0xaf02f2aae88f2aae1a2,0x102f212582f212502f2,0x6c72c406c5ac601c72c4,0x432ca06432c606476c40,0x72c4101432a091432609]
private def g253D8Page12 : Array Nat := #[0x50c104730c10476c4104,0x6113fac6113faca10c7,0x4183faca12bfb0c113fb,0xc94324173fb0c119432,0xbbf2a61a93b2a0c93b26,0x322ca1cba2c62213b241,0x82ca39aaaca392c2c639,0xaa446c72c246c72a246a,0xc247c5aa646c6ac446c6,0x648bfaa647c6ac447c72,0x48baaca489472648baac,0x845ac64846aa6491472a,0xc72a258baaca49bfaca4,0x6ac458c6a8458c72c258,0xeca58baaca58c5aa658c,0x845ac72c25abaaca593a,0xa5c3aac65c46ac45ac6a,0x5a3aaca5a46aa659baac,0xd462843d3aac85b9472a,0xc62a43ec62843ec62c43,0xa6ca3eba2ca3ec62c43e,0x2a63f3e2ca3dc42a63cb,0x244393b22439432043c4,0x44293b2242943204292b,0x4313b2243143204312b2,0xec62844e91b264312b24,0x3a6c64eba2c64ec62c44,0x2b245313b22531432053,0xb2252143205214720511,0x2252943205292b245213,0x6608f32a5292b245293b,0x60b9aca60a270660b9ac]
private def g253D8Page13 : Array Nat := #[0x239ac66239ac6612270a,0xe32a65b8ac661b9aca6,0x2f2a68b9aca4b0e32666,0xaa48a9c2ca7c8e3226c9,0xc88b45ac68b3faa48ebf,0x4933aac88cbfaca8b432,0x939472896baac896baac,0xab8ac69abab0a963aaca,0xc2ac8b042a84b021f069,0x2ac8b6c2ac8b0c2a84b0,0xacab920f06b935ac6b94,0xcaba35ac8b9a0f0ab935,0xabca0ac8beb5acab535a,0xdcbaac4dc9e70abd35ac,0xdbaec4ddbaac4ddbaac8,0x1472cdd9432cddbfacad,0xaa86dfbaac8df3aac4df,0x32ada14320da3aac8e03,0xc900ba2c50094320d98f,0xd078e32b0a8e325043a2,0x181c70d081c30d081c30,0xc9c2c9138e72b101c2c9,0x432c8078e723141c2c91,0x730c0f4332808c32ca08,0x30412472c41247304104,0x412947300fc730c1247,0x12ae6ec12ae2ec12c6b,0x15143301794730129433,0x523306152e6e6152e2e6,0x2e6ec152e2ec153faca1,0x4330181472c152330c15,0xaca13bfd0c1194724159]
private def g253D8Page14 : Array Nat := #[0xca1614330189473013bf,0xc162350c162330c163fa,0x14bfb28143fb24141472,0x1472416ae30c192e30c,0xa2f0c0ba2f0c0b22d300,0x77201aa2f0c19a2d300b,0xb0c1aadeec1aadaec1ac,0xca2222f0c1b22f0c1aa2,0x422adeea222daea223a2,0x1d0a72c0e0a72c0dba32,0x8aad2e1d2ab2e1d3f322,0xa32e628a32c628a32a62,0x32ec28a32ea28a32ca28,0x2ec2493f222493f22242,0x2e25282ec250a32a2728,0xa260a32c278a72c258a3,0x36182e8360a32a280a72,0x69830a369830a35186e8,0x1830c3918530308a32a3,0xa72a399830a398a32c39,0x3263a983303a0a7263a0,0x2c290a3241f9832c3a98,0xa378a3282b2bac82a0a7,0x2c2baca2d186ea37982e,0xe18530321870c320a72c,0x8a3282fa83042da2b042,0xa3282f183042f183042e,0x324340a324330a32c338,0x243c183283418324340a,0x6479432c469432a46983,0x481472c479432c479472,0x82330c48432c84814722]
private def g253D8Page15 : Array Nat := #[0x9472c481432c482370c4,0x47224a1472a499472249,0xaa458c33284a147264a1,0x2a58ae6ea58ae2ea58c6,0xc589432c589472a58943,0x5a947305894330589472,0xa9432c5a947265ac7302,0x147305a943305a9472c5,0xaaca5e147265e233065e,0xaa65c9472a5e2330a5e3,0x65bc5ac65b947225bc6,0xa5ba37085bbaec85bc5b,0x5b9472c5b9432c5bbfac,0xd147225d147305b94330,0x947225e9472a5d3aaca5,0x472a5ea330a5ebaaca5e,0xb285dbab265dbab225d9,0xe83d147265f147225f3a,0xc3d2daec3d2dee83d2da,0x3d22f0c3d22b0c3d2dee,0xec52a63e93f2c3d13b2c,0xadaea3eadee83eadae83,0x2f0a3ea2b0a3eadeea3e,0xeec3eadaec3e93f2a3ea,0xec3da230c3ca230a3cad,0xc3da230c3daceec3daca,0x3f12f2c3d92b2c3da270,0xf2ceea3f2caea3f46f20,0x12f2a3f2270a3f2230a3,0xc6e83e2270c3f2230c3f,0xb0c3e2c6ec3e2c2ec3e2,0xc401830a4021f0c3e21]
private def g253D8Page16 : Array Nat := #[0xc440a32a441830a44183,0x3faaaea3f8a32c441830,0x3863303f8a32e3f9c30c,0x86330438a32e439c30c4,0xa72c409870c409830c40,0x32c449870c449830c448,0x2c41986ec41982ec418a,0xc45986ec45982ec45867,0x412e7204114720410632,0x29870c411830c410a72a,0xa32a4506330428a32e4,0x3f22421870c451830c45,0x32e430672a4222f22421,0x64e8632a4606330430a,0x84eadae84e93f264ea2f,0x4e2deec4eadaec4eadee,0xf2270c4e2230c4e22706,0x2230c4f227064f46f204,0x67304f9c30c4fa270c4f,0x32e531c30c5321f06530,0xe854a1f065006330530a,0xc54982ec54986e854982,0x509830c508632c54986e,0x39870c539830c539870c,0x1830c512e720510a32c5,0x6330520a32e521870c51,0xf26519870c541830c540,0x2651a1f2651a19265191,0x65506330528a32e52867,0x61a86ec61a2706610632,0x2a82ec6293f22628e32c,0xa82e862ba72262a86ec6]
private def g253D8Page17 : Array Nat := #[0x86ea62a82ea62a86e862,0x6ec648e72a629c70a62a,0xca67986e867982e867a8,0xa67986ea67982ea679c2,0x669870a63a82ca638632,0x3282ec631870a66a82ca,0xe7266339b2463286ec6,0x1f26652852e632832e63,0x2a6788632668286ec651,0xa7838aa678222a67923,0x6798e72a780e32a781c3,0x798632a799c2ca79a1aa,0xb9e2a67aa0aa67a0672a,0x93f2272982a67b282a67,0x2f224b183307ea0f0872,0xf264b92f224b92f2a4b1,0x26563e3225612f225592,0x66912f226946aa66abe3,0x6912b2c692270869442c,0x9b9aca6992f226992f2c,0x11f264c2baca4c92f2a6,0x632a4d8632c4d182ec4d,0x6ec58182ec58186e8580,0x2856ae720568632c5818,0x8579870c569830c568a7,0x6e0a32c579870c578a32,0xe1c2ca6e186e86e182e8,0x186ea6e182ea6e1c6ca6,0x86ec6e182ec6e0632a6e,0x2ca6d1870a6ba82ca6b9,0x246b0e7226b1870a6d28,0xe6b2832e6b3270a6b39b]
private def g253D8Page18 : Array Nat := #[0x6e9e2ca6e863226ea852,0xda82ca6c186ec6e982ec,0x6322738632a73282ca6,0xa726740a722740672a7d,0x326718a7267f0a7227f0,0x22722230670223027006,0x270aab066faab026f863,0x71183027118306709830,0x50632674867227d98306,0x8a322750a32674863227,0x22a676a32a676232a675,0x32a7721aa67706722772,0x30899e2a6778672a7706,0x48ea33048eae30490947,0x8b2e2ec8b45b088a1472,0xb2370c8b2330c8b2e6ec,0x143308b1472c8b1432c8,0x6b048cbfb0c8c147308b,0x7308c943308c947288cc,0x88f45ac68f45a868f14,0xc8f3faca8f147288f233,0x8f2330c8f2e6ec8f2e2e,0xd947248dc5b088d1472c,0x947308d943308dc33088,0xe2ec8fbfaca8f947248f,0x72c8fa330c8fae6ec8fa,0x24901472890147249014,0x89023328902372490233,0x96947309314330932372,0x3a330896a330496baac4,0x3aaca973ab0a952e6ea9,0xaaca97a330a972e6ea97]
private def g253D8Page19 : Array Nat := #[0x728982330a97ae6ea97b,0xca321f06910a32a8514,0xc89232ea89232ca89183,0x85b8aca85c5f2085a32e,0x6abeea8611f2a85ac6ea,0x1870c881830c88282ec8,0xa72a872e720870a32c88,0x32a9ca86ea9b8a32a888,0x28a518322a5186ea9d0a,0x4a6186ea9f1832ca5183,0xa698322a69832ca61832,0x2dee4b0232849f9832a,0xadee4b0adeecb02daecb,0xb0cafadeecb0adaecb0,0xeeab11830cb2acee4b22,0xcb110f2ab120f0ab12b,0xcb40a32cb320f0cb120b,0xb18a72ab1986ecb4182e,0x38a32ab39870cb19830c,0xadee4b69870cb39830cb,0xcee4b62deecb6adaecb6,0x30cb818706b82cee4b7a,0xcb71830cb71870cb818,0x6bba82c6bb9870cb8987,0xb99870abba82cabb9870,0xaa82ecbaa86ecb9a82ec,0xa832ebab5b28baa86ecb,0x8330c78a32abc2852eba,0xf22b590f2ab510f22b51,0x22c80672ac590f26b590,0xac81830ac8282cac80a7,0xc88a726c88a722c88a72]
private def g253D8Page20 : Array Nat := #[0xc986ecbe982ecbe98330,0x286ecbd282ecbd20f0ab,0x832ebd3270abd35b28bd,0x6ecbf182ecbf2852ebd2,0x2ac38632cc30a32abe18,0xec020b08c011f26c0063,0xc0a0b08c09850ec01830,0x1c3720c11850ec09830e,0xacf24c1ac924c1ae720c,0x6326c48632cc42872cc1,0x326c998322c98672ac50,0xe4dc9472edc1832cc998,0xdd9472edd9432eddae6,0xdf472e2df14730dd9433,0x13aec4e13aac4e11432e,0x3aec8e13aac8e12e2e4e,0xfacae114728e12e2e8e1,0x304e33aac4e31472ce13,0x28e323308e33aac8e323,0x6de1472edd3ff2ae3147,0xdfbaae6dfbaac6dfae6e,0x1baae8e53aae8dfbab06,0xae6e6e3ae2e6e194722e,0x4730de9472edea3306e3,0x728e22e2e8e23aac8e21,0x8e43aac8e42e308e694,0x8e0a32e8e794728e4233,0xe294722e29432ee0c32e,0xd8672ece22f0ecd1472c,0x982e6cf8672ece98530c,0xdee4d00632ccf982eccf,0x70cd21830cd20a72ed0a]
private def g253D8Page21 : Array Nat := #[0x2cd28632ed38a32cd218,0x4d18a324d30a724d10a3,0xd80a32eda182e4d4182e,0x81830cd81870ed81830e,0x98530d818330d81870cd,0x830cda8a32ed99830ed9,0x32edb0672ed89870cda9,0xe4e90632cdb8672cd906,0x6eb282ece82daece92da,0xe88632eec18706eb282c,0x98a32ceba86ece8a82ec,0x982e8ec982e4ec982e4e,0x82e8fa9e2e8fa232e8f9,0x706f12cac4f118328fa9,0x2cf10a32cf11870cf118,0xcf20a724f1982e6f38a7,0xf2984ecf4182ecf41870,0xd0a324f31870cf28a724,0x98324fd8a324fe9830cf,0x8530d52270ed498328fd,0x2e2d78672ed70672ed59,0x2eef8632cd7982ecd798,0xef018708eeacae6ed063,0xef282c6ed8a722ed8632,0x982e2f0982e6ee0a322,0x232e8fba32e2fb982e6f,0x82e2fc9e2e8fc1e2e2fc,0x328fc98322fc982e8fc9,0x22f48632cf5982ecf598,0x6f50a722f51870cf48a7,0xf698304f69c2c2f60a72,0x6ac726f6ac126f698704]
private def g253D8Page22 : Array Nat := #[0x8a728f698708f698308f,0x8304f7a872cf6aaf2af6,0x306f70a722f70a328f79,0x22f88a322f818706f718,0xd0114721011c530ff983,0x13af21011c70d011c30,0x11c30f010e72b011c70b,0x9870f021830f021c70f0,0xc30d018a32b049870b04,0x72b019c70b019c70d019,0x25029c70f019c30f018e,0xb051870f029830f0292f,0x60672f030a32b051870,0x88a32b0b0a325058632f,0x632f0b9870f089830f0,0x830f091c70f081c30f08,0x32f0c0632d0c1870f091,0x2b0a0632b0c8672b0986,0x714a82e7148632b0d067,0x161c70b14a82eb149c70,0x69870b16282cb1618707,0x182e9181870916a82c91,0x82cb171c70b15282eb15,0x2eb189c2cb189870b172,0xb17b270b158632b1898,0x1110e72b108e72310aaf,0x11282eb110e723113af2,0x90e727118e723118e72b,0x282cb190a723192e7211,0xa727198a723198a72b19,0x3231f8a72b1f1830b1f0,0xe30f183291f983271f98]
private def g253D8Page23 : Array Nat := #[0xb0f863230fb5aeb0da2a,0x1c1c70b128632b0f982e,0xa182e91cae2e91c3aac9,0x282cb1b1c70b1a282eb1,0x82eb1d1c2cb1d1870b1b,0x2a91d8a7291b8632b1d1,0x231e222a71e8e727141e,0x72018323200a7271e0a7,0xa80a72a830a72b261832,0x893f20a893b2ca842ac8,0x8a720a793f28a8ba2c8a,0x632aa9986eaa99830ca7,0x32aaa186eca9982eca98,0xc8a906320aa982ecaa06,0x4ab86320ab986eaab282,0xcb8a32acc86720ac0632,0xb0a72acaa82c6ca9830c,0x9c709219c2c7220a32ac,0x86e9240a72b248a72324,0x3c805c0080007c0001,0x60046c08080e0017a029,0x1e7038a069c0c1015302,0x8146826e049608ac1048,0x7a0c7017e02db05840a9,0x3e707860e981bf835d06,0x8244046908a210d82050,0xb414e028a04f409a212a,0x60b0bd017182d205810a,0x434886750cd019103120,0xf81d2839106fc0dae1ad,0x849104620103e787ab0e,0x47008bf113821f842d0]
private def g253D8Page24 : Array Nat := #[0x3225ac4ae09361224241,0xa30141027c84ec09b913,0x45678ab7151a29c85278,0xc02d185948b1a16022b7,0xc2817d82f4c5ce0b7816,0x86810cd8195c322462c0,0xc437246d88d911aae34b,0xeb41d10398471d8e0f1b,0x47ab0f371e503c347768,0x143fcc7f10fbe1f443de,0xd9215a421882e903620,0x8bb114c2258446c87b9,0xe0493091411fe23ac469,0x345262c4bdc96992af24,0xa0a13f2279a4ea49be9,0x533ca51148528ae50d,0x5c92b485610aac95262a,0xb43965d2c72583caf31,0x405da0ba1971e2da05ac,0x88430d860ccc0397be2f,0x4cb7194331e26344c579,0xc668f4d0519e5338e666,0xb76367c6c14d6a1a9b34,0xe351c33381a6f9cdd69,0x707464e7d1cdb3966725,0xde73b8a767cebe9d583a,0xf461e743ccc78c0f0b9,0x8e7c8cf811ee63d947a9,0xfe53f987e78fbc1f603e,0xd04ea07740b080d100a1,0xe68541095210641ba82d,0x247443087f50e4a19142]
private def g253D8Page25 : Array Nat := #[0x518d22e545728a75139a,0xf08f611d4238446ca8d0,0x49348da910d218a41847,0x129ea50f49e09379259a,0x4497cd2e125a84b1e95c,0x7124dc89aed348265e4c,0x53f227bf4f1c9da539ea,0xc2a2f944a285d5072a05,0x9bb5304a545493290251,0x554baa71547ea8654f2a,0x80ae255af2b2755ecaad,0xc5c5872b095606abf057,0x168bace8599eb2a963b2,0x16b7416d3ad855ad2b53,0xee15d60ba117362e435c,0x57c52f6a5e96bc8577ca,0xd6c0f980daff45f9abeb,0x1586264c41986530a560,0x590db1f263a6c69d8bdb,0x2acbdd96bb29f64ccc92,0x3bb6744cdb59a4b32666,0x5a3534486836cfcd9ed3,0xed591a9b35036978d24,0x62e6c2cd7c9ae835a66b,0x5b70b6c06d66da39b263,0x12ddedbb6b74a6e46dc1,0x87a707ae031bf3b7ae6f,0x1ca3391471dee325c553,0x44e849ced39bf7324e5b,0xadb7588ea8dd48ba5974,0x9dc7bb6d7696ec95d7eb,0x9af0c5e04bbed7792eec]
private def g253D8Page26 : Array Nat := #[0xcdc797ef281e453c6978,0x5ec83d6a7a9af489e813,0xb2f8b1f06bded7ba0f6b,0xedb7d82fa89f41be687c,0x1fa93f367e3efc45f7ab,0xb2ff29fd33f977eeefd8,0x3c804f0035ffc3fe17f,0x204c409080f3017a0294,0x2d03b606940c6815f028,0x17f82b9054209e413482,0xa0fac1de838706a60ca4,0x2b0a1213742488465085,0x2fd85db0b56162c2b585,0xa1b9c353866b0ca21854,0x3d10261f4c3d187690e2,0x47388cd115a21f442e88,0xe271c4d4896d126e2474,0x4f16022adc52e8a1513e,0x6208c0717de2f0c5be8b,0x6360c69e8d09197a31c4,0x191dba3a8c7238e031b7,0x82590211fee3ef47b78f,0xa44fc89090e9215e41d4,0xbb24ee492c8fb919d22e,0x9c8937526724ca498792,0xa5184a16940327aa4ea4,0x7b2ab654eca8594b9293,0xb3596212c225804ae195,0xe5e44ba597232dde5a94,0x5d309a60f4c16981d2fa,0xc56989d311a61f4c3698,0xa63f4c7698dd319a62f4]
private def g253D8Page27 : Array Nat := #[0x5d329a64f4c96991d321,0xcd6999d331a65f4cb699,0xa67f4cf699dd339a66f4,0x5d349a68f4d169a1d341,0xd569a9d351a69f4d369a,0xa6bf4d769add359a6af4,0x5d369a6cf4d969b1d361,0xdd69b9d371a6df4db69b,0xa6ff4df69bdd379a6ef4,0x5d389a70f4e169c1d381,0xe569c9d391a71f4e369c,0xa73f4e769cdd399a72f4,0x5d3a9a74f4e969d1d3a1,0xed69d9d3b1a75f4eb69d,0xa77f4ef69ddd3b9a76f4,0x5d3c9a78f4f169e1d3c1,0xf569e9d3d1a79f4f369e,0xa7bf4f769edd3d9a7af4,0x5d3e9a7cf4f969f1d3e1,0xfd69f9d3f1a7df4fb69f,0xa7ff4ff69fdd3f9a7ef4,0x5d409a80f5016a01d401,0x56a09d411a81f5036a0,0xa83f5076a0dd419a82f5,0x5d429a84f5096a11d421,0xd6a19d431a85f50b6a1,0xa87f50f6a1dd439a86f5,0x5d449a88f5116a21d441,0x156a29d451a89f5136a2,0xa8bf5176a2dd459a8af5,0x5d469a8cf5196a31d461,0x1d6a39d471a8df51b6a3]
private def g253D8Page28 : Array Nat := #[0xa8ff51f6a3dd479a8ef5,0x5d489a90f5216a41d481,0x256a49d491a91f5236a4,0xa93f5276a4dd499a92f5,0x5d4a9a94f5296a51d4a1,0x2d6a59d4b1a95f52b6a5,0xa97f52f6a5dd4b9a96f5,0x5d4c9a98f5316a61d4c1,0x356a69d4d1a99f5336a6,0xa9bf5376a6dd4d9a9af5,0x5d4e9a9cf5396a71d4e1,0x3d6a79d4f1a9df53b6a7,0xa9ff53f6a7dd4f9a9ef5,0x5d509aa0f5416a81d501,0x456a89d511aa1f5436a8,0xaa3f5476a8dd519aa2f5,0x5d529aa4f5496a91d521,0x4d6a99d531aa5f54b6a9,0xaa7f54f6a9dd539aa6f5,0x5d549aa8f5516aa1d541,0x556aa9d551aa9f5536aa,0xaabf5576aadd559aaaf5,0x5d569aacf5596ab1d561,0x5d6ab9d571aadf55b6ab,0xaaff55f6abdd579aaef5,0x5d589ab0f5616ac1d581,0x656ac9d591ab1f5636ac,0xab3f5676acdd599ab2f5,0x5d5a9ab4f5696ad1d5a1,0x6d6ad9d5b1ab5f56b6ad,0xab7f56f6addd5b9ab6f5,0x5d5c9ab8f5716ae1d5c1]
private def g253D8Page29 : Array Nat := #[0x756ae9d5d1ab9f5736ae,0xabbf5776aedd5d9abaf5,0x5d5e9abcf5796af1d5e1,0x7d6af9d5f1abdf57b6af,0xabff57f6afdd5f9abef5,0x5d609ac0f5816b01d601,0x856b09d611ac1f5836b0,0xac3f5876b0dd619ac2f5,0x5d629ac4f5896b11d621,0x8d6b19d631ac5f58b6b1,0xac7f58f6b1dd639ac6f5,0x5d649ac8f5916b21d641,0x956b29d651ac9f5936b2,0xacbf5976b2dd659acaf5,0x5d669accf5996b31d661,0x9d6b39d671acdf59b6b3,0xacff59f6b3dd679acef5,0x5d689ad0f5a16b41d681,0xa56b49d691ad1f5a36b4,0xad3f5a76b4dd699ad2f5,0x5d6a9ad4f5a96b51d6a1,0xad6b59d6b1ad5f5ab6b5,0xad7f5af6b5dd6b9ad6f5,0x5d6c9ad8f5b16b61d6c1,0xb56b69d6d1ad9f5b36b6,0xadbf5b76b6dd6d9adaf5,0x5d6e9adcf5b96b71d6e1,0xbd6b79d6f1addf5bb6b7,0xadff5bf6b7dd6f9adef5,0x5d709ae0f5c16b81d701,0xc56b89d711ae1f5c36b8,0xae3f5c76b8dd719ae2f5]
private def g253D8Page30 : Array Nat := #[0x5d729ae4f5c96b91d721,0xcd6b99d731ae5f5cb6b9,0xae7f5cf6b9dd739ae6f5,0x5d749ae8f5d16ba1d741,0xd56ba9d751ae9f5d36ba,0xaebf5d76badd759aeaf5,0x5d769aecf5d96bb1d761,0xdd6bb9d771aedf5db6bb,0xaeff5df6bbdd779aeef5,0x5d789af0f5e16bc1d781,0xe56bc9d791af1f5e36bc,0xaf3f5e76bcdd799af2f5,0x5d7a9af4f5e96bd1d7a1,0xed6bd9d7b1af5f5eb6bd,0xaf7f5ef6bddd7b9af6f5,0x5d7c9af8f5f16be1d7c1,0xf56be9d7d1af9f5f36be,0xafbf5f76bedd7d9afaf5,0x5d7e9afcf5f96bf1d7e1,0xfd6bf9d7f1afdf5fb6bf,0xafff5ff6bfdd7f9afef5,0x5d809b00f6016c01d801,0x56c09d811b01f6036c0,0xb03f6076c0dd819b02f6,0x5d829b04f6096c11d821,0xd6c19d831b05f60b6c1,0xb07f60f6c1dd839b06f6,0x5d849b08f6116c21d841,0x156c29d851b09f6136c2,0xb0bf6176c2dd859b0af6,0x5d869b0cf6196c31d861,0x1d6c39d871b0df61b6c3]
private def g253D8Page31 : Array Nat := #[0xb0ff61f6c3dd879b0ef6,0x5d889b10f6216c41d881,0x256c49d891b11f6236c4,0xb13f6276c4dd899b12f6,0x5d8a9b14f6296c51d8a1,0x2d6c59d8b1b15f62b6c5,0xb17f62f6c5dd8b9b16f6,0x5d8c9b18f6316c61d8c1,0x356c69d8d1b19f6336c6,0xb1bf6376c6dd8d9b1af6,0x5d8e9b1cf6396c71d8e1,0x3d6c79d8f1b1df63b6c7,0xb1ff63f6c7dd8f9b1ef6,0x5d909b20f6416c81d901,0x456c89d911b21f6436c8,0xb23f6476c8dd919b22f6,0x5d929b24f6496c91d921,0x4d6c99d931b25f64b6c9,0xb27f64f6c9dd939b26f6,0x5d949b28f6516ca1d941,0x556ca9d951b29f6536ca,0xb2bf6576cadd959b2af6,0x5d969b2cf6596cb1d961,0x5d6cb9d971b2df65b6cb,0xb2ff65f6cbdd979b2ef6,0x5d989b30f6616cc1d981,0x656cc9d991b31f6636cc,0xb33f6676ccdd999b32f6,0x5d9a9b34f6696cd1d9a1,0x6d6cd9d9b1b35f66b6cd,0xb37f66f6cddd9b9b36f6,0x5d9c9b38f6716ce1d9c1]
private def g253D8Page32 : Array Nat := #[0x756ce9d9d1b39f6736ce,0xb3bf6776cedd9d9b3af6,0x5d9e9b3cf6796cf1d9e1,0x7d6cf9d9f1b3df67b6cf,0xb3ff67f6cfdd9f9b3ef6,0x5da09b40f6816d01da01,0x103ce01a11b41f6836d0,0x37015e0c1682c0600e02,0x102701a007e060e8140,0x3a0f8081ed0a0100ed82,0xf817014d0200d0a585f0,0x1358370a0a404d84f080,0x3d0b000b41414c00064,0x51144202ad000a706420,0xec0301581707e17c170,0x2684402150c11e418012,0x742022e0886484820016,0xe000048401c0f0203e49,0x1504e60c4320611302c0,0x563042280580e1310f8,0xa04c160181f03815285,0x1059111372185012842,0x81b0160a83a0630c0928,0x80e218e100601004a406,0x683a4a4c098517a6180d,0x54080304a15406a0d01,0x214830840a84528a0877,0x4088a922a43417c25802,0x9614a1803e8492c21505,0x1d24e464218590a281c4,0x43861301a22418a0f401,0x21390490b23e4691b92e]
private def g253D8Page33 : Array Nat := #[0x721612da0ccb58158606,0x82c9c2210888760e868a,0xb1c43687547d19046158,0x310640a12409a02a1206,0x102598380d448a2a0830,0x4dc0938690942d1e904a,0x14b93e40981c8b30980d,0x6c9a4106714b22c43d00,0x570760e45a2050a44c02,0x12786b05e1cc324708f0,0x24918358044b0b917314,0x488ba1590a83e0412240,0x944a113fc21325059032,0x6a587e8941cbf9e41cbf,0xf8968457ee41b9eac611,0x90c7e124457d04b422bf,0x2f1b99a175e7b7236f9,0xd3cfa1168caf181499f1,0x65cf5b781973b57e065,0xf5f4196590982133b57e,0x2d075f5c25c7c3410809,0x4213a29ba131a47076f9,0xef6e84274537424b77b7,0xafdb0cba141f0b2e8496,0x918bc27ca99613e54c9,0x50745f807004cebe3d1,0x532b61f3e64ac7463878,0x78947cf048744ccdf7d9,0x7b37bf32d5a1c2328824,0x46f62807ccd398f55236,0x80cb6ddcd04233b3f6e8,0xef1891193ebf032d63e9]
private def g253D8Page34 : Array Nat := #[0x4818e3df26235741e232,0xc065b0a5fc0851fe2444,0xcde042abd6cf021421f3,0x4cb18929f58fc44ccac1,0x9985ff4a02a1434ffe55,0x6fe75943e1092aba0f00,0xb425be3443292b4ec1b2,0xd201378546aff2295082,0xe1427b69726122b9485,0x190b94de10548a81c3fd,0xf6edee1099da81caacd9,0xe41a7f84264f7a786846,0x2720faa6e42c272c6a07,0x26d06affe25a133f4293,0xe7d49115f2fb14a85b7,0xa07c96c83ca6f082a454,0xfa9220b94d072be12456,0xbad71c214455f8003524,0x38110401442f849101fd,0x243e3f90902424383ff9,0xd19ff452655408f8524,0xb3fdf5c4123ab4f6b185,0x2df2ca3ccca7cc0a4094,0xba664af3f97d818bb9a5,0x1ad0c24de4599de448fd,0x1983f25db8899d5c7e62,0x1330e07fb52474e5f909,0x3fe7e057513497fa207b,0xb81e7e4664f61c4884af,0x36687f39cd0981f6ad90,0xeed5099e020c9118fd09,0x1c2014a4cf09056858c1]
private def g253D8Page35 : Array Nat := #[0xe89666778ef5450ac7e3,0x2100a502f3f5cccd14f3,0x8bdb3d944f006a393f20,0x84142e9f4f4231988c1,0x40438bfca468810deffe,0xcf5fca2884ccea3f932c,0x5255a1d015277bd72884,0xf57822128e044dd419e1,0xbfca10196bfca101975f,0xc7fc9642010d4ed08212,0x405086cfffd90812e069,0x2b40a4aa7d1b06567ec7,0x55f94351ebfc64108970,0x1f5e849ba1260e044452,0x9b387319220d018f5c27,0x19612a833558d90a6a02,0x83d067c7fb04ca1350f,0xfe67c032cbf640424787,0x9abe609dc0ce87c46a3a,0x853998f5c28cebf94521,0x273e9cb696161eaa6ae5,0x5354c0a195e464b96d2c,0x48e169555a470a057c10,0x261efd6616d5fa552aab,0x85aaa004674b176c5b64,0xe8a22bc00465b1a01fe6,0x1ec36a5a41dbe8cd3094,0xb2384acb9ef596dd5949,0xff43b6eb848257c6db62,0x647b0d8eabac8f61803f,0xcd141f50b551486c755d,0xadbb0ea391e8c47c978]
private def g253D8Page36 : Array Nat := #[0x346216e93dc0a4b75b34,0x15a9c682225eee04817,0x2588c3f13052005373f3,0x5cd84481100f172e0931,0x8857d59882c48110cf8e,0xe46229981e4c916630b4,0xe218a029fd678186852f,0x31a34d6be02014b170c0,0x5fcc193dff36202174db,0x51e0e415c3cd34e0c9d,0xbd096587b912042a5bdf,0xb1fa1c652c7e13019abf,0x38f18911bcf302a381a4,0x7c319607cfc367b29154,0x48a4f942c2c2e772b1a4,0x11f720509b15848bb158,0x7e531cf89112ef2040a9,0xfc1671050d4f954ac42d,0xd7f5f0c8e8673b211323,0x432e78791232ae3fc122,0x635c440799a88e17340f,0xb7b60911a567cc891215,0x273ba48050b1fc4ee2cb,0x42188ceaab1949fc0424,0xf5c1a2a448717d1ddb42,0x5ffd414ac434ebf44437,0xcb0242a1a1fc8c456218,0x43f30e980a56f0106487,0x241090b4e9d9fef1d287,0x45b9c2a358ef2d047e7e,0x89d5dad4143d5e60c152,0x1614b86c54233ed41427]
private def g253D8Page37 : Array Nat := #[0x46dbdc8861296f123b1c,0x14a974f9da11a78f7cd0,0x1b9dbe04207846f7db08,0xf3a022e06987f0702902,0x241a7f898f5e03d42574,0x1021b0edc9941014d8e4,0x702d24a08112027f76a,0x6c243bc1672c5810f0f,0x4243572d3a251997eac7,0x485ffac12d090cfc5a49,0xd0af65a80855eb1f0550,0x4be4ad02153f23e11ba0,0xbed916a44fc8f846e834,0x66ad21a0879be4500a44,0xc4a0cba782c24052c3ff,0x67baf0149dddfd0656c7,0x5ce11b068d3f95b8b091,0x19b1fd9a6504341109f9,0x7f66a90580874e9b7a58,0xff963e02196fa4b41a4c,0xfbc4128e48ddecc48063,0x494aff5781986358589,0xcc79db7bc92d6bd0cdee,0x7262696d628da26ceb3,0x207b7a17089b387c72c6,0x365c6a826cd763e87a13,0x906848d03fc12216db25,0x70e18e5a0c8d30b1ff51,0x380e11a2bfead5cc5b39,0x1b83ea397b25c1a6debd,0x437aedd44d98bee70a65,0x19c8a21dfc9ecda9b10c]
private def g253D8Page38 : Array Nat := #[0x31e7f89844d9bd86cf92,0xa84c3cbd13404243476e,0xad70985ce2f6367f4611,0x767291a9e14378486b7e,0x84c3c410549ac590509a,0x52428dfd4302a4b7e082,0xa4030d36e3546931fa76,0xf7d7cfc19426a211fc18,0xeedc0042111005586885,0x8290a77dcc260d4b0ff8,0x3b09a19dfa702426be3b,0x4a1396070691e1a9e2d,0x1ee6a1a73c493f08f8e9,0x3883c0d2801f7a3f45fe,0xbfe5a0853b81a40bfe1c,0x66235bc00a8c6fc40a8c,0x8747fa08284a33620548,0xd1a36ecc74ff70b521c0,0xd76d4059a3acac7a6d98,0x44f24d20a1f1e420a193,0xecea8e84983f20685498,0xc06fb1df804047d04569,0x5092850dafbfc0b853a1,0x6df6a8dcc54bc523bfd,0x95ecb9032c9f50d9094a,0xe8fb46979944276a6814,0x48047ddf8ba42088c49d,0x4a7922242240d2e2c463,0x41290cfe82a36bdb202a,0x48a92277f01090997f00,0x2e9082231055afb02a4a,0x84d1c329e088c691d77e]
private def g253D8Page39 : Array Nat := #[0xf0f5731150878803be5c,0x193948c6e9f22fd0d0c6,0x4ddcca2a936f852c6a49,0xf8651549c7e318744153,0xc18a4030c9ffc05532fd,0xfb1c203a110d92ad911f,0x74fc00aa3a11176446cd,0x6e62303bf6719fb32873,0x4288d1ef0f1277c39099,0xe9dc488500fe4121669a,0x93ddbd7984160f372119,0xf8768433b945676faf2,0x394586e4785890f1a3c6,0xe82e984b53ec8387c488,0xf51a0faf98b51c1e344a,0xbefe44508ee1bfc342db,0x548264e4a33b0bd013d4,0xdd3a84ab8d251c5f7675,0x8459c35ac38be8d51ebc,0xd22c774a0af5c360cac3,0x17747b78b1a8f5f9341d,0xf983c6de60f1b798383a,0x267b794677a68b98174b,0xa684663bd30cef4d1730,0x9e9a200d3430766d7349,0xd171a68b1b7383e34d11,0x1de9a205b2f07642155,0xb2f07642b6ae8b9c0800,0x21f0a946e97e77a78505,0xb299ab5524a0c2ac100,0x2de0d2bfa6325bc112de,0x3f064c3b1f84db6745a9]
private def g253D8Page40 : Array Nat := #[0x45f6ee281d2558b45876,0x7ba1d8339ac3a6f0d58b,0x5475617ba17be0a27ba1,0x42b0dac6daa3ab0b58db,0xe54b43cc74bb6ce8907d,0x5159ac351fcc24b471d1,0xf7c144f742f743079a2e,0xa0eac2e37ea0eac2f742,0x6170a2d095d58b46487e,0x862f0c56c218b4916870,0x219d22bd8a8d2179ca98,0x28367867491752890fec,0x1ea514df5c68e5079c38,0x7858bc250bed0be2442a,0xae4a35b6c1d5486bc161,0x89fc448843bfb088a4e8,0x46afe18838725bcdaaa1,0x72922e16b48252c51bc9,0x112de0818c9f07c78817,0xce8dab567464b78225bc,0xd5da0e2d0ab93e41a58a,0xa94dc8cc98f90caed05e,0x893c2139c382bbc2ac65,0x518075862c18f017a586,0x544055d14a0c64547d05,0x31d32438450777aa2d3d,0x8cc2e7e3c10ac2c644de,0x3ab2a26da47ba17ba1fd,0x23f519ad200004e0dc6c,0xbd8fd637ac58837ac5a3,0x8d25102651a4af462ac9,0x8fbad0e1288132]
def g253D8 := limbs80 #[g253D8Page0,g253D8Page1,g253D8Page2,g253D8Page3,g253D8Page4,g253D8Page5,g253D8Page6,g253D8Page7,g253D8Page8,g253D8Page9,g253D8Page10,g253D8Page11,g253D8Page12,g253D8Page13,g253D8Page14,g253D8Page15,g253D8Page16,g253D8Page17,g253D8Page18,g253D8Page19,g253D8Page20,g253D8Page21,g253D8Page22,g253D8Page23,g253D8Page24,g253D8Page25,g253D8Page26,g253D8Page27,g253D8Page28,g253D8Page29,g253D8Page30,g253D8Page31,g253D8Page32,g253D8Page33,g253D8Page34,g253D8Page35,g253D8Page36,g253D8Page37,g253D8Page38,g253D8Page39,g253D8Page40]
def g253H8 := limbs80 #[#[0x2000000082007090000,0x490050400c04414c34,0x8204460508314310000,0x800880033020030c2002,0x1c06c05c2000070030,0x8604108220000314424,0x344c30874800c04c5002,0x1b5a11b35207d29a14,0x80031579dc002a28000,0x1,0x680000003b80000c116,0x2b3200000002af0551cb,0xe12842609c2a90080028,0x3c00000001337400039,0x47000248a22a26d,0x4c40023c400110c0000,0x3d40013d000000009623,0x66144000003bd4000452,0x3980028b11b40021982,0x17000000140d0b400104,0x1a70000003139194003,0x2b7132e9f42cc0000000,0x30021c00012233849400,0x316f43ca51318003073,0x10b00000030d000102c0,0x3f00010c800122d8243b,0xc00e4000003134000003,0x24a43a84a20800780021,0x11e80000021ec00,0x100c000003184000000,0x21ab4362970ee460a480,0x4c01a426b1640039f800],#[0x144383fa640001f8,0x2aa80000000000,0x2eb28d0a83ed84d06789,0xab3e8000000000000003,0x2f91c4000c783280024,0x215000000000000,0xd4003273a6935e8ac000,0x44821073433611039fd2,0x8480034180000000003e,0x880032c205c000200000,0xf4b09600000012a23793,0x27c48c2f12470511933c,0x7314d0cc000000003031,0x8d0fc0000000000023,0x46a42000331c00145800,0x4e19e45400136b37c47e,0x4001242048431a582fe0,0x7400030c0029e400101,0x346533c000002124001,0x2414000000000000c7c0,0x334800239233000000,0x8b4841d92901a2958044,0x80840000000020f91b98,0x8834c0000012b34b,0x82e417400000000023c,0x1a421dc2240002840014,0x9317c0000000032f7bd,0x40000030270eb44b85c,0x21f40011f00004,0x12543241ac00000,0xb40023f815d2bb3081cc,0x1a9ba951e63cb2d80003],#[0x2e29f03c3b63317219a2,0xf50073bfa80a2d1d143b,0x49f0ac00000098c1153,0x2381484762a713c00000,0x309b0f31e0000002,0x20c0024bc00136c0,0x31124a8550a0001a4c00,0x5e4280000014c8002002,0x2130003b,0x205490003222a3d8a,0x23a40000023da0c4000,0x292e11d17b81b0dca180,0xb91bda042094ac00,0xdc1100032602770f4000,0xf3ac00125c0d5a45a3a3,0xe000325000000324e3f,0x3280000000000000,0x706d2bc4010bd38f2100,0x3e000327a41000049a4b,0x28953853062c4234,0xc358354000a600000000,0x18302195d33745c8431f,0x2d2c800321703992a478,0x81b22d20a481c0020281,0x2de42c00015a38241c05,0x32ee1d40012b4000367,0xf29f18c0000033958b80,0x44400346e0353a001fa7,0xd8002188000000000063,0x825a0180000000000030,0x116800034528]]
private def g253D9Page0 : Array Nat := #[0x501104c9104c11048510,0x5411050d105091050510,0x5511054d105491054510,0x5911058d105891058510,0x5d1105cd105c91059510,0xd89109d9105d9105d510,0xdc910d9510d9110d8d10,0xdd910dd510dd110dcd10,0x5092050520501204c520,0x54d20549205452050d20,0x58d20589205852058120,0x5cd205c5205952059120,0x9d9205d9205d5205d120,0xd9520d9120d8d20d8520,0xdd520dd120dcd20dc520,0x50921505214c921dd920,0x5912158d215852150d21,0x5d9215d1215cd215c121,0xdc121d9121d8d219d921,0xdd921dd521dd121dcd21,0x50930505304c93048530,0x54930545305413050d30,0x58d30589305853058130,0x5c9305c5305953059130,0x9d9305d9305d5305d130,0xd9530d9130d8930d8530,0xdd530dd130dc930dc530,0x589315853150931dd930,0x5d9315c9315c13159131,0xdc131d9131d89319d931,0xdd931dd531dd131dc931,0x9d9325d932589321d932]
private def g253D9Page1 : Array Nat := #[0x48540dd932dc532dc132,0x54540509404c9404c540,0x5914058d405894058540,0x5d5405cd405c54059540,0xd8940d85409d9405d940,0xdc940dc540d9540d8d40,0x4c941dd940dd540dcd40,0xd89419d9415d94158941,0x48550dd941dc941dc141,0x58150505504c9504c550,0x5c9505c5505895058550,0xd8950d85509d9505d950,0x48560dd950dc950dc550,0x50960505604c9604c560,0x58d60589605856050d60,0x5cd605c9605c56059160,0xd9160d89605d5605d160,0xdcd60dc960dc560d9560,0x589614c961dd560dd160,0x5d1615c9615c16158d61,0xdc161d9161d8d615d561,0xdd561dd161dcd61dc961,0x5d5625cd625c56258d62,0xdd162dcd62dc562dc162,0x4cb604c76048760dd562,0x58b6050f6050b6050760,0x4cb615cf605cb605c760,0x5d3615cf615cb6158f61,0xbbedfafe7f9ee6f5cf62,0xdbf5fcfeffbfafdbeef7,0xedfafe7b7fdfb7ddef77,0xf7bddf6fbfefbbdeefba]
private def g253D9Page2 : Array Nat := #[0xfcfeffbbedfafeaf9fdf,0xffbfdff3fbfebf9fdff6,0x6588a20508840e1047ff,0x6b4840535969c1e0a41,0xc806b58406b54406b504,0x658c06654c06650c0664,0x515d4049e1004961006,0xd8049e14049614051dd4,0xb5440eb4840d1dd80515,0xd15c80e35080eb5840e,0x900e35500c9e0c0d1dc8,0xb4841c9e140c96140e35,0x1dd5481eb5841eb5041e,0x501c9e0c1d1dcc1d15cc,0x15d81dd5941c9e101dd5,0x285080284c8011dd81d,0x10010dd00105d0028548,0x8e14008614008e100086,0x8618010dd80105d800,0x8110dc81105c8108e18,0x861412255012250c108e,0x208e18108618108e1410,0xcc2105cc21c54c208e08,0xdd82105d8208e10210d,0x3105c8308e1820861821,0x8c31858c308e08310dc8,0x8590310dcc3105cc318d,0x318594308e10318d9031,0x14310dd43105d4318d94,0x2e1c08261c088e04088e,0x24f5c824261c14f5c814,0x1c34261c349e0034261c]
private def g253D9Page3 : Array Nat := #[0x5e1044261c5c86045c2e,0x44de1044d210442e0c44,0xc6c2e18442e14442e10,0x26186c26146c26106c26,0x28261c18e5cc188e0418,0x438261c28e5cc288e04,0x8604602e1c38261c388e,0x482e10482e0848261c60,0x10702608702e18482e14,0x261c2c26187026147026,0x64261c3cb5d83cddd03c,0x84c261c64b5d8648604,0x2e184c2e144c2e0c4c2e,0x74261474260c74260874,0x468261c40b5d8402618,0x2e0850261c68b5d86886,0x782e18502e10502e0c50,0x1878261078260c782608,0x2e10542e0c542e085426,0x588604589600582e1454,0xc7c26087c261c585610,0x1dc48426147c26107c26,0x86359086958886954885,0x48a29508a09e18849618,0x1dcca115cca29588a295,0xa09e10a19d90a19590a1,0xd4a115d4a19d94a19594,0x7608d09600d0bdd8a51d,0xb8261cd0bdd8d05610d0,0xce0f548e0f508e05e10,0x2618e02614e02610e026,0x8c76188c7e148e15908c]
private def g253D9Page4 : Array Nat := #[0x1098fdcc98f5cc987e18,0xfdd898f5d899b594987e,0xaa9e00a87e1898761898,0x90a97590a8fdcca8f5cc,0xfdd4a8f5d4a87e10a97d,0x90ddd090e5cc907e14a8,0x1cace5ccac261c9c261c,0x7608d49600d42e1cac26,0xbd1e00bc9e00bc261cd4,0x18bc2e14bc2e10bc2e04,0x2614e42610e42604e42e,0xb0b5d8b0d5d0b02618e4,0x8d88604d89600d8261c,0x2e04c0261cd8b5d8d876,0xe82e18c02e14c02e0cc0,0x18e82614e8260ce82604,0x9600dc261cb4c5d4b426,0xc42e04c4261cdc7608dc,0x4ec2e18c42e10c42e0c,0x2618ec2610ec260cec26,0xc82e04c91e00c89e00c8,0xcc2e14c82e10c82e0c,0x2604f0261ccc7608cc96,0x542614f02610f0260cf0,0x495664c9549e05551dc5,0xd59556658d56650d55d5,0x549619551dd95515d955,0x896264c9609e05609e19,0x650d611dc9619d896195,0x619d9161959162658d62,0x15611dd5619d95619595,0xf50d486e0d4254c9409e]
private def g253D9Page5 : Array Nat := #[0x65558d646e0d586e0d49,0xd91558d909601906e0d,0x2609a0261d9056119066,0xa02615a02611a0e50da0,0x89465549466e01442619,0x661144edd144e5d14655,0x44e5d9446e15446e1144,0x14c6e1944661944edd9,0x660d949601942e1d689e,0xa42605a49e017c261d94,0x15a42611a4e58da4e50d,0xf591506e09502619a426,0x6c6e19506619506e1551,0x956c6e116c6e096e6e01,0x6e156cedd56d5d956d55,0x98960198261d70d5d170,0x580261d98660d988605,0x2e19802e15802e09802e,0xa82615a82609a82605a8,0xd9c96019cb5d9742619,0x2605ac261d9cb5d99c66,0x882619ac2611ac2609ac,0x9882e05891e01889e01,0x96018c2e15882e11882e,0xb02605b0261d8c660d8c,0xa0c2615b02611b02609,0x4592494592210dc62215,0x58260a58261e48561249,0xca14261a58261658260e,0xd5da185e16182e1e14fd,0x245e1a18561a18ddda18,0xca4c2e1e24b5da254592]
private def g253D9Page6 : Array Nat := #[0xb5da4c56124d45924cfd,0x5c260e5c26065c261e4c,0x1e28261a5c26165cd592,0x260660261e505612502e,0x60261660d59260260a60,0x162cddd62c5e0a2c261a,0x260664261e545612545e,0x40261a64260e64260a64,0xa40f20a402e06407e0a,0x2e16402e0e402e0a40fe,0x44561244860644960244,0xe68260a68260668261e,0x958a9c9e069c26166826,0x9d1dce9d1dca9d9d8a9d,0x969d9d929d95929c9e0e,0x4616b85612b89602b9d5,0xc0260ec0260ac0261eb8,0x1ea42e1e94261ac02612,0x261ebc4616bc9602bc2e,0xc42612c4260ec42606c4,0x2b42e0ab02e06b0261a,0x260ac82606c8261eb496,0x14260f14260b14fdcacc,0x1714b59714261314b593,0x4592dc2e1ed5758ad426,0xe99e02e89e02e8361add,0x13083e16e83e12e8bdd2,0x260f1826071836170836,0xe0261718261318b59318,0xb1c26071c9e02ed4592,0x26171cb5971c26131c26,0xc360b0c3e16f03e0af0]
private def g253D9Page7 : Array Nat := #[0xb202607207e0b003617,0x360b10261720260f2026,0x24260b24260724361310,0x1f8505c784261324260f,0x261f90261f8905c78826,0x8cf5cb8d758b8cb593a0,0x93942e1f8c261f8ce5cf,0x261f94361b94d5d39545,0xa43e179c3e139cb5d39c,0x13a4b593a42e0fa42e07,0xd5d3994593982e17a42e,0xa82e0ba82e07a8261f98,0x52c5e11102e17a82e13,0x260d2cf5092d05852d05,0xf826192c26152c26112c,0x18fa250cfa84c8f88e00,0x84c9048e01048e18f886,0x58d8d05858d06850906,0x91058591050dcd0505cd,0x8e04f50dd5048e11058d,0xf47610f6558cf6550cf6,0xd8f47e14f4fdd4f47e10,0x1590fc7e0cfcfdd8f4f5,0x8261d08261d007e14fe,0x514261d248605242e1d,0x2e11150e05142e01148e,0x302601302e19142e1514,0xd10c2619302615302611,0x860528261d0cb5d90cdd,0x182e0118261d28b5d928,0x1342e19182e15182e0d,0x261934261534260d3426]
private def g253D9Page8 : Array Nat := #[0x38261138260d38260138,0x51c2e011c8e051c2619,0x2e151c2e111c2e0d1d0e,0x20561120760920860520,0x113c260d3c26013c261d,0x2609dd0585dc26153c26,0xb82619dc2615dc2611dc,0xd5b98d91b98591b90dc9,0x8605d42e1dbc8e15b90d,0xe02601e08e05c8261dd4,0xd1c02619e02615e02611,0x2601e4261dd88605d8dd,0xe82619e42615e42609e4,0x19e82611e82609e82601,0xe05cc2e01cc8e05cc26,0xd02e15cc2e11cc2e09cd,0x1dd05611d0660dd08605,0x2611ec2609ec2601ec26,0x80260e80260a802615ec,0x1e702e1e6c261a802616,0x260e84260284261e7c2e,0x742e0274261a84261684,0x288261e788606782e0a,0x260f4c260b4c260a8826,0x2826174c26134cb5934c,0x3508e072c2e1f29558f,0x261350b59350260f5026,0x318e07308e0730261750,0x13443e1730bdd7303e13,0x260b5426035436174436,0x48360f48261754261354,0xf58260b582603583617]
private def g253D9Page9 : Array Nat := #[0x26035c6e0f4026175826,0xac26135c260f5c260b5c,0xd3ace5cfad558facf5cb,0x2e03b42e1fac261facd5,0xb02e17b42e13b42e0fb4,0x3b83e17b0b5d7b03e13,0x2e17b82e13b82e0bb82e,0xbcd60fbcd60bbcd603bc,0x8e00f58a00260600d617,0x261a00261600261200e5,0x4261604261204260204,0xdf6558df47e05f4261a,0x7dd9f571d9f47e15f65e,0xf0b5d9f08605f09601f1,0x1f8bdd9f87e09f82a1d,0x7609fcfe09f82e05f82e,0x8260208261dfcbdd9fc,0x1370260f702607702606,0x260f7426037426177026,0x687e0b60261774261374,0x13782607782603783e1b,0x26077c26037c26177826,0x8026038026177c260f7c,0x3c0261380260f802607,0x2e17c02e13c02e07c02e,0x6d58806d54806d50804,0x880ed5480ed4c80ed590,0xdd8c0ed58c0edd880ed5,0x1ed4c81edd940ed5940e,0x81edd881ed5881ed508,0xd60c1edd8c1ed58c1ed6,0x1ed6101edd901ed5901e]
private def g253D9Page10 : Array Nat := #[0x9402c58c02da181ed618,0xc58812c54812c4c812c5,0x12cd8c12c58c12cd8812,0x822c4c822cd9412c594,0xc58c22cd8822c58822c5,0x32cd9022c59022cd8c22,0x8832c54832c50832c4c8,0xc59432c59032c58c32c5,0xaa5880aa5480ace040a,0xd4092dd00925d00a758c,0xae1408a614092dd40925,0x8a618092dd80925d808,0xd81525d41525cc14ae18,0x2dcc2525cc26a5882525,0x252dd02525d024ae0c25,0x18252dd82525d825e594,0x25cc36de0034ae1824a6,0x3525d034ae0c352dcc35,0x14352dd43525d4352dd0,0xa60c5d2dd83525d834ae,0x5d25d45d2dd05d25d05c,0x9445258c44a6145d2dd4,0x25946d258c6d254c6d25,0x292dd829e5942a758c29,0xd038ae083ace0438a618,0xad9439a594392dd03925,0x38ae14392dd43925d439,0xd060a608612dd83925d8,0x25d461a594612dd06125,0x48ae0848a614612dd461,0xc3d2590492e0848ae18,0x25d83cae143d25d43cae]
private def g253D9Page11 : Array Nat := #[0x4ca6146525d464a60c65,0x94752594752d944d2594,0xae0c40ae0842c604412d,0x41261c412dd84125d840,0x850a60c68a608692a1c,0x2218512e0850ae1850ae,0x592e0854ae08552e1851,0x8486d54486d4c484a608,0xd59486d58c86d54c86d5,0xa2d544a2d504a2d4c4a2,0x4ca2d50ca2d604a2d584,0xd594a2d60ca2d58ca2d5,0x82c58482c54482d614a2,0x4c82a58882a54882a508,0x25d4812dd08125d08275,0x80ae1480a614812dd481,0x1880a618812dd88125d8,0x25cc8aa5888aa54888ae,0x96c5849525d88925d489,0xd094ae0c96a58896a508,0x2dd89525d8952dd09525,0xa6a508a4ae1894a61895,0x8ca5a58ca6a588a6a548,0x2dd0a525d0a4ae0ca5ad,0xa525d4a5ad94a5a594a5,0xd8a525d8a4ae14a52dd4,0xa594d0a60cd1a58cd12d,0x8d2594e1258ce0a614d1,0x8c9aa50c9aa5948ea58c,0xa58caaa54caaa50caaa5,0x90ae149125d492a594aa,0xd89cae049cae189125d8]
private def g253D9Page12 : Array Nat := #[0x25d0acae04ad2dd89d25,0xadad94ada594ad2dd0ad,0xd8acae14ad2dd4ad25d4,0xa594d4a604d52dd8ad25,0xd8ae14bcae04bca614d5,0x94e92594c0a614d8a60c,0xae0cb6a608b4ae04b525,0xb5261cb52dd8b525d8b4,0x4c4a60cdca604dd2a1c,0x2e0cc52e04c4ae0cc4ae,0x54a614cca60ccca604cd,0x956d60556d50556d485,0xd59156d60956d58956d5,0x62d48562d61956d61156,0x4962d50962d60562d505,0xd59162d60962d58962d5,0x42c50542d61562d61162,0x8d42a54942a50942c585,0x2dd540ae1140a6114275,0x4125d940ae1540a61541,0xc948ae1940a619412dd9,0x758d48ae09492dc94a74,0x4925d948ae15492dd54a,0xc958ae1948a619492dd9,0xa591652dc9652dd1592d,0x91a59190a609912dd165,0x1178ae0978a611912dd1,0x2589a12549a12509a0ae,0x4e758d4cae054d2591a1,0xd94cae154d2dd54e4591,0xae194ca6194d2dd94d25,0x5d25d95ea5895cae055c]
private def g253D9Page13 : Array Nat := #[0x8d6a750d68ae05692dd9,0x25d169ad9169a5916a75,0x692dd568ae11692dd169,0x91952dd96925d968ae15,0xae117ca611952dd195a5,0x6e75916e7e096d2595a4,0xd570ae0970ae05727e11,0x2dd97125d970ae15712d,0xa92595a8ae0980a60999,0x984a6119ca6099d2d95,0xae1188ae0988ae1184ae,0x8ca6098d2e11892e0988,0xa12c58612c54610a611,0x2dd6124592112dca1245,0x112dda1125da10ae1611,0xca1ec5861cae1a10a61a,0x450a212dda1d25da1d2d,0x21ad8e21a58e212dca22,0x9621a59622459220ae0e,0x25da20ae16212dd621ad,0x48a60e49a58e492dda21,0x9659258e58a61649a596,0x458e18ae1614ae061525,0x4ca60e4ca6064e45961a,0x62925965d258e5ca616,0xad9629a5962a459228ae,0x2925da28ae16292dd629,0x1651a59650a606512dda,0x45962cae1a38ae1638a6,0x32461230ae0e30ae0632,0x1e31261e312dda3125da,0xae0e3ca60e54a606552a]
private def g253D9Page14 : Array Nat := #[0x9ca61644a60e44ae1a3c,0x869ed5069ed4c69ed486,0xd4ca9ed6069ed5c69ed5,0x9ed5ca9ed58a9ed50a9e,0xce9ed58e9ed50e9ed60a,0xd5d29ed5929ed60e9ed5,0x8ec5868ec5068ed6129e,0xe8d2dce8ea50a8ea4ca,0xae128ca6128cae0e8ca6,0x8ca61a8d2dda8d25da8c,0x8690ae1e8ca61e8cae1a,0x2dd290ae0a912dca92c5,0x912dda9125da90ae1291,0x1e90a61e90ae1a90a61a,0x25da98ae0a992dca98ae,0x98ae1a98a61a992dda99,0xcaa2c5c6a0ae1e98a61e,0xad8ea1a58ea0ae0aa12d,0xa1ad92a1a592a0ae0ea1,0xdaa125daa0ae12a12dd2,0xa60ab8ae1ea0a61ea12d,0xb92dd2b8a60eb9a58eb8,0xaa925caa8a61eb8a612,0x25d2a8ae0ea925cea8ae,0xa929daa925daa8ae12a9,0x8ac1258ac124cac0ae1a,0xae06952d8ec1258ec12d,0x952dda9525da96a58a94,0x1e94a61e94ae1a94a61a,0x2dcea6a5caa4ae06a4ae,0xa525daa4ae12a4ae0ea5,0x6bcae1ea4a61ea52dda]
private def g253D9Page15 : Array Nat := #[0xa61ebca612bca60ebca6,0xacae0ead25ceacae06ac,0x6b0ae1aad25daacae12,0x2e06b12606b0ae0ab0ae,0xb4a606b52e0ab1260ab1,0x16cda596ccae0ecca60a,0xad8ad1a58ad2c586d0ae,0xd1a592d2750ed12dcad1,0x12d0a612d12dd2d1ad92,0x2dd6d1ad96d1a596d0ae,0xd0ae1ad0a61ad0ae16d1,0x8ad9a58ad8ae1ed0a61e,0x2dceda450ed92dcad9ad,0xd9ad96d9a596d8ae0ed9,0x1ad8a61ad8ae16d92dd6,0xa58ae4ae1ed8a61ed8ae,0xf5a596e5a592e5a58ee5,0xef525cef525caf5a58a,0xae12f525d2f5a592f4ae,0xd4ae16f525d6f5a596f4,0x8ee8ae16d5a596d4ae06,0xa5cee9a50ee9a596e9a5,0xf925cef9a50f09a5d6e9,0x6e1250f1925d6f9a596,0x2dd6e1ad96e24592e0ae,0xe0ae1ae0a61ae0ae16e1,0x92ecae06ecae1ee0a61e,0xde02fcae16ecae12eda5,0xfd25d2fda592fcae06fe,0x16fd25d6fda596fcae12,0x25d701a59701a5d6f0ae,0x84ae1304ae0f04ae0705]
private def g253D9Page16 : Array Nat := #[0x8b88ae178525d78525cf,0x25d389a5938925cb89a5,0x9125cf9125cb91a58b91,0xcf95250ba0ae179125d7,0x250fa5a50f9d25d79525,0xfec58d06c58cf9258d2d,0xd10925d108ae010aa58c,0x25d908ae15092dd5092d,0x28a615252dd5252dd909,0x89dcae09c4a61528a60d,0xc589bac509b92591dd25,0xbcae01bd25d9b6c591ba,0x11bd2dd1bdad91bda591,0x25d9bcae15bd2dd5bcae,0xd5a591d4a601d52dd9bd,0xd5c0ae09c0ae01c0a611,0x2dd9c125d9c0ae15c12d,0xd0a601d0a609d8a601d9,0x8e812d8a81258a80a609,0x25da6ea58a6d2d8e8125,0x712dce70ae0270a61a6d,0xda7125da70ae1670ae0e,0xa6167ca60e7ca6027d2d,0x29a59328ae0328ae0b34,0x932da58f2cae032cae13,0xae0338ae172cae132da5,0xf6ae05f4ae0b3cae033c,0xf652dcf65258f72ae15,0x25cf74ae17652dd764ae,0x74a6177525d774a60f75,0x768ae0760ae0361258f,0xa60778ae17692dd768ae]
private def g253D9Page17 : Array Nat := #[0x6cae076ca6177925d778,0x780a60f80a60780ae0f,0xe59416e58c15260f8126,0x36e58c36e54c36e58c26,0x9482e5d436e59436e5cc,0xe61482e5d482ed9482e5,0x82e61882e9d882e5d882,0x948ae58c8ae54c8aea18,0xe5cc96ed8c96e58c96e5,0x96e9d896e5d896e60c96,0x8ca6e54ca6ea1896e618,0xe614a6e594a6e60ca6e5,0x4ae6049ee59492e54cba,0x966e5095ae5894ae549,0xe58a12e5d54ee5954ee5,0x1eed9612e59612ed8a12,0x8e22ed8a1ee58a1ee4ca,0xe6062ae58e36e59622e5,0x2ae5d62ae5962aee062a,0xe32e60632ee162ae616,0xe58a92e50a92e58e8ee6,0x9ae58a9ae4ca9ae59292,0x8aa2e9da9ae5da9aed8a,0xe58ad2e50ad2e592a2e5,0xdae5d2d2e592d2e5cad2,0xd6dae596dae5cedae58e,0xe5d45ee5d836e601bee5,0x42e60842e5943ee5903a,0x4cd2e61c96e61c82e610,0xe61c9ee9d89ee5d89ee5,0xaee610aeee04aee604ae,0x14aee614aee594aeee10]
private def g253D9Page18 : Array Nat := #[0xe610b6e60cb6e604b6ee,0x2ae59636e5d94ee5097a,0x1e32e5963aee1e2ae61e,0xe5ca92e5da8ee5ce8ee6,0xa2e5ca9ae5da92e5d292,0xd2bae5daa2e5d2a2e5ca,0xed8aaae58aaae4caaae5,0x96e5da96ed8eaae58eaa,0xdaa6e5cea6e58ea6ee1e,0xe5d6d2e60ab2e606b2e5,0xf6ee0ef6e60ef6e50ef6,0x16f6e616f6ee12f6e612,0xe60f06e60706e5d6e2ee,0xbeee01bee50b8ae61306,0x15beee11bee611bee591,0x300002e58e72ee15bee6,0x76002e40116005d001,0x1b100be8057802880118,0xaa02420110807b403a40,0x4057202a70145809c004,0xd9406800312017d00b6,0xfa00f6c077403a401c30,0x702428118c087c042301,0x55f029981420099a04a,0xc1c05db02d4016540af6,0x880d0a0671032d818ec0,0x1ca00e0806e7036101a,0x3e081e700ee8075f039d,0x4f041c820680ff007e30,0x608c704568220810dc08,0x12f6096504a58249011e,0x9dc14860a0d04eb026a0]
private def g253D9Page19 : Array Nat := #[0x882c2815d20ab9054c02,0x5d982e5416e60b4e059,0xc75062b830c417f20bd8,0x380cfd066f032d8191e0,0xc1ba80dae06ba035341a,0x3a041cc80e400710037f,0x8703be41dce0ec707508,0xa07dd03e481eae0f3a07,0x106508218409820140fd,0x25e110a0871842cc2112,0x9c238211a008c2045602,0x49542470121d0900047,0x98d04bc8258c12a3093c,0xb209cf04df826c413390,0x6143e0a0b84fc427a213,0x2a1014ec0a630525c28c,0x7282b2a15780aae854c0,0x60598c2c72161c0afa85,0xb8805bb82d8616a60b4,0x7c70bcf85e142eb81732,0x2618710c20860ac2fdc1,0x4321a18ec0c68062c431,0x66ec3330197e0caf864f,0x3e86948346019f50ced0,0x70d9506c0435ba1a9f0d,0x1bd80de106e5836f21b4,0x91a1c640e1e0706c37fc,0xbc3a061ce70e61872a83,0x877143b461d760eac874,0xf44079a03c761e100ef7,0x2a0f7e07b7c3d8a1ea20,0xa1fc50fca87db83e981f]
private def g253D9Page20 : Array Nat := #[0x40ee2055101b080383fc,0x4d0420a20e4106288270,0x4086a84326216d10a908,0x112c888d8441221e610e,0x2f0116908ae04530227b,0x16236711a308ca046142,0xc482223eb11e508e9c47,0x933049502486122f090b,0xc4095884a8e251d127a8,0x413050978c4b96259e12,0x26c11351899e84cac263,0xefc2754139b09c344dca,0xe0503a27fb13e889ea04,0x8a390517a2897142f0a0,0x4d08a60052b629391482,0x4b151b8a85c53d029d51,0x82add155c0aa3054da2a,0x57082b6315a18ac7455f,0xfc581a2be815e28ae94,0xe0b33459542c8a16338b,0x16bd8b5785a7c2d24167,0xe0516f88b7705b6c2d8f,0x442e8617318b8f05c522,0x5e4e2f0c17720bb145d,0xbf7c5f6a2f9417ba8bd3,0x438c1ac6094303018028,0x918930c44061c830c318,0x31e718df0c66c62dc314,0x51e326d19250c8b06428,0x10663e32f6196b0cac86,0x8cf2c674e338b19b78cd,0xa488d180685a341119fa]
private def g253D9Page21 : Array Nat := #[0x4a1a910d41869c634c11,0xa35dd1ad90d6586ad635,0x6d0e36671b220d8b06c0,0xcfc6e3636f21b678dab4,0xd8def86f3c37741bac0d,0x1c3c8e180708038201bf,0x90e1c730e338716c3897,0x42397e1cb08e500724e3,0x743c39f91cec8e6f873,0xeb14754c3a821d318e92,0xb50ed30764a3b071d738,0xd1df78ef2877583b8c1d,0x3cac1e410f16c78743c0,0xb003d591e950f4007992,0x907c123de61ee20f6647,0xfad07d1a3e6f1f238f8,0xfb58fd2c7e423f001f6b,0x40200d0ff647f5e3f931,0x240e3205c9025080d440,0x83ac41a720b6104e8821,0xb208556427f212290828,0xd10dac867e4317217290,0x222f910d4881243d121c,0x529227d1133c8944447c,0xf645e322de1164c8acc4,0x8cf6464f231b1184c8b,0x1c688dec46d9235d91a7,0xe411ea88f18477123a19,0x9243492110904a47f223,0x49302484923849150488,0x374499424be1258c9296,0x3494a84a202500927609]
private def g253D9Page22 : Array Nat := #[0x12c9495de4ac7255412a,0x5ee92ed0971c4b6825a4,0xa1263b1314498544c082,0x4d19267a1338899884c,0x9b9e4da726c3935909a8,0x9f89cb24e332709937bc,0x413c709de24ed7275493,0x27e593e949f044f5e27a,0x8528361410ca0284ff2,0x5a5101287614310a1545,0xca342518828b994568a2,0x48e0a430520528f09471,0x6d94af0a5285270292e9,0xc29b014ceca62c530029,0x53f429e594ed4a722537,0x93854772a3115108a83c,0xe8aa4054f82a6f152f8a,0x956ccab1c55722aac154,0xb1a1585cac0a55e92ae6,0xe22b6195a90ad0a565d2,0xa574e2b9c95c68adfa56,0xafe057d02bd495e2caed,0x204b0bc58352c119601c,0x816458b1da58c62c5096,0x2cdb16664b2e8594b2c9,0xa672d241687cb40a59e8,0x365af72d6d96ae8b5285,0xb7485b842dad96cfcb6,0x7104b8465bff2df216f1,0x7297324b9525c8d2e331,0x62eab174f8ba485d042e,0x5def2ee8976acbb225d7]
private def g253D9Page23 : Array Nat := #[0xd6a5e872f2e178c8bc24,0x90be6c5f0c2f7617b40b,0x97fd8bfac5fab2fc317d,0x4a981f8c0b6603f300f,0x38308e18400c1bc60bb3,0xe61b330c3985acc2a861,0xc4a262383109187ccc39,0xc9cc5fa62cd315698a00,0x818ed8c720636931a898,0x322c190bcc82663f231e,0x4f8326c192e0c9306478,0x58658432b399528ca3e6,0x8cc58660e32fc19734cb,0x9b7ccd666688332e1991,0xc119d84ce92672a337f9,0x1340719fa4cf9867a833,0x68b7344b9a1ecd0a4683,0x2d2694434921a408d1ae,0x30d3d669be34ce9a608d,0x9aa1cd4bc6a4035109a8,0x5999ac3cd5f66ae13556,0xd535dc9ae54d6d66b473,0x46c54361b1b03cd7e26b,0xda086ce936609b26cd8e,0x6a0db0c6d6836a39b4a0,0xf1b8e4dc2a6df036e41b,0x37669bac8dd2e6e7d372,0xf6437a29bcb4de1c6eee,0xec6fd137db9be78df026,0x4e11c706f38239c068df,0xc508e24870ff386f1c2e,0xf21c730e35c719838b09]
private def g253D9Page24 : Array Nat := #[0x39451c980e464720938,0x736e39931cc18e5b472b,0x8d874433a0c9cfd0e772,0x8ea6c74f53a661d250e,0x9d840ebf475d53ad81d6,0xb789db18ed1476573b16,0xfc3bd89ddc0eea6772d3,0x478983c371e164f03a77,0xf29a79203c779e370f17,0x7b0f3a679bc3ccb9e5b8,0x69e99cf4827a233d031e,0x3d959ebd8f59e7aaf3d4,0xbd83dd79ee40f6e47b4d,0x287c723e281f078f7e47,0xfa5e7cf23e681f2b4f9,0xf848fbaa7da53ebe1f56,0x831fb08fcf27e4c3f179,0x13fe39fe58feba7f2a3f,0x80ff4063a01f5004c7ff,0x3d881bd40c5a05850260,0x4904dc82434111208190,0x20c71060482e1415920a,0x1ee20e9107008360419e,0xba424c211b90866840a4,0xa856e42a52147d09ea84,0xc3485f942eaa16d50b2,0xb690d528683432fa1901,0x521e4d0ed8874c4387a1,0x444aa21751068880343e,0x97244a72247111e688c5,0x868a1c44f82270113348,0x115aa8aaa45442299114]
private def g253D9Page25 : Array Nat := #[0x2fa117608b7b45a022bf,0x4ea322118be8c3e4600a,0x446aca34c91a0e8ce046,0x8e7e4717238311b808d8,0xf3a8f4a478b23bc51d6a,0xb921549066481b23f7d1,0xa466122f6915c4898243,0x93aa492523f091db48dc,0xa749afa4c8925fe92bc4,0x94b54a44a512527de93,0x2b1895584a9aa53e529b,0x9912c6896124aeba56e5,0x25ce92e1296e34b54a5,0x4bf3a5f112f3e97814bb,0x89f4c3ca6151305c9808,0xea994d4c962641531789,0x9344899e54ce12668132,0x6d3936569b0a4d63269d,0x232701d37b09ba64dc22,0x54e68a72cd391e9c644e,0x9d854eb3a751d3a3c9cf,0xcd09e324eff277113b4c,0xa53e0a9ede4f5aa7a293,0x27efd3f309f704fa427c,0x40a8171406ca00c4ff3,0x715099a843d4198a0a65,0x4a2245102a8781433ea1,0x45b0a2b65153a89cd449,0xe6546eea34e518f28c0d,0x52901947d2a3d251d9a8,0x52552920548baa441521,0x55352962940d49c2a4c5]
private def g253D9Page26 : Array Nat := #[0xf4a5e152e0296414ae8a,0x94d20a66f5328a98c14b,0x9c914e18a6ef536b29af,0xf1a9edd4f10a76853a1a,0xd543c2a14d505ca80e53,0xa937547b2a349514ea88,0x418a9e454e02a65552ce,0x7d54f0aa5d55202a8bd5,0xaac3955f4aad7555c2aa,0x5d52ae3d56deab4f5597,0x3056082afe157c4abc65,0x8aca856472b1bd58a8ac,0x5afaad3f568aab3bd59a,0x8b15beaadd156d9ab661,0x42bb715d5eae805730ab,0x57d72be095ec8af37578,0x875832ac0b16000afda,0xbab121587f2c3796158b,0x9645ab1f458e32c63d62,0xcc3565dcb2c65947ac94,0xeb2ce8d6704b364599fa,0xb5a2d2d0c96828b3fb59,0xb5655a98ad42969a4b49,0xc04b5dc5adf2d6996b08,0x116d7eb6835b232d8a16,0xadfb96f4cb77f5ba3adc,0xc89ae341713cb85b5c17,0xf45ce52e68172c4b9385,0x2baca5d482e9517448b9,0x77cebbc15dbfaed11760,0x331794cbc7b5e29af0ad,0x9af5d17a96bd205e7d2f]
private def g253D9Page27 : Array Nat := #[0x5f25af8817bf6bde15ed,0xf1e5f71afb057d42be7e,0x32bffa5fe52fe017ea8b,0x58148c07e6031b00f980,0x5918256c114607db033,0x1d307fd83b8c1af60c8b,0xb617030b018536c25f61,0xc39061b7b0d3d864ec2f,0x8d0c424620430f99877a,0x3d8a38c4ed6263b12858,0xb182d8bcec5b062c1b15,0x35c31a698cc6c64a6314,0xb763bcb1d158e38c6e46,0xac82f640631fbd8facc7,0x925ec904646e3221590a,0x8dd93c0c98e64bab2535,0xbb2c4195a0ca936536b2,0x65dbb2e4596f0cb61659,0xc8166293309997f8cbdd,0x7ecd1f6682b3351993ec,0x19bcecdbe66c9b35ad9a,0x3ab19d0ace566717b382,0xe233e419eaacf386788b,0x1684bb4191a048cff467,0xd18268a634485a1f6d0d,0x4ded24a6902b478da344,0xf1a61cd2f36961b4aa1a,0xb4f2da752d38469b2b4c,0xa50b51b9a894d42869fb,0x506a9ab5421a9d2d4cc6,0x8d6026ae8b56a5ab1ad5,0xae34d6dd6b56b59d1ac9]
private def g253D9Page28 : Array Nat := #[0x81afb6d79a6bb735d01,0xcb63b9b178d8816c26b6,0x6cf9b669db2e8d9456c8,0xaac6d403698db4a8da2d,0xd4db4a6d9036bf1b5b6d,0xdb838dbe56dddb6e51b6,0x7385b97cdc876e2d370f,0xdbb7635bab8dd306e84b,0xd6f3ab78fdbc34ddf46e,0xdf706f9eb7c49bda8de9,0x110e0477007b7f61bf4e,0xcdc27ce11d7077b82f5c,0x3889dc40ee1e270ddb85,0x17fb8afdc510e2687124,0xd171dc38e29c6b8e3367,0x2e454721ab9049c7f0e3,0xc9e6e4cf7258b9235c8e,0x6a5cb08e55a729bb9449,0x339915cc2ce5eb72e4b9,0x738639b81cd6ce68c733,0x7f173e3b9e99cf06e751,0x4ce87d7430ba0edd01ae,0x9d252e9087473ba319d1,0xa761d378e99b74bb3a52,0x49ba9d5d4aeea2174f7b,0x775983ac3dd5eceabd75,0xebe175da3ae5dd6eeeb5,0x992ec8576333b0e5d81c,0xbdda92ed33768abb3c1d,0x3b84ddbe8edcd76d13b5,0x7633ba95dd16ee65771d,0x9a77b5bbcddde26eee97]
private def g253D9Page29 : Array Nat := #[0xcf0387808bbf75df72ef,0xe1ccf0c47852bc1fde0b,0x615e2cef14878923c415,0xa3c855e3e2f1cd78d4bc,0x79713cac1e506f25c791,0x3be79c9bcd91e67ef310,0xf0f45d7a1ebd055e7daf,0x9ea30f4e87a5c3d261e8,0xd7d5eb9af59e7ab53d4f,0x583d9fdecbcf6317b0ab,0x67bb03dccdee08f6e07b,0xf84a7c0d3dfa5ef82f79,0x240f8f97c673e28df0f8,0xb5f38cf9977cb8be52df,0x3ea31f4c8fa3f7d0c3e7,0xdae3ecc5f60efad37d5a,0x307e033ef69f756fb7e7,0x6fcd47e56bf1f5f8aafc,0xfb28fd737ea6bf48df9f,0x9a5fc78fe097ef4bf6f9,0xdbfc19fdbcfeb27f463f,0x7fadbfd4dfe96ff437f9,0xf837fbdbfdcdfed6ff63,0x56ffa37fcdbfe4dff16f,0xdff96ffc37fddbfecdff,0xffcdffd6ffe37fedbff4,0xdc004e001700037ffdb,0x3801dc00ce0057002380,0x63802dc014e0097004,0x1170083803dc01ce00d7,0xce015700a3804dc024e0,0xc034e019700c3805dc02]
private def g253D9Page30 : Array Nat := #[0x7dc03ce01d700e3806d,0x23808dc044e021701038,0x70143809dc04ce025701,0x2d7016380adc054e029,0x5809b820e042e0c3cc02,0x840e985c0a850a053a0c,0x24a081d0c0371003d0d3,0x811382509c070882c114,0x3e07c860a68107b850b7,0x82a1303065830802e020,0x56058411c090840ac05,0x1426a1406b041549c00b,0x361a8620d140fc0b124,0x2b0310c2080e46404801,0x41048182d0241806210,0x14048f2160e1640000d,0xb13e800bc100ab80034,0x5643a190449503c1b415,0x43840230549b07110818,0x16011c0589183c05830,0x612e048683112a0225e,0x34b48d24c364021124b,0xbd45e15134ae4b05104e,0x90ce0d0c88a0e516258,0x52130124a0992010d46d,0x88163d2a0ab2a4aa0d4,0x294dd304f04605c57821,0x5446018122098c115221,0x1b47d3e3051230d0f140,0x9744e37a3e07308a346a,0x8c110bcc661c85b140ee,0xe8e316248803f1b5c11c]
private def g253D9Page31 : Array Nat := #[0xfa090941f455e234020e,0xcbe14e3d2a2342c6b943,0x6cb7b4219fa81c35b619,0x45b4a7e0d8643783a0d3,0x583a78800c215a1eb214,0xc215b5f0a222d34fbe0,0xc95df0741d398257548,0x1644267cc40fc0b077de,0xa670e5963ef2e0732b3c,0x22d7df941596bf5eb64e,0x48c4d8fd845c845ef7e1,0xee121dda73076f10018,0xe2cb8a8557a73070f8d1,0xcc9eef8432d43ca84ca4,0xe019840c0144c367c210,0x94a4cce0f4e7011a1a1f,0xc103543060fc0b07db37,0x210d1b1cebc57a91269c,0x9b7faf602449efda2d5c,0x326f1218d4e874ff1050,0x9db8265dfaca74562ede,0x8b9c92b0a176a9708ade,0x19b7c4879e81da0666e1,0x32b3cb420a1733fa167,0x4e7ed20a132b0c79fe6d,0x8756350991c31f3fac88,0xb441a61fe813c66f6882,0xa2010e4f8c008050c2f,0xdc08a2fcde202141929e,0x2467fe6d70091d86b1ae,0xbe845a80695ff4bd9409,0xd1deadf1244c034d7c8]
private def g253D9Page32 : Array Nat := #[0x963b2eb0cbdf45f1a074,0x2e3da046c6043c77a461,0x822c7e316a0666fd5303,0x784b2cbef4185c859ae7,0x977cf8c608c9e12cb242,0x7da9f42a44034d7da981,0x12d7cac0c8dde5284335,0x52a0662fe24540cc5fd6,0xf7ef9422d39a40842fe1,0xe8d028331797f02da819,0xa06637fe488080492233,0xb8ca1f5a076819f3e916,0xfa077196706ea118bd03,0x3327eb5032eacbe114b,0x1b70c49e8aa0cb9f48b5,0x4b064ec233aab068ad43,0x48cffa669849c40d49b,0x3306707f84c8493eac75,0xb24c27ad7a064afe3f02,0x3ef87dcc2323eae81095,0xffd688740cf5f2890403,0x1f122a066cfa18740cc1,0xe49227021b762f3a5091,0x23f4ba50195beb81921,0xc1b5228e7ae088347eb5,0x794832cd73c1142f7022,0xb04b2cad4c9b55c19f3f,0xaeb2847a7a9d3540866f,0x4b27bd424366259655f7,0x68825ea5f845efa6064d,0xc23a67a28329619f864f,0x10660ff69d00cda976ef]
private def g253D9Page33 : Array Nat := #[0xd1dfc29cc20c0d181e50,0x17fcd858464e3d51b500,0x419f764e6e6121ab9619,0xc2419378cc2247a26581,0x6a0670ffc3dc31403417,0x5228f7d358d423e6bad3,0xa74c0cd5f25283033c1b,0x8e5e55064ddee111bf5,0xf19632d03c65c3f5f8c6,0xea1239968a1ac8682f40,0xb62e709035f6226ec9c1,0x2a00446a372926f30bbb,0x1814243f4b2c61fe1f25,0x85f788a1c893a32e3f41,0xf91953cf51933d9ea32e,0xde2363f8448001438728,0x97335664e7e085082a87,0x7026498d7d88b1f0e711,0x711b3fc5a05825023576,0x4e23c7e23090267d11c6,0x7fe5b60222e28d530dd,0x52fd8993a330fca7de23,0x283e588543890e82fec4,0x7438ffc993e466cb4fe2,0xba97d84557ee6522146a,0x1983f0d3981987fa5b08,0x9f5630fd9a3237db81a6,0x10c9e7c8c99c3f668cb5,0x1ebd78358d0d6f805328,0x509e5e3902067139925,0x904f5f0eb07233c1fe5b,0x268cf8fe3801021abfc3]
private def g253D9Page34 : Array Nat := #[0xcd5990de520210bf9917,0xf88b857e2247da2b465c,0xa9c478fc1753881a1769,0x960370664e594119661b,0xd7ac22d3ff044ce04327,0xd31650664f84b028336a,0xcc8e8f10420c2f58454f,0xa297f445185983a28942,0x2195b3aa0e4d211521f1,0x765e0649e6aa1173d23c,0xaa8452fc849dd7c0a033,0x387e2986658b991a8e79,0x2e7d0e7465cff0d40a03,0xd79197a1ce8c9ded15a3,0xf11261afc451afb11330,0x46ed6a819661afc45c2b,0x7c8c95e82beacbab77d8,0xfab77d8466f6b540cc9e,0x40d0a94fe22efc319a08,0x46de96e350484f71c47a,0x341203aff3e09f44791c,0x4833e7e89048332ea96e,0x1c8d047ef120c9da4bb0,0x7dd41760906843ed0f7e,0x9e467dc8dbc3891ee6d0,0x9aa846154a7f11a3e45c,0x5d3f88bda4bbad067dfc,0x17a4893a334efcbce234,0x19d529fc452fe8893a33,0x17ba829650674dba26a8,0xb3c6da9a8248bfc19712,0xb35999df0741a73f854c]
private def g253D9Page35 : Array Nat := #[0xcd1fdbf4abda2e694d5b,0x99525f629333278bea4c,0x287e9e97629334175f8a,0xa994b08fc54cd5aff153,0x21d3f25bb6c4143975f8,0xfd7c8adf208eacb9a357,0x4922a6dfd4ccb3548684,0xa10a16be06fb0b9a27fb,0x89fedc91823f1532eb37,0x50807fd648a2eddc2542,0xe042c200aabe1181e014,0x81fddb30a162647c2323,0xb28b00ce38fe6172c424,0x7daaf8046035fd248cde,0x2bfc23910033a0b3f804,0x8b6458d61136a475e012,0x108f170869d930642fe8,0x5e90f9e273158518fa4b,0xbd9412ed6efc2345f218,0x4557ff28d08df92ecad9,0xf421426d6aaf846dcde0,0xa3d749113f22acad9a5,0x32f692eaac19d5779f45,0x35583388aabe1182b8ab,0xed033cb4627630bda40,0x8cbb809841e13d11386b,0xfffb170d1580d29d960c,0xbcb00ce499e385380cb1,0x9a3b2e3ff88084cad98f,0x4950a0ff816080864fc9,0xc54d0c0f9700a285872c,0x55ebe0116df1094deaa2]
private def g253D9Page36 : Array Nat := #[0x80ca7f5be213f7ec5266,0xf5d2455daddf846cfd9e,0xe66b08fbef5c6804753,0x8c9f40c8b0280f7e1234,0x680ce5a8fa80ccd9ca0c,0xb672832327d03237608f,0xa26021f1fc120644043,0x9235be534844043c3f3d,0xf56264127d7008e27eab,0xdd0db4065985fcb80480,0x667ecf40642ff000ca0c,0x334a1cb12543170c6c52,0x68d611966a1113e8b12d,0xc7f2d408e9d9e80cabd,0x481167f008e1573f923,0xc089d688740cd3031d78,0x2e1cc8ba99fb3d01936b,0x9507e3010089b6ae2284,0x1ec8ca1136c8860cdef9,0x94451a71958dd928ca12,0x88638f60635d4bf08b17,0xc61e01635fa1dd68470f,0x4f3813215439d196b3ea,0xb4644f3813273e872485,0x778605242e7a25a32f44,0x88bd12d190a9e1472067,0x1d7c459b9b3fc461c3af,0x8bb5bbf08b0fcde6420e,0xd411757bf9a823ecfea0,0x3983042111ee96084d9f,0x2947197508066a878059,0x98665a2ff1a66333a1e8]
private def g253D9Page37 : Array Nat := #[0x3532066dfe99d408ede0,0xb482810348afd3117bff,0xe9068cffa83a419a3dfd,0x520e1faa0a542f780e82,0xb75311a0f121fcc24430,0x2932dd03271d0f04a4df,0xa08bcff50e490bc743c1,0x97d311a6e96efc23ecfe,0xbf0ce6103fa20e7466df,0xf50f788cb41ff073a331,0xf0909e7c8c90deaa100c,0xb9645b6672235c1e25bb,0x3abf31203ae1042660fe,0x8f40999760fbec4485d8,0xfe5e48d5faf944533278,0x4024a4a863cac66250f1,0xa71e948009a950c71e3,0x200268dcc7bd6804925f,0xfb8265200006aaff9047,0xa0cfdfd405b290013567,0x7f419136fa0c81edda4c,0x59c10bdfd07b09403441,0xe08939d9b60e40cecc99,0x7c3d038d02069dcc71c8,0x15833f7f51168c682356,0x60c85d24ab58339706e8,0x50b8068dbf0f7411e3d9,0x40249db7487ea09350ad,0xd5b4cd2900135cf1f718,0x87ea09150ad50b8068ef,0x650f0c6de84c9d19b6f4,0x4dc3636fb04b2cbd686c]
private def g253D9Page38 : Array Nat := #[0x1b5ca84ca0feb001050d,0xd9a3219138547dfc6899,0xf49470266ce1fb34650f,0x7a25a3207df249604ce5,0x46d19939694645d15f11,0xa2d7f95038d04688fe9e,0x15a32f7145acd997c1bc,0x8b461251a90f4fe22b6d,0x66142f07c3030b337f28,0x2c652b6c7590f1911d56,0x5ee03d5899afe80943c0,0xe2297f0c1b11986be004,0x221bfcab848009a26393,0x14bade324bfcf8002449,0x4d2b42258fe8f04cff1,0x960f318e2337f824ad52,0x1c474bcbcded1c2dcab5,0x76b3f7149e9899e474b7,0xda0662f40e8197bc0516,0x92a0678f891503377e81,0xf096593bf6dd03297e87,0x5583327f4cd01947e424,0x5f90212dc0168217bb4b,0x5ea1ce40cd1ff668c8ce,0x8cb6e1c8810b1ff668c9,0x2042f3dc81490b9e896,0x55833d7fe81da06687c8,0x3522043615f8899fda4b,0xcad98f3f6a940819d5f0,0x42fb695a085afecf4065,0x84745e2a410b2fe02a0,0x90b9fc31b16019d1ee96]
private def g253D9Page39 : Array Nat := #[0x684142facca0dde9e405,0xbb08cecad9e1ce283679,0x8133c7a61726933f38a0,0xd2e287eb32838f978b8,0x859306dff74de32fb6a2,0x2c0a137121effddb1235,0x9977121b708dba1999e,0x17213bf88d3a19abdb0e,0x85e9658cd9308b90bcee,0xd939f075290acf2d082,0xa1cbf450a4281e90e304,0x55099b3fad9284cd2b1,0x79742844ffc9a865eff8,0x5f2129e873290a80f43a,0x9a3f47251fcd294547d9,0x3a9453f638943c3944b1,0x8c85f7922838fd1c9574,0x1abf8141ef586886fe0b,0x99b6fd1146dc312bf814,0xc277f11a743377f94a05,0xe33d28bde360d9399ac4,0x19c65ef668b269ef944d,0x8151978ab165e7141053,0xdf1442c42e5e20547978,0xd8b2c946fc915e4ec612,0x88a44efe2366b3370c51,0xf42ce32cafe712295eae,0x2f42ce3357e7ee4266af,0xa84ccbd21d138aa3646f,0x53ca2d3d0825617bede8,0x29e5165c3d066215879c,0x113bf8c612cc35f6224e]
private def g253D9Page40 : Array Nat := #[0x217a3ca5c9a4cfceaed2,0x9934606793484f692abd,0x49790870b49790870a04,0x211bff469b2ccef04507,0x3782a1393782a11dcb97,0x8c95a7c3b8cb5d0f1939,0x9228557e01e642a7c3b,0x18b6628c2227a9b243c9,0x962b2121cf89c23bc114,0x7e7345897963962b20d5,0xd0d0a2c5e41cbc1d8353,0xbbd62d49becf4a2abfd2,0xa18f8040a86e4de0a84a,0x3d478614ce6e1c2192a1,0x82a1212de5931dcac187,0x430a6785be8102a1b937,0x40a8547f02b21035fad,0xba9484d7e01c8cd0dcd3,0x8c7e55090fc7a1138567,0x81a2ee62a8ecc8d5e906,0xcfb6a58caaf49241c295,0x10a8e6ede5173fcddc65,0x56906560689acd1d926c,0x1d350c86f9389b510caf,0xd858a7378cbee5e7530b,0x16dc243d3a520c182076,0xca32c3a42d892a1cd878,0x1533361fc40fca33e47c,0xca273ffc64a50adf843f,0x764e1215b8e281e33019,0x465ef1a65196bfa363c7,0x3e9214cd91e3cc85e1b9]
private def g253D9Page41 : Array Nat := #[0x115e8896135e4a2a123e,0xd006109f4d2a109f4d2a,0xbced910c0838b0aa17df,0x998bdaf0c99f83864179,0x6a3333d0406123fbb53a,0xcb1e0364e9658ebf6fc4,0x3c9652a183de63166c60,0x5f15ace2f37a5922189b,0x41dcdacfc9bc1508dc2c,0x932d65931a7d186656f8,0xcad959c58c4285a26d3,0x17e605242e9b90a8cbd3,0x666d7981ac276014c765,0xa69509aff4b0655e12e5,0x3bbbb1050c4fa695084f,0xa175fdaa2109f702884d,0x1b9b9834e32b1f11f6a2,0x99f946147567d7f0a0c2,0xbfc42b20ea90c18f0590,0xa5f9798d26603a10a8d,0x7fdb172849344bec721d,0xd574a50b10e873d23a24,0x5290b9fc2a44ca36287a,0xdcac187e938f329be8f7,0x450a644e151b3dcac1b3,0x2270a8c6e8c745c7e2c8,0xa4f072b0a9f843129663,0x21721c13257fc0c49335,0x72b09801cad949e4ca5,0x12df8346841a257d179f,0xad9b33fa16719b1f8332,0x66123db8720142f692ec]
private def g253D9Page42 : Array Nat := #[0x89bbc3a2373cd865dfa6,0xd6ddcac234658645e90e,0xaca273cb8d84a5bb9584,0xe22c35a4212dba584228,0xe2397746c80759445da7,0x20d679dfb71c46dfa50c,0x6d083515be368e5fcc51,0x8a642b35b0147886b6e6,0xb731310b8f72b88497f2,0x744761e48658d705d905,0x8564ac2d8f5f56911300,0x3c307d6121531958f30f,0x9f7400a32868ecb4c4a3,0xb086c6566ac21a54c99c,0x5acc34867ac21a54c99f,0x668560646c96aa2584ce,0xba0338e8646d2fff9740,0xfe1603388b23545bffe1,0x5900e3933b165fcf997b,0x9c12659d3687e654cd0,0x41d98dfa046928472233,0xec6b1127af1a2647781f,0xd7ff5c2c675104026d9f,0x2f220a169eebbd882868,0x8d9338863b7eb28442bb,0x41810e4585396ab3d36d,0xfebf302fd6069e7c7023,0x17eb034c7f08f86066ee,0xac9ecde0c042f77f5f98,0xbf9e5e26080602293861,0x3ebf0da6ea415270371,0xb1105e514044cb2f83a1]
private def g253D9Page43 : Array Nat := #[0x975a21b91686d1da1bbe,0x7988fbc2512654f83509,0xc4c40122bfee3af802cf,0xfe31004707dc2e420cff,0xd062789112ea604d4927,0xac96fd08838794a0fde1,0x29110bcfaa0c042d4bf0,0xcc3911089cbea132c3a2,0xd8f6cfa26837e0b1050b,0xf1ede032d7e0164cb1eb,0x50bad3006135a69c84c,0x75080863e9489adff016,0xc195c4c1f650068737c5,0x271958e5f0d08844fe80,0x26ad7f220a117e3a1a23,0x2d004cf5c7de34f640a,0xe1da292179fe241212bf,0x169b35273cabb1a0347b,0xc6c999f9b64e4f84c7b5,0x60377618f553959e8ab,0x6180e6cee9eb2655144c,0x9ccf5a84664fc27b1b51,0x1a6be93487dcda339d26,0xcf9aad321130692f877b,0xe49d62d40b4c588b1d02,0x9dfd228d3424a8e0700e,0x3fde926dda541636b53e,0xc0cf3aa1af2233a0969d,0x32fc8ca3021ebf6e9f54,0xb5d0a350edea9c7d9b31,0x761131d61f248d43cbe8,0xce6a3e05845f848451c]
private def g253D9Page44 : Array Nat := #[0x1845b5b120a44a785a1a,0x54231728f186068855b1,0x66729611978c84487a26,0x62170cfe221313fe9399,0xf3e23fc035001a713746,0xf814da166eb065fc2899,0x9a66efd7b05c8b4c0d45,0x8506a4e5a40194bdb4cb,0x5f9c685c3367c54b8f48,0x8ff9282654f272d200ce,0x422621d032f47e512c66,0xc4d4227ec481b2a3ed2e,0x1ff165919eb41958507d,0x4cbe371350a9fb1206ca,0xf08f860689eeffc4b002,0x93fd6005cb4c0d4594f,0xd358d32e699abf8da99,0x25460a488efd2b1c2080,0x99e7ab8e8c7b0930ff74,0xa3e344b04135746b8410,0x200533aecfff081024f5,0x961277eb98a388f5ff2c,0xd669725a42859cfc48c6,0x1a2df5a91d85e2fd08a,0x8de05a24761bb6fa3422,0x196ba0704cb1f1a16719,0x5ba86a6a5bd5973e940f,0x45ad5f1328d42d38b01,0x44406225b4f2eff7913a,0x396d81d8022d2ef48b48,0x754d8c5ece0913406221,0x156560bd9c122680c44b]
private def g253D9Page45 : Array Nat := #[0xcf2d0c2f4f3134909b47,0x559b3d39fb02a53024b5,0x4678d2c5c10ace9d2d1c,0x1a8639e9fc5a3c7a2345,0xa35b81b5bd4bfba241b8,0x86a7ab596bfe296d1829,0x2fd3fe12c6a1298e06d,0xd06835641bea1314e06a,0x6986973d6b362797f74a,0xc8906e070ac9315e7a90,0xd9d580b626dd38894751,0xd0832a0dc0e2de9c4766,0xd3a47700874f23ac4934,0xc43c7dfa8db362684e87,0x684f6f20cb9da0bba816,0xe7bc19c6d6f4d38899f,0x129b4aec929ba2610ad5,0x4aec89d6aa9b2dbf0216,0x876d2205a460241ba9b,0x8e045a3c1a74484337f,0x8895b41b29ff006d48a6,0x16b0cb9d02cadd3927dc,0xd83cd09c5f145d4b27a8,0x30177502da3f8f07ea04,0x62033b0120e25e39683b,0xb159c683657fa722d213,0x13abf4e8028430722286,0x12c26e71e20596fe19d6,0x2b29b469b2a9e7630617,0xb9e81059d6f378a07f61,0x5ae416509bbf33422a7c,0x623a12739c715659c76b]
private def g253D9Page46 : Array Nat := #[0xd24b404e69405b26bf34,0x2cc96b17159d46c2607f,0x507f31150e243e738f10,0x9b2039912610bf660d36,0xb9b619434971a6ca5b06,0xab26ba259a9f0c9108dd,0x3d5f28c5a92ac9ae8966,0xc41b4bea2ac939d73382,0xa38ab3570f55bec0a9c9,0xfa908842a25a34d953a5,0x97d635951cf9314d433b,0xa898d46835fb37a8984c,0x99c5032565381bf0bfee,0x14bc0492b2816d6fff0a,0x53f05d699f684e8edffe,0xafc7102cb9f604165dfb,0xd146a137a1ef9c25b04b,0x8c05a32dfa1e88e06987,0x27cf55671b609d98f3a1,0x9d29181059f0f9834510,0x842971942c999e71a6cb,0x14a5b332ec8a52da2a32,0x1ea9080e4ea9096665d9,0x131ba3156564d744b2d0,0xa39020684b1a83159e76,0x954f4bc593f704b4ff2f,0x243694a5641672d83285,0xb285fc5fb4475fb17bc8,0x64d2175a2cb420759c69,0x44d2141c1664d2141c16,0x40f585d62e12690accdf,0x4b7585b592d4ed61ad75]
private def g253D9Page47 : Array Nat := #[0x1ee444287743cf998983,0x502c2b5b2883f32a66d4,0xd65a2eebccd1f8c3d45,0x807d724a7e3d85a2aa77,0x3fe8f0b455028ed6b553,0x99a3e197321611f8a998,0x4d1bc0ffab2474e89bcb,0x7ea665ae451f0f8f5672,0x6fd4cc91ce55d5959ebb,0xffab247eafa2a96c568,0x509bf712276de710cabc,0x65cba495189e244b55c4,0xfbd9741b46563ee39f42,0x317c516444287f405932,0xe7ea132b3e2741e3e528,0xfd802161542f9ba850bd,0x419d5fc8a0cdcdd13094,0x431bb9f222123ffda170,0x3a103c7a7085c10698fa,0x96498b094f984423bf81,0x440e1e63cfbc1340f99e,0x991312d8c6408e8a39c8,0xbd0193778ea9c8fdf90d,0x5656cf5fe50acb199f3e,0x9c84cfc02b3b4ce96f80,0xe387cca9870fce65b7a6,0x47e4cc1f1c31cc9d0d34,0x38356b2d0ad9765af08b,0xa80af750f9ff5b1cea2,0x9f5933515be35d64cf8e,0x32d8a179248d96168ade,0x4a0e3cc51fd0701941f2]
private def g253D9Page48 : Array Nat := #[0x1fc03581985e2741c3f9,0x1b46ca5ffa9993717c89,0x65090e8826848be438cb,0xeeef1d085aac46cbac1f,0xfea664cfea664049dd07,0xbf44d992bd018f35663c,0x65090fa3a0e3f2eacd94,0x84a50c019c7eae448722,0x335bc9122b0b2074517b,0x7a80528280d7dff21c9b,0xd091fa9993bf53326785,0xb1d334c7f8ba3b2d3e68,0x7b7c0ba3225a09be3f03,0xaf853000521f3f4a6b25,0xe4512b59d25f22895ace,0x5656d090f2c6acada335,0x9522862ca9959339f63,0x2b185497c12b2b6777cb,0x7022018bc74b0219d473,0xb0d2e76b29bc1b3ec46,0x564f5ea47021eda19d6d,0x35b3c5f408437557c84,0x60bd40b46147d96c5ea7,0x67a4d276f84dc0d44df9,0xb3acc0a0221032f25f30,0xbd4e06bb76ea48429bc1,0xa65602f502d295db5d00,0xafe1684557e19182858f,0xef6b348defb681490043,0xd0d87bc465ee5b41937,0x7bf7b59a46acbfc82d02,0xce40166ee5b419354650]
private def g253D9Page49 : Array Nat := #[0x31fe3df9a399324c8db,0xb49006a17e81ecaa0011,0x34cfbdacc047cc39371,0x212d968442669db8da48,0xb2dec5644f0563778342,0x92ac9aed266ab26bb499,0xf95db24555236b8cb48d,0x12d6df0d3c0818a46d51,0x51b1b33e1cf0e9c1b05,0x86f84dc0d5d0b37f6ccd,0x40e06bcf1ec802cd1ceb,0x8050008a6fffb6412c30,0xd96fd80d8acf6ff9a32c,0x1685d60f585ea746d09,0xf5d0f6992934a9ef8724,0xe901237ff96948c35cf7,0x71cfd0bf6ba404c1afda,0xf96e42b85f7e5b90ae15,0xc3341a2de452194ca1fd,0x7c7ad5d818f612f34f9b,0x2c6a37fcaa984010222,0xeaf2b968526a5b5af032,0xdcb9744d01081aa7cf6b,0xd2337ff7fc5a16c088d4,0x1fa139da85809dbff582,0x5c8570bef15c8570abac,0xc75385965b008570def1,0x2e685513b7d6c99285e8,0xd44cea02e5feb5209169,0xb7c8214d55e89ad3548f,0xcdf9731e598ffaa04931,0xbba55f5112110bce24c]
private def g253D9Page50 : Array Nat := #[0x75dae565afe4bd57408d,0x4d32eaea142755797328,0xc7e262690f97b4bd7c4c,0x99b157a8f15112331ea1,0xfa66800fc7fe10a6ace2,0x44142b7f38864afa0c62,0x17c45061fe194265375e,0x47b7ce4c998bffa03065,0x58fbe84c6efa31404043,0x99f21d9adc6201cd4d19,0x850c9fea132076ee5c03,0x4d3dfb75099542fe95a,0x5d7e4d065a2ff87d442c,0xa64ca9c449b04f2742d7,0xf2e2f20cd874f212bf27,0x8dd0f9eccc8c1c0f9ecc,0x1a1a5f8101096f158108,0x656e75fc853333fad901,0x38121355fc8a0d3ad553,0x69c44039aa0ff7b639e2,0x5270b0c9e6d442876b4,0x6b21f1fefaa2d4431a4d,0xf224fc2084d10f93e709,0x143e8da34afcd1ac6919,0xd24c99fa71a0ca9ffc06,0x5119d0763ee5d6832f72,0x1934d706417b20ca8150,0x3e633a801aa1f83b02f2,0x6104340fe7deac91dbf4,0xfc37aca08223557f0afe,0x348b399a445d38fc8adf,0xe44c4d0b4b69a821656f]
private def g253D9Page51 : Array Nat := #[0x8331a8cf8c4f5a0124ab,0xf091f4fb7ffe156a241d,0x4cc81c61f67019d7dcea,0xc45cc1c1433e83b3670e,0x7cfd735a88ab545c2a51,0xaffebcad44dd520d0d46,0xc042cfafc0eba04894a7,0xa9f1fc548487cd4afe60,0x3a178b9fc3d4dc986dac,0x42253c35caa90cce5ea2,0xaab72e2742fbc3a0f66,0x23a953e059320beb689d,0xa4917d4100a286dbab54,0x4d1d872c320ff916650,0xb0da8b82da2be96f4860,0x4cce5aac46cb19edb1a5,0x4919b37af4ccd9b370e3,0xca39fc99f447dfecd5f0,0x4d0b6e8c848217bf8ac0,0x33cfae0e470449579a42,0x50890852e1cf03cf354,0xf736f23b7fbda97bc282,0x345188433537f7119178,0x126be1d744d191a2bf85,0x7779abe412b540ff918c,0x9a16ffea27bef5409335,0x73955009101fd3b78900,0x84cddffb5d02332bffa,0xc89a175acd78224067c2,0x26b5fc009464ff8fb0ec,0x67c2ccb51fda1aa63a08,0x6afffbc9c1298a7035f6]
private def g253D9Page52 : Array Nat := #[0xa76f205902d5c9d76b66,0xf8c0dc1210f8e89a0cab,0x4ab87d7a81671744d06e,0x1975da0ec25bfc0989a1,0x9eccfd5d2dab2f43fad0,0x959fc5f381010c48c1ef,0x2669279ce0685eccf859,0x3b5e51a2d3397d9c2345,0x495d9f53782c2536d8d9,0x890436251e1741b784eb,0x24247179b323be185a0,0xe6cdfcc748611a4cc71e,0x8319fbfc385038650180,0x74ba8840a992dabb819e,0x82b813517514c2ca5b4,0x292abe9067466cfc9b94,0xc0fa6548a267de299d69,0x5009a3ff8ac4f9808834,0x4c7929257ffe713e0a98,0x2657ff8c98a61340e27,0x8d1499a04fea26ea4ea,0x408436be977984862ffe,0x927bf0c082ba33a3eae8,0x75418854a1bff3d69540,0xc23454488d53f1eba843,0xd075c8a3ee81d133070f,0xe999c39418bb159edf89,0xf2d1b29a58acadfca0d5,0x34684b7a23034a1a7878,0x3034a15de8694d286c7f,0x914d444be286d650caf8,0x6cc9071203a935260c1e]
private def g253D9Page53 : Array Nat := #[0x671d11bfded2197486e5,0x342fbfa18084378f0b41,0xa1adff58a342abe5b15,0x3bf1005c64a1fdedb151,0x70790c9497217f648c43,0xe068594336c96157f3fd,0x42abf9a4521085114d9c,0xfeb4d1b200b42bfd9c25,0x166afe3e09b591005aab,0x3879e3f1313477ed8606,0x70950e1eb41dd42801a9,0x9df0d0285b15a51f06b7,0xc10cd8da7f4c42c10cd2,0xf2ab8911a6adf8c57442,0x28ce5fe18b13553407f6,0xe068c780504277e1b654,0x84b348d40db1c3b78601,0x65487ed680cd51fda1a,0x590109df836cc9197e34,0xa459a4d61059b64613dd,0x1803c0d61c1bd38402c1,0x4ff3255319101876874e,0x7db89419e1f6529c8556,0xe2f9139773de240872f2,0x88427b0a0fdf92da342e,0x9f80a8f9ec414203d9d0,0x951972cfa132a81f9419,0xf4a60c8cf67f110827d0,0x5f3d2505491e9ed42656,0x267e7d509949fd08c828,0xaf8cc9fb48932e3c9c14,0xc27a4723c7a1878e3afa]
private def g253D9Page54 : Array Nat := #[0xd9a18d974b3c8521b970,0xf2185e75560a86c7cc2a,0x8db10b420adb51a3748c,0xd09afa3301710c3b7d4d,0xd14b0ce177038457cb44,0x2b34934323c73419b6c2,0xa3c7341a7b7da6ccaef9,0x84e701a68427f52d1342,0x398612de48c309ef2126,0x8975e868626217e4213c,0xf48f1cd09a276ddc85e7,0x8606d90fd8d98e2e81a8,0xc8ee5e26423964443966,0xa8b7ecd5dd3ab25176c6,0x8337e9072ce348c40561,0xb00216151fe61109ef0e,0xc9aec8cd082cdb23080f,0x9b3f79625d6b99eb3f36,0x31794cbc0b662f39b5aa,0x35947d306467bbe3782c,0x1642d7fde120a171018,0xf441b25be0e50a179a79,0xdcd3af995b142c716c7d,0x97b058e9367466f986d9,0x90b247eba131f23584c2,0x42bbea6f8cc8697e4079,0xdda74277abcc94ff3c66,0xfe3dda742fb4d6c28527,0xebccd10cd31fd716ccaa,0xb4e8437eefac72b0c1cf,0xae60c334967dbbb32fbb,0xb22173ed5d4233073fe]
private def g253D9Page55 : Array Nat := #[0xcb45810b0ed0f28427aa,0x8427eed3a13bfeaf325b,0x39a3a901afd74273bb4e,0xb2eac4188dcf903a128f,0xa6b2e7dbb4232a7fe6a6,0xcfd74267dbb4232d7c2b,0xc9e767214193ce806145,0x1830161c1c9e717110c0,0x56193842fc3d267545ca,0x61b9e0aac50a4fb3deca,0x263e349d90c2f9bb6ca5,0xf2a61c29274c77e7c67,0xa17877b24a8e85f6c293,0xa486129313b613c8e1c1,0x4a61f1ad6cccea61ddc,0x2986253a7e26175ad999,0xc710a21cd2988970ed05,0x8e85f6c2a3e4c8b24386,0x6c36a8e1c1a17877b24a,0x530eaf29218457e346bd,0x9c142e29021c5313f1db,0xf88c629021fdc260d216,0x5a906e1ebe62bd0d2cf4,0xbc2b314e9f898687466d,0x7063d399de443ca8ea59,0x9ca4241878a71f933636,0xe762b0dcd16700615992,0x8aec2ea5a7ed5586a709,0xb790a83652c57619069b,0xc386cf0349ede42c0d27,0x7db32142f15d858aef29,0x790a4e6b0906162bb2f9]
private def g253D9Page56 : Array Nat := #[0x7ed9958164c5e149d1cb,0x616c2d10f9506113b723,0xd42a512d628b4b05ed93,0x3c86a730e6a145ecf52b,0x617a3c5ae630cafc6ea6,0x1f89be9c85f53f9f0828,0xab64bf4e42e32f7b9a16,0x8d5ec8c2e9937d81c443,0x7603270ba87c260e174,0xe19fc1328ddde84134a2,0xd2d01c2ba959c9d3908d,0x3f88ad1c263282b01b86,0x49a688e195fb56000b04,0x1b77a4e159eee02c2733,0x3b019385b081dddac86c,0xaea8ed973238710]
def g253D9 := limbs80 #[g253D9Page0,g253D9Page1,g253D9Page2,g253D9Page3,g253D9Page4,g253D9Page5,g253D9Page6,g253D9Page7,g253D9Page8,g253D9Page9,g253D9Page10,g253D9Page11,g253D9Page12,g253D9Page13,g253D9Page14,g253D9Page15,g253D9Page16,g253D9Page17,g253D9Page18,g253D9Page19,g253D9Page20,g253D9Page21,g253D9Page22,g253D9Page23,g253D9Page24,g253D9Page25,g253D9Page26,g253D9Page27,g253D9Page28,g253D9Page29,g253D9Page30,g253D9Page31,g253D9Page32,g253D9Page33,g253D9Page34,g253D9Page35,g253D9Page36,g253D9Page37,g253D9Page38,g253D9Page39,g253D9Page40,g253D9Page41,g253D9Page42,g253D9Page43,g253D9Page44,g253D9Page45,g253D9Page46,g253D9Page47,g253D9Page48,g253D9Page49,g253D9Page50,g253D9Page51,g253D9Page52,g253D9Page53,g253D9Page54,g253D9Page55,g253D9Page56]
private def g253H9Page0 : Array Nat := #[0x385131210082140c201,0x4100001008412542810,0x5810030181020008302,0xb81124c180081808d1c4,0xd0008280000c18e0408,0x2020ce0e02041054e2c0,0x40921014081000028,0x43800c081010e48407,0x30500022c01e140c5070,0x9005020c30000002810a,0x51b0c000822c205930a1,0x13063c30200002830804,0x5167ca82080420522041,0x18080080624089000008,0x1041000243040800781,0x8206000850a004090,0x8300040048c000400000,0x2201608201023c080200,0x1000050508082811c0c,0x100389000a0000d08400,0x10001923a04016020009,0xa1c0050e602170810080,0x802042d780063c0000,0xc080080001f221050300,0x6600289000c282040,0x4d002c201023c0000820,0x51228201021400108049,0x181c1035a00c00321078,0xa2070128087801e0c581,0x491306c3101e2020c0,0x4d0014140050c0828200,0xb030c0400514004050c0]
private def g253H9Page1 : Array Nat := #[0x12460104061400d0c00,0x624121040c9a422002,0x4f060c00081220000,0x2082832a446060000882,0x1c303006800300000880,0xc0062460119022001006,0x214399061c50e041,0x860e8830a0205a16183c,0x3002401e0404c0000504,0x70b4001365c294241818,0x8a830002344060a10380,0x153e67931c82e188170,0x132800000,0x26000000005412adba7e,0x8189a01a229800000000,0x4000009d61c400000020,0x2940b191643232faf3d,0x223d0cd18030ef00842,0x9b53e89666972e,0x8319e94800067ffab400,0x9e86b290b20000322d61,0x492f2055100021b10001,0x52c0b025499a8d970a12,0xe838000000138a0e3551,0x3c2d0c00000000000000,0x2180a22f000000000009,0x83dc0000003517c1,0x6e4392ee07f4bc000,0x99a84d2290fc80000000,0xc333d5898411976adf44,0x4c6c0002994000ee0e26,0x38211070b365d3b4000]
private def g253H9Page2 : Array Nat := #[0xd9361000000050ee52ac,0x11200e3ca17c5940386b,0xa760000000009d084000,0xd2000000000000000002,0x3000000083a5aa702ed1,0xca549e500020cb000302,0x534000cd160a80390000,0x700006a653f5c6b0000a,0x70d3d3e9281133585e42,0x5a4cb0856400020ae118,0x131d6cdf,0xf000000000002ca835c0,0x315e90112a,0x150be1900001557020,0xa9504128f3ea210,0x4161000251c447e30d00,0x209050d2ad8de6066cc0,0xdcd1b42de804e85d274a,0x684d3022c37d55d52c4a,0x24f06d830e59b00014f,0x4e400009c7417c0cd28d,0x50cc74614d00024a41,0x20caa670000000000000,0x3ff00015110003c884a0,0x4cc05e0a94d453156cec,0xd4ac400047d333ad1c91,0x11800000000d38a3a,0x286950600000000000,0x8b707d00000000,0x59d000143000031ed00,0xb19ee5647900013ce000,0x78000007e00000d08dba]
private def g253H9Page3 : Array Nat := #[0xc7082b770e7627f00032,0x4933a03553931c000308,0x3fe3f4ae3ac2c91121c6,0xd51ec000000043123d70,0x80040000000066c3b541,0xa18e0300000001ba1167,0x16000233c0000000c16d,0xb2ea752800020af00001,0x8f23abdcef8000c7a051,0x220299d5a2bcfc166a15,0xa3adf0000000d000000c,0xba0c00022ccd10400043,0x24b60c4448000092447e,0x3f14508d16bd74a7c27e,0x649b454b07800000013,0xd56941006bf36c844400,0x2b80002cc400015189b0,0xec0a2000331803970b7d,0xe389361890000447a6,0xb6f84970370000000000,0xf31f400015173114cc8,0x9052ab9c4a6d57fed683,0x8fcf20b000152286e2b5,0x5d558807f91f70000000,0x83381859d3f80000000d,0x85900003af780a000066,0x3b454e38780000000d1b,0xadf15b4691c,0xd0907a3200012e800000,0x306b0000b546e9a0e,0xea0a24000052e,0x682d1132000000033f60]
private def g253H9Page4 : Array Nat := #[0x9a25638000a4d806cc6,0xc06e387000,0x9c00030a44fec000cdbc,0xe425f2698dd40f100014,0xd4900005178000000339,0x35d000112d31e0000,0x2b910000db2000332e0,0x3e20001291000093700,0x2c30003bbcd0b91c5000,0x5615d584e14000c509,0x4000000016b32f000000,0x50919580002c24000137,0x93c0004f2d40352150d1,0xc00041044a3ce6d2b64,0x207e7b80000f1759682,0x19864eb0348ae8000000,0xa514ef000000050e7,0xeef25151000000090080,0x95ad0940002405f2125a,0xcfe2b9d034000a362484,0x903298add202af3307fa,0x12db22e4abee990000b4,0xa4e00023afd4800008b6,0x20f5f197ba001c9,0x936dc366000000000000,0xd543337000332d00033e,0xeec000f1db52f0000000,0x120ad5940000000000e,0x8000d3c80000c1400000,0x46b5445d1465a9a84,0x69cbbc0008d340000000,0xeed240000000000275c0]
private def g253H9Page5 : Array Nat := #[0x18b3928b20daf30134f,0xc12000ad6f450c485547,0xcc5014d5212e00000000,0x2288ed36a3e0000b364d,0x92dcc300000000000000,0x80000000d38257d5252,0xf037530a0001a70a1713,0x12be411728,0x3dc00000000000000000,0xc0000000c0e00000009,0x38582aa8000d4,0x2f800021cfd5042ae000,0x48000053c0000000d54f,0xce7f388000000000032,0x1508000eb4400,0xccc34200000106,0x213a000011c42ce94d50,0x2a881482c66d5a01683,0xb2fc318000923904680b,0xfd16ad2bdd1abc08042d,0x20000227c8bec5900008,0xafdc00000015910003c0,0xb500a000023bfeb84000,0x64bb7000020516724892,0xe45800005aa4750acc08,0xc664b9e5434166d31,0x90003221c4cb3df0000,0xa2ccd03de18417c45503,0x53f4233356c0000d115b,0xa7540000000000,0x38b73d1b00006c3c0000,0x4d25192ca13b3d0e]
private def g253H9Page6 : Array Nat := #[0x9038529d37c543cae,0x3ba0c147b06180008d90,0x1ceac0004674bd000001,0xc7071ae0003595000209,0x51520000000c3c0000,0x7,0x4000914c000000000000,0x206343daa25230,0x8333a0b0003043ca78,0x894000000000,0x229800016cc000649c00,0x6e000000000000000000,0x44b0000000cd4d468b,0xacf248a811000000,0x598d024000000025e000,0x2249f4000cd5800096e1,0x86e24000149499e72d64,0x67f400062453d200f91d,0x14dcea6a9800053102df,0x399cc0000000cdec0108,0x220f0003060000216b42,0x48c4fc400000032d9000,0x30c4f24f3d5cd3dd0001,0xc910000000000000025,0xec400001175b5d00012b,0x37f08522e2d19b3a9,0x4035b558321054ac0000,0x559e57e8b4d84c52,0xc7900000004a60000000,0x223dc1581970002,0x8b3d217c8ac0,0x2d00000c5632314e5800]
private def g253H9Page7 : Array Nat := #[0x89400000019a8,0x48040c94802dc8800000,0x3127cd3c000139d28c03,0x8d592dc00011584a1000,0xd26be2234498b4eb556f,0x655a7ab556a00008edcb,0x24c,0xcf8b97d1dc0000003057,0x81254d4025b2ad0613dc,0x2122c57e25711,0x9d90002b010000000489,0x17957f5490003b4f679d,0xe856c000520e1f304993,0x2341b0d19c54a845dcf,0xa5bea85d53aec1e2470,0xac000c6ac8be0f09021e,0x8ada27680008b840008f,0x8754c58895d3581c7439,0x6e8c37a84af32ae5df,0x1b144580000b1b00,0xd20a1ef00031e42d6000,0xfc000000293f42a8000,0x900008ff80c50000000c,0x4000913b0950000bb0a2,0xcad4e9c566cb351a0628,0xde913716d734eb48c652,0x61019206294c0004f021,0xc5229e954c7279cb990a,0x8b04a800000000002bff,0x58000000000005113ca6,0x51bfb3bfb7e4b10000d0,0xcf9d9c2077]
private def g253H9Page8 : Array Nat := #[0xa00029f672240000000,0x616ec000843e1eb00001,0x2ba8000c7290bf00002d,0x7972f4047b2a99395a50,0x3800047a800095e82778,0x65b1a60800000012a2a1,0x45693bd47980002f0,0x1cc6dc1ff00021e00000,0x10000000d6d80000f050,0x80330d600001dba5e3a5,0x5c0000910351acb9e21c,0x22a624aec0005669c581,0x367960d096139b02b88,0x2b500031760002115000,0x7a0003a5600030c26330,0x5075f146000000081cea,0x142cc60b0fc8af3b0,0x23cb08000000011911cd,0xa529d556000000002e91,0xdb8d904d3108dc403b0d,0x3570003cae00000008a5,0x3c6185d38680002,0xcf9800000000,0x92bc0000000554102000,0xf1d2d20e3000000030cd,0x6dcd64cb1c850e9bc552,0x72f344d956c0000000a6,0x41a00004dc526e1bc05c,0xcf923a411d705ec285,0x221605f83ceae700000,0x828c000405400,0x1b1300023f704cc000]
private def g253H9Page9 : Array Nat := #[0x341b00000004a2a2fb0,0x35a312d985992f800000,0x3000002502865b336000,0x50e00038fc45ff,0xaab2e25309c800044e80,0x162b21bc5efab7000344,0xbf0000c5b15198764000,0xe32ff04a8000000142bc,0x2261c8dd15020,0x9bc000000,0xe3891d86c48340000000,0xe00012670000bce05a24,0x829d036a09400061da13,0x1080004c9800000010ce,0x41432c9671f682783890,0x9108949a54b624a31e6b,0x29267cc00089283e5883,0x3b2b364ce00015760000,0xaa851d8cc64e3a304012,0x318566a80002cd64e,0x25400000000000000000,0x32aa8f8eca576880001,0x5372dda80b000000000,0x52cc784000e8644b0ec1,0x1b969b1cecb1c2d7aec7,0x9d64c41ec26c0008f601,0x92d743a64f02a78ce5a2,0xa60b500022434c82384,0x13b273a44a9a95c0000,0x140f4d40000000346b00,0x44652d0a41f3d9444,0x6600000c7c4a7559a6c8]
private def g253H9Page10 : Array Nat := #[0x445000000012c02ce5c,0x8c3835c0000000000117,0x4f91872bb10eb0000000,0x31a6644c6b4e47c80006,0xc00011e307c90040008d,0x337c040,0xcf000318a85e00004408,0xd00000001633a68b55da,0x567e47600003c,0x2a5f00000000000000,0xb800000019cecf553480,0x4000d074000948400003,0x7a85fa242681708b8f4,0xe76c43490a80009171,0xb1294000c3e78676efc0,0x1c6d0cf4000e9a836,0xc303976e4c0008801802,0x8f0bee5d006e00000002,0x49fcc8f8000cd4800046,0x5a7d30b4e10d2eb6c47d,0xbf42740000130c6d6,0x14505a124ca5800000,0x1a220cac000ef5800,0xc7f00004150000,0xc0008b17c0a00001be0,0x21b64ec02ebd2440000e,0xa9b0001159c024000000,0x5d0002b3e67d5427a4a5,0x2000143d81dc1630003a,0xb4580000000000000245,0x353500000001460000,0x156ac33c0000]
private def g253H9Page11 : Array Nat := #[0x40890000000cb052ec00,0x43f0003b9f4593128f31,0xe02a9000029cd2464155,0xf0000b9bd2b655e001b2,0x8e940008ab000053ec08,0x37e000252d0000000,0x3c0000000000c9f95940,0xc0f44a8336286401f016,0x43872658b54000d18,0xcb4acfbad000000085a8,0x154484559361438cd3a1,0xc53d213894428e2dd547,0x6e437800038b7aab8000,0x77c00487f0ac0c519418,0x800000035adce692dcc1,0x27391d01e748e857b145,0x82553140a40054c00003,0x8730d360000000095350,0xc4c1bd132f39,0x13efa31a4ecd203d23,0x2c6bca85423469832f0,0x1af353a4b0e000242900,0x320000290801f3b3000,0x2d1c0000003,0x24ee400000000b900000,0x7442a1a55cb37063e58b,0xad000000000000000000,0xf00000f7000000000004,0x8000000000000bb88649,0x1d50eee27a26f8000afb,0xeb0400014153b60000,0x125c000d34e18800000]
private def g253H9Page12 : Array Nat := #[0xe5e8000d10aa6e000000,0xb680000044000cb94000,0x2aad00014ac941f0760,0x82e8000d3659c600,0x99fcf6fb6934dd4ee42c,0x5700012870002c8c0002,0xc0a2c8df89000006c4a1,0x446b3c40000000000011,0x1fb4a4d35fad0f049,0xee3ba8b2d3aa00024430,0x10fb16f21a80003aacc9,0x8000000009558000f2f,0x2ae40003,0xac8b0000a7c353400000,0xd0c45970ff69c500031a,0x11c0d40001a5500031c0,0xcd002ebe800006370790,0x21d35393a098bb51daa1,0x16ed35c2c9cdf40874ce,0x67ec06fd5719f28972,0xc160000d6001f8f6c40,0x2ef713f4607ac2000000,0x18300014da0000000,0xb400a00014f8c6780030,0x3bc0001179000322eb6,0xfd0000532e8113fc000,0x34d400000000001,0x20710000000515c0,0x356e0000000475800,0x64a2a386d3070a7f8000,0x3c261684000e3d99d41,0xc00000000000c7d56100]
private def g253H9Page13 : Array Nat := #[0xc3c47738fa47bb0e0cf0,0x4bea1fd0000000c672,0x386d897f3c682140,0xb422938132712f680400,0x6d40b3e2ad4860000000,0x490ef94ec4bf516f3a21,0xf14f36acb38000e3,0x35e000335a487800012e,0x1440ab1050a6a0f85221,0x542501fc96d9d88e094,0xaeda061669fc63e41800,0x8fc000620e5780003435,0x1427588e541cc0350de4,0xb4ffc2f4000000256f09,0x184000000008bf,0x358bcfa82e4f2ec,0xeedc34cc000293d10cc0,0x839d874000253a6e192e,0x48c012c6335bdac45cb8,0x8d4bb86caa26c96303c2,0xc43c0000ac0000025d0b,0x19fab8eb6492af3e00e2,0xceb003a5084000521d,0x3a1600000,0xce4c3b14bdc0bc000000,0x5b4000093ab0de2efd5d,0x1344fc09a1a488c082b9,0x4536000058489d80006e,0x28d0c1912ab2e9,0x7a0002ac90c480000000,0x90003201ad54000c78f1,0x286d85ad47c21245dc16]
private def g253H9Page14 : Array Nat := #[0x12a1a592aa0ab82b4000,0xbb87048faf1547a5338,0xc985688000e4e6222ee,0x41195f04b3000214e0da,0xf21a29691f141905be,0xbd52101acd6254f00000,0x158e8566fe61bb16dc48,0xbc000cf5826bc7320b6,0xee4f5d0b6d380001d260,0x43a191952bf485910771,0x4f2b98035d207446534,0x4c0e47fec6c0000000,0x88e671e2451715c74b40,0x2359129b0b427e513,0x83610500000000,0xb8000d443afcd1300000,0x40000855137000246fc9,0xc0c7436d05,0xc3664b90000,0x50000000969529c02280,0x233bc8d6b4,0x4f6c5b902f0c90003005,0x6547deebda98a72c000d,0x63df3900002113b2,0x571819c1b38860a33430,0xf60c90000c8763f9efa2,0x898d0680001b99d4752,0xc86834a00032ea000000,0x1a40db927e4e88492473,0x2c01dcf1e49d044a4c19,0x31620000000c504000c5,0x4c2c0004bd70f2000]
private def g253H9Page15 : Array Nat := #[0xb0000000000004d00000,0xc00015570d5400000005,0x9164c0800000009b,0x4cfc2680000000000,0x6e3d1d0ed890ec0,0x723c000214700035af00,0x1331000000092f,0x7578000000042534d4,0x3218c00000031c9c8980,0x286f560985,0xcc0000a4be2850003579,0x3d9f151f8000026549ae,0xcb5704740008d0400080,0xb6bf1fc00033138da402,0x46aa000002600000003,0xb095817d4f4c8dd854c2,0xcdb51016e634dda13695,0xfa5740427334c9911c3,0x1b5a040672f2af363475,0x399dc4b0000c4612dd4a,0xaa911884b4cbc6bc3635,0x800023800000000234f,0xcf8415547a40,0xd237a5e0001581d17d34,0x9b42b200020d51421426,0x1c3cc407814090dd1f9a,0x7bed8d8f39c00e7a6170,0x28343700000000000f41,0x3,0x88a00000003becc12c0,0x4b5000000023ed068400,0x13c90000000]
private def g253H9Page16 : Array Nat := #[0x7c000e68400000000000,0x1bd10000000c437a5c0a,0x9c7131658d0000000000,0xf000233541700000000,0xc060000000000012c85,0xc21b3330000000000000,0x52e8000,0x0,0x4d0800024d000000,0x28900000000a92195000,0xa7d24a552eafc0000a95,0x8dc8000000342fca0a1,0x480d0dace50000c7c400,0x1a8000809000056e647a,0x7e0748577135eeea3210,0x61390003236000000061,0x19100009c8558800046a,0x802b4a0e2e79b0fe0ee2,0x3eaac23800033da101fb,0x53f122ad5104dbc5c917,0xddc000ee48149537886b,0xb38299c94e13d18f88,0xcc7c60ea49e41ec00000,0x577e0f20904c181ba6ec,0x89aa4a2c1380000000,0x8273c4a04c1fa9270340,0x20fa0002bef000196,0x304c00000006080000,0x80008f7b2a600000000,0xc00000035060000000f3,0x527544e3fa4638000077,0x28925b223548da48455a]
private def g253H9Page17 : Array Nat := #[0xca8b90b8000018f00033,0x95008f4c62d9e3e6eb40,0x42bae5a32d587cc6804d,0xd23eea1e8c03f5d52329,0xf32754fd0140fc000067,0x9289c1391a9ec2556f4,0xc831c6a00033760194,0x8430000a0ec8ae4e540,0x8fb09d0b28c00,0xc971840000000,0x25a00000000d0c0000,0x8428000000000034f100,0xa4d0000000830510ef6e,0x5a00020ea134a4c321a9,0x33f541fa7bd49828094,0xbe6386d3e400,0x3449]
def g253H9 := limbs80 #[g253H9Page0,g253H9Page1,g253H9Page2,g253H9Page3,g253H9Page4,g253H9Page5,g253H9Page6,g253H9Page7,g253H9Page8,g253H9Page9,g253H9Page10,g253H9Page11,g253H9Page12,g253H9Page13,g253H9Page14,g253H9Page15,g253H9Page16,g253H9Page17]
def g253D10 := limbs80 #[#[0x505404c9314c12148110,0xdbf62d87605896158150,0xa6ffffdfdfdfdfdfbfbf,0xc9083aa00ea003a6000b,0x402b9032c20ca8832820,0xee802ba00ee602b980ee,0x8eec02bb00eea02ba80,0xa90aa8423b88bac02ea0,0x22ba08ee622b98aac42a,0xec22bb08eea22ba88ee8,0xa26463b89bac06ea818e,0xa18ae868b19a28663b91,0x3b8b0eec62bb18eea63b,0xac6b230ee6c3b931a84c,0xee30eb040eecc2bb30ee,0x48ee323bb40aed03b940,0xb248ee723b9496c524b1,0x25b2c92cb23ba496c924,0xe782b9612c582b8e0eeb,0xee042bae0ae984b260a,0x992a844a99132c24ca09,0x3ba90ee842ba10ee642b,0x48cb0a0ee083bb10aec4,0xeec82bb20eea83ba20ee,0x50eece2bb38ee4e3b838,0xb9d16c744b1d0ee543b8,0xa3bad0ee945b2512c943,0xe9a2b9e92c7a2b968ae1,0xaac4a3b8a8ee0a2bae8a,0x9d8ee363b858eeca2bb2,0x2b8f0ae1c3bad8ee963b,0x4109900aebc2ba70ae7c],#[0x2e411b1042c410a90428,0x846c610b1842a610a184,0xba046c810b2042a810b9,0x10bb042ea11b2842ca10,0xc230a88c28230988c4ec,0xc2a630a18c2e231b08c2,0x20c2c830b98c6c630b18,0xba8c6ca30b28c2e831b,0x270a09c242713b0c2ec3,0x28470b89c6c270b09c2a,0x1c2e471b11c2c470a91c,0xb29c2ca70ba1c6c870b2,0xd090b44ec70bb1c2ea71,0xe2d1b0b42c2d0a8b4262,0x42e4d1b1342c4d099342,0x2b42cad0b9b46c6d0b1b,0x90c44ecd0bb342ead1b,0x311b0c42c310a0c42631,0x2e511b1442c51099442e,0xcc2633090cc4ed10bb44,0xa14c26530b8cc2c330a0,0x30b1cc28730b94c2c530,0xeb30b2cc2e930b24c2e7,0x426590a0e42639090e42,0x19428650b81428790a16,0x1b2142c850b9946c650b,0x913b142ec50ba942e85,0x2e491b1242c490a1242e,0x242ea90ba246c890b224,0xb13c264f0b83c4ec90bb,0x513b3c2ecf0b93c6c4f0,0xc750b9542c55099542e1],#[0xc2eb50ba542c950b9d42,0x8ac2e2b1b82c2e0b0996,0x1bb2c4ecb0bb2c0ecb1b,0x771b8dc2e371b85c2e17,0x6e970ba5c6e770b9dc2c,0x22804800046eb70badc,0x9e8220073018004a00e4,0xe04760ff03a60d002e80,0x868e18b85dc15c852012,0x89220a07d61df872a1b3,0xce29d8a2026d096a23c8,0x83160c022ec0b6a2c80a,0x3978e163720d5033d0c9,0x1890063ef0f543c08ec0,0xf11ee469115843d90ba4,0x13c64dc931a4b6928048,0x55654094ce51e142a4fe,0x3a5b6166e58515e056b1,0x4638188a60e97e45e717,0x6b99a9268999e065e992,0x409c9e7139bde6e39b46,0x11ee87a09e287729d567,0xa11083220627ff1fa07d,0x2d28a22246880a1c6858,0xc291823fe8e7a36a8ca2,0x699c2622972a56c94824,0xa30a8649fea7929cda6d,0xaa2a5aa82a9aaa552918,0xeacecb1f2c08ae12b24a,0x2f10bafae58b78ad7eb4,0x13ec2fb042bf9afa4bd4,0x96cc232a8c8a31e0c65b],#[0xcd68b510d2e3466d06b3,0xdeb3746dbeb6b6d99361,0x71396ae48b8d2e1e3830,0x63b94ecebae6ea6ba3ee,0x3dfef69bd52f423c94f0,0xfe6fe4bf38fbabe9af90,0x5f081c19b041c07b00eb,0xd10243a50d342f70af42,0x19045df163450f12dc47,0x2ec84d1f4475d1bb4699,0x74ae92a14a19267c92b2,0xcd4d335cc55306cbd12d,0xefd3ab4e61382cdc7362,0x4b43e50a54184feb3e14,0x74c252c7493d1fd46f51,0x53d54b5513d4134f0536,0xb4568958bd5dd561d545,0x9589160fd7c95dd571f5,0xdae16a3da23670596b63,0xd2f732dc576f6db896ca,0x157b1de5f785ddc77605,0x382e605f803dfc17dadf,0x8abe23787be19b855e10,0x26e43f8f963918d062fb,0xb665997ee5a595464e39,0x384034030585c1e70f9a,0xca63c432150283412130,0x8141a1a2103818198082,0x2760008452c40880101e,0x808209a060208850060f,0x4430000920a3e1400436,0xb868250e870243a1b8e0],#[0x9854403f108b05306168,0xe208ae282a0b09c921f0,0x8f0b8c40e55048bc9e1,0xa190b239641432872441,0xc3cad104e2543096118d,0x28a4e324b252492e9a88,0x479cfb40047198e46a9b,0x11d7fc8c68a0918702cc,0x447d5e6561164a9b8c34,0x4491cfff25111e71f558,0xffb4960f4a5c2a73d554,0xa2044c9e3fcc1004838,0x19377fe0ae0a246f9304,0x43dd8a23cf1d7086a46c,0xe5090471cf8cb8d2044b,0x11ce3fe9f42f8459bff,0x38ff813302024efff260,0x90359cc7440a49e1b981,0xf7af64220342d7f31100,0x92081e652dd9eed04024,0x10099a39e221e029479f,0xe7f30a008f3fb585f338,0x91030481ff1836450812,0x8c023cf0689c40254f3f,0x4c488f247a224485ffaa,0x721c933e870d544858d,0x1c073649a73f46275ebc,0x7064e5ebc250a112b79f,0xeeabf722471c8c46c083,0xcefc257e095ce3d50a23,0x478d0f2a89138e5e4463,0x1e94011dbe3b6090801a],#[0xd4d009115781262a254f,0xbd9340259f27504e3c78,0xcc4411f7c75c0047dc29,0xb7fd509e7c6deaa23cd7,0x3ea2208c39af98410493,0xff3744052287e95d3893,0xdb48907c50263e28135f,0xf9c039fdf272202a1ef5,0xd44208246ebbf2a8090e,0x925d79a0775e681d7f,0x1ebfeb40040250cf5cdd,0xd7c00893bcfd7d208049,0xbe201237df00011e7c7b,0xa200913fd708208e3c67,0x8899d23218ece665f3c7,0xe665ff63965996942a63,0x143f9212a69997565a4a,0xb530b160a5eff429e029,0xfc7351823c5cb9c99449,0xdc0239d17f4840cdf976,0x8911e8ecc989c34cd7e3,0xfe279a2c70a58e852c2f,0x4f9148ced4b17a90d038,0x68dce284a1978963bfc8,0x8ec055d09a383d883123,0x53423d2ebb492586868e,0x47af569024a62d238aa0,0x89417ac1e40481f37800,0x44e17bd22361fe163382,0x5d40475cd11ea301f7ce,0x7d9827dcc78ba8090b8c,0xf85ebee80249bfb00e73],#[0xcc824695dfe04f22a24e,0x475eb02b5c0093df00c,0x933f5360eb89277e7a71,0xc981a1c628f3c8430ea2,0xea1873a490cee4827bf2,0x1e694de5291c00342f88,0xfc23c824d6953e2a2fa6,0x3b140cea38bf78101247,0xe6937c926f3e50260f2d,0x7000cf3e3decbe029233,0x21164cdfd2b8108f9acc,0x87aa19441a17ff1f1b10,0x4c1f8ff58e1012281363,0x4d12012c7fedc7130c80,0x8acb35ce9235207ffc74,0x899bfff7448a224b7a56,0xc211444bdfa9fddb1228,0x35e84d518e926248f5dd,0xe4ec09f2e0e20c849179,0x834209a1e94c62f73419,0x3e8402a0826affb3eed8,0x1e238f9bdf00e242ffbf,0xc924e9bbf30d479abf2,0x1d97830068107f7f90d5,0x8fa751cfa1a802a04fce,0x913ebff9a0a4d94026,0x2a489e7418a024cfdd92,0x81ef8d42816509dfe68d,0x719f78e34722499bd5a7,0xe3f038291e7e8e2891d,0x34cf3d9200903cd1e023,0xe1548c81353cb96c4d00],#[0xa0689fb22b04755fe338,0xcdb9f898808f98843c8,0x136e7966cc6a579f5500,0x631422405ef3ead18e61,0x9240955e78f382503fac,0x4493431ead1088d15fe5,0xc644164c9fabfde7a8c0,0xf8958c540992c7baff58,0x27c0a1ccebe13806485f,0x3edb184da7879d969516,0x635d088e4151f490e687,0xfdea4468bf3bac02523d,0x62233a99ffadc88f9c4,0x7414049e9f13b2ca45fd,0x671c0908286f3c76a674,0xf64498028898b7f0238a,0x4ac69a42ff338008a42f,0x4f1200339f32389a7eff,0xab001a47dec7510123bf,0x633fe798c8024bcdb1f1,0x61167d4471341f331899,0xac11d73fe79c560c082,0x48ee51ca9448340ffce,0x30b3e2410067df1fb164,0xd43211337f359184a281,0x79d627d4c104d9efe687,0x2099bf9cd23432113170,0x6840508d5bf9cf21448,0x5fdfce574801b2607fba,0xc82812b7e163eb01204b,0x3e3c362600a06adfce7d,0x61828cf8525a408081aa],#[0x320321130cd8e04e7f39,0x8fe7cd3000260ff7ff8f,0xa3bab7b0126db900a17b,0x484f1ed9000ceb39021,0xd9367e22a1012377cd50,0x32112a7feb1fc4e4000,0xffc24c400c88d53ffcf2,0x3fee6c0c0a47f3440466,0x6c500840d53fe6911048,0xe400119eafd480a73ed9,0x23af71fad2f300026778,0x24565af20200689ab6e3,0x92443f4dd495ffac3c02,0x167ee02a85725b7a666c,0xd18705663ad1cb66998a,0xf5227fa1ac80242e4ca3,0x6619ac8bf3da42ca3179,0x1a42cd1eb1d47a4e0c2b,0x6b0e4649a499e754abe9,0x4f700a38714fd0496e4a,0x5da35343cf526a167dfd,0xfdc3d88290b1fffe1074,0x26c28d35facd11abe68d,0xc475faa973e23e70e335,0x674ea124497ad1aaa788,0x3e36f4b480991e3aa492,0xd1dfdb4673360035eff7,0xd791335b3e7e6c94ad42,0xc54bf291a446a948f658,0xe3e0a50a0250f32206a3,0xc93b851222a1e071a3ef,0x49e00485faa97b98913f],#[0x256a624e8527471a44c5,0x95826cf26ae83148deef,0x739ee68f5f9bbab29362,0xbca120a653165aa42ae3,0xe2ca4d06f7c336ebfee8,0xc4048ec7f2a186626837,0x24efee9fd401237a7c4,0xc979d3c200ca363c44c6,0xf71b80b4843ff6078008,0x3fc080919c30c02219c6,0xe2a127b6d7080067deb7,0x3397c130334e04c7e]]
private def g253H10Page0 : Array Nat := #[0x104600800100c0108000,0x40108040080a130003,0x100600000200002114a2,0x104c0000005000002c24,0xe0034820ac0900020,0x40301022008a520401,0x20000040000000820,0xe8e1140100000000a2,0x83000000002410440,0x84010080a3800000421,0x140110020118601000b,0x18821000010088000500,0x220080000020,0x42200400882040001,0x10800000020042031020,0x100023c481040410004,0x820800300082094a0,0x30400000000800508003,0x840504800104a501800,0x1b440000e10080238003,0xcc0080000940000800,0x8041100200802308142,0x8000108420184138066,0x28ce301401100010946a,0x11804504004102320840,0x31020000200880000023,0x805380618848008003,0x300400802000001009a0,0x108a400c830806200006,0x7020630006009800,0x2014031040101000,0x21280a008121]
private def g253H10Page1 : Array Nat := #[0x204631e0030144730823,0x840119c2160c2011801,0x46009082101210ac05,0x18026000410b40000001,0x1801200230804200820,0xce000000070a06308405,0x175b80002e1b3,0xf3d6acf1630001f46000,0x109fd6bb,0x909842000000000,0x239a0000b0f330000000,0x0,0x268ca03534cd028,0x22c08000000000000000,0x184c0000000000665,0x50800000029949790000,0x40c20000000b6487ae0,0x533800059ec000000000,0x7fc0004cdf872a70e000,0x684d078a5d2eb70,0xeb488000da5eaa584f80,0x39,0x0,0x9066c0000000a5100000,0x1f2,0x95a000000000065a602a,0x1c996eaec000402c0003,0x10350000000294800046,0x55a2000000,0xb398d080000000000,0x1322000586000000000,0x78ddc6e9a8200]
private def g253H10Page2 : Array Nat := #[0x914000000047c0000000,0x56000000183780000f0f,0xa0002694000000000037,0x36b30d380000004c5,0x9700000000001e410000,0x10ae000000000000012,0x2936a70136f09b800000,0x2e80004d4e0000000000,0x207800000000000004,0x29ae000000000000,0xa4a00000004616000000,0x8678740000000000215e,0x646c00000011,0x5d640000000000000000,0x9e600000000000000000,0x2fb118000dc000000000,0x78d8000000191940,0xab9c662000000,0x4842,0x951f294a3aa000011a40,0x80008db791c0cb0000df,0x9ae8000a8f662328b,0x202c9800000000000000,0xdfd76d400039,0x1df7790000000,0xde18a81d4ba0956c69a,0x4b619,0x87de9e0000000000000,0xa3980000000000000,0x3080aee2300000,0x12f2000000009b600000,0x4020ac78001b03000]
private def g253H10Page3 : Array Nat := #[0x6000000,0x580011f86554eb580000,0x18540000000881000185,0x598000000000061d8000,0x119c498000000000004,0x0,0x258c65c0000001b1a000,0x9340001827a297,0x29f0874800000000000,0x8001d6c8000000000000,0x198de30e0000000a8d,0x130d800000000000000,0x0,0x1d3e000000,0xee97c595d9bd7eb94236,0x180004710001d8b06dbe,0x32740000b6c00000015b,0x5b9359b3ec303aa0a32a,0xa3a80001bc8000737e,0x2058000793200000,0x2242b63ac82cb213e800,0x88470600000002e28001,0x2000105ae63baf0bc681,0x5a959fa0aae99,0x1b6f743c4b792f,0x1a440000000374a0000,0x1944ed1200000,0x6af2fa00000008b2800,0x118b0000,0x999e7260,0xd2cb06e488e000000000,0xb5200000000e580010d5]
private def g253H10Page4 : Array Nat := #[0xd3343db2f20003,0x20005780a10000000000,0x119d1d6,0x18fd8000,0xa6fcb58cbb87142000,0xa0c4000657cdde800000,0x1a9e032b420000839,0xce32b200000000,0xa0000000000000000000,0xa8c8000000183e000312,0x36bc5a4ab42,0x7a160,0x70e600,0x1c0580000000000181,0x121b00011650000b230,0x45f52956b8c00000,0x42ec0000000000226,0x632017cc9329fe0000,0xaee32100,0x3cec0000000000000000,0x407a3163f48e60000000,0x191700000000a1daa32,0xe000000022f3ade00000,0x26f00000000000000489,0x0,0x6ac4000000000000000,0x800000069da000000169,0xa58000502310d22838b3,0xa3000000002,0x0,0x57d80000000000000,0x0]
private def g253H10Page5 : Array Nat := #[0x6d0dd80800000000000,0x80000658000000000000,0xd780000740190,0x7c8200000004b08,0x0,0x0,0x608000000281000023ec,0x2353e5223fb60b57619,0x67cd05f94ac000000000,0x65c80000000000000,0x0,0x11728a900c1000000000,0x43cc8d8a51,0x6b6600000008208af2,0xc907e000650b22480000,0xf4d8000d2,0x107080000000000000,0x2f02800000023660000,0x4000591a000402a00025,0x153c43a00000015a9086,0x4bab22e00019958000,0x3815cd7000099626300,0xadcc85a126092c00,0xd142fe241eec8376000,0xf60000000ec000000002,0x6fff716000000000060,0x2a8cdad1e00001dcf000,0x7a000000000000000001,0x181e000000000006,0x48a000000000015d600,0xa5545700000000000,0x1ea80002228]
private def g253H10Page6 : Array Nat := #[0x44742f88000e2000,0x1d1896a3060000000000,0x18af4065,0x232a00000000,0x135bb6700007aa400,0x1af6800000000012dd,0x2a23f80000002b0c0000,0x62728000000000000045,0x23400006b9c00073d,0x0,0x1800000000000004a3e0,0x80000000001dae000099,0x6ee00000000000000dee,0x0,0x20000000000000109a00,0x5b698a97b61cd0b7b,0x6de10520000000,0xb60800000068da0,0x6a720000001949800000,0x44e2000,0x4a0000,0x1298000370600000,0x790c0000000000000,0x4c2c00048628a40000,0x32f6ad1c90800000000,0x6ac324e91aa00,0x12758000ae68000000,0x1d9e0,0x702e80001d880011a180,0x40e0980dd5e644ed5,0x2f80019c000011f08000,0x22adad3bcf9456ac23b]
private def g253H10Page7 : Array Nat := #[0x15ec7148000719000000,0xce40ba984bafb3cb8000,0x95846800000000000006,0x2a8924fe000000000000,0x55b486900302cf890,0x20460000000,0x198f800000013e40,0x6252899e1f000,0x26400000000000001894,0xb524190e9860d5222add,0x4002000000000034,0xac700011ee0000000000,0x4a6327b0ae21711a5cda,0x1036830a000385a7,0xcaffa0ff31800000,0xbd6fb80000001c1c86c,0xae00000000000001b2e0,0x109664a3f2bc5,0x43468f691c0082000,0x646e2d200000000000,0x44940006be000000000,0x56dba1fe71c000207a00,0x39cc00046ec000,0xfcda8e1ea00000000000,0x839000000000005bb60,0x4d3ca5f69ed33ad2c,0x661b2aa00011148000,0x10b30c0a0,0x4934000000000042d400,0x0,0x6b200000000000,0xa1b50000000000000000]
private def g253H10Page8 : Array Nat := #[0x635c57a45e8000008,0x117b4a68,0x6bae000000000000000,0xc93e2c0000406000,0x278a430000,0x43c00000001b5c8,0x1c825360004a3a00000,0x46b42f4585e000000,0x205a0006805c69d754,0x7044493526aa00040680,0x2,0xc7400000d814ba000,0x2c3e0000cee0000,0x19258a21c7d00,0xa35456a0968add00d000,0x1c7ac820001862,0xa0000518fa2400004be0,0x2e0a7ee0000001c7,0xa1d8001f608001af0,0x98ccd7e00000000000,0xa66624b80003ae8ab880,0xc7e82c00029840007b6,0x45724400048161a600a3,0x38000eb9a42a0001ceac,0x2154000000070b0001c4,0x22800008f99eb0000000,0x187f000000000000004,0x198f000000078aa93800,0x1b10da7a0fc29a000000,0x613caa7228b,0x23a51ae383a200000000,0x108d285e0e]
private def g253H10Page9 : Array Nat := #[0xa0567bc8480000000,0x18ea000031600000000,0x158722420000000a7480,0x39060000756000000,0xa1180936b0a74e,0x7e844e570ca4a6697380,0x800000000001290000cd,0x9fc000000000043aa184,0x7,0x51cf33180,0xb34e0900019ea000,0x33a00000000000000,0xd0000000000000000000,0x194180000000001e6,0x1b78000000,0x11cf0,0x5f0086000000010ef00,0x1ab60000000000,0x2ec8000,0x5224ac92ad6a00029e80,0x20129020a7e2a3800027,0x7c0000329199329b977,0x9d4000000000000002,0x24800,0x70840000001b56000,0x0,0x86980000,0x80000000001880800000,0x2679285e58eda1,0x0,0x0,0x26e00000000000000000]
private def g253H10Page10 : Array Nat := #[0x78ec00000000000000,0x6c20,0x1856a222000370800,0x7db8b900000006be4000,0x6046b441000064cb3478,0xa0002d76000093cdb90d,0xa33a0068f2e0b26ae0a5,0x41000072f82f025e8001,0x2b04000794c00024d89,0x495c0004ae516a5caa00,0x9fe00000000002596000,0x181c2d9e00000000000,0x0,0x0,0xb80000474c7520000000,0x68001ec8800000063c90,0x2aff8d,0x48b600000019c3,0x2800005b716280000000,0xdf28000000000000007,0xa9f000000000000cd000,0x1e998001,0x5a1d365c5180,0xe8e20003cf0000000000,0xcbc28e00000000000aa1,0x70ec00044580006,0xa0000000000000000000,0x32f80004b5,0xfb000000000000000000,0xeeaa0a8b44720000000e,0x64558b,0x194e1ae2000]
private def g253H10Page11 : Array Nat := #[0x8220000,0x5be2060000001edc00,0x29100000000000000000,0x54bc269c5cc0000000,0xa0d000182a80000,0x626c0000000cb724d600,0x25660000000000,0x4c7184500000000,0x40000000000000000000,0x32100000004b57884c77,0x2c60,0x1422000000000000,0x80000005b1aa48800000,0x1c2a80001e7a2f9006,0x1423800000000000000,0x17ff73e0006d4132d80,0xb9a5adb51a5b120b800,0x19a0d91a224c734d0000,0x7b2800000001,0x1b3ca63800,0x51ec133d00000000033,0x4,0x368800000019dc00000,0x1a760005499043000,0x1a59000000052a4,0x2a8400000004d680000,0xe75000000,0x1b29800188c80011f0,0x147a80003510,0xdc00000,0x0,0x3570cf00006bd4]
private def g253H10Page12 : Array Nat := #[0x28000000000000000000,0xb0b80012dbd7ce91,0x0,0x1a5dc11c1f600000000,0xe0000000808ac9000000,0x356a88729d8000b0796e,0x4663b19c4c1096782ad1,0xba210004e600017f7b,0x5bc8000000000000,0x75e3d2a0000000000,0x1cb1319600020d20000,0x11ee8000000000000000,0x89f23782e48000000000,0x3c800000018729bfeca3,0x60d60001324000288c8,0x0,0x0,0x31e000000007876910,0x5ef00c8a00009871a480,0x7a0,0x68980017228000,0xc00000000d0e00000000,0x3a2a8c5000149,0xea000000090cdcc20c7,0x38000000000000010152,0x9b480010bf3838700c8,0x8eda8d00f698a000000,0xdf0001ed400000007294,0xfc38fdcdc6b600000010,0x8c4a0004413c4a3bd895,0xf800000000000001ad4,0x5b2000000000008934]
private def g253H10Page13 : Array Nat := #[0x2144000000000000,0xd0400000005d1800,0xa220000000,0x1a99c43c07000000,0x10598000000633200,0x67e5da2,0x0,0x26383f00006b9433400,0x180f8438b09000,0x1ac2f96e0002788,0x20c1e65ebc600000000,0x12d000000,0x100e,0x9f80002d17d6a8,0x89c489617f00,0xa6880000000000000000,0x1e80000003a9781596f5,0x18000000000117c10a4a,0x47ea85e000000000011b,0x612,0xfc00000009a100000000,0x20b7800050a0000362c4,0x2ea64c,0x222c95480017310cd4,0xd888218900000c0c7de0,0x46a49ceea120000001c6,0x5df15800000000000087,0x4a81d9d6600000000000,0x10db800005df24000068,0xa7080011af8000000000,0x698c00000000000001,0x72bf6000000119f63000]
private def g253H10Page14 : Array Nat := #[0x1d070000abe000062,0x0,0x2400002aa0007c2e0000,0x26a1bc29d902381,0x445f148800,0xd0800000001d6000729c,0x9,0x10458001b17ab8400,0x26c0000000,0xda00022b800000000000,0x80000000000000000041,0x8ad1f694336ac000481,0x3bea0d97de7990a71307,0x67839,0x0,0x0,0xa19a428,0x104b0001710000000000,0x6f200000000000000000,0x9f6a143c860000001,0xa0000000000000000000,0x3d4a0000001ddc80002b,0x6d4a8878000000,0x138a9e37ea71a1c83020,0x40000001040183231d54,0x43862f2a7f78910c3,0xd44737b3d8001a09e180,0x26090b6163be22aad908,0xa263654cc060000000b3,0x7736e4800096261b5a6a,0x416c0006,0x258400000]
private def g253H10Page15 : Array Nat := #[0x31042213474a82000000,0x4bd6,0x6a5c6000000000000000,0x1abae92a01f8001d8,0x440a000075c000,0x128d0001aa60,0x131580,0x28c00000007d35858800,0x27f786ca854a61,0x4520273800000000000,0x0,0x0,0x62980000000aa28,0xc91aed7c000708db2380,0x9b9000000000000005d2,0x199a00000000000000,0x19370000a0380000,0xe480000005ca600,0x469d0120000000,0x94b634adaa0e80001668,0x9a28001979d0,0x1cb80000000000,0x2c7200000000000000,0x0,0x4b5422c0000000000000,0x6c9c000653e000,0x1e67399ef05380000000,0x71f38000e81800000024,0x230d2b3427,0x22000000000000000000,0x1b,0x5d5c0000000861839c00]
private def g253H10Page16 : Array Nat := #[0x15fc00000000000000,0x19be000123900000000,0x0,0x1ebb0001aed800,0x26e130528360000a4c,0xd00009df800000000000,0x12680015d,0x0,0x8cf585000000000000,0x0,0x0,0x5348,0x8001910800000000000,0xdd,0x246000,0x91880011c900011450,0xa492ca034b2cfe00000,0x28f,0x672abfd6fe4f20000000,0x3,0x192200,0x451a000,0x36266f496f13d20000,0x115b17a99f4d6c200000,0xa30cce60000000000000,0x6d11,0x78c600017a400000000,0x8001882e9ba0fffb4600,0x48600000000000001e70,0x1022455d603db2a0002,0x1512da2e00000,0x2f326b92de6bc4000000]
private def g253H10Page17 : Array Nat := #[0x77800045c8,0x87be82c880014b380000,0x8000cb60001295800053,0x1505,0x7da00f70,0xd8faa1520006aac00000,0xf88001182cad2000614,0x51b400000000000000,0xae6282807980000,0x21cc0002c1c00,0x58600001bb96f8001ad3,0x2b160004b404a7e,0x1230000000000000000,0x24e419bf586000000,0x394e0005bd02b80000,0x84574000000000022d20,0x80000000000000000122,0x28989693d33afb,0x0,0x40a10f7ec45ed980,0x8580000000000000,0x3d800100000009b2fd80,0x19a400000000001a,0x9cc0000000000000000,0x37e86d54b18000,0x10ad000000000000000,0xf45e7b7a6d7000183880,0xf5c4c12000000094b033,0x386915a000101a8000,0x0,0x0,0x36e2000]
private def g253H10Page18 : Array Nat := #[0x4600000000000000e748,0x38,0x0,0x37fa0004bba0000000,0xa94000000000069e40,0x0,0x0,0xd0000000187d678d9c58,0xc0000000000000000002,0x98279d6000000000070a,0x2c40000000,0x44a02f3f800000000000,0x4da4000000000056a616,0x84780000000000000,0x0,0x7b06537aa70b2480,0x3d1605800,0x3643848f4f78a0006a4a,0xa2c282810000000492eb,0x21b309d691981b7abf92,0xa52ad1432408e369cb40,0x2eef9f7fecb7e49c0098,0x1d4d9e6f7,0x11898001a90969,0x805000013c73ee,0x9e5b2000000000044da0,0x80009e58000000000158,0x249868800000000000bd,0x93721000194e80000007,0x1fe98,0x48ba000000170f000,0x18ac68c8]
private def g253H10Page19 : Array Nat := #[0xbe6bc000000000054be0,0x42fe000091a0000000e0,0x2bd20000000000,0x9a000000000000000000,0x66a2cae000279422540,0x482800000047a4000000,0x1,0x85e80000,0x0,0x48a38dd0000000,0x6000000000000000000,0x19786792089000000026,0xf07a65111d800,0x80a000000063d8,0x19d20000c7b80000,0x11abe2b6000000000,0xda0f01667791e0000000,0x1c000000000055849338,0xb548000000000000008,0x6218000000,0x50eeb0e800000049c4,0x66cc0000000ddb00000,0x13200,0x59e2000,0x18cddd3bd62a7ca0000,0x110b000000000,0x47a60004640000000,0x7d5af831e81ffafa8000,0xf80000007bc60001749a,0x10ea0000000000000108,0x2da000094e0000000000,0x6600042a20000000255c]
private def g253H10Page20 : Array Nat := #[0x7ce400065ba00049,0x9f167900000000304000,0x670001124c4c00000001,0x12,0xe96e0010000694800000,0x7d4b383126000618820a,0x504dda6b6c01470,0x1315000000000009d280,0x951a8ae0000000000000,0x14000000000000002185,0x1066000000000000001,0xd6fc0002210000000000,0x305800000000018f5,0x10066414040caaa2fe8,0xc0000000000000000000,0x10d348f,0xca78f200074da0000000,0x2800000000000000000a,0xbf1a0,0x38fe000,0x46600e99200000000000,0x1e92000000044,0xc94000188b8000000000,0x19f18000,0xf000043d000197680000,0x1adf80000000001ad,0x8ecab120000daba5c,0x7a0000001052a4dfadd8,0x16f6800136a000000003,0x4d2e00000012be800,0xc1400000000000,0x24ba00000000]
private def g253H10Page21 : Array Nat := #[0x142a00,0x2da08d02ae0000000,0x84e800000003122ac0,0x20000000000000018300,0x1e9fc8a40006d6,0xba9aa20004be9560a6ea,0x64f800000000001877d,0x1cb596018e3978a5d000,0xa1763100000000000,0x192800000000,0x884e2960000000000000,0x9767871587e2556846c4,0x3480001cb00000002cb0,0x6304e82eb00002,0x8e4000000,0x54a40000001cd0,0x720002b88719f1c80000,0x170000654a00066,0x19c68000000000,0x77820000000,0x15bded9400064d20,0x232e0000000000000000,0x0,0x15c080000006a6a0290,0x8d1000197e80,0x706800118a800086f800,0xd7800000062860000550,0x49fa9fc42568cc00009,0x6dcaa5e000000000,0x86000000000043f931b,0xd9f5b0000b4fa4ae0003,0x408c0000001867f4]
private def g253H10Page22 : Array Nat := #[0xb0981e40000000000000,0xcd0000000000000066dc,0x927983d4,0x48f5062322000000000,0x25300000306000,0x282000027038da0,0x7044800000000019dd80,0x27b291f8488000414,0x6900000640000b27d10c,0xe800012080011dba9a47,0x378e000000152d800015,0xe37975daa9c05e000,0x1c00000004ea4644c108,0x4838000610cc1ab5b09,0x479ca770000000000,0x1b1b8000342a372,0x70000000000000046d00,0xdd460000000000000110,0x8039010000889cd99f09,0x241800000009aa2,0xc00063e549191ed9e100,0xa93cc4cb259777086d19,0x76fb31f80000000000,0x80000000004599a659e0,0x44859a,0x56d0000,0x25440000,0x1b638000000000000000,0x995627225b0001b4c000,0xa4c705973bb56e8616bf,0x1b4874869ed13a2a,0x1bc0000001651b7ee00]
private def g253H10Page23 : Array Nat := #[0x41dc0000000000,0x436469b80000000,0x9dc0000000000000000,0x942585200000000f9800,0x52000000000019856a79,0x18000000000000000013,0x412a000000166d80004b,0x66281a73e4f659b2000,0x17224cf400000000006,0x0,0x42940000950000000,0x250000000000000000,0x29200000,0x6bb40003836000000000,0x48680000001d55,0x693000000000000,0xdfc800123280,0x95200017505c92000000,0x3d6a0000000000647c,0x11680001b3300000,0x4b060000000000000000,0xa460000001065,0x0,0x0,0xe00000805817c000000,0x0,0x62a80,0x8001b0c17ea000000000,0x20930e000030f4573ca9,0x1ac900012bc00014b47,0xc0000000000253d48300,0x2a64a868001abd64a]
private def g253H10Page24 : Array Nat := #[0x4a620001ada0000000,0x0,0x0,0x26c8000000000021e,0x7000000000000000,0xc0000000000000000000,0x58bd9cb8000000494,0x33800000000012138000,0x8bb88a7b,0x1f523d0400,0x16510001b317372000,0x1e9c0af60000,0xe4d8000000000000000,0x200036a000000,0xfb62f4ad7eab5c728000,0x1,0x10798e9427800043ba00,0x8d761fc2ae66280acf02,0xac5701cf6e4200f40004,0x5957dca99700000a4066,0x84880000005bf8212452,0xa3800000000000000000,0xc20000156480011,0x3d525d000000040e800,0x0,0x7a0000001c4b80000000,0x18668000000398c00058,0x47540000000000000,0x2ade00076ce0000348,0x0,0x23580000718000000000,0x824a5f80000fb8000000]
private def g253H10Page25 : Array Nat := #[0x18ce000000000009bd8,0x740000000031a00000,0x2f78001b535a46000000,0x129c29226a0000,0x0,0xb2a20006490000000000,0x1360003b26000000014c,0x4c059a06,0xafe0000000000000000,0x237c0ae0000000000000,0x11d961b7,0x269e0,0xdb1e00001a8000000000,0xc884c0001d4f0000a4f,0xa5c800000000000006,0x6af98000b57800000000,0x60bf625e86,0x629e,0x4bfe00046a200000000,0x41d59cc83ada45800000,0xad696aa5340000001a0c,0x6a00043cf33762c62024,0x3bcf956000000066,0x99190b8000000000,0x0,0x4000028dc00000000,0x7d60000000000000000,0x3a7e4600002ca80016b8,0x672d800000000000007,0x118443c49da586bb6061,0x2f38000000000,0xd42000000000007f2]
private def g253H10Page26 : Array Nat := #[0x0,0x120f0000000000000,0xcec0007926000,0xe7180000000,0xc0000000000000000000,0xec000000000004c,0x0,0x0,0x4578000470a2e4000000,0x0,0xe1000000000,0x1db64461032a10e9b580,0x102e000,0x6b80010673c8f2c68000,0x825800000000000,0x1d2600007fe00,0x1a9b4424000,0xe4000291260e80000000,0xa00023f2000198800078,0x21ee75d8000000489,0xfa000000008060000000,0xcf8d200000009bf203a0,0xa38ad068000000562149,0x9eb116864f8993a9ab4d,0xacc0000000000135d6,0x69430d780,0xccf80000000001c68800,0x1744b2000218e183c8cd,0x6c32000000000000010,0x0,0x11d3,0x19f40001171412ea9e8]
private def g253H10Page27 : Array Nat := #[0xca498000000000000000,0x87780000000000a1bb12,0x4c500004c860000001,0x58c606200020f00,0x264c00,0x1ad40000000,0x0,0x598d4c7c000000033080,0x4c662a2421,0x2d0600000014300832,0x20001466000000000000,0x800000000000000001a8,0x107dcc52cb20000340,0x4fa800000001651ac0,0xa3e8000000000000000,0x774e99280002a7800,0x610001c66800023d0000,0x20001a068000000424e7,0x133e0000000384593,0xb3a00060242e78000000,0xf508001a6780420004,0xada54ba600000008eb80,0x204fa150a0e970a5e,0xd60b81334c54213df05c,0x27b0000000000000019,0x47be00,0x1f32d28000000,0x87e8,0xe0000001864800000000,0x6a97073b6d,0x9068001688376a,0x5408000000100380000]
private def g253H10Page28 : Array Nat := #[0x48520006661349cba400,0xb2e00000000000000000,0x6,0x0,0x888245000,0x5ac0000,0x5ccc000000000049c80,0x10e4000000000,0x119e80000000001522,0x1d6665d40000,0xeadec870866000000000,0x169,0xc000000004c641fd0000,0x90000310ac632778000a,0x800191c0b3d1cd36b495,0x4988000015da04,0xb40000001a5a00006618,0x141a57a3,0x52da0000001a66000,0x4fc0100004c6a0000000,0x13b488000043545,0x1238000000043b800,0x127b80000005940000,0x5c000000007b00000000,0xabb800000044560000c,0x1aaeeb32000000,0x0,0x758c000000000000000,0x62a00000000000000000,0x129423a00000001280,0x2b1cc000000062c99038,0x123c8001e4387]
private def g253H10Page29 : Array Nat := #[0x0,0xafc8000c0e0000,0x478e000000000000000,0x14b800111e800000,0xd500000000704000122a,0x2ac0000001f2680,0x8000210a854000000000,0x5a6,0x0,0x24c58ff0000000020e0,0x153,0xee00000000000000000,0x1d6c2a1174080008d2c,0xc000000090a000000000,0x502,0x592400000014598bb0,0x4a62800000000000b6a0,0x168c0000000000125,0x4705200000000000000,0x4be7910f3ea9bce8e45b,0x8f0001b00800000076,0x0,0x182d00000000000,0xc8000000688400043160,0x127,0x278a34e8000000,0x5c00000019bead540000,0x9a2c800096880000002b,0x98b861fb3e8ce,0x8f1800000074dc,0x0,0xd8b8001a90000000]
private def g253H10Page30 : Array Nat := #[0x8200000000000000000,0x1cdae90c0001,0x8130c80000363815000,0x0,0xe37be360100000000000,0x6c00000507c5de62e20,0x3b7f2d90000000000000,0x4ac60004ad45f4,0x1c0f0,0x1a3a0000000000019f80,0x291e000465ea2f800,0x0,0x1814f5ac0005c940,0x7a120000001710a77a00,0x25c00000000000000000,0x59420000000aff6,0xb9200000000000000000,0x2b08b66959,0x41000000069400000000,0x18,0x94a6b5e8000000000000,0x738000000131d800158a,0x5800000000260d240002,0xa153519e92ac00800038,0x1ddbb0e31c8c86,0x19c4908c7140006d38,0xd8000000000000000000,0xb4a61e80e,0x7b600000010586905308,0x18bce,0x11134d1a62800,0x947e2b20000000000000]
private def g253H10Page31 : Array Nat := #[0x3b917400011cc000495a,0x66961f8c7600003699a,0x420c000000000047dc00,0x0,0x260800000000000718,0xedf000113d00006cd80,0x688f6f121d7ac,0x2b7000000016779636,0x43093b6bccab0a300000,0x6c9927859a0f3,0x1e880012e5cafc000,0x81cca817380,0x833c3a603f800000000,0x0,0x36180000000000,0xeb2d4523800000000000,0xe1100006168b5a000109,0x78600007e69d9f336a89,0x5a000000000000018e09,0xa0004b36000000025e77,0xc440000000243e00060f,0xd0000ac500000000000,0x1813002cb584cf76b6e,0x0,0x74f4bd8000,0x8a3800000066e60000,0x44e00000,0x32500005f50000000000,0x4a2b,0x3928000000000000000,0x611800026e2000000000,0x2b2c5e10000000]
private def g253H10Page32 : Array Nat := #[0xb0ccdbe9d000182c0,0x0,0x20b60000000000000,0x97800000000000000000,0x62318513800107e00000,0x2bdc000000000066c8a3,0xa600000000006516b45,0x0,0x7821ed719e829be00000,0x28a000000000000006cd,0xaca9ac00062480002557,0xb8000000276a0006bf4a,0xf3c8000000000081,0x84000000000066c0a3b,0x2a7400000000004,0xcb300,0x180000000009d0000000,0x1ba000000045d6,0x162780000,0x0,0x1e000000000006a1e000,0x1964c3950af8000aaf6,0x0,0x2b10000000,0xa2271000000000000000,0x50e000000000000000,0x7440000001dd0198400,0x112c,0x700001cce00000000000,0x8820000000000005aba3,0xa270001f03b9c985635a,0x26d21340002947]
private def g253H10Page33 : Array Nat := #[0x2a9a000000000000000,0xc600,0xbc4000000000072f4000,0x299a0e1a19b380000003,0xc00000000000001905e1,0x48b4000040,0xf80000,0x280000006d2aa2b00000,0x13a80000003b3533,0x90e00000000000000000,0x4,0x417b8001a15e5f8a5600,0xf36000000022d8000417,0x670562a1c8000000256e,0x18b700019,0x45b40000000265800000,0x10036cacb2d0000110,0x9a000000000000018a00,0xb1c237269b600000006c,0x69300018b5c172520db8,0x3770d2a276d,0x183124e00000,0x36000000000,0x0,0xca0000000f5100000000,0xe00000009120001f61ea,0x6b0bb,0x42842ef0000000075a,0x18000000000000000000,0x403b59000023,0xcfccdc00000000000000,0xc8000094a0000c4e0004]
private def g253H10Page34 : Array Nat := #[0x126000000000057,0x19f2000]
def g253H10 := limbs80 #[g253H10Page0,g253H10Page1,g253H10Page2,g253H10Page3,g253H10Page4,g253H10Page5,g253H10Page6,g253H10Page7,g253H10Page8,g253H10Page9,g253H10Page10,g253H10Page11,g253H10Page12,g253H10Page13,g253H10Page14,g253H10Page15,g253H10Page16,g253H10Page17,g253H10Page18,g253H10Page19,g253H10Page20,g253H10Page21,g253H10Page22,g253H10Page23,g253H10Page24,g253H10Page25,g253H10Page26,g253H10Page27,g253H10Page28,g253H10Page29,g253H10Page30,g253H10Page31,g253H10Page32,g253H10Page33,g253H10Page34]
def g253D11 := limbs80 #[#[0x760581505013048110ff,0x36258932d85615053148,0xaed3e8f3a168842b0a80,0x7090a0d4b9cc9a24f46b,0x81608060402010103050,0x34221e1a320a28201c1,0xa2043b4808754021cc01,0x840077fe80107fa1043b,0x79a2028bea80287fcb00,0x1ccc03b50045fd00051,0x1900764]]
def g253H11 := limbs80 #[#[0x1922828560e008342e00,0x4c0d160a01a04000a43a,0x80f1503800180400c,0x58000c04028c80a03010,0x6000342a100801412100,0x63c0703c1e310d0200e0,0x4ba03011050c17000909,0xd3433100a8000a1e83,0x230003a0032000262000,0xd01060002a8202c1686,0x26170081c4a080232c18,0x89bb2058e59c01313eac,0xa749f9fcc0b8f0ce31a,0xd682e17cd8e08055a24a,0x7de8d999be0011fe001d,0x186d9ca9aa06b11315,0xdd46dde3d45101a2c970,0xb0394a159e90d9ad8859,0x50fc4d93151b8a2d67dd,0x1e84f0bba0a03c8c69d8,0x4da0cbcdc30588b0a3da,0x93adba2189b82338ab0c,0x420600010a986410e20d,0x78099068d18eea140008,0x23693800083258b4cb02,0x10ce99a0cc000000098,0xb9741d540d18953ea1c0,0x81e04d08b90a00082b46,0xf7804c690f39fa001844,0x8802a2b5c580c000d0d0,0xe188219e6a1b9bd8ed97,0x11df1e814b1b494e001],#[0xd8220355208aca0912c0,0x1ed5a89536299db18c09,0x10924019148915439012,0xc89a8680521821690675,0x1365a6c6181cd6cc07c1,0x2b0d3c7f0fc81590211c,0xf0dc194d2cd0088f878d,0x1cc61e0e1933de18b50b,0x259d30e384953b0cb9b6,0x62b88d980846441dd58,0x1ae998cd00c89a512007,0x6001a168e6075a2f631,0xadb442bc2d9229c251e8,0x49c00099620e00181a1e,0x7e0019279e59f6d41909,0x609482da38000dfd8109,0x114643415915f9cf08,0xdfc840000011a7206986,0x112a0000e91c80939900,0x95096e96d9e22308ae85,0x1014211e9b20014a505e,0x8a4f856192116a4d0d5e,0x87ae2de098bd15ac6541,0x186e817a29119d6a8b8,0x9f3c5a89e9e0ce60300,0x24818400091a1455c804,0x8a2120fa00055192e00f,0x7c4f9d75d95808720281,0x88217a00180b9f59ee9c,0xe623562f83b51889098e,0x396adaba210ff160077d,0xc30535d918c024785d1a],#[0x122100018db59ba26cc9,0x20891542031a0d474bf5,0x5fe4da0019f10a003f5a,0x548979f98d85bc13d13e,0x4d38934c910c2a258a5c,0x16724223e855d885521c,0x4a94099d9d18b78f8,0x296507e000a3b8f59720,0xa440010ea94d19e22386,0x6515de0e4b8240000ce4,0xa502c4796387d1778d6d,0x18369b0e0c92920005,0xb3c7c110001499904c4a,0x1d040]]
def g253D12 (j : Nat) := if j=0 then 0x5080c1010037f else 0
def g253H12 := limbs80 #[#[0xb0000009800000008800,0x4b80b600000000000001,0x380000004e0002583a4c,0x94000003,0x1c00,0x1f000000e8,0xa03c4900000160000000,0x75ab2251,0x6a800000000014c00000,0x18]]
def g253L : Nat → Packing
  | 6 => (7,6,7,0,0,6,0,g253D6)
  | 7 => (307,5,7,5439637,120,12,1059,g253D7)
  | 8 => (1470,4,7,9372237,138,15,1298,g253D8)
  | 9 => (1752,3,7,3080433,104,17,1240,g253D9)
  | 10 => (296,2,7,589839,68,14,1141,g253D10)
  | 11 => (15,1,7,65537,0,9,1047,g253D11)
  | 12 => (1,0,7,0,0,0,0,g253D12)
  | _ => emptyPacking
def g253I : Nat → Nat → Option (Nat × Nat)
  | 7 => lookupShort 2 13 0 6 3 1 g253H7
  | 8 => lookupShort 91 587 6 12 9 1 g253H8
  | 9 => lookupShort 496 2953 7 14 11 1 g253H9
  | 10 => lookupShort 601 6011 5 14 11 1 g253H10
  | 11 => lookupShort 101 439 9 12 9 1 g253H11
  | 12 => lookupShort 6 101 3 7 4 1 g253H12
  | _ => fun _ => none
def g253 : Forest := ⟨253,12,fun i => g253Y[i]?.getD (0,0),g253C,g253A,g253L,g253I⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_5 : CutRow g253 9 5 48 := by
  apply checkedRow
  apply cellsBlock (ar:=8) (rows:=0) (d:=3)
  simp only [cells,boxes]
  repeat' apply And.intro
  all_goals decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem g253P9_1681 : CutRow g253 9 1681 48 := by
  apply polarBlock (data:=fun _ => (word80 [0x820088,0xc42a244100820241a098,0x244100820088c42a2441,0x8200c0e03824410102,0x88412284201020008,0x84122842010200088412,0x284200a1120140881531,0x3030088c43238420081,0x2014088143101020008,0x841228420188402a141a,0x8c620906000884126842,0x208020300a090630102,0x8841228420108000a,0x4128862090600088412,0x68420181824160981c31,0x188402a141a8c620081,0x2014088143100a11301,0xc0c8153100840089442a,0x44510084008140284451,0xa11301c0c815310084,0x81402844510808000a,0x482c065008102014088,0x143100820088c42a2441,0x108a0241a098a4410082,0x241a098244100820241,0xa098244100820088c42a,0x244100820241a0982441,0x840081402844510082,0x241a0982441108a0088,0xc42aa44100820088c42a,0x244100820088c42a2441,0x820088c42a24410082,0x88c42a244102080203,0xa090630808000a0482,0xc06500a0c422310a0d20,0x90604229118684200a0,0xc422310a0d2000a0c422,0x310a0d20010200088412,0x28420204002110285053])) rfl
  decide +kernel
end PEqualNP.Outside.L_meta_121814

open PEqualNP.Outside.L_meta_121814 in
theorem PEqualNP.Outside.L_meta_121814 : CutRow g253 9 5 48 ∧ CutRow g253 9 1681 48 := ⟨g253P9_5,g253P9_1681⟩
