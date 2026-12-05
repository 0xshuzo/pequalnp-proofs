import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147752

-- BitVec 64 lower-bound kernel adapted from b-chase (V_meta_127691__k13, Apache-2.0) and grayboywilliams (PR #144778, Apache-2.0).
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
abbrev Row := Fin 64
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega


def w0 : Nat := 0x000000000aaa0aaa
def w1 : Nat := 0x00000000aaaaaaaa
def w2 : Nat := 0x00000000cccccccc
def w3 : Nat := 0x00000000f0f0f0f0
def w4 : Nat := 0x00000000faaafaaa
def w5 : Nat := 0x00000000fafa0000
def w6 : Nat := 0x0000aaaa0000aaaa
def w7 : Nat := 0x0000cccc0000cccc
def w8 : Nat := 0x0000ff000000ff00
def w9 : Nat := 0x0000ffc00000ffc0
def w10 : Nat := 0x003f0000003f0000
def w11 : Nat := 0x00aa00aa00aa00aa
def w12 : Nat := 0x00cc00cc00cc00cc
def w13 : Nat := 0x00ff000000ff0000
def w14 : Nat := 0x00ff00cc00ff00cc
def w15 : Nat := 0x00ffcccc00ffcccc
def w16 : Nat := 0x0a0a0a0a0a0a0a0a
def w17 : Nat := 0x0a0a0a0aaaaaaaaa
def w18 : Nat := 0x0aaa0aaa00000000
def w19 : Nat := 0x0aaa0aaa0aaa0aaa
def w20 : Nat := 0x0aaa0aaa0eee0eee
def w21 : Nat := 0x0c0c0c0c0c0c0c0c
def w22 : Nat := 0x0c0ccccc0c0ccccc
def w23 : Nat := 0x0ccc0ccc00000000
def w24 : Nat := 0x0eee0eee0aaa0aaa
def w25 : Nat := 0x0f0f000005050000
def w26 : Nat := 0x0fff0fff00000000
def w27 : Nat := 0x0fff0fff0aaa0aaa
def w28 : Nat := 0x2222222222222222
def w29 : Nat := 0x222222222aaa2aaa
def w30 : Nat := 0x22222222aaaaaaaa
def w31 : Nat := 0x3000f0f03000f0f0
def w32 : Nat := 0x3030303030303030
def w33 : Nat := 0x3030303030f030f0
def w34 : Nat := 0x30303030f0f0f0f0
def w35 : Nat := 0x3300330033003300
def w36 : Nat := 0x3333000033330000
def w37 : Nat := 0x3333cccc3333cccc
def w38 : Nat := 0x33ff000033ff0000
def w39 : Nat := 0x3f0000003f000000
def w40 : Nat := 0x3f003f003f003f00
def w41 : Nat := 0x3f3f00003f3f0000
def w42 : Nat := 0x3f3f0c0c3f3f0c0c
def w43 : Nat := 0x3f3f3f003f3f3f00
def w44 : Nat := 0x3f3fcccc3f3fcccc
def w45 : Nat := 0x4444444444444444
def w46 : Nat := 0x44444444cccccccc
def w47 : Nat := 0x5050000050500000
def w48 : Nat := 0x5050505050505050
def w49 : Nat := 0x5050505050f050f0
def w50 : Nat := 0x50505050d0d0d0d0
def w51 : Nat := 0x50505050f0f0f0f0
def w52 : Nat := 0x5454545454545454
def w53 : Nat := 0x5500550055005500
def w54 : Nat := 0x5555000055550000
def w55 : Nat := 0x5555555500000000
def w56 : Nat := 0x5555555550005000
def w57 : Nat := 0x55555555aaaaaaaa
def w58 : Nat := 0x5555aaaa5555aaaa
def w59 : Nat := 0x55ff000055ff0000
def w60 : Nat := 0x55ff44cc55ff44cc
def w61 : Nat := 0x5a5a5a5a5a5a5a5a
def w62 : Nat := 0x5fff000055550000
def w63 : Nat := 0x6666666666666666
def w64 : Nat := 0x7070707070707070
def w65 : Nat := 0x7575757530303030
def w66 : Nat := 0x7700770077007700
def w67 : Nat := 0x7777000077770000
def w68 : Nat := 0x8080a2a28080a2a2
def w69 : Nat := 0x8080aaaa8080aaaa
def w70 : Nat := 0x8888888888888888
def w71 : Nat := 0x88888888cccccccc
def w72 : Nat := 0x8888aaaa8888aaaa
def w73 : Nat := 0x8a8a8a8a8a8a8a8a
def w74 : Nat := 0x8c8c8c8c8c8c8c8c
def w75 : Nat := 0x8c8ccccc8c8ccccc
def w76 : Nat := 0xa000a000aaaaaaaa
def w77 : Nat := 0xa0a0a0a0a0a0a0a0
def w78 : Nat := 0xa222a222aaaaaaaa
def w79 : Nat := 0xa2a2a2a2a2a2a2a2
def w80 : Nat := 0xa8a8a8a8a8a8a8a8
def w81 : Nat := 0xaa00aa00aa00aa00
def w82 : Nat := 0xaa80aa80aa80aa80
def w83 : Nat := 0xaa88aa88aa88aa88
def w84 : Nat := 0xaaaa0000aaaa0000
def w85 : Nat := 0xaaaa8888aaaa8888
def w86 : Nat := 0xaaaaaa00aaaaaa00
def w87 : Nat := 0xaaaaaaaa00000000
def w88 : Nat := 0xaaaaaaaa0a0a0a0a
def w89 : Nat := 0xaaaaaaaa22222222
def w90 : Nat := 0xaaaaaaaaa000a000
def w91 : Nat := 0xaaaaaaaaaaaaaaaa
def w92 : Nat := 0xaaaaaaaaeeeeeeee
def w93 : Nat := 0xaaaaaaaafafafafa
def w94 : Nat := 0xaeaeaeaeaeaeaeae
def w95 : Nat := 0xafafafaf00000000
def w96 : Nat := 0xafffafffaaaaaaaa
def w97 : Nat := 0xb0b0b0b0b0b0b0b0
def w98 : Nat := 0xbabababababababa
def w99 : Nat := 0xbb33aa00bb33aa00
def w100 : Nat := 0xbbbbaaaabbbbaaaa
def w101 : Nat := 0xbfbfaaaabfbfaaaa
def w102 : Nat := 0xc000ff00c000ff00
def w103 : Nat := 0xc0c00000c0c00000
def w104 : Nat := 0xc0c0c0c0c0c0c0c0
def w105 : Nat := 0xc0c0f0f0c0c0f0f0
def w106 : Nat := 0xc0c0ffc0c0c0ffc0
def w107 : Nat := 0xc0eac0eac0eac0ea
def w108 : Nat := 0xc0ff0000c0ff0000
def w109 : Nat := 0xcc00cc00cc00cc00
def w110 : Nat := 0xcc00ff00cc00ff00
def w111 : Nat := 0xcccc0000cccc0000
def w112 : Nat := 0xcccccccc00000000
def w113 : Nat := 0xcccccccc44444444
def w114 : Nat := 0xcccccccc88888888
def w115 : Nat := 0xccccccccc000c000
def w116 : Nat := 0xccccccccc444c444
def w117 : Nat := 0xcccccccccccccccc
def w118 : Nat := 0xcccceeeecccceeee
def w119 : Nat := 0xccccffccccccffcc
def w120 : Nat := 0xcceecceecceeccee
def w121 : Nat := 0xccff0000ccff0000
def w122 : Nat := 0xccffccccccffcccc
def w123 : Nat := 0xcfcfcfcf8a8a8a8a
def w124 : Nat := 0xd0d0d0d050505050
def w125 : Nat := 0xd0d0d0d0d0d0d0d0
def w126 : Nat := 0xdcdc000050500000
def w127 : Nat := 0xdcdc0000d0500000
def w128 : Nat := 0xdcdcdcdc50505050
def w129 : Nat := 0xdcdcdcdcd050d050
def w130 : Nat := 0xdddd000055550000
def w131 : Nat := 0xdddd0000d5550000
def w132 : Nat := 0xdddd0000dddd0000
def w133 : Nat := 0xe0c0e0c0e0c0e0c0
def w134 : Nat := 0xe0e0c0c0e0e0c0c0
def w135 : Nat := 0xe0e0e0e0e0e0e0e0
def w136 : Nat := 0xee00ee00ee00ee00
def w137 : Nat := 0xeecceecceecceecc
def w138 : Nat := 0xeeeecccceeeecccc
def w139 : Nat := 0xeeeeeeeeaaaaaaaa
def w140 : Nat := 0xeeeeeeeeeaaaeaaa
def w141 : Nat := 0xeeeeeeeeeeeeeeee
def w142 : Nat := 0xf000f000f000f000
def w143 : Nat := 0xf000f000faaafaaa
def w144 : Nat := 0xf050f050f050f050
def w145 : Nat := 0xf0c0c0c0f0c0c0c0
def w146 : Nat := 0xf0c0f0c0f0c0f0c0
def w147 : Nat := 0xf0f0000050500000
def w148 : Nat := 0xf0f00000f0f00000
def w149 : Nat := 0xf0f03030f0f03030
def w150 : Nat := 0xf0f05050f0f05050
def w151 : Nat := 0xf0f0c0c0f0f0c0c0
def w152 : Nat := 0xf0f0f0f000000000
def w153 : Nat := 0xf0f0f0f050505050
def w154 : Nat := 0xf0f0f0f0a0a0a0a0
def w155 : Nat := 0xf0f0f0f0f0f0f0f0
def w156 : Nat := 0xf300f300f300f300
def w157 : Nat := 0xf500f500f500f500
def w158 : Nat := 0xf555f55500000000
def w159 : Nat := 0xf555f555f000f000
def w160 : Nat := 0xf555f555faaafaaa
def w161 : Nat := 0xfa00fa00fa00fa00
def w162 : Nat := 0xfaaafaaa00000000
def w163 : Nat := 0xfaaafaaaf000f000
def w164 : Nat := 0xfaaafaaafaaafaaa
def w165 : Nat := 0xfafa000050500000
def w166 : Nat := 0xfafa0000fafa0000
def w167 : Nat := 0xfafafafa50505050
def w168 : Nat := 0xfafafafaaaaaaaaa
def w169 : Nat := 0xfafafafafafafafa
def w170 : Nat := 0xfc00fc00fc00fc00
def w171 : Nat := 0xfcfc0000fcfc0000
def w172 : Nat := 0xfcfcfcfcfcfcfcfc
def w173 : Nat := 0xff000000ff000000
def w174 : Nat := 0xff003300ff003300
def w175 : Nat := 0xff00cc00ff00cc00
def w176 : Nat := 0xff00ccccff00cccc
def w177 : Nat := 0xff00ff00ff00ff00
def w178 : Nat := 0xff33ff00ff33ff00
def w179 : Nat := 0xff3fff00ff3fff00
def w180 : Nat := 0xff550000ff550000
def w181 : Nat := 0xffc00000ffc00000
def w182 : Nat := 0xffc0ffc0ffc0ffc0
def w183 : Nat := 0xffccccccffcccccc
def w184 : Nat := 0xffccffccffccffcc
def w185 : Nat := 0xfff0fff0fff0fff0
def w186 : Nat := 0xffff000050500000
def w187 : Nat := 0xffff000055550000
def w188 : Nat := 0xffff0000f0f00000
def w189 : Nat := 0xffff0000f5550000
def w190 : Nat := 0xffff0000ffff0000
def w191 : Nat := 0xffff3300ffff3300
def w192 : Nat := 0xffff3f00ffff3f00
def w193 : Nat := 0xffff8888ffff8888
def w194 : Nat := 0xffffaa00ffffaa00
def w195 : Nat := 0xffffaaaaffffaaaa
def w196 : Nat := 0xffffcc00ffffcc00
def w197 : Nat := 0xffffccccffffcccc
def w198 : Nat := 0xffffff00ffffff00
def w199 : Nat := 0xffffffff00000000
def w200 : Nat := 0xffffffff0aaa0aaa
def w201 : Nat := 0xffffffff50500000
def w202 : Nat := 0xffffffff50505050
def w203 : Nat := 0xffffffffaaaaaaaa
def w204 : Nat := 0xfffffffff000f000
def w205 : Nat := 0xfffffffffafa0000
def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,5,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (3,0))) (RN (RL (2,1)) (RL (2,6)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w91,w117,w155],[1,2,3,4,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x6666666666666666
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  intro q h; cases h
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,4,s1_C.map (mkCut true s1_Z),(RN (RN (RL (2,0)) (RL (1,3))) (RN (RL (1,0)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0 : List StP := [([w91,w117],[1,2,3,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_G2x0_ok : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_G2x0_ok)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 0 rfl
def s2_T : Nat := 0xbcbcbcbcbcbcbcbc
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x0000000000000055,3,[1,2]) := phaseSlice (w := 0) (flip := false) s1_B s1_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x2c2c2c2c2c2c2c2c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x00000000000000aa,3,[1,2]) := phaseSlice (w := 1) (flip := false) s1_B s1_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0xaef0aef0aef0aef0
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x000000000000cccc,4,[0,2,3]) := phaseSlice (w := 2) (flip := false) s2_B s2_L rfl
theorem s4_L : LowN true s4_R s4_T 5 := lowProjected (k := 4) s4_B s4_slice (by decide)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  intro q h; cases h
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,7,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (5,0))) (RN (RL (2,0)) (RL (1,7)))) (RN (RN (RL (5,6)) (RL (2,4))) (RL (1,4)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP := [([w91,w117,w155],[1,2,3,4,5,6,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_G2x0_ok : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
noncomputable def s5_D2 : BTree StP := (BL s5_G2x0)
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_G2x0_ok)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 0 rfl
def s6_T : Nat := 0xaefcaefcaefcaefc
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x0000000000003333,3,[0,2,3]),(0x0000000000005555,3,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 0) (flip := false) s0_B s0_L rfl,phaseSlice (w := 0) (flip := false) s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (1,[])) (RL (0,[])))
def s6_t : Tabs := (2,10,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (2,0)) (RL (10,8))) (RL (4,0))) (RN (RL (3,1)) (RL (4,12)))) (RN (RN (RN (RL (9,8)) (RL (9,1))) (RL (5,1))) (RN (RL (15,14)) (RL (10,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0 : List StP := [([w53,w117,w155,w177],[1,8,5,9,7]),([w91,w155,w172,w177],[2,7,10,4,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_G3x0_ok : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
noncomputable def s6_D3 : BTree StP := (BL s6_G3x0)
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_G3x0_ok)
noncomputable def s6_G4x0 : List StP := [([w91,w117,w155,w177],[0,11,12,6,8,3,10,2,7,9,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_G4x0_ok : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
noncomputable def s6_D4 : BTree StP := (BL s6_G4x0)
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_G4x0_ok)
theorem s6_L : LowN true s6_R s6_T 5 := lowSearchT s6_B s6_I4 0 rfl
def s7_T : Nat := 0xacccacccacccaccc
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x000000000000ff00,3,[0,1,2]) := phaseSlice (w := 8) (flip := false) s0_B s0_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0x6e6e6e6e6e6e6e6e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x00000000000000f0,3,[0,1]) := phaseSlice (w := 4) (flip := false) s1_B s1_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0xbcfcbcfcbcfcbcfc
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0x000000000000ff00,4,[0,1,2]) := phaseSlice (w := 8) (flip := false) s2_B s2_L rfl
theorem s9_L : LowN true s9_R s9_T 5 := lowProjected (k := 4) s9_B s9_slice (by decide)
def s10_T : Nat := 0x2cec2cec2cec2cec
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0x000000000000ff00,4,[0,1,2]) := phaseSlice (w := 8) (flip := false) s3_B s3_L rfl
theorem s10_L : LowN true s10_R s10_T 5 := lowProjected (k := 4) s10_B s10_slice (by decide)
def s11_T : Nat := 0xaef0fcf0aef0fcf0
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,24,25),(1,8,10),(2,0,4),(3,2,10),(4,9,25)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x00000000ffff0000,5,[0,1,2,3]),(0x00000000ff00ff00,5,[0,1,2,4]),(0x00000000cccccccc,5,[0,2,3,4]),(0x0000000055555555,5,[1,2,3,4]),(0x00000000cccc0000,4,[0,2,3]),(0x0000000033003300,3,[0,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 16) (flip := false) s4_B s4_L rfl,phaseSlice (w := 8) (flip := false) s6_B s6_L rfl,phaseSlice (w := 2) (flip := false) s9_B s9_L rfl,phaseSlice (w := 0) (flip := false) s10_B s10_L rfl,phaseSlice (w := 18) (flip := false) s2_B s2_L rfl,phaseSlice (w := 8) (flip := false) s0_B s0_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (5,[]))) (RL (1,[]))) (RN (RN (RL (3,[])) (RL (4,[]))) (RL (0,[]))))
def s11_t : Tabs := (6,11,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (10,8)) (RL (12,28))) (RL (4,0))) (RN (RN (RL (29,28)) (RL (5,1))) (RL (20,28)))) (RN (RN (RN (RL (11,9)) (RL (10,2))) (RL (25,17))) (RN (RL (25,24)) (RL (25,9))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D4 : BTree StP := BL []
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := levelEmpty
noncomputable def s11_G5x0 : List StP := [([w21,w91,w155,w177,w190],[16,17,5,10,1,11,6,9,8,3,2,4,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := rfl
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_G5x0_ok)
noncomputable def s11_G6x0 : List StP := [([w91,w117,w155,w177,w190],[0,12,13,14,15,5,2,6,3,4,8,7,9,10])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_G6x0_ok : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := rfl
noncomputable def s11_D6 : BTree StP := (BL s11_G6x0)
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_G6x0_ok)
theorem s11_L : LowN true s11_R s11_T 7 := lowSearchT s11_B s11_I6 0 rfl
def s12_T : Nat := 0x8e8e8e8e8e8e8e8e
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  intro q h; cases h
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,6,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (2,0)) (RL (2,6))) (RL (7,5))) (RN (RN (RL (1,0)) (RL (1,5))) (RL (7,6)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([w91,w117,w155],[1,2,3,4,5,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 0 rfl
def s13_T : Nat := 0x80ee80ee80ee80ee
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x000000000000f0f0,4,[0,1,3]) := phaseSlice (w := 4) (flip := false) s12_B s12_L rfl
theorem s13_L : LowN true s13_R s13_T 5 := lowProjected (k := 4) s13_B s13_slice (by decide)
def s14_T : Nat := 0x0aea0aea0aea0aea
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x000000000000cccc,3,[0,2,3]) := phaseSlice (w := 2) (flip := false) s5_B s5_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0x8aea8aea8aea8aea
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x000000000000f0f0,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 4) (flip := false) s12_B s12_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s15_t : Tabs := (1,15,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (6,4)) (RL (9,8))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (15,13)) (RL (3,0))) (RN (RL (6,14)) (RL (6,12))))) (RN (RN (RN (RL (1,0)) (RL (1,2))) (RN (RL (9,13)) (RL (11,10)))) (RN (RN (RL (3,2)) (RL (1,8))) (RL (5,13))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP := [([w64,w91,w117,w177],[2,6,5,4,8,7]),([w91,w117,w155,0xff88ff88ff88ff88],[1,3,2,6,5,8,4]),([w66,w91,w117,w155],[2,8,7,5,6,4]),([w91,w117,w135,w177],[2,3,4,6,5,8,7]),([w91,w117,w136,w155],[1,3,2,8,7,6,5]),([0x00ee00ee00ee00ee,w91,w117,w155],[7,4,3,6,5,9,1]),([w91,w120,w155,w177],[1,3,4,6,5,9]),([w91,0xcc44cc44cc44cc44,w155,w177],[1,3,2,6,5,8,7]),([w91,w117,w144,w177],[1,3,2,6,5,9]),([w91,0xddccddccddccddcc,w155,w177],[1,3,2,6,5,8,7]),([0x88cc88cc88cc88cc,w91,w155,w177],[1,6,5,3,2,9]),([0xa0f0a0f0a0f0a0f0,w91,w117,w177],[2,6,5,3,1,9]),([0x30f030f030f030f0,w91,w117,w177],[2,6,5,4,8,9,15,1]),([w91,w117,w146,w177],[2,3,4,6,5,9,15,7]),([w12,w35,w91,w155],[4,6,5,9,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_G3x0_ok : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
noncomputable def s15_D3 : BTree StP := (BL s15_G3x0)
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_G3x0_ok)
noncomputable def s15_G4x0 : List StP := [([w70,w91,w117,w155,w177],[4,3,5,16,0,7,10,1,2,6,8]),([w91,w117,w141,w155,w177],[10,4,3,2,6,5,8,7,1,0,16]),([w28,w91,w117,w155,w177],[2,3,5,6,7,8,1,4,11]),([w45,w91,w117,w155,w177],[4,1,6,5,8,7,2,3,11]),([w81,w91,w117,w155,w177],[9,1,3,5,6,8,12,7,2]),([w91,w117,w155,w177,0xffaaffaaffaaffaa],[1,3,5,6,12,9,8,2,7]),([w11,w91,w117,w155,w177],[2,1,0,5,16,8,3,6,7,9,13]),([w53,w91,w117,w155,w177],[9,1,0,5,16,7,3,6,2,8,13]),([w91,w109,w117,w155,w177],[2,14,6,5,3,16,0,7,15,8,1]),([w91,w117,w155,w177,w184],[2,3,4,6,5,9,15,7,1,0,16,8]),([w12,w91,w117,w155,w177],[2,4,1,6,5,7,8,9,3,0]),([w35,w91,w117,w155,w177],[2,9,3,5,6,8,4,1,7,0])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_G4x0_ok : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
noncomputable def s15_D4 : BTree StP := (BL s15_G4x0)
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_G4x0_ok)
noncomputable def s15_G5x0 : List StP := [([w91,w117,w155,w177],[0,1,2,3,4,16,5,6,7,8,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_G5x0_ok)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 0 rfl
def s16_T : Nat := 0x8afa8afa8afa8afa
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x0000000000003333,3,[0,2,3]) := phaseSlice (w := 0) (flip := false) s5_B s5_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0x80aaeeaa80aaeeaa
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,27,31),(3,2,10),(4,9,25)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x00000000f0f0f0f0,6,[0,1,3,4]) := phaseSlice (w := 4) (flip := false) s15_B s15_L rfl
theorem s17_L : LowN true s17_R s17_T 7 := lowProjected (k := 6) s17_B s17_slice (by decide)
def s18_T : Nat := 0xaaacaaacaaacaaac
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x00000000000000ff,3,[0,1,2]) := phaseSlice (w := 0) (flip := false) s0_B s0_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x2aea2aea2aea2aea
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x000000000000f0f0,3,[0,1,3]) := phaseSlice (w := 4) (flip := false) s5_B s5_L rfl
theorem s19_L : LowN true s19_R s19_T 4 := lowProjected (k := 3) s19_B s19_slice (by decide)
def s20_T : Nat := 0x3e3e3e3e3e3e3e3e
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x0000000000000055,3,[1,2]) := phaseSlice (w := 0) (flip := false) s1_B s1_L rfl
theorem s20_L : LowN true s20_R s20_T 4 := lowProjected (k := 3) s20_B s20_slice (by decide)
def s21_T : Nat := 0x0efa0efa0efa0efa
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x000000000000cccc,4,[0,2,3]) := phaseSlice (w := 2) (flip := false) s20_B s20_L rfl
theorem s21_L : LowN true s21_R s21_T 5 := lowProjected (k := 4) s21_B s21_slice (by decide)
def s22_T : Nat := 0x1a1a1a1a1a1a1a1a
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000000000033,3,[0,2]) := phaseSlice (w := 0) (flip := false) s1_B s1_L rfl
theorem s22_L : LowN true s22_R s22_T 4 := lowProjected (k := 3) s22_B s22_slice (by decide)
def s23_T : Nat := 0xbebebebebebebebe
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000000055,3,[1,2]) := phaseSlice (w := 0) (flip := false) s1_B s1_L rfl
theorem s23_L : LowN true s23_R s23_T 4 := lowProjected (k := 3) s23_B s23_slice (by decide)
def s24_T : Nat := 0x8bec8bec8bec8bec
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x0000000000000f0f,4,[0,1,3]),(0x000000000000f0f0,4,[0,1,3]),(0x0000000000003333,4,[0,3,2]),(0x0000000000005555,4,[1,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x000000000000ff00,3,[2,1,0]),(0x0000000000000505,3,[1,3]),(0x0000000000002222,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 0) (flip := false) s2_B s2_L rfl,phaseSlice (w := 4) (flip := false) s12_B s12_L rfl,phaseSlice (w := 0) (flip := false) s3_B s3_L rfl,phaseSlice (w := 0) (flip := false) s22_B s22_L rfl,phaseSlice (w := 1) (flip := false) s23_B s23_L rfl,phaseSlice (w := 8) (flip := true) s5_B s5_L rfl,phaseSlice (w := 0) (flip := false) s1_B s1_L rfl,phaseSlice (w := 1) (flip := false) s1_B s1_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (3,[])) (RL (7,[])))) (RN (RN (RL (4,[])) (RL (6,[]))) (RN (RL (1,[])) (RL (5,[])))))
def s24_t : Tabs := (8,15,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RL (2,0)) (RL (11,13))) (RN (RL (2,10)) (RL (6,4)))) (RN (RN (RL (5,4)) (RL (15,13))) (RN (RL (5,1)) (RL (11,1))))) (RN (RN (RN (RL (11,10)) (RL (3,1))) (RN (RL (8,10)) (RL (8,0)))) (RN (RN (RL (2,4)) (RL (6,14))) (RL (8,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0 : List StP := [([w35,0x88aa88aa88aa88aa,w117,w155,w177],[7,8,1,2,3,17,6,14,4,5,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_G4x0_ok : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
noncomputable def s24_D4 : BTree StP := (BL s24_G4x0)
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_G4x0_ok)
noncomputable def s24_G5x0 : List StP := [([w91,w117,w172,w177],[22,19,9,4,8,7,3,2,21]),([w32,w91,w117,w177],[21,16,2,3,7,8,10,6,4]),([w91,w117,w155,w177,w184],[22,23,3,2,7,6,11,5,1,12,20,19]),([w35,w91,w117,w155,w177],[0,22,8,7,2,3,23,5,20,19,1,13,12,18])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_G5x0_ok : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := rfl
noncomputable def s24_D5 : BTree StP := (BL s24_G5x0)
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_G5x0_ok)
noncomputable def s24_G6x0 : List StP := [([w91,w117,w155,w177],[0,16,1,17,2,19,5,8,3,18,20,6,7,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_G6x0_ok : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := rfl
noncomputable def s24_D6 : BTree StP := (BL s24_G6x0)
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LL s24_B s24_W s24_I5 s24_G6x0_ok)
theorem s24_L : LowN true s24_R s24_T 7 := lowSearchT s24_B s24_I6 0 rfl
def s25_T : Nat := 0x07aa07aa07aa07aa
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x0000000000000f0f,4,[0,3,1]) := phaseSlice (w := 0) (flip := false) s8_B s8_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def s26_T : Nat := 0x8ffa8ffa8ffa8ffa
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000cccc,4,[0,2,3]),(0x0000000000001111,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 0) (flip := false) s20_B s20_L rfl,phaseSlice (w := 2) (flip := false) s23_B s23_L rfl,phaseSlice (w := 0) (flip := false) s1_B s1_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s26_t : Tabs := (3,12,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (15,13)) (RL (10,0))) (RL (4,0))) (RN (RN (RL (1,0)) (RL (4,14))) (RL (8,12)))) (RN (RN (RN (RL (15,14)) (RL (8,14))) (RL (4,12))) (RN (RN (RL (8,0)) (RL (1,13))) (RL (6,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0 : List StP := [([w91,w117,w142,w185],[3,1,2,6,10,4,8,12]),([0xaafaaafaaafaaafa,w117,w155,w177],[3,1,2,7,10,4,9,12]),([0xafaaafaaafaaafaa,w117,w155,w177],[3,1,2,5,8,6,11,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_G3x0_ok : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
noncomputable def s26_D3 : BTree StP := (BL s26_G3x0)
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_G3x0_ok)
noncomputable def s26_G4x0 : List StP := [([w91,w117,w142,w155,w177],[3,1,2,13,14,5,8,4,9,7,6,0]),([w91,w117,w155,w177,w185],[3,1,2,7,10,6,11,13,14,0,5,4]),([0x00f000f000f000f0,w91,w117,w155,w177],[2,0,15,14,5,6,3,7,1,10,4,9,12]),([0x0f000f000f000f00,w91,w117,w155,w177],[2,0,15,14,7,4,3,5,1,8,6,11,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_G4x0_ok : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
noncomputable def s26_D4 : BTree StP := (BL s26_G4x0)
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_G4x0_ok)
noncomputable def s26_G5x0 : List StP := [([w91,w117,w155,w177],[0,15,14,3,2,4,6,5,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_G5x0_ok : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
noncomputable def s26_D5 : BTree StP := (BL s26_G5x0)
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_G5x0_ok)
theorem s26_L : LowN true s26_R s26_T 6 := lowSearchT s26_B s26_I5 0 rfl
def s27_T : Nat := 0x80bfeecc80bfeecc
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,18,22),(3,1,9),(4,0,16)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x00000000f0f0f0f0,7,[0,1,3,4]),(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x000000000f0f0f0f,5,[1,0,4,3]),(0x0000000000ff00ff,5,[0,1,4,2]),(0x0000000055555555,5,[1,2,3,4]),(0x00000000ff00ff00,5,[0,1,2,4]),(0x00000000ffff0000,4,[3,1,2,0]),(0x0000000000f000f0,4,[0,1,4]),(0x00000000f000f000,4,[0,1,4]),(0x0000000000550055,4,[1,4,2]),(0x0000000003030303,4,[0,4,3]),(0x0000000030303030,4,[0,4,3]),(0x0000000050505050,4,[1,3,4]),(0x00000000a0a0a0a0,4,[1,3,4]),(0x00000000cccc0000,3,[3,2,0]),(0x00000000f0f00000,3,[3,1,0]),(0x0000000005050505,3,[1,4,3]),(0x0000000000500050,3,[1,4]),(0x0000000002020202,3,[3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_Y : ∀ q ∈ s27_Z, SliceN true s27_R s27_T q := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 4) (flip := false) s24_B s24_L rfl,phaseSlice (w := 1) (flip := false) s26_B s26_L rfl,phaseSlice (w := 0) (flip := false) s21_B s21_L rfl,phaseSlice (w := 0) (flip := false) s9_B s9_L rfl,phaseSlice (w := 0) (flip := false) s25_B s25_L rfl,phaseSlice (w := 8) (flip := false) s13_B s13_L rfl,phaseSlice (w := 16) (flip := true) s19_B s19_L rfl,phaseSlice (w := 4) (flip := false) s2_B s2_L rfl,phaseSlice (w := 12) (flip := false) s12_B s12_L rfl,phaseSlice (w := 0) (flip := false) s8_B s8_L rfl,phaseSlice (w := 0) (flip := false) s3_B s3_L rfl,phaseSlice (w := 4) (flip := false) s3_B s3_L rfl,phaseSlice (w := 4) (flip := false) s22_B s22_L rfl,phaseSlice (w := 5) (flip := false) s23_B s23_L rfl,phaseSlice (w := 18) (flip := true) s5_B s5_L rfl,phaseSlice (w := 20) (flip := true) s5_B s5_L rfl,phaseSlice (w := 0) (flip := false) s5_B s5_L rfl,phaseSlice (w := 4) (flip := false) s1_B s1_L rfl,phaseSlice (w := 1) (flip := false) s1_B s1_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,3)]))) (RN (RL (9,[])) (RL (16,[])))) (RN (RN (RL (5,[])) (RL (13,[]))) (RL (14,[])))) (RN (RN (RN (RL (4,[])) (RL (1,[(3,2,3)]))) (RL (12,[]))) (RN (RN (RL (10,[])) (RL (15,[]))) (RL (7,[]))))) (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,2,3)]))) (RN (RL (18,[])) (RL (0,[(3,1,3),(3,4,0)])))) (RN (RN (RL (3,[])) (RL (1,[(0,2,3)]))) (RL (8,[])))) (RN (RN (RN (RL (2,[])) (RL (17,[]))) (RL (6,[]))) (RN (RN (RL (11,[])) (RL (1,[(3,2,3),(1,4,0)]))) (RL (0,[(3,1,3)]))))))
def s27_t : Tabs := (26,48,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (10,26))) (RL (3,1))) (RN (RN (RL (6,22)) (RL (9,27))) (RL (20,28)))) (RN (RN (RN (RL (16,24)) (RL (11,25))) (RL (10,0))) (RN (RN (RL (9,25)) (RL (18,30))) (RL (13,5))))) (RN (RN (RN (RN (RL (23,22)) (RL (23,1))) (RL (31,30))) (RN (RN (RL (31,27)) (RL (6,30))) (RL (2,26)))) (RN (RN (RN (RL (18,26)) (RL (6,4))) (RL (10,24))) (RN (RN (RL (11,27)) (RL (2,1))) (RL (21,5)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (14,30))) (RL (17,1))) (RN (RN (RL (20,22)) (RL (14,12))) (RL (16,8)))) (RN (RN (RN (RL (16,0)) (RL (10,28))) (RL (6,0))) (RN (RN (RL (19,27)) (RL (23,27))) (RL (7,1))))) (RN (RN (RN (RN (RL (18,22)) (RL (13,29))) (RL (2,8))) (RN (RN (RL (9,1)) (RL (2,22))) (RL (17,24)))) (RN (RN (RN (RL (10,8)) (RL (14,22))) (RL (18,0))) (RN (RN (RL (31,29)) (RL (3,27))) (RL (9,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s27_D2 : BTree StP := BL []
theorem s27_I2 : LevelNT true s27_T 2 s27_D2 := levelEmpty
noncomputable def s27_G3x0 : List StP := [([0x80bfaaaa80bfaaaa,w117,w177,w190],[1,3,2,8,9,18,33])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G3x0_ok : K true s27_T s27_t 2 s27_D2 s27_G3x0 = true := rfl
noncomputable def s27_G3x1 : List StP := [([w68,w182,w190,w197],[4,2,12,3,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G3x1_ok : K true s27_T s27_t 2 s27_D2 s27_G3x1 = true := rfl
noncomputable def s27_G3x2 : List StP := [([w69,w182,w190,w197],[4,2,12,3,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G3x2_ok : K true s27_T s27_t 2 s27_D2 s27_G3x2 = true := rfl
noncomputable def s27_G3x3 : List StP := [([0x7f4055407f405540,w117,w182,w190],[1,9,6,8,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G3x3_ok : K true s27_T s27_t 2 s27_D2 s27_G3x3 = true := rfl
noncomputable def s27_G3x4 : List StP := [([w44,w69,w177,w190],[1,2,5,12,4,3,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G3x4_ok : K true s27_T s27_t 2 s27_D2 s27_G3x4 = true := rfl
noncomputable def s27_G3x5 : List StP := [([w41,w82,w117,w181],[2,11,6,3,1,7,5]),([w44,0x8080222280802222,w177,w190],[5,12,1,4,2,3,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G3x5_ok : K true s27_T s27_t 2 s27_D2 s27_G3x5 = true := rfl
noncomputable def s27_G3x6 : List StP := [([w40,w91,w181,w197],[3,2,4,11,5,1,8,13]),([w82,w104,w181,w197],[2,3,5,9,22,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G3x6_ok : K true s27_T s27_t 2 s27_D2 s27_G3x6 = true := rfl
noncomputable def s27_D3 : BTree StP := (BN (BN (BN (BL s27_G3x1) (BN (BL s27_G3x0) (BL s27_G3x3))) (BL s27_G3x5)) (BN (BL []) (BN (BL s27_G3x2) (BN (BL s27_G3x6) (BL s27_G3x4)))))
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := (LN (LN (LN (LL s27_B s27_W s27_I2 s27_G3x1_ok) (LN (LL s27_B s27_W s27_I2 s27_G3x0_ok) (LL s27_B s27_W s27_I2 s27_G3x3_ok))) (LL s27_B s27_W s27_I2 s27_G3x5_ok)) (LN levelEmpty (LN (LL s27_B s27_W s27_I2 s27_G3x2_ok) (LN (LL s27_B s27_W s27_I2 s27_G3x6_ok) (LL s27_B s27_W s27_I2 s27_G3x4_ok)))))
noncomputable def s27_G4x0 : List StP := [([0x4040554040405540,w106,w117,w177,w190],[4,1,3,2,8,5,11,12,6,9,27])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x0_ok : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
noncomputable def s27_G4x1 : List StP := [([w41,w91,w182,w190,w197],[0,2,5,12,3,55,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x1_ok : K true s27_T s27_t 3 s27_D3 s27_G4x1 = true := rfl
noncomputable def s27_G4x2 : List StP := [([w41,w69,w177,w190,w197],[5,12,58,3,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x2_ok : K true s27_T s27_t 3 s27_D3 s27_G4x2 = true := rfl
noncomputable def s27_G4x3 : List StP := [([w42,w68,w177,w190,w197],[5,12,9,3,2,15,11,1,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x3_ok : K true s27_T s27_t 3 s27_D3 s27_G4x3 = true := rfl
noncomputable def s27_G4x4 : List StP := [([w40,w91,w117,w181,w190],[0,3,2,1,11,12,4,6,10,9]),([w82,w104,w117,w181,w190],[2,3,16,5,11,4,6,0,7,1,9]),([w41,w91,w108,w117,w177],[2,13,4,3,1,9,35,5,12,8]),([w40,w43,w91,w117,w190],[3,2,1,9,13,8,11]),([w39,w101,w117,w177,w190],[0,1,11,58,5,13,3,2,8,9,18,34]),([w101,w102,w117,w177,w190],[3,2,1,9,8,34,12,18])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x4_ok : K true s27_T s27_t 3 s27_D3 s27_G4x4 = true := rfl
noncomputable def s27_G4x5 : List StP := [([w69,w117,w177,w179,w190],[1,3,2,9,8,33,35,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x5_ok : K true s27_T s27_t 3 s27_D3 s27_G4x5 = true := rfl
noncomputable def s27_G4x6 : List StP := [([w41,w59,w91,w117,w177],[9,4,13,1,3,2,5,35,12,7]),([w41,0xaa80aaaaaa80aaaa,w117,w177,w190],[2,1,7,12,3,11,59,6,9,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x6_ok : K true s27_T s27_t 3 s27_D3 s27_G4x6 = true := rfl
noncomputable def s27_G4x7 : List StP := [([w91,w104,w177,w180,w197],[2,5,12,11,4,9,15,17,1,22,6]),([w41,w101,w177,w190,w197],[58,12,5,3,2,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x7_ok : K true s27_T s27_t 3 s27_D3 s27_G4x7 = true := rfl
noncomputable def s27_G4x8 : List StP := [([w42,w91,w182,w190,w197],[0,2,5,12,55,3,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x8_ok : K true s27_T s27_t 3 s27_D3 s27_G4x8 = true := rfl
noncomputable def s27_G4x9 : List StP := [([w9,w41,w91,w117,w182],[13,3,2,1,8,12,11,6,5,14]),([w42,0xbfbfaeaebfbfaeae,w177,w190,w197],[12,5,3,2,9,15,4,17,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x9_ok : K true s27_T s27_t 3 s27_D3 s27_G4x9 = true := rfl
noncomputable def s27_G4x10 : List StP := [([w91,w104,w182,w183,w190],[2,3,7,12,4,42,6,9]),([w40,w41,w91,w190,w197],[58,5,12,2,3,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x10_ok : K true s27_T s27_t 3 s27_D3 s27_G4x10 = true := rfl
noncomputable def s27_G4x11 : List StP := [([w41,w91,w117,w181,w182],[2,11,6,3,0,12,1,9,55,8,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x11_ok : K true s27_T s27_t 3 s27_D3 s27_G4x11 = true := rfl
noncomputable def s27_G4x12 : List StP := [([w15,w91,w104,w177,w190],[1,3,2,4,9,13,11,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x12_ok : K true s27_T s27_t 3 s27_D3 s27_G4x12 = true := rfl
noncomputable def s27_G4x13 : List StP := [([w40,w41,w91,w108,w117],[4,13,3,2,5,1,8,9,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x13_ok : K true s27_T s27_t 3 s27_D3 s27_G4x13 = true := rfl
noncomputable def s27_G4x14 : List StP := [([w60,w91,w104,w177,w190],[1,3,2,4,5,9,13,11,8]),([w40,w42,w91,w190,w197],[58,5,12,2,3,4]),([w68,w104,w177,w190,w197],[2,3,4,0,5,15,9,22,1,8,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x14_ok : K true s27_T s27_t 3 s27_D3 s27_G4x14 = true := rfl
noncomputable def s27_G4x15 : List StP := [([w69,w117,w182,w190],[0,68,58,12,9,4,17,6,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x15_ok : K true s27_T s27_t 3 s27_D3 s27_G4x15 = true := rfl
noncomputable def s27_G4x16 : List StP := [([w91,w104,w176,w177,w190],[2,17,3,11,6,34,4,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x16_ok : K true s27_T s27_t 3 s27_D3 s27_G4x16 = true := rfl
noncomputable def s27_G4x17 : List StP := [([w91,w108,w117,w182,w190],[2,3,4,12,1,11,16,6,15,13]),([w91,w106,w117,w182,w190],[68,2,11,3,14,6,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x17_ok : K true s27_T s27_t 3 s27_D3 s27_G4x17 = true := rfl
noncomputable def s27_G4x18 : List StP := [([w7,w41,w69,w177,w190],[0,5,12,2,1,3,17,8,9,11,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x18_ok : K true s27_T s27_t 3 s27_D3 s27_G4x18 = true := rfl
noncomputable def s27_G4x19 : List StP := [([w41,w91,w117,w177,w181],[2,11,6,3,1,8,9,35,34])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x19_ok : K true s27_T s27_t 3 s27_D3 s27_G4x19 = true := rfl
noncomputable def s27_G4x20 : List StP := [([w91,w104,w181,w182,w197],[2,3,0,12,15,9,42,5,13,8,1]),([w9,w91,w104,w182,w197],[3,2,9,1,8,15,12,5,14,4,42])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x20_ok : K true s27_T s27_t 3 s27_D3 s27_G4x20 = true := rfl
noncomputable def s27_G4x21 : List StP := [([w40,w91,w104,w122,w190],[3,2,9,13,1,8,11,22])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x21_ok : K true s27_T s27_t 3 s27_D3 s27_G4x21 = true := rfl
noncomputable def s27_G4x22 : List StP := [([w41,0x80aaaaaa80aaaaaa,w117,w177,w190],[2,11,4,1,59,5,12,6,3,7,9,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x22_ok : K true s27_T s27_t 3 s27_D3 s27_G4x22 = true := rfl
noncomputable def s27_G4x23 : List StP := [([w69,w104,w177,w190,w197],[2,3,4,0,5,23,9,22,1,8,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x23_ok : K true s27_T s27_t 3 s27_D3 s27_G4x23 = true := rfl
noncomputable def s27_G4x24 : List StP := [([w40,w41,w91,w117,w192],[2,4,13,3,9,58,5,7,12,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x24_ok : K true s27_T s27_t 3 s27_D3 s27_G4x24 = true := rfl
noncomputable def s27_G4x25 : List StP := [([w91,w103,w173,w177,w197],[2,3,11,4,19,1,8,35,5,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x25_ok : K true s27_T s27_t 3 s27_D3 s27_G4x25 = true := rfl
noncomputable def s27_G4x26 : List StP := [([0x3f1500003f150000,w91,w117,w177,w190],[2,1,7,12,3,11,4,50,6,9,18]),([w41,w91,w117,w177,w180],[2,11,4,1,18,17,5,12,3,9,7,55]),([0x3fbf00aa3fbf00aa,w91,w117,w177,w190],[2,11,1,9,5,18,17,4,14,34]),([w41,0x7f7f00007f7f0000,w69,w117,w177],[58,7,12,17,4,9,1])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x26_ok : K true s27_T s27_t 3 s27_D3 s27_G4x26 = true := rfl
noncomputable def s27_G4x27 : List StP := [([w10,w69,w117,w177,w190],[0,1,4,58,5,6,3,2,8,9,35,33])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x27_ok : K true s27_T s27_t 3 s27_D3 s27_G4x27 = true := rfl
noncomputable def s27_G4x28 : List StP := [([w91,w104,w177,w181,w197],[2,3,12,11,0,15,4,22,5,8,1,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x28_ok : K true s27_T s27_t 3 s27_D3 s27_G4x28 = true := rfl
noncomputable def s27_G4x29 : List StP := [([w41,w44,w91,w177,w190],[0,58,5,12,2,1,3]),([w7,w13,w41,w91,w177],[9,15,1,17,8,11,4,2,3,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x29_ok : K true s27_T s27_t 3 s27_D3 s27_G4x29 = true := rfl
noncomputable def s27_G4x30 : List StP := [([w41,w69,w117,w182,w190],[0,58,7,12,1,3,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x30_ok : K true s27_T s27_t 3 s27_D3 s27_G4x30 = true := rfl
noncomputable def s27_G4x31 : List StP := [([w44,w91,w177,w190],[2,1,58,0,12,5,8,3,35,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x31_ok : K true s27_T s27_t 3 s27_D3 s27_G4x31 = true := rfl
noncomputable def s27_G4x32 : List StP := [([w41,w82,w117,w177,w190],[58,11,9,4,3,7,2,34]),([w41,w82,w117,w182,w190],[0,58,11,9,68,3,7,2]),([w40,w41,w69,w117,w190],[58,7,12,4,3,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x32_ok : K true s27_T s27_t 3 s27_D3 s27_G4x32 = true := rfl
noncomputable def s27_G4x33 : List StP := [([w91,w107,w177,w190,w197],[2,3,4,11,15,9,1,17,5,8,6]),([w82,w104,w177,w190,w197],[2,3,4,11,15,9,22,1,5,8,6]),([w40,w91,w182,w190,w197],[0,58,9,1,8,4,15,3,2]),([w82,w104,w182,w190,w197],[2,3,12,4,15,9,42,0,5,1,8,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G4x33_ok : K true s27_T s27_t 3 s27_D3 s27_G4x33 = true := rfl
noncomputable def s27_D4 : BTree StP := (BN (BN (BN (BN (BN (BL s27_G4x0) (BL s27_G4x8)) (BN (BN (BL s27_G4x4) (BL s27_G4x21)) (BL s27_G4x13))) (BN (BL s27_G4x27) (BN (BN (BL s27_G4x5) (BL s27_G4x24)) (BL s27_G4x15)))) (BN (BN (BN (BL s27_G4x17) (BL s27_G4x9)) (BN (BL s27_G4x22) (BN (BL s27_G4x14) (BL s27_G4x30)))) (BN (BN (BL s27_G4x19) (BL s27_G4x11)) (BN (BN (BL s27_G4x6) (BL s27_G4x26)) (BL s27_G4x32))))) (BN (BN (BN (BL s27_G4x1) (BL s27_G4x29)) (BN (BN (BN (BL s27_G4x2) (BL s27_G4x18)) (BL s27_G4x10)) (BL s27_G4x25))) (BN (BN (BL []) (BN (BL s27_G4x23) (BL s27_G4x31))) (BN (BN (BN (BL s27_G4x3) (BL s27_G4x20)) (BN (BL s27_G4x12) (BL s27_G4x28))) (BN (BL s27_G4x7) (BN (BL s27_G4x16) (BL s27_G4x33)))))))
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LN (LN (LN (LN (LN (LL s27_B s27_W s27_I3 s27_G4x0_ok) (LL s27_B s27_W s27_I3 s27_G4x8_ok)) (LN (LN (LL s27_B s27_W s27_I3 s27_G4x4_ok) (LL s27_B s27_W s27_I3 s27_G4x21_ok)) (LL s27_B s27_W s27_I3 s27_G4x13_ok))) (LN (LL s27_B s27_W s27_I3 s27_G4x27_ok) (LN (LN (LL s27_B s27_W s27_I3 s27_G4x5_ok) (LL s27_B s27_W s27_I3 s27_G4x24_ok)) (LL s27_B s27_W s27_I3 s27_G4x15_ok)))) (LN (LN (LN (LL s27_B s27_W s27_I3 s27_G4x17_ok) (LL s27_B s27_W s27_I3 s27_G4x9_ok)) (LN (LL s27_B s27_W s27_I3 s27_G4x22_ok) (LN (LL s27_B s27_W s27_I3 s27_G4x14_ok) (LL s27_B s27_W s27_I3 s27_G4x30_ok)))) (LN (LN (LL s27_B s27_W s27_I3 s27_G4x19_ok) (LL s27_B s27_W s27_I3 s27_G4x11_ok)) (LN (LN (LL s27_B s27_W s27_I3 s27_G4x6_ok) (LL s27_B s27_W s27_I3 s27_G4x26_ok)) (LL s27_B s27_W s27_I3 s27_G4x32_ok))))) (LN (LN (LN (LL s27_B s27_W s27_I3 s27_G4x1_ok) (LL s27_B s27_W s27_I3 s27_G4x29_ok)) (LN (LN (LN (LL s27_B s27_W s27_I3 s27_G4x2_ok) (LL s27_B s27_W s27_I3 s27_G4x18_ok)) (LL s27_B s27_W s27_I3 s27_G4x10_ok)) (LL s27_B s27_W s27_I3 s27_G4x25_ok))) (LN (LN levelEmpty (LN (LL s27_B s27_W s27_I3 s27_G4x23_ok) (LL s27_B s27_W s27_I3 s27_G4x31_ok))) (LN (LN (LN (LL s27_B s27_W s27_I3 s27_G4x3_ok) (LL s27_B s27_W s27_I3 s27_G4x20_ok)) (LN (LL s27_B s27_W s27_I3 s27_G4x12_ok) (LL s27_B s27_W s27_I3 s27_G4x28_ok))) (LN (LL s27_B s27_W s27_I3 s27_G4x7_ok) (LN (LL s27_B s27_W s27_I3 s27_G4x16_ok) (LL s27_B s27_W s27_I3 s27_G4x33_ok)))))))
noncomputable def s27_G5x0 : List StP := [([w91,w104,w137,w177,w190],[58,61,59,9,11,4,6,13]),([w91,w107,w117,w177,w190],[0,58,68,73,62,17,9,4]),([w82,w104,w117,w177,w190],[0,58,68,62,3,9,2,4,1]),([w40,w91,w117,w182,w190],[0,58,63,62,2,3,4,8,11,6,13,9]),([w82,w104,w117,w182,w190],[58,11,68,3,73,2,0,9,8,6,5,62]),([w83,w104,w117,w177,w190],[58,61,59,9,11,13,4]),([w37,w91,w155,w177,w190],[58,61,2,10,3,8,11,4,24,23,35]),([0x00ffff0000ffff00,w91,w117,w155,w190],[61,2,12,19,1,25,27,11,4,16,40,8,48])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x0_ok : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := rfl
noncomputable def s27_G5x1 : List StP := [([w41,w91,w177,w190,w197],[0,58,2,5,12,3,4,9,1,11,34,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x1_ok : K true s27_T s27_t 4 s27_D4 s27_G5x1 = true := rfl
noncomputable def s27_G5x2 : List StP := [([0x2a2a00002a2a0000,w41,w91,w117,w177,w190],[58,5,1,12,14,9,4,74,61,3,2]),([w41,w91,w117,w173,w177,w190],[61,2,62,4,1,12,19,11,6,3,55,9,35,34]),([w91,w104,w175,w177,w190,w197],[2,3,19,4,11,15,9,22,5,8,20,1,12,6]),([w91,w105,w177,w190,w197],[61,55,29,2,3,9,4,11,5,15,1,17,22,8]),([w22,w91,w117,w173,w177,w190],[2,11,4,1,6,62,3,19,10,16,35,5,13,26,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x2_ok : K true s27_T s27_t 4 s27_D4 s27_G5x2 = true := rfl
noncomputable def s27_G5x3 : List StP := [([w13,w81,w91,w117,w148,w190],[1,16,3,4,11,13,27,5,14,28,7,6,2,34])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x3_ok : K true s27_T s27_t 4 s27_D4 s27_G5x3 = true := rfl
noncomputable def s27_G5x4 : List StP := [([w72,w117,w148,w177,w190],[58,59,17,12,11,5,15,4,6,10,8,2,3]),([w36,w91,w117,w148,w173,w177],[2,18,6,10,62,3,15,19,1,4,35,41,8,11,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x4_ok : K true s27_T s27_t 4 s27_D4 s27_G5x4 = true := rfl
noncomputable def s27_G5x5 : List StP := [([w41,w91,w104,w177,w190,w197],[2,58,0,4,12,5,3,9,22]),([w15,w91,w117,w155,w177,w190],[0,2,3,16,11,12,9,13,10,4,5,54]),([w13,w91,w105,w117,w177,w190],[61,2,3,1,11,4,13,34,12,55,6,10])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x5_ok : K true s27_T s27_t 4 s27_D4 s27_G5x5 = true := rfl
noncomputable def s27_G5x6 : List StP := [([w40,w91,w104,w117,w190,w192],[0,68,13,58,3,2,8,4,11,1,12,15]),([w91,w103,w117,w173,w177,w190],[0,61,2,12,19,55,4,11,1,3,10,9,6,13]),([w13,w91,w117,w149,w177,w190],[2,3,1,10,11,4,5,6,8,13,34,12,27])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x6_ok : K true s27_T s27_t 4 s27_D4 s27_G5x6 = true := rfl
noncomputable def s27_G5x7 : List StP := [([w13,w91,w117,w151,w177,w190],[2,3,1,10,11,4,5,6,8,13,34,12,27])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x7_ok : K true s27_T s27_t 4 s27_D4 s27_G5x7 = true := rfl
noncomputable def s27_G5x8 : List StP := [([w13,w81,w91,w104,w117,w190],[14,5,3,28,4,11,7,6,2,1,61,12,17,27,13,10,34]),([w8,w91,w104,w117,w182,w190],[3,2,11,0,52,1,8,12,13,5,14,16,4,6,9]),([w91,w104,w117,w177,w181,w190],[0,2,3,12,11,8,6,61,55,16,4,1,26,9]),([w9,w91,w104,w117,w182,w190],[3,2,11,0,52,1,8,12,9,5,14,16,4,6,27]),([w13,w40,w91,w104,w117,w190],[0,62,3,2,13,34,4,5,55,6]),([w43,w91,w104,w117,w177,w190],[0,62,3,9,2,13,5,1,52]),([w91,w104,0xc0ffc0c0c0ffc0c0,w117,w177,w190],[62,3,9,2,13,4,52,1])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x8_ok : K true s27_T s27_t 4 s27_D4 s27_G5x8 = true := rfl
noncomputable def s27_G5x9 : List StP := [([w100,w110,w117,w155,w177,w190],[3,2,1,4,9,15,8,11,7,22,18])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x9_ok : K true s27_T s27_t 4 s27_D4 s27_G5x9 = true := rfl
noncomputable def s27_G5x10 : List StP := [([w39,w41,w91,w117,w177,w190],[11,2,58,0,61,5,4,1,63,45,12,6,3,8,9,35,34])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x10_ok : K true s27_T s27_t 4 s27_D4 s27_G5x10 = true := rfl
noncomputable def s27_G5x11 : List StP := [([w91,w117,w155,w177,0xff55cc44ff55cc44,w190],[2,16,11,5,19,17,12,15,18,4,52,50,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x11_ok : K true s27_T s27_t 4 s27_D4 s27_G5x11 = true := rfl
noncomputable def s27_G5x12 : List StP := [([w60,w91,w117,w155,w177,w190],[2,3,16,10,11,4,12,5,13,9,0]),([w91,w117,0xf3f03300f3f03300,w177,w190],[68,58,61,2,1,16,3,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x12_ok : K true s27_T s27_t 4 s27_D4 s27_G5x12 = true := rfl
noncomputable def s27_G5x13 : List StP := [([w91,w117,w155,w177,w180,w197],[0,2,11,5,19,12,16,9,10,4,18,23,1,15,31,6]),([w91,w105,w117,w177,w178,w190],[2,3,1,4,16,11,13,9,8,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x13_ok : K true s27_T s27_t 4 s27_D4 s27_G5x13 = true := rfl
noncomputable def s27_G5x14 : List StP := [([w85,w91,w104,w177,w190,w197],[3,4,11,5,14,9,15,17,47,1,2,22,8,6]),([w42,w91,w177,w190,w197],[2,4,0,11,12,5,9,61,15,55,3,22,30,42]),([w86,w104,w117,w177,w190],[68,61,62,2,3,6,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x14_ok : K true s27_T s27_t 4 s27_D4 s27_G5x14 = true := rfl
noncomputable def s27_G5x15 : List StP := [([w86,w117,w148,w177,w190],[61,59,16,1,11,14,2,4,3,6,13,25])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x15_ok : K true s27_T s27_t 4 s27_D4 s27_G5x15 = true := rfl
noncomputable def s27_G5x16 : List StP := [([w91,w104,w117,w177,0xffc0c0c0ffc0c0c0,w190],[63,2,3,6,9,12,11,8,52,26]),([w91,w117,w149,w173,w177,w190],[1,16,3,4,2,11,19,6,9,5,13,26,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x16_ok : K true s27_T s27_t 4 s27_D4 s27_G5x16 = true := rfl
noncomputable def s27_G5x17 : List StP := [([w91,w117,0xf0500000f0500000,w177,w180,w190],[59,16,12,1,5,2,19,11,4]),([w91,w117,w148,w177,w180,w190],[1,16,2,5,19,12,11,4,52,50,31,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x17_ok : K true s27_T s27_t 4 s27_D4 s27_G5x17 = true := rfl
noncomputable def s27_G5x18 : List StP := [([w69,w104,w117,w177,w190],[0,58,68,7,74,12,4,3,9]),([w91,w117,w148,w173,w177,w197],[0,2,3,4,10,16,11,19,6,1,31,5,13,26,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x18_ok : K true s27_T s27_t 4 s27_D4 s27_G5x18 = true := rfl
noncomputable def s27_G5x19 : List StP := [([w91,w103,w177,w190,w197],[4,2,11,3,5,12,23,15,1,17,55,61,9,0,8]),([w91,w104,w177,w183,w190],[4,2,11,3,7,12,1,17,6,15,0,63,61,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x19_ok : K true s27_T s27_t 4 s27_D4 s27_G5x19 = true := rfl
noncomputable def s27_G5x20 : List StP := [([w100,w117,w155,w177,w178,w190],[1,3,2,4,16,11,13,9,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x20_ok : K true s27_T s27_t 4 s27_D4 s27_G5x20 = true := rfl
noncomputable def s27_G5x21 : List StP := [([w14,w91,w104,w177,w190,w197],[2,3,11,4,5,15,9,1,42,12,8,21,13]),([w72,w117,w155,w177,w178,w190],[1,3,2,4,22,8,9,24,11,15,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x21_ok : K true s27_T s27_t 4 s27_D4 s27_G5x21 = true := rfl
noncomputable def s27_G5x22 : List StP := [([w91,w104,w117,w173,w182,w190],[0,68,2,6,9,19,11,12,55,5,13]),([w91,w104,w117,w181,w182,w190],[0,2,3,1,11,12,6,55,16,63,8,5,9,26]),([w40,w91,w104,w117,w190,w198],[0,68,13,58,3,2,34,8,11,1,12,4]),([w41,w91,w102,w117,w177,w190],[2,0,4,11,1,63,5,46,6,3,8,12,9,34,35]),([w43,w91,w117,w177,w190],[0,61,62,2,3,9,13,4,5,11,1,17,14]),([w91,w111,w155,w173,w177,w197],[2,3,19,0,4,9,16,24,11,1,22,5,13,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x22_ok : K true s27_T s27_t 4 s27_D4 s27_G5x22 = true := rfl
noncomputable def s27_G5x23 : List StP := [([w91,w99,w117,w155,w177,w190],[3,49,2,1,16,4,11,28,5,9,13,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x23_ok : K true s27_T s27_t 4 s27_D4 s27_G5x23 = true := rfl
noncomputable def s27_G5x24 : List StP := [([w91,0xc0c0eaeac0c0eaea,w117,w177,w190],[58,61,59,12,5,9,4,11,17,33])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x24_ok : K true s27_T s27_t 4 s27_D4 s27_G5x24 = true := rfl
noncomputable def s27_G5x25 : List StP := [([w36,w91,w117,w155,w177,w180],[2,5,11,9,18,17,12,51,4,15,10,31,7,1,22,24]),([0x33bb00aa33bb00aa,w91,w117,w155,w177,w190],[2,1,4,7,9,18,17,5,11,49,3,50,52,32,22,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x25_ok : K true s27_T s27_t 4 s27_D4 s27_G5x25 = true := rfl
noncomputable def s27_G5x26 : List StP := [([w91,w117,w155,w176,w177,w190],[2,3,19,0,4,10,16,6,15,11,31,12,53,5]),([w91,w105,w117,w173,w177,w190],[61,2,12,19,1,4,11,6,9,3,10,55,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x26_ok : K true s27_T s27_t 4 s27_D4 s27_G5x26 = true := rfl
noncomputable def s27_G5x27 : List StP := [([w91,w117,0xf0fa00aaf0fa00aa,w177,w190],[68,62,16,1,3,2,4,6,55,15]),([w83,w117,w148,w177,w190],[58,61,59,11,13,1,16,4,6]),([0xaaa0aa00aaa0aa00,w117,w148,w177,w190],[58,68,16,62,1,3,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x27_ok : K true s27_T s27_t 4 s27_D4 s27_G5x27 = true := rfl
noncomputable def s27_G5x28 : List StP := [([w91,w104,w108,w117,w177,w190],[0,2,3,12,4,1,13,61,55,11,10,6,8,15,27]),([w13,w91,w103,w117,w177,w190],[61,2,3,12,55,11,4,1,6,10,34,15,13]),([w91,w104,w106,w117,w177,w190],[0,63,2,6,9,3,5,58,59,7,27]),([w91,w106,w117,w177,w190],[0,68,61,2,5,6,9,11,3,27]),([w91,w117,w151,w175,w177,w190],[1,16,3,4,6,11,15,19,9,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x28_ok : K true s27_T s27_t 4 s27_D4 s27_G5x28 = true := rfl
noncomputable def s27_G5x29 : List StP := [([w7,w91,w104,w173,w177,w190],[1,17,62,0,9,2,3,19,4,11,6,35,5,13,26,12]),([w72,w104,w117,w177,w190],[58,61,3,12,9,4,2,11,5,15,10])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x29_ok : K true s27_T s27_t 4 s27_D4 s27_G5x29 = true := rfl
noncomputable def s27_G5x30 : List StP := [([w91,w105,w110,w117,w177,w190],[2,3,4,1,6,15,11,8,10,9,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x30_ok : K true s27_T s27_t 4 s27_D4 s27_G5x30 = true := rfl
noncomputable def s27_G5x31 : List StP := [([w14,w91,w117,w151,w177,w190],[2,3,8,10,11,4,5,13,9]),([w22,w36,w91,w177,w190],[0,61,55,5,12,1,11,2,16,10,3,33,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x31_ok : K true s27_T s27_t 4 s27_D4 s27_G5x31 = true := rfl
noncomputable def s27_G5x32 : List StP := [([w72,w105,w117,w177,w190],[58,61,3,12,9,4,2,11,5,1,15,10])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x32_ok : K true s27_T s27_t 4 s27_D4 s27_G5x32 = true := rfl
noncomputable def s27_G5x33 : List StP := [([0x0f0cffcc0f0cffcc,w91,w117,w177,w190],[61,2,25,3,6,15,14,4,11,10,8,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x33_ok : K true s27_T s27_t 4 s27_D4 s27_G5x33 = true := rfl
noncomputable def s27_G5x34 : List StP := [([w40,w41,w91,w117,w190],[0,58,7,12,3,1,4,2,9,62,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x34_ok : K true s27_T s27_t 4 s27_D4 s27_G5x34 = true := rfl
noncomputable def s27_G5x35 : List StP := [([w41,w69,w104,w117,w177,w190],[0,58,7,12,3,9,4,1,22]),([w41,w69,w91,w117,w177,w190],[58,7,12,17,1,9,4,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x35_ok : K true s27_T s27_t 4 s27_D4 s27_G5x35 = true := rfl
noncomputable def s27_G5x36 : List StP := [([w59,w91,w104,w117,w177,w190],[0,2,3,12,7,11,1,4,13,61,55,6,10,15]),([w91,w104,w117,w177,w180,w190],[0,2,5,19,11,17,12,18,55,4,10,7,61,6]),([w41,w101,w117,w177,w190],[74,58,0,11,1,12,5,3,2,8,9,34])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x36_ok : K true s27_T s27_t 4 s27_D4 s27_G5x36 = true := rfl
noncomputable def s27_G5x37 : List StP := [([w59,w91,w117,w148,w177,w190],[2,3,1,12,10,7,11,4,6,36]),([w7,w41,w91,w177,w190],[0,58,61,4,12,5,17,8,2,11,9,3,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x37_ok : K true s27_T s27_t 4 s27_D4 s27_G5x37 = true := rfl
noncomputable def s27_G5x38 : List StP := [([w41,w91,w117,w177,w179,w190],[0,2,1,3,9,8,34,11,62,45,5,4,13,35,12]),([w42,w91,w104,w177,w190,w197],[2,58,0,12,5,3,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x38_ok : K true s27_T s27_t 4 s27_D4 s27_G5x38 = true := rfl
noncomputable def s27_G5x39 : List StP := [([w7,w13,w91,w104,w177,w190],[0,61,2,3,11,4,1,62,17,15,6,13,12]),([w91,w117,w151,w173,w177,w190],[1,16,3,4,2,11,19,6,9,5,13,26,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x39_ok : K true s27_T s27_t 4 s27_D4 s27_G5x39 = true := rfl
noncomputable def s27_G5x40 : List StP := [([w40,w91,w104,w108,w117,w190],[0,3,2,1,13,4,8,55,5,12,27,62,10,6,15]),([w10,w41,w91,w117,w177,w190],[4,2,58,0,61,5,11,1,62,12,46,13,3,8,9,35,34]),([w13,w41,w91,w117,w177,w190],[0,61,2,62,4,3,1,12,11,55,9,13,34]),([w13,w22,w91,w117,w177,w190],[11,4,2,3,16,10,5,6,1,13,15,12,27])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x40_ok : K true s27_T s27_t 4 s27_D4 s27_G5x40 = true := rfl
noncomputable def s27_G5x41 : List StP := [([w91,w104,w173,w177,w190,w197],[2,3,19,4,11,0,9,22,5,15,40,12,8,1,6]),([w13,w91,w104,w177,w190,w197],[2,3,11,4,5,9,0,15,34,22,12,27,8,1,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x41_ok : K true s27_T s27_t 4 s27_D4 s27_G5x41 = true := rfl
noncomputable def s27_G5x42 : List StP := [([w91,w104,w122,w177,w190],[4,2,11,3,1,17,7,12,9,13,62,0,61])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x42_ok : K true s27_T s27_t 4 s27_D4 s27_G5x42 = true := rfl
noncomputable def s27_G5x43 : List StP := [([w41,w81,w91,w117,w177,w190],[0,58,4,9,7,11,1,61,17,2,34]),([w41,w84,w91,w117,w177,w190],[58,61,5,12,2,14,9,4]),([w41,w91,w117,w177,w182,w190],[0,58,9,11,68,2,3,8,1,34,44]),([w41,w69,w117,w177,w190],[0,58,1,7,12,3,9,4,2,74,17,8,34,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x43_ok : K true s27_T s27_t 4 s27_D4 s27_G5x43 = true := rfl
noncomputable def s27_G5x44 : List StP := [([w91,w104,w138,w177,w190],[58,61,59,11,12,4,9,1,15,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x44_ok : K true s27_T s27_t 4 s27_D4 s27_G5x44 = true := rfl
noncomputable def s27_G5x45 : List StP := [([w11,w41,w91,w117,w177,w190],[0,58,4,9,7,1,17,3,61,11,34]),([w41,w91,w117,w182,w190],[2,58,0,11,1,12,63,5,3,8,9]),([w40,w41,w91,w117,w177,w190],[0,58,4,9,61,3,2,62,34,1,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x45_ok : K true s27_T s27_t 4 s27_D4 s27_G5x45 = true := rfl
noncomputable def s27_G5x46 : List StP := [([w81,w91,w104,w177,w190,w197],[2,4,11,12,9,15,1,61,0,28,5,3,17,22,8,6]),([w11,w91,w104,w177,w190,w197],[3,4,0,55,12,9,61,1,17,11,5,2,32,15,22,8,6]),([w84,w91,w104,w177,w190,w197],[58,5,4,11,12,14,9,1,3,22]),([w91,w104,w177,w182,w190,w197],[2,3,0,58,4,9,42,15,1,8,61]),([w91,w104,w182,w190,w197],[0,58,5,12,3,2,9,1,8,11,4,42]),([w40,w91,w104,w177,w190,w197],[3,2,11,5,9,15,1,8,4,0,45,22,6]),([w40,w91,w104,w190,w197],[0,58,5,12,3,2,9,15,1,8,11,4,22])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G5x46_ok : K true s27_T s27_t 4 s27_D4 s27_G5x46 = true := rfl
noncomputable def s27_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s27_G5x0) (BN (BL s27_G5x14) (BL s27_G5x36))) (BN (BN (BL s27_G5x8) (BL s27_G5x32)) (BN (BL s27_G5x22) (BL s27_G5x42)))) (BN (BN (BL s27_G5x4) (BL s27_G5x18)) (BN (BL s27_G5x10) (BL s27_G5x24)))) (BN (BN (BN (BN (BL s27_G5x2) (BL s27_G5x28)) (BN (BL s27_G5x16) (BL s27_G5x38))) (BN (BL s27_G5x34) (BN (BL s27_G5x23) (BL s27_G5x43)))) (BN (BN (BN (BL s27_G5x6) (BL s27_G5x30)) (BN (BL s27_G5x20) (BL s27_G5x40))) (BN (BN (BL s27_G5x12) (BL s27_G5x35)) (BL s27_G5x45))))) (BN (BN (BN (BN (BN (BL s27_G5x1) (BL s27_G5x27)) (BN (BL s27_G5x15) (BL s27_G5x37))) (BN (BN (BL s27_G5x9) (BL s27_G5x33)) (BL []))) (BN (BN (BN (BL s27_G5x5) (BL s27_G5x29)) (BN (BL s27_G5x19) (BL s27_G5x39))) (BN (BL s27_G5x11) (BN (BL s27_G5x25) (BL s27_G5x44))))) (BN (BN (BN (BL s27_G5x3) (BL s27_G5x17)) (BL [])) (BN (BN (BN (BL s27_G5x7) (BL s27_G5x31)) (BN (BL s27_G5x21) (BL s27_G5x41))) (BN (BL s27_G5x13) (BN (BL s27_G5x26) (BL s27_G5x46)))))))
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LN (LN (LN (LN (LN (LL s27_B s27_W s27_I4 s27_G5x0_ok) (LN (LL s27_B s27_W s27_I4 s27_G5x14_ok) (LL s27_B s27_W s27_I4 s27_G5x36_ok))) (LN (LN (LL s27_B s27_W s27_I4 s27_G5x8_ok) (LL s27_B s27_W s27_I4 s27_G5x32_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x22_ok) (LL s27_B s27_W s27_I4 s27_G5x42_ok)))) (LN (LN (LL s27_B s27_W s27_I4 s27_G5x4_ok) (LL s27_B s27_W s27_I4 s27_G5x18_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x10_ok) (LL s27_B s27_W s27_I4 s27_G5x24_ok)))) (LN (LN (LN (LN (LL s27_B s27_W s27_I4 s27_G5x2_ok) (LL s27_B s27_W s27_I4 s27_G5x28_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x16_ok) (LL s27_B s27_W s27_I4 s27_G5x38_ok))) (LN (LL s27_B s27_W s27_I4 s27_G5x34_ok) (LN (LL s27_B s27_W s27_I4 s27_G5x23_ok) (LL s27_B s27_W s27_I4 s27_G5x43_ok)))) (LN (LN (LN (LL s27_B s27_W s27_I4 s27_G5x6_ok) (LL s27_B s27_W s27_I4 s27_G5x30_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x20_ok) (LL s27_B s27_W s27_I4 s27_G5x40_ok))) (LN (LN (LL s27_B s27_W s27_I4 s27_G5x12_ok) (LL s27_B s27_W s27_I4 s27_G5x35_ok)) (LL s27_B s27_W s27_I4 s27_G5x45_ok))))) (LN (LN (LN (LN (LN (LL s27_B s27_W s27_I4 s27_G5x1_ok) (LL s27_B s27_W s27_I4 s27_G5x27_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x15_ok) (LL s27_B s27_W s27_I4 s27_G5x37_ok))) (LN (LN (LL s27_B s27_W s27_I4 s27_G5x9_ok) (LL s27_B s27_W s27_I4 s27_G5x33_ok)) levelEmpty)) (LN (LN (LN (LL s27_B s27_W s27_I4 s27_G5x5_ok) (LL s27_B s27_W s27_I4 s27_G5x29_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x19_ok) (LL s27_B s27_W s27_I4 s27_G5x39_ok))) (LN (LL s27_B s27_W s27_I4 s27_G5x11_ok) (LN (LL s27_B s27_W s27_I4 s27_G5x25_ok) (LL s27_B s27_W s27_I4 s27_G5x44_ok))))) (LN (LN (LN (LL s27_B s27_W s27_I4 s27_G5x3_ok) (LL s27_B s27_W s27_I4 s27_G5x17_ok)) levelEmpty) (LN (LN (LN (LL s27_B s27_W s27_I4 s27_G5x7_ok) (LL s27_B s27_W s27_I4 s27_G5x31_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x21_ok) (LL s27_B s27_W s27_I4 s27_G5x41_ok))) (LN (LL s27_B s27_W s27_I4 s27_G5x13_ok) (LN (LL s27_B s27_W s27_I4 s27_G5x26_ok) (LL s27_B s27_W s27_I4 s27_G5x46_ok)))))))
noncomputable def s27_G6x0 : List StP := [([w91,w117,w125,w177,w190],[55,57,59,3,8,2,10,5,12]),([w91,w117,w137,w155,w177,w190],[0,58,61,51,9,11,54,16,6,50,13]),([w81,w91,w104,w117,w177,w190],[0,58,63,59,11,13,17,9,2,61,8,5]),([w91,w117,w120,w155,w177,w190],[51,3,2,58,17,4,30,53,61,9,50,6]),([w91,w117,w144,w177,w190],[55,59,53,19,1,12,2,10,5]),([w11,w91,w104,w117,w177,w190],[0,58,68,62,17,11,18,9,59,3,61]),([w84,w91,w104,w117,w177,w190],[59,3,58,11,0,62,14,63,17,4,9,8,12,33]),([w6,w91,w104,w117,w177,w190],[0,58,61,59,9,11,12,17,4,2,62,63,33]),([w91,w104,w117,w177,w182,w190],[0,58,62,9,3,2,1,6,11,4,61]),([w91,w104,w117,w182,w190],[0,58,9,3,2,5,62,1,6,12,11,4,8]),([w40,w91,w104,w117,w177,w190],[0,58,63,2,3,13,9,8,62,61,4]),([w40,w91,w104,w117,w190],[58,3,2,0,11,8,1,63,12,13,5,4,9]),([w91,w104,w117,w177,w184,w190],[0,58,61,9,2,63,11,4,13,6,3]),([w35,w91,w104,w117,w177,w190],[58,61,2,9,62,3,13,4,11]),([w83,w117,w155,w177,w190],[0,59,57,53,61,1,2,6,3,10,9]),([w91,w117,w146,w177,w190],[58,62,1,2,3,16,5,12,11,4]),([w91,0xc0f0c0f0c0f0c0f0,w117,w177,w190],[55,57,63,17,2,7,12,3,10,11]),([w91,w117,w155,w173,w190,w198],[0,61,57,16,1,2,19,12,11,26,40,29,5,53,25]),([w91,w117,0xf0f0f000f0f0f000,w177,w190],[58,53,1,16,4,3,2,5,12,50])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x0_ok : K true s27_T s27_t 5 s27_D5 s27_G6x0 = true := rfl
noncomputable def s27_G6x1 : List StP := [([w91,w117,w151,w177,w190,w197],[0,58,60,2,3,65,12,4,10,16,11,9,15,1]),([w91,w117,w155,w175,w177,w190,w197],[0,60,2,12,19,4,10,16,9,11,15,3,23,1,63,53,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x1_ok : K true s27_T s27_t 5 s27_D5 s27_G6x1 = true := rfl
noncomputable def s27_G6x2 : List StP := [([w91,w117,w155,w177,w190,w191],[61,57,16,1,2,3,13,11,36,52,50,5,49,25,12]),([w14,w91,w117,w155,w177,w190,w197],[0,60,2,3,12,16,11,10,4,15,9,54,23,8,62,13]),([w36,w100,w117,w155,w177,w190],[61,58,51,16,69,0,5,1,2,3,22,9,11,4,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x2_ok : K true s27_T s27_t 5 s27_D5 s27_G6x2 = true := rfl
noncomputable def s27_G6x3 : List StP := [([w13,w81,w91,w117,w155,w190],[0,57,62,67,13,16,1,5,4,7,61,12,15,53,14]),([w8,w91,w104,w117,w177,w190],[0,61,63,2,8,11,6,3,58,9,4,14,59,12,13,17,5,18,27]),([w13,w91,w104,w117,w177,w190],[2,59,3,58,11,4,0,62,61,63,1,17,12,33,13,34,27]),([w13,w35,w91,w117,w155,w190],[61,57,53,13,2,10,14,1,56,12,29,3,34,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x3_ok : K true s27_T s27_t 5 s27_D5 s27_G6x3 = true := rfl
noncomputable def s27_G6x4 : List StP := [([0x0f00ff000f00ff00,w91,w117,w148,w177,w190],[58,71,63,2,8,13,3,62])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x4_ok : K true s27_T s27_t 5 s27_D5 s27_G6x4 = true := rfl
noncomputable def s27_G6x5 : List StP := [([w11,w36,w91,w117,w155,w177,w190],[0,58,9,4,7,61,59,1,11,17,5,3,56,10,22,15]),([w36,w91,w104,w117,w177,w190],[2,58,61,0,65,62,5,63,3,22,11,4,9,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x5_ok : K true s27_T s27_t 5 s27_D5 s27_G6x5 = true := rfl
noncomputable def s27_G6x6 : List StP := [([w91,w117,w149,w177,w190],[0,58,16,1,11,6,60,4,13,2,3,50,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x6_ok : K true s27_T s27_t 5 s27_D5 s27_G6x6 = true := rfl
noncomputable def s27_G6x7 : List StP := [([w91,w117,w155,w177,w190,w194],[61,59,54,16,1,11,13,51,19,2,52,12]),([w91,w117,w155,w177,w190,0xffff00aaffff00aa],[61,51,53,1,16,2,3,18,4,31,52,50,5,25,12]),([w91,w111,w155,w177,w190,w197],[10,2,16,3,4,11,5,12,23,37,1,17,55,0,60,9,38,22,8]),([w36,w91,w105,w117,w177,w190],[2,58,61,0,50,5,3,1,22,11,4,9,15]),([w86,w117,w155,w177,w190],[0,59,57,53,61,1,2,6,3,9,10]),([w8,w13,w91,w117,w155,w190],[0,61,57,53,2,8,10,3,12,29,5,25,27,43])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x7_ok : K true s27_T s27_t 5 s27_D5 s27_G6x7 = true := rfl
noncomputable def s27_G6x8 : List StP := [([w91,w117,w155,w177,w190,w193],[55,57,56,16,1,2,3,5,12]),([w91,w117,w155,w177,w183,w190],[0,61,57,63,2,6,12,9,11,52])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x8_ok : K true s27_T s27_t 5 s27_D5 s27_G6x8 = true := rfl
noncomputable def s27_G6x9 : List StP := [([w13,w91,w111,w117,w155,w177,w190],[0,61,2,12,55,3,1,4,11,13,6,10,62,15,22,23,36])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x9_ok : K true s27_T s27_t 5 s27_D5 s27_G6x9 = true := rfl
noncomputable def s27_G6x10 : List StP := [([w91,w104,w117,w173,w177,w190],[0,68,2,11,3,6,9,12,58,61,8,62,19,26]),([w91,w104,w117,w177,w190,w198],[4,2,11,3,1,17,5,14,33,13,59,61,0,58,62,34,26,12,6]),([w91,w117,w155,w173,w184,w190],[61,57,2,6,9,19,16,12,8,11,29,7,53,56,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x10_ok : K true s27_T s27_t 5 s27_D5 s27_G6x10 = true := rfl
noncomputable def s27_G6x11 : List StP := [([w91,w117,w150,w177,w190],[55,57,3,8,2,10,11,50,5,12]),([w8,w91,w117,w148,w177,w190],[61,63,2,8,16,11,3,62,4,14,25,59,58,12,6,18,27]),([w13,w91,w117,w148,w177,w190],[0,62,3,10,2,4,1,12,61,33,13,58,11,63,16,71,59,27])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x11_ok : K true s27_T s27_t 5 s27_D5 s27_G6x11 = true := rfl
noncomputable def s27_G6x12 : List StP := [([w91,w117,w148,w177,w190,w197],[0,58,60,2,3,10,12,4,16,11,33,56,1,63,62]),([w36,w91,w117,w148,w177,w190],[2,58,61,0,10,50,62,5,63,3,1,15,11,4,9,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x12_ok : K true s27_T s27_t 5 s27_D5 s27_G6x12 = true := rfl
noncomputable def s27_G6x13 : List StP := [([w91,w117,w155,w174,w190],[55,57,16,56,1,12,5,3,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x13_ok : K true s27_T s27_t 5 s27_D5 s27_G6x13 = true := rfl
noncomputable def s27_G6x14 : List StP := [([w91,w104,w117,w177,w190,0xffffc0c0ffffc0c0],[58,61,2,9,3,12,4,11,64,65,34,63,62])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x14_ok : K true s27_T s27_t 5 s27_D5 s27_G6x14 = true := rfl
noncomputable def s27_G6x15 : List StP := [([w91,w117,w155,w177,w190,w196],[55,54,56,2,3,16,1,5,12,33,15,51,49]),([w7,w13,w91,w117,w155,w177,w190],[0,60,2,3,4,16,10,11,57,62,13,67,1,15,6,41,36,12]),([w36,w91,w117,w155,w177,w178,w190],[2,0,16,4,62,61,5,54,13,3,1,22,8,9,24,11,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x15_ok : K true s27_T s27_t 5 s27_D5 s27_G6x15 = true := rfl
noncomputable def s27_G6x16 : List StP := [([w91,w117,w155,w177,w190,0xffff00ccffff00cc],[58,53,56,10,8,2,3,5,12]),([w91,w117,w155,w177,0xff330000ff330000,w190],[58,53,56,1,16,2,5,12,19]),([w91,w117,w155,0xff00ffccff00ffcc,w190],[58,53,56,16,8,2,5,12,3,1])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x16_ok : K true s27_T s27_t 5 s27_D5 s27_G6x16 = true := rfl
noncomputable def s27_G6x17 : List StP := [([w81,w91,w117,w148,w177,w190],[0,58,63,59,16,11,13,1,2,60,5]),([w11,w91,w117,w148,w177,w190],[0,68,58,17,62,10,18,11,59,3,60]),([w84,w91,w117,w148,w177,w190],[59,3,58,16,11,62,14,63,1,4,6,12,33]),([w6,w91,w117,w148,w177,w190],[58,59,17,12,11,33,6,10,8,4,5,2,69,62,63]),([w35,w91,w117,w148,w177,w190],[3,58,2,61,8,0,6,13,1,10,11,4,9]),([w91,w117,0xf0f000f0f0f000f0,w177,w190],[55,57,16,11,12,5,1,3,2,50])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x17_ok : K true s27_T s27_t 5 s27_D5 s27_G6x17 = true := rfl
noncomputable def s27_G6x18 : List StP := [([w7,w36,w91,w155,w177,w190],[0,61,55,5,12,17,8,16,11,4,2,10,3,24,41,39,9,35])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x18_ok : K true s27_T s27_t 5 s27_D5 s27_G6x18 = true := rfl
noncomputable def s27_G6x19 : List StP := [([w91,w117,w148,w177,w184,w190],[0,58,61,2,3,6,13,8,16,4,11,1,9]),([w91,w117,w148,w177,0xfff0ff00fff0ff00,w190],[0,58,71,62,1,2,6,3,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x19_ok : K true s27_T s27_t 5 s27_D5 s27_G6x19 = true := rfl
noncomputable def s27_G6x20 : List StP := [([w91,w111,w117,w155,w173,w177,w190],[0,61,2,12,55,19,4,1,6,11,3,10,62,9,22,31,13]),([0xaaaa2222aaaa2222,w117,w155,w177,w190],[55,57,3,8,56,2,10,5,12]),([w72,w117,w155,w177,w190],[0,59,57,61,12,1,2,6,3,10,7,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x20_ok : K true s27_T s27_t 5 s27_D5 s27_G6x20 = true := rfl
noncomputable def s27_G6x21 : List StP := [([w36,w81,w91,w117,w155,w177,w190],[0,58,9,4,7,61,59,11,1,5,15,17,10,2,22]),([w36,w84,w91,w117,w155,w177,w190],[58,61,5,4,11,9,59,14,1,10,2,22,12]),([w13,w91,w117,w155,w177,w190,w197],[2,3,16,10,11,4,5,9,0,23,15,1,34,62,12,27,54,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x21_ok : K true s27_T s27_t 5 s27_D5 s27_G6x21 = true := rfl
noncomputable def s27_G6x22 : List StP := [([w91,w117,w155,w177,0xffcc0000ffcc0000,w190],[61,53,2,1,16,3,12,4,6,31,11,52,50,7,51,49,29]),([0x0000ffcc0000ffcc,w91,w117,w155,w177,w190],[61,53,2,10,3,8,4,6,31,55,50,11,5,51,49,54,16,14,25]),([w36,w72,w117,w155,w177,w190],[58,61,10,59,0,5,57,1,17,4,11,3,12,2,15,39,8,24,25,9]),([0x3333330033333300,w91,w117,w155,w177,w190],[3,51,2,49,53,4,52,61,50,5,9,13,1,17,11,14,39,25]),([w91,w117,w122,w155,w177,w190],[0,61,62,2,9,13,72,7,10,4,51,3,52,5,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x22_ok : K true s27_T s27_t 5 s27_D5 s27_G6x22 = true := rfl
noncomputable def s27_G6x23 : List StP := [([w91,w103,w117,w177,w190],[0,58,3,2,15,6,61,17,11,4,64,8,12,10])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x23_ok : K true s27_T s27_t 5 s27_D5 s27_G6x23 = true := rfl
noncomputable def s27_G6x24 : List StP := [([w91,w117,w148,w173,w177,w190],[0,68,16,2,1,61,12,19,62,11,6,71,3,58,26])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x24_ok : K true s27_T s27_t 5 s27_D5 s27_G6x24 = true := rfl
noncomputable def s27_G6x25 : List StP := [([w38,w91,w117,w155,w177,w190],[55,54,56,2,3,8,10,12,5,51,49,33,15,17])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x25_ok : K true s27_T s27_t 5 s27_D5 s27_G6x25 = true := rfl
noncomputable def s27_G6x26 : List StP := [([w67,w91,w117,w155,w177,w190],[58,57,56,17,10,5,12,2,8]),([w7,w91,w104,w177,w190],[0,58,11,3,2,17,6,61,13,8,65,4,12,35]),([w7,w91,w117,w155,w173,w177,w190],[2,70,57,1,4,62,0,9,3,19,10,16,6,24,11,31,5,13,26,12]),([w36,w91,w117,w155,w173,w177,w190],[0,61,2,55,12,19,57,4,62,1,9,11,70,10,6,3,22,24,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x26_ok : K true s27_T s27_t 5 s27_D5 s27_G6x26 = true := rfl
noncomputable def s27_G6x27 : List StP := [([w59,w91,w117,w155,w177,w190],[0,59,54,8,2,3,10,11,12,7,55,13,61,15,4]),([w91,w117,w155,w177,w180,w190],[0,59,53,1,16,4,18,2,19,12,7,55,61]),([w36,w91,w110,w117,w155,w177,w190],[2,0,57,53,10,4,63,5,61,6,3,1,8,11,9,15,22,24])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x27_ok : K true s27_T s27_t 5 s27_D5 s27_G6x27 = true := rfl
noncomputable def s27_G6x28 : List StP := [([w85,w91,w117,w155,w177,w190,w197],[0,58,4,5,10,9,16,11,12,14,59,3,1]),([w36,w91,w155,w177,w190,w197],[0,61,2,12,25,55,3,10,4,11,9,39,16,15,17,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x28_ok : K true s27_T s27_t 5 s27_D5 s27_G6x28 = true := rfl
noncomputable def s27_G6x29 : List StP := [([w13,w36,w91,w117,w155,w177,w190],[0,61,2,3,55,12,1,4,11,57,62,15,9,67,10,13,22,41,34])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x29_ok : K true s27_T s27_t 5 s27_D5 s27_G6x29 = true := rfl
noncomputable def s27_G6x30 : List StP := [([w91,w117,w138,w155,w177,w190],[0,58,61,57,2,9,3,12,16,50,11]),([w91,w117,w118,w155,w177,w190],[58,57,59,17,7,11,5,12,60,9]),([w91,w117,w155,w173,w177,w190,w197],[2,3,19,0,4,10,16,9,1,11,62,5,15,40,12,54,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x30_ok : K true s27_T s27_t 5 s27_D5 s27_G6x30 = true := rfl
noncomputable def s27_G6x31 : List StP := [([w36,w72,w91,w117,w155,w177,w190],[58,7,11,9,17,4,1,12,59,5,10,2,22])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x31_ok : K true s27_T s27_t 5 s27_D5 s27_G6x31 = true := rfl
noncomputable def s27_G6x32 : List StP := [([w41,w91,w104,w117,w177,w190],[2,58,0,61,65,1,12,63,5,62,3,22,9,8,34])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x32_ok : K true s27_T s27_t 5 s27_D5 s27_G6x32 = true := rfl
noncomputable def s27_G6x33 : List StP := [([w91,w117,w148,w177,w190,w198],[0,61,62,1,2,3,16,4,63,11,5,58,14,33,13,59,25,26,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x33_ok : K true s27_T s27_t 5 s27_D5 s27_G6x33 = true := rfl
noncomputable def s27_G6x34 : List StP := [([w91,w117,w121,w155,w177,w190],[61,57,2,1,12,10,3,55,50,29,13,36]),([w91,w105,w117,w177,w190],[0,58,9,11,17,3,2,61,13,4,64,8,12]),([w91,w117,w119,w155,w177,w190],[8,2,57,3,61,49,42,9,6,52,50,5,25,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x34_ok : K true s27_T s27_t 5 s27_D5 s27_G6x34 = true := rfl
noncomputable def s27_G6x35 : List StP := [([w41,w91,w117,w177,w190],[0,2,4,58,11,1,61,64,12,5,17,3,9,8,35,34]),([w22,w91,w117,w177,w190],[0,58,3,15,2,61,6,11,4,16,10,12,1,50])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x35_ok : K true s27_T s27_t 5 s27_D5 s27_G6x35 = true := rfl
noncomputable def s27_G6x36 : List StP := [([w81,w91,w117,w155,w177,w190,w197],[0,58,9,4,10,59,16,11,15,5,2,60,1,54,53]),([w11,w91,w117,w155,w177,w190,w197],[0,58,9,11,10,59,5,61,16,4,3,56,15,1,54,53]),([w84,w91,w117,w155,w177,w190,w197],[0,58,4,5,10,16,11,9,59,12,14,3,1]),([w91,w104,w117,w177,w190,w197],[58,61,2,3,9,12,4,11,64,10,15,63,62]),([w91,w104,w177,w190,w197],[0,58,61,2,3,9,12,4,11,5,1,15,64,8]),([w91,w117,w151,w177,w190],[0,58,16,1,11,6,60,4,13,2,3,50,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G6x36_ok : K true s27_T s27_t 5 s27_D5 s27_G6x36 = true := rfl
noncomputable def s27_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s27_G6x0) (BL s27_G6x16)) (BN (BL s27_G6x7) (BL s27_G6x27))) (BN (BN (BL s27_G6x3) (BL s27_G6x22)) (BN (BL s27_G6x10) (BL s27_G6x31)))) (BL s27_G6x12)) (BN (BN (BN (BN (BL s27_G6x1) (BL s27_G6x18)) (BL s27_G6x28)) (BN (BN (BL s27_G6x4) (BL s27_G6x23)) (BL s27_G6x32))) (BN (BL []) (BN (BL s27_G6x6) (BN (BL s27_G6x14) (BL s27_G6x35)))))) (BN (BN (BN (BL s27_G6x17) (BL s27_G6x11)) (BN (BN (BL s27_G6x20) (BN (BL s27_G6x8) (BL s27_G6x29))) (BN (BN (BL s27_G6x5) (BL s27_G6x25)) (BN (BL s27_G6x13) (BL s27_G6x34))))) (BN (BN (BL s27_G6x19) (BN (BL s27_G6x24) (BL s27_G6x33))) (BN (BN (BN (BL s27_G6x2) (BL s27_G6x21)) (BN (BL s27_G6x9) (BL s27_G6x30))) (BN (BL s27_G6x26) (BN (BL s27_G6x15) (BL s27_G6x36)))))))
theorem s27_I6 : LevelNT true s27_T 6 s27_D6 := (LN (LN (LN (LN (LN (LN (LL s27_B s27_W s27_I5 s27_G6x0_ok) (LL s27_B s27_W s27_I5 s27_G6x16_ok)) (LN (LL s27_B s27_W s27_I5 s27_G6x7_ok) (LL s27_B s27_W s27_I5 s27_G6x27_ok))) (LN (LN (LL s27_B s27_W s27_I5 s27_G6x3_ok) (LL s27_B s27_W s27_I5 s27_G6x22_ok)) (LN (LL s27_B s27_W s27_I5 s27_G6x10_ok) (LL s27_B s27_W s27_I5 s27_G6x31_ok)))) (LL s27_B s27_W s27_I5 s27_G6x12_ok)) (LN (LN (LN (LN (LL s27_B s27_W s27_I5 s27_G6x1_ok) (LL s27_B s27_W s27_I5 s27_G6x18_ok)) (LL s27_B s27_W s27_I5 s27_G6x28_ok)) (LN (LN (LL s27_B s27_W s27_I5 s27_G6x4_ok) (LL s27_B s27_W s27_I5 s27_G6x23_ok)) (LL s27_B s27_W s27_I5 s27_G6x32_ok))) (LN levelEmpty (LN (LL s27_B s27_W s27_I5 s27_G6x6_ok) (LN (LL s27_B s27_W s27_I5 s27_G6x14_ok) (LL s27_B s27_W s27_I5 s27_G6x35_ok)))))) (LN (LN (LN (LL s27_B s27_W s27_I5 s27_G6x17_ok) (LL s27_B s27_W s27_I5 s27_G6x11_ok)) (LN (LN (LL s27_B s27_W s27_I5 s27_G6x20_ok) (LN (LL s27_B s27_W s27_I5 s27_G6x8_ok) (LL s27_B s27_W s27_I5 s27_G6x29_ok))) (LN (LN (LL s27_B s27_W s27_I5 s27_G6x5_ok) (LL s27_B s27_W s27_I5 s27_G6x25_ok)) (LN (LL s27_B s27_W s27_I5 s27_G6x13_ok) (LL s27_B s27_W s27_I5 s27_G6x34_ok))))) (LN (LN (LL s27_B s27_W s27_I5 s27_G6x19_ok) (LN (LL s27_B s27_W s27_I5 s27_G6x24_ok) (LL s27_B s27_W s27_I5 s27_G6x33_ok))) (LN (LN (LN (LL s27_B s27_W s27_I5 s27_G6x2_ok) (LL s27_B s27_W s27_I5 s27_G6x21_ok)) (LN (LL s27_B s27_W s27_I5 s27_G6x9_ok) (LL s27_B s27_W s27_I5 s27_G6x30_ok))) (LN (LL s27_B s27_W s27_I5 s27_G6x26_ok) (LN (LL s27_B s27_W s27_I5 s27_G6x15_ok) (LL s27_B s27_W s27_I5 s27_G6x36_ok)))))))
noncomputable def s27_G7x0 : List StP := [([w70,w91,w117,w155,w177,w190],[0,55,57,49,11,15,14,51,1,10,56,3,12]),([w28,w91,w117,w155,w177,w190],[0,58,57,59,49,8,12,10,5,2,50]),([w81,w91,w117,w155,w177,w190],[0,59,54,49,13,16,11,58,1,51,7,9,2]),([w11,w91,w117,w155,w177,w190],[0,57,59,49,53,17,18,58,10,4,9,3,50]),([w84,w91,w117,w155,w177,w190],[0,59,57,49,16,11,58,14,1,9,12,3,6]),([w6,w91,w117,w155,w177,w190],[0,59,57,49,17,61,12,6,10,7,9,2,55,50]),([w91,w104,w117,w177,w190],[0,58,3,2,9,7,4,1,11,13,50,8,17,12]),([w91,w109,w117,w155,w177,w190],[0,55,57,19,11,15,54,17,10,56,12,5,2,8,7,20]),([w91,w117,w155,w177,w184,w190],[0,62,58,6,61,8,2,16,4,7,57,3,11,9,49,20,50]),([w12,w91,w117,w155,w177,w190],[0,58,53,9,3,4,2,16,8,54,7,5,12,21,56]),([w35,w91,w117,w155,w177,w190],[0,57,63,13,61,2,1,10,53,55,7,9,50,3,21,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G7x0_ok : K true s27_T s27_t 6 s27_D6 s27_G7x0 = true := rfl
noncomputable def s27_G7x1 : List StP := [([w8,w91,w117,w155,w177,w190],[0,57,63,8,61,2,6,5,9,53,3,10,55,50,12,11,27]),([w13,w91,w117,w155,w177,w190],[0,62,3,57,67,2,10,4,1,53,12,13,15,55,5,27])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G7x1_ok : K true s27_T s27_t 6 s27_D6 s27_G7x1 = true := rfl
noncomputable def s27_G7x2 : List StP := [([w7,w91,w117,w155,w177,w190],[0,58,56,16,2,3,65,6,60,13,4,10,12,49,1,53,54,24]),([w36,w91,w117,w155,w177,w190],[0,64,61,58,2,5,1,9,15,12,4,17,8,51,65,54,53,11,3,49,24])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G7x2_ok : K true s27_T s27_t 6 s27_D6 s27_G7x2 = true := rfl
noncomputable def s27_G7x3 : List StP := [([w91,w117,w155,w173,w177,w190],[0,57,63,16,11,19,1,2,12,6,9,53,55,5,26]),([w91,w117,w155,w177,w190,w198],[57,2,61,16,1,66,3,5,53,0,49,62,13,15,55,4,50,26,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G7x3_ok : K true s27_T s27_t 6 s27_D6 s27_G7x3 = true := rfl
noncomputable def s27_G7x4 : List StP := [([w91,w117,w148,w177,w190],[0,58,1,16,3,2,7,4,11,6,15,50,25,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G7x4_ok : K true s27_T s27_t 6 s27_D6 s27_G7x4 = true := rfl
noncomputable def s27_G7x5 : List StP := [([w91,w111,w117,w155,w177,w190],[0,58,56,7,3,17,2,64,12,11,6,61,13,10,53,54,22,8,23])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G7x5_ok : K true s27_T s27_t 6 s27_D6 s27_G7x5 = true := rfl
noncomputable def s27_G7x6 : List StP := [([w91,w117,w155,w177,w190,w197],[0,65,61,58,2,12,3,10,9,16,4,5,15,11,51,64,54,53,23])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G7x6_ok : K true s27_T s27_t 6 s27_D6 s27_G7x6 = true := rfl
noncomputable def s27_D7 : BTree StP := (BN (BN (BN (BN (BL s27_G7x0) (BN (BL s27_G7x1) (BL s27_G7x3))) (BL [])) (BL [])) (BN (BN (BL s27_G7x4) (BL s27_G7x2)) (BN (BL []) (BN (BL []) (BN (BL s27_G7x5) (BL s27_G7x6))))))
theorem s27_I7 : LevelNT true s27_T 7 s27_D7 := (LN (LN (LN (LN (LL s27_B s27_W s27_I6 s27_G7x0_ok) (LN (LL s27_B s27_W s27_I6 s27_G7x1_ok) (LL s27_B s27_W s27_I6 s27_G7x3_ok))) levelEmpty) levelEmpty) (LN (LN (LL s27_B s27_W s27_I6 s27_G7x4_ok) (LL s27_B s27_W s27_I6 s27_G7x2_ok)) (LN levelEmpty (LN levelEmpty (LN (LL s27_B s27_W s27_I6 s27_G7x5_ok) (LL s27_B s27_W s27_I6 s27_G7x6_ok))))))
noncomputable def s27_G8x0 : List StP := [([w91,w117,w155,w177,w190],[0,1,2,49,3,50,4,5,6,7,8,9,10,11,12,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_G8x0_ok : K true s27_T s27_t 7 s27_D7 s27_G8x0 = true := rfl
noncomputable def s27_D8 : BTree StP := (BL s27_G8x0)
theorem s27_I8 : LevelNT true s27_T 8 s27_D8 := (LL s27_B s27_W s27_I7 s27_G8x0_ok)
theorem s27_L : LowN true s27_R s27_T 9 := lowSearchT s27_B s27_I8 0 rfl
def s28_T : Nat := 0x2acc2acc2acc2acc
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x000000000000f0f0,4,[0,1,3]) := phaseSlice (w := 4) (flip := false) s3_B s3_L rfl
theorem s28_L : LowN true s28_R s28_T 5 := lowProjected (k := 4) s28_B s28_slice (by decide)
def s29_T : Nat := 0x7e7e7e7e7e7e7e7e
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_Y : ∀ q ∈ s29_Z, SliceN true s29_R s29_T q := by
  intro q h; cases h
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s29_t : Tabs := (0,9,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RL (2,0)) (RL (6,0))) (RL (4,0))) (RN (RL (5,7)) (RL (3,0)))) (RN (RN (RL (1,0)) (RL (3,7))) (RN (RL (6,7)) (RL (5,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s29_D1 : BTree StP := BL []
theorem s29_I1 : LevelNT true s29_T 1 s29_D1 := levelEmpty
noncomputable def s29_G2x0 : List StP := [([w70,w141,w155],[7,5,3,6]),([w91,w117,0xf2f2f2f2f2f2f2f2],[1,3,5,4,2]),([w91,w117,w125],[1,4,2,6,3]),([w91,w117,0xf4f4f4f4f4f4f4f4],[2,3,4,5,1]),([w91,w97,w117],[2,6,4,3,1]),([w77,w117,w169],[1,3,8]),([w91,0xcececececececece,w155],[1,3,5,6]),([w91,0xc4c4c4c4c4c4c4c4,w155],[1,3,2,4]),([w91,0xdcdcdcdcdcdcdcdc,w155],[1,3,2,4]),([w74,w91,w155],[1,3,2,6,5]),([w91,w104,w172],[2,3,4,9]),([w94,w117,w155],[2,4,3,5,6]),([w79,w117,w155],[1,3,2,4]),([w98,w117,w155],[1,3,2,4]),([w73,w117,w155],[1,4,2,6,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_G2x0_ok : K true s29_T s29_t 1 s29_D1 s29_G2x0 = true := rfl
noncomputable def s29_D2 : BTree StP := (BL s29_G2x0)
theorem s29_I2 : LevelNT true s29_T 2 s29_D2 := (LL s29_B s29_W s29_I1 s29_G2x0_ok)
noncomputable def s29_G3x0 : List StP := [([w70,w91,w117,w155],[4,3,5,6,0,1,2]),([w91,w117,w141,w155],[0,4,3,2,5,6,1]),([w28,w91,w117,w155],[2,3,5,0,1,4,7,6]),([w45,w91,w117,w155],[4,1,5,0,2,3,7,6]),([w77,w91,w117,w155],[4,1,3,6,0,5,2]),([w91,w117,w155,w169],[1,3,0,4,6,2,5]),([w16,w91,w117,w155],[2,1,0,6,3,5,4,8]),([w48,w91,w117,w155],[4,1,0,5,3,2,6,8]),([w91,w104,w117,w155],[2,4,3,6,0,5,1]),([w91,w117,w155,w172],[2,3,4,0,6,1,5]),([w21,w91,w117,w155],[2,0,1,6,3,4,5,9]),([w32,w91,w117,w155],[2,0,3,5,4,1,6,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_G3x0_ok : K true s29_T s29_t 2 s29_D2 s29_G3x0 = true := rfl
noncomputable def s29_D3 : BTree StP := (BL s29_G3x0)
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := (LL s29_B s29_W s29_I2 s29_G3x0_ok)
noncomputable def s29_G4x0 : List StP := [([w91,w117,w155],[0,1,2,3,4,5,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_G4x0_ok : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
noncomputable def s29_D4 : BTree StP := (BL s29_G4x0)
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_G4x0_ok)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 0 rfl
def s30_T : Nat := 0x2efc2efc2efc2efc
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x000000000000aaaa,5,[1,2,3]) := phaseSlice (w := 1) (flip := false) s29_B s29_L rfl
theorem s30_L : LowN true s30_R s30_T 6 := lowProjected (k := 5) s30_B s30_slice (by decide)
def s31_T : Nat := 0x08f808f808f808f8
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x000000000000cccc,3,[0,2,3]) := phaseSlice (w := 2) (flip := false) s5_B s5_L rfl
theorem s31_L : LowN true s31_R s31_T 4 := lowProjected (k := 3) s31_B s31_slice (by decide)
def s32_T : Nat := 0x3efc3efc3efc3efc
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x000000000000aaaa,5,[1,2,3]) := phaseSlice (w := 1) (flip := false) s29_B s29_L rfl
theorem s32_L : LowN true s32_R s32_T 6 := lowProjected (k := 5) s32_B s32_slice (by decide)
def s33_T : Nat := 0x0aeaffc00aeaffc0
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x00000000cccccccc,6,[0,2,3,4]) := phaseSlice (w := 2) (flip := false) s30_B s30_L rfl
theorem s33_L : LowN true s33_R s33_T 7 := lowProjected (k := 6) s33_B s33_slice (by decide)
def s34_T : Nat := 0xeac8eac8eac8eac8
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_Y : ∀ q ∈ s34_Z, SliceN true s34_R s34_T q := by
  intro q h; cases h
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s34_t : Tabs := (0,9,s34_C.map (mkCut true s34_Z),(RN (RN (RN (RN (RL (6,4)) (RL (9,5))) (RL (6,2))) (RN (RL (3,2)) (RL (9,0)))) (RN (RN (RL (3,1)) (RL (9,1))) (RN (RL (9,12)) (RL (6,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s34_D2 : BTree StP := BL []
theorem s34_I2 : LevelNT true s34_T 2 s34_D2 := levelEmpty
noncomputable def s34_G3x0 : List StP := [([w91,w117,w155,w177],[1,2,3,4,5,6,7,8,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_G3x0_ok : K true s34_T s34_t 2 s34_D2 s34_G3x0 = true := rfl
noncomputable def s34_D3 : BTree StP := (BL s34_G3x0)
theorem s34_I3 : LevelNT true s34_T 3 s34_D3 := (LL s34_B s34_W s34_I2 s34_G3x0_ok)
theorem s34_L : LowN true s34_R s34_T 4 := lowSearchT s34_B s34_I3 0 rfl
def s35_T : Nat := 0x08fa08fa08fa08fa
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x000000000000cccc,3,[0,2,3]) := phaseSlice (w := 2) (flip := false) s5_B s5_L rfl
theorem s35_L : LowN true s35_R s35_T 4 := lowProjected (k := 3) s35_B s35_slice (by decide)
def s36_T : Nat := 0x0388038803880388
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x0000000000000f0f,4,[0,3,1]) := phaseSlice (w := 0) (flip := false) s3_B s3_L rfl
theorem s36_L : LowN true s36_R s36_T 5 := lowProjected (k := 4) s36_B s36_slice (by decide)
def s37_T : Nat := 0xbefebefebefebefe
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x000000000000ff00,4,[0,1,2]) := phaseSlice (w := 8) (flip := false) s23_B s23_L rfl
theorem s37_L : LowN true s37_R s37_T 5 := lowProjected (k := 4) s37_B s37_slice (by decide)
def s38_T : Nat := 0x8abbeac88abbeac8
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
def s38_Z : List SliceD := [(0x00000000f0f0f0f0,7,[0,1,3,4]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x0000000000ff00ff,5,[0,2,4,1]),(0x0000000033333333,5,[0,4,2,3]),(0x0000000055555555,5,[2,1,3,4]),(0x00000000aaaaaaaa,5,[1,3,4,2]),(0x00000000ffff0000,4,[3,2,1,0]),(0x000000000000ffff,4,[0,1,2,3]),(0x0000000000f000f0,4,[0,1,4]),(0x0000000000550055,4,[2,4,1]),(0x0000000030303030,4,[0,4,3]),(0x0000000050505050,4,[1,3,4]),(0x00000000a0a0a0a0,4,[1,3,4]),(0x0000000022222222,4,[3,4,2]),(0x00000000f0f00000,3,[3,1,0]),(0x0000000003030303,3,[0,4,3]),(0x00000000000f000f,3,[0,4,1]),(0x0000000000500050,3,[1,4]),(0x0000000020202020,3,[3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_Y : ∀ q ∈ s38_Z, SliceN true s38_R s38_T q := by
  unfold s38_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 4) (flip := false) s24_B s24_L rfl,phaseSlice (w := 8) (flip := false) s15_B s15_L rfl,phaseSlice (w := 0) (flip := false) s4_B s4_L rfl,phaseSlice (w := 0) (flip := false) s28_B s28_L rfl,phaseSlice (w := 0) (flip := false) s36_B s36_L rfl,phaseSlice (w := 1) (flip := false) s37_B s37_L rfl,phaseSlice (w := 16) (flip := true) s35_B s35_L rfl,phaseSlice (w := 0) (flip := false) s34_B s34_L rfl,phaseSlice (w := 4) (flip := false) s2_B s2_L rfl,phaseSlice (w := 0) (flip := false) s3_B s3_L rfl,phaseSlice (w := 4) (flip := false) s3_B s3_L rfl,phaseSlice (w := 4) (flip := false) s22_B s22_L rfl,phaseSlice (w := 5) (flip := false) s23_B s23_L rfl,phaseSlice (w := 1) (flip := false) s8_B s8_L rfl,phaseSlice (w := 20) (flip := true) s5_B s5_L rfl,phaseSlice (w := 0) (flip := false) s0_B s0_L rfl,phaseSlice (w := 0) (flip := false) s0_B s0_L rfl,phaseSlice (w := 4) (flip := false) s1_B s1_L rfl,phaseSlice (w := 5) (flip := false) s1_B s1_L rfl,by simp⟩
def s38_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(2,0,3)]))) (RL (1,[(3,0,3)]))) (RN (RN (RL (13,[])) (RL (1,[(2,0,3),(1,4,1)]))) (RL (1,[(2,1,3)])))) (RN (RN (RN (RL (10,[])) (RL (14,[]))) (RL (0,[(3,1,3)]))) (RN (RL (1,[(3,0,1)])) (RL (1,[(1,0,1),(0,4,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,1,3),(3,4,2)]))) (RL (18,[]))) (RN (RL (1,[(1,0,1)])) (RL (8,[])))) (RN (RN (RN (RL (9,[])) (RL (15,[]))) (RL (1,[(1,1,3)]))) (RN (RL (6,[])) (RL (1,[(1,0,1),(2,4,3)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(3,0,3),(3,4,2)]))) (RL (0,[(3,1,2)]))) (RN (RN (RL (12,[])) (RL (1,[(2,1,3),(3,1,3)]))) (RL (1,[(3,1,3)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(3,0,3),(1,4,1)]))) (RL (1,[(0,1,3)]))) (RN (RL (7,[])) (RL (1,[(1,0,1),(0,4,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,3),(0,2,4)]))) (RL (0,[(1,1,2)]))) (RN (RL (11,[])) (RL (16,[])))) (RN (RN (RN (RL (5,[])) (RL (17,[]))) (RL (0,[(1,1,3)]))) (RN (RL (1,[(1,0,3)])) (RL (1,[(0,0,3)])))))))
def s38_t : Tabs := (42,42,s38_C.map (mkCut true s38_Z),(RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (3,10))) (RL (11,10))) (RN (RN (RL (16,0)) (RL (16,8))) (RL (14,30)))) (RN (RN (RN (RL (6,2)) (RL (25,8))) (RL (14,12))) (RN (RL (6,22)) (RL (17,0))))) (RN (RN (RN (RN (RL (3,1)) (RL (9,24))) (RL (31,29))) (RN (RL (19,18)) (RL (16,1)))) (RN (RN (RN (RL (16,24)) (RL (25,1))) (RL (13,29))) (RN (RL (6,5)) (RL (19,1)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (20,5))) (RL (7,5))) (RN (RN (RL (17,1)) (RL (6,30))) (RL (21,29)))) (RN (RN (RN (RL (25,29)) (RL (15,29))) (RL (13,5))) (RN (RL (16,18)) (RL (16,2))))) (RN (RN (RN (RN (RL (3,2)) (RL (21,4))) (RL (3,0))) (RN (RL (6,12)) (RL (23,22)))) (RN (RN (RN (RL (9,1)) (RL (14,22))) (RL (14,10))) (RN (RL (25,24)) (RL (13,12))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_W : TabsP true s38_R s38_T s38_t := ⟨cutsGoodT s38_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s38_D3 : BTree StP := BL []
theorem s38_I3 : LevelNT true s38_T 3 s38_D3 := levelEmpty
noncomputable def s38_G4x0 : List StP := [([w58,0xa0a05050a0a05050,w117,w177,w190],[1,7,14,4,5,6,8,28,2,10,9,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G4x0_ok : K true s38_T s38_t 3 s38_D3 s38_G4x0 = true := rfl
noncomputable def s38_G4x1 : List StP := [([0x3030c0c03030c0c0,w37,w91,w177,w190],[2,7,8,6,5,3,14,11,1])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G4x1_ok : K true s38_T s38_t 3 s38_D3 s38_G4x1 = true := rfl
noncomputable def s38_G4x2 : List StP := [([w36,w91,w151,w184,w190],[2,16,5,6,3,7,9,1])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G4x2_ok : K true s38_T s38_t 3 s38_D3 s38_G4x2 = true := rfl
noncomputable def s38_D4 : BTree StP := (BN (BL s38_G4x2) (BN (BL s38_G4x1) (BL s38_G4x0)))
theorem s38_I4 : LevelNT true s38_T 4 s38_D4 := (LN (LL s38_B s38_W s38_I3 s38_G4x2_ok) (LN (LL s38_B s38_W s38_I3 s38_G4x1_ok) (LL s38_B s38_W s38_I3 s38_G4x0_ok)))
noncomputable def s38_G5x0 : List StP := [([w91,w117,w133,w137,w177,w190],[61,54,13,10,19,23,69]),([w91,w117,w133,w177,w190],[61,13,14,2,28,5,23,6,19,7,8,9,3]),([w58,w117,w155,w177,w190],[0,52,51,7,3,4,19,27,2,5,8,26,6,35]),([w35,w91,w117,w121,w155,w197],[4,5,2,6,13,23,81,70,38,7,11,1,9]),([w35,w91,w117,w151,w190,w197],[47,4,8,7,5,2,6,11,19,13,3]),([w37,w91,w155,w177,w190],[0,47,2,8,7,3,30,4,38,5,6,1,19,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x0_ok : K true s38_T s38_t 4 s38_D4 s38_G5x0 = true := rfl
noncomputable def s38_G5x1 : List StP := [([w91,w117,w151,w184,w190,w197],[0,47,4,7,8,5,2,11,6,14,13,26]),([w91,w117,w121,w155,w177,w197],[2,6,11,8,5,13,81,70,23,14,38,1,7,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x1_ok : K true s38_T s38_t 4 s38_D4 s38_G5x1 = true := rfl
noncomputable def s38_G5x2 : List StP := [([0xa000f0f0a000f0f0,w91,w117,w177,w190],[81,69,76,3,11,32,1,9,14,5,6,23])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x2_ok : K true s38_T s38_t 4 s38_D4 s38_G5x2 = true := rfl
noncomputable def s38_G5x3 : List StP := [([w36,w91,w117,w155,w177,w191],[84,5,4,6,16,7,3,14,41,9,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x3_ok : K true s38_T s38_t 4 s38_D4 s38_G5x3 = true := rfl
noncomputable def s38_G5x4 : List StP := [([w36,w91,w137,w155,w177,w190],[4,1,5,6,7,19,13,46,3,48,9,17,11,12,31,25])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x4_ok : K true s38_T s38_t 4 s38_D4 s38_G5x4 = true := rfl
noncomputable def s38_G5x5 : List StP := [([0x3333220033332200,w91,w117,w155,w177,w190],[4,5,6,16,7,13,23,14,48,8,12,1]),([w60,w91,w117,w155,w177,w190],[2,4,19,14,6,5,8,7,23,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x5_ok : K true s38_T s38_t 4 s38_D4 s38_G5x5 = true := rfl
noncomputable def s38_G5x6 : List StP := [([w59,w91,w117,w155,w177,w197],[2,11,19,13,14,5,81,7,8,9,6,1,70,23])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x6_ok : K true s38_T s38_t 4 s38_D4 s38_G5x6 = true := rfl
noncomputable def s38_G5x7 : List StP := [([w35,w36,w91,w155,w190,w197],[8,7,6,5,2,16,30,44,3,1,31])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x7_ok : K true s38_T s38_t 4 s38_D4 s38_G5x7 = true := rfl
noncomputable def s38_G5x8 : List StP := [([w36,w91,w117,w150,w177,w190],[2,16,14,5,6,8,7,9,3,1,12,13,31])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x8_ok : K true s38_T s38_t 4 s38_D4 s38_G5x8 = true := rfl
noncomputable def s38_G5x9 : List StP := [([w35,w91,w117,w151,w190],[70,47,4,7,8,5,11,6,3,14,9,10,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x9_ok : K true s38_T s38_t 4 s38_D4 s38_G5x9 = true := rfl
noncomputable def s38_G5x10 : List StP := [([w91,w117,w150,w184,w190],[61,82,7,13,5,19,9,8,12,81])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x10_ok : K true s38_T s38_t 4 s38_D4 s38_G5x10 = true := rfl
noncomputable def s38_G5x11 : List StP := [([w91,w99,w117,w155,w177,w190],[4,6,5,16,1,19,48,7,13,23,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x11_ok : K true s38_T s38_t 4 s38_D4 s38_G5x11 = true := rfl
noncomputable def s38_G5x12 : List StP := [([w36,w91,w117,w155,w177,w194],[4,16,14,5,6,48,7,23,9,12,1,13,31,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x12_ok : K true s38_T s38_t 4 s38_D4 s38_G5x12 = true := rfl
noncomputable def s38_G5x13 : List StP := [([w91,w117,0xddffccccddffcccc,w155,w177,w190],[80,5,11,13,6,2,23,7,1,14,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x13_ok : K true s38_T s38_t 4 s38_D4 s38_G5x13 = true := rfl
noncomputable def s38_G5x14 : List StP := [([w35,w36,w91,w117,w121,w155],[4,6,5,16,13,81,8,23,39,12,7,14,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x14_ok : K true s38_T s38_t 4 s38_D4 s38_G5x14 = true := rfl
noncomputable def s38_G5x15 : List StP := [([w35,w36,w91,w117,w155,w191],[41,7,23,2,4,84,6,5,8,16,14,9,1,31]),([w91,w117,w145,w177,w183,w190],[69,78,2,10,4,13,6,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x15_ok : K true s38_T s38_t 4 s38_D4 s38_G5x15 = true := rfl
noncomputable def s38_G5x16 : List StP := [([w91,w117,w134,w138,w177,w190],[82,2,9,13,11,7,6,19,26,8]),([w35,w91,w117,w155,w191,w197],[4,5,2,6,23,70,30,19,8,14,13,1])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x16_ok : K true s38_T s38_t 4 s38_D4 s38_G5x16 = true := rfl
noncomputable def s38_G5x17 : List StP := [([w91,w117,0xf0f04040f0f04040,w177,w190],[47,4,7,5,25,6,8,14,28,10,19,2,26,3]),([w31,w35,w91,w117,w121,w190],[5,6,47,4,2,12,7,8,23,39,11,1,14,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x17_ok : K true s38_T s38_t 4 s38_D4 s38_G5x17 = true := rfl
noncomputable def s38_G5x18 : List StP := [([w91,w117,w134,w177,w190],[61,7,14,2,28,5,8,6,19,25,9,26,3])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x18_ok : K true s38_T s38_t 4 s38_D4 s38_G5x18 = true := rfl
noncomputable def s38_G5x19 : List StP := [([w85,w91,w117,w151,w177,w190],[4,14,19,5,6,7,26,9,47,10,27,2,13,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x19_ok : K true s38_T s38_t 4 s38_D4 s38_G5x19 = true := rfl
noncomputable def s38_G5x20 : List StP := [([w36,w91,w155,w184,w190,w197],[0,2,5,8,7,16,6,45,22,12]),([w36,w91,w117,w151,w177,w190],[2,16,14,5,6,8,7,9,3,4,0,13,31])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x20_ok : K true s38_T s38_t 4 s38_D4 s38_G5x20 = true := rfl
noncomputable def s38_G5x21 : List StP := [([w91,w118,w155,w184,w190],[61,49,83,6,5,7,3])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x21_ok : K true s38_T s38_t 4 s38_D4 s38_G5x21 = true := rfl
noncomputable def s38_G5x22 : List StP := [([w36,0x7070505070705050,w91,w117,w177,w190],[5,6,2,16,14,8,7,9,3,1,12,13,31])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x22_ok : K true s38_T s38_t 4 s38_D4 s38_G5x22 = true := rfl
noncomputable def s38_G5x23 : List StP := [([w91,w117,w121,w155,w190,w191],[1,2,6,14,11,5,4,26,7,41,44,39])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x23_ok : K true s38_T s38_t 4 s38_D4 s38_G5x23 = true := rfl
noncomputable def s38_G5x24 : List StP := [([w31,w91,w117,w177,w190],[81,69,77,32,3,11,1,9,23,14,5,6]),([w31,w35,w91,w117,w190],[81,69,32,3,23,1,22,9,7,11,14,5,6,77])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x24_ok : K true s38_T s38_t 4 s38_D4 s38_G5x24 = true := rfl
noncomputable def s38_G5x25 : List StP := [([w84,w91,w117,w151,w177,w190],[11,3,19,5,6,7,26,10,2,4,27,9,8]),([w91,w117,w151,w184,w190],[47,19,61,4,28,78,7,70,5,0,13,26,8]),([w91,w117,w145,w177,w190],[69,78,2,28,9,13,3,5,6,14,10])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G5x25_ok : K true s38_T s38_t 4 s38_D4 s38_G5x25 = true := rfl
noncomputable def s38_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s38_G5x0) (BN (BL s38_G5x7) (BL s38_G5x19))) (BN (BN (BL s38_G5x2) (BL s38_G5x15)) (BL s38_G5x22))) (BL s38_G5x8)) (BN (BN (BN (BL s38_G5x1) (BL s38_G5x20)) (BN (BN (BL s38_G5x3) (BL s38_G5x16)) (BN (BL s38_G5x11) (BL s38_G5x23)))) (BN (BL s38_G5x14) (BN (BL s38_G5x5) (BN (BL s38_G5x13) (BL s38_G5x24)))))) (BN (BN (BL s38_G5x10) (BN (BL s38_G5x9) (BN (BN (BL s38_G5x4) (BL s38_G5x18)) (BL s38_G5x12)))) (BN (BL s38_G5x17) (BN (BL s38_G5x21) (BN (BL s38_G5x6) (BL s38_G5x25))))))
theorem s38_I5 : LevelNT true s38_T 5 s38_D5 := (LN (LN (LN (LN (LN (LL s38_B s38_W s38_I4 s38_G5x0_ok) (LN (LL s38_B s38_W s38_I4 s38_G5x7_ok) (LL s38_B s38_W s38_I4 s38_G5x19_ok))) (LN (LN (LL s38_B s38_W s38_I4 s38_G5x2_ok) (LL s38_B s38_W s38_I4 s38_G5x15_ok)) (LL s38_B s38_W s38_I4 s38_G5x22_ok))) (LL s38_B s38_W s38_I4 s38_G5x8_ok)) (LN (LN (LN (LL s38_B s38_W s38_I4 s38_G5x1_ok) (LL s38_B s38_W s38_I4 s38_G5x20_ok)) (LN (LN (LL s38_B s38_W s38_I4 s38_G5x3_ok) (LL s38_B s38_W s38_I4 s38_G5x16_ok)) (LN (LL s38_B s38_W s38_I4 s38_G5x11_ok) (LL s38_B s38_W s38_I4 s38_G5x23_ok)))) (LN (LL s38_B s38_W s38_I4 s38_G5x14_ok) (LN (LL s38_B s38_W s38_I4 s38_G5x5_ok) (LN (LL s38_B s38_W s38_I4 s38_G5x13_ok) (LL s38_B s38_W s38_I4 s38_G5x24_ok)))))) (LN (LN (LL s38_B s38_W s38_I4 s38_G5x10_ok) (LN (LL s38_B s38_W s38_I4 s38_G5x9_ok) (LN (LN (LL s38_B s38_W s38_I4 s38_G5x4_ok) (LL s38_B s38_W s38_I4 s38_G5x18_ok)) (LL s38_B s38_W s38_I4 s38_G5x12_ok)))) (LN (LL s38_B s38_W s38_I4 s38_G5x17_ok) (LN (LL s38_B s38_W s38_I4 s38_G5x21_ok) (LN (LL s38_B s38_W s38_I4 s38_G5x6_ok) (LL s38_B s38_W s38_I4 s38_G5x25_ok))))))
noncomputable def s38_G6x0 : List StP := [([w64,w91,w117,w177,w190],[47,49,6,4,5,21,7,8,11,14]),([w66,w91,w117,w155,w190],[47,46,48,6,21,2,5,11,7,8,14]),([w91,w117,w135,w177,w190],[51,52,7,14,71,5,70,8,4,11,18,6,19]),([w91,0xbb00bb00bb00bb00,w117,w155,w190],[47,49,6,11,5,2,8,7,3,14,12]),([w45,w81,w117,w155,w177,w190],[51,49,55,5,13,6,19,32,16,28,4,3,9,17]),([w91,w117,w137,w155,w177,w190],[0,51,54,53,5,13,9,48,19,56,57,6]),([w84,w117,w155,w177,w190,w195],[0,51,46,5,6,19,26,1,8,27,2,16,28,34,35,4,3,32]),([w84,w91,w117,w155,w184,w190],[61,49,74,19,6,26,5,8,12,11]),([w6,w54,w117,w155,w177,w190],[0,51,46,5,7,22,3,6,19,11,29,4,32,16,28,36,37]),([w6,w91,w117,w155,w184,w190],[0,61,49,75,19,6,8,5,12,7,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x0_ok : K true s38_T s38_t 5 s38_D5 s38_G6x0 = true := rfl
noncomputable def s38_G6x1 : List StP := [([w91,w117,w151,w177,w190,w197],[0,57,2,61,5,28,14,19,8,13,78,26,7,30,3,66,70]),([w91,w117,w155,w175,w177,w190,w197],[57,2,5,6,8,14,19,16,13,4,30,1,70,69,25,44,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x1_ok : K true s38_T s38_t 5 s38_D5 s38_G6x1 = true := rfl
noncomputable def s38_G6x2 : List StP := [([w91,w117,w155,w177,w190,w191],[0,49,57,69,67,3,4,5,2,6,23,45]),([w35,w91,w117,w155,w190,w191],[0,49,69,3,2,14,6,5,23,4,67,45,8,28,44])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x2_ok : K true s38_T s38_t 5 s38_D5 s38_G6x2 = true := rfl
noncomputable def s38_G6x3 : List StP := [([w91,w117,w155,w177,w190,0xffff5500ffff5500],[49,51,52,7,3,19,5,6,8]),([w91,0xaaff0000aaff0000,w117,w155,w177,w190],[49,51,52,3,6,5,8,14,26,2,11,12]),([0xa0a0f0f0a0a0f0f0,w91,w117,w177,w190],[51,52,9,56,7,76,1,5,19,11,6,70,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x3_ok : K true s38_T s38_t 5 s38_D5 s38_G6x3 = true := rfl
noncomputable def s38_G6x4 : List StP := [([w91,0xbbbb0000bbbb0000,w117,w155,w177,w190],[47,50,7,1,8,5,19,6,2,16,48,44,13,25,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x4_ok : K true s38_T s38_t 5 s38_D5 s38_G6x4 = true := rfl
noncomputable def s38_G6x5 : List StP := [([w6,w36,w91,w117,w155,w177,w190],[51,2,3,1,5,47,0,7,8,11,16,14,6,13,12]),([w36,w91,w117,w155,w184,w190],[0,51,47,68,5,7,4,16,6,8,19,1,13]),([w35,w36,w91,w117,w155,w177,w190],[0,68,4,5,6,16,13,48,1,7,56,14,9,31])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x5_ok : K true s38_T s38_t 5 s38_D5 s38_G6x5 = true := rfl
noncomputable def s38_G6x6 : List StP := [([0x3300ff003300ff00,w91,w117,w155,w190],[47,49,6,11,5,2,44,8,3,14])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x6_ok : K true s38_T s38_t 5 s38_D5 s38_G6x6 = true := rfl
noncomputable def s38_G6x7 : List StP := [([w91,w117,w155,w177,w190,w194],[0,54,57,58,3,4,5,48,6,16,23,45]),([w91,w111,w155,w177,w190,w197],[0,56,57,2,28,8,14,19,5,6,1,3,7,22,45,13,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x7_ok : K true s38_T s38_t 5 s38_D5 s38_G6x7 = true := rfl
noncomputable def s38_G6x8 : List StP := [([w91,w117,w155,w177,w190,w193],[47,49,19,2,11,6,5,1,7,8]),([w91,w117,w155,w177,w193],[47,49,19,2,28,6,5,1,7,8]),([w91,w117,w155,w177,w183,w190],[49,4,2,28,6,69,5,65,9,56,19,13,0,45])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x8_ok : K true s38_T s38_t 5 s38_D5 s38_G6x8 = true := rfl
noncomputable def s38_G6x9 : List StP := [([w8,w91,w111,w117,w155,w177,w190],[4,2,68,1,21,5,24,8,23,11,6,14,69,70,30,9,7,39])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x9_ok : K true s38_T s38_t 5 s38_D5 s38_G6x9 = true := rfl
noncomputable def s38_G6x10 : List StP := [([w91,w117,w155,0xff00aa00ff00aa00,w190],[49,51,52,7,3,19,22,5,6]),([w36,w91,w117,w155,w177,w190,w197],[0,47,4,8,7,5,16,6,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x10_ok : K true s38_T s38_t 5 s38_D5 s38_G6x10 = true := rfl
noncomputable def s38_G6x11 : List StP := [([w91,w117,w150,w177,w190],[0,54,49,61,4,57,8,5,1,13,2,28,6,12,7,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x11_ok : K true s38_T s38_t 5 s38_D5 s38_G6x11 = true := rfl
noncomputable def s38_G6x12 : List StP := [([w91,w117,w155,w174,w190],[47,49,6,11,5,2,3,8,7,14,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x12_ok : K true s38_T s38_t 5 s38_D5 s38_G6x12 = true := rfl
noncomputable def s38_G6x13 : List StP := [([0x0000eeee0000eeee,w91,w117,w155,w177,w190],[52,57,51,5,4,8,73,3,16,48,19,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x13_ok : K true s38_T s38_t 5 s38_D5 s38_G6x13 = true := rfl
noncomputable def s38_G6x14 : List StP := [([w91,w117,w155,w177,w190,w196],[49,47,4,6,5,7,8,1,28,14,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x14_ok : K true s38_T s38_t 5 s38_D5 s38_G6x14 = true := rfl
noncomputable def s38_G6x15 : List StP := [([w7,w36,w91,w155,w177,w190],[0,51,56,57,5,7,6,3,21,14,19,2,28,22,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x15_ok : K true s38_T s38_t 5 s38_D5 s38_G6x15 = true := rfl
noncomputable def s38_G6x16 : List StP := [([w67,w91,w117,w155,w177],[47,49,6,16,5,7,8,3,2,14,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x16_ok : K true s38_T s38_t 5 s38_D5 s38_G6x16 = true := rfl
noncomputable def s38_G6x17 : List StP := [([w36,w81,w91,w117,w155,w177,w190],[46,0,56,50,14,5,6,48,7,44,9,2,1,45,8,13,3,33,4,11,12,31,25])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x17_ok : K true s38_T s38_t 5 s38_D5 s38_G6x17 = true := rfl
noncomputable def s38_G6x18 : List StP := [([w91,w117,w155,w177,w190,0xffff4444ffff4444],[0,47,57,50,3,8,2,19,11,5,6,13,25,48,44])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x18_ok : K true s38_T s38_t 5 s38_D5 s38_G6x18 = true := rfl
noncomputable def s38_G6x19 : List StP := [([w38,w91,w117,w155,w177,w190],[49,47,11,6,2,5,1,14,7,8,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x19_ok : K true s38_T s38_t 5 s38_D5 s38_G6x19 = true := rfl
noncomputable def s38_G6x20 : List StP := [([w91,w117,0xeeee0000eeee0000,w155,w177,w190],[51,52,7,1,5,72,9,19,4,26,11,6,8,48])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x20_ok : K true s38_T s38_t 5 s38_D5 s38_G6x20 = true := rfl
noncomputable def s38_G6x21 : List StP := [([w67,w91,w117,w155,w177,w190],[47,49,6,4,16,5,21,14,8,7]),([w35,w36,w91,w117,w155,w190],[0,51,47,7,8,4,5,6,16,68,13,48,44,14]),([w7,w91,w117,w155,w173,w177,w190],[2,4,1,6,5,65,8,48,16,14,19,9,31,7,23,41])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x21_ok : K true s38_T s38_t 5 s38_D5 s38_G6x21 = true := rfl
noncomputable def s38_G6x22 : List StP := [([w59,w91,w117,w155,w177,w190],[0,54,56,48,59,11,14,6,2,5,45,23]),([w36,w91,w110,w117,w155,w177,w190],[56,16,6,7,3,21,24,2,25,44,14,5,9,4,13,31])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x22_ok : K true s38_T s38_t 5 s38_D5 s38_G6x22 = true := rfl
noncomputable def s38_G6x23 : List StP := [([w85,w91,w117,w155,w177,w190,w197],[0,51,5,7,6,14,19,13,8,26,54,4,1]),([w36,w91,w155,w177,w190,w197],[56,57,2,6,8,5,14,19,28,51,1,7,22,3,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x23_ok : K true s38_T s38_t 5 s38_D5 s38_G6x23 = true := rfl
noncomputable def s38_G6x24 : List StP := [([w8,w36,w91,w117,w155,w177,w190],[64,4,2,1,21,5,24,8,25,16,14,6,48,13,31,7,42])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x24_ok : K true s38_T s38_t 5 s38_D5 s38_G6x24 = true := rfl
noncomputable def s38_G6x25 : List StP := [([w91,w117,w138,w155,w177,w190],[0,51,54,49,6,19,26,8,5,56,13]),([w91,w117,w118,w155,w177,w190],[0,51,49,54,6,3,5,7,8,57,13]),([w91,w117,w155,w173,w177,w190,w197],[2,4,6,5,16,14,19,30,13,1,70,69,7,25,67,40,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x25_ok : K true s38_T s38_t 5 s38_D5 s38_G6x25 = true := rfl
noncomputable def s38_G6x26 : List StP := [([w36,w72,w91,w117,w155,w177,w190],[0,51,5,7,8,6,3,1,13,46,14,2,47,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x26_ok : K true s38_T s38_t 5 s38_D5 s38_G6x26 = true := rfl
noncomputable def s38_G6x27 : List StP := [([w91,w117,w121,w155,w177,w190],[0,49,56,69,64,11,14,2,6,45,5,23]),([w91,w117,w119,w155,w177,w190],[49,69,68,9,2,6,5,16,4,13,57,21,45])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x27_ok : K true s38_T s38_t 5 s38_D5 s38_G6x27 = true := rfl
noncomputable def s38_G6x28 : List StP := [([0x3030f0f03030f0f0,w91,w117,w177,w190],[47,51,9,56,7,14,77,11,21,5,6,70,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x28_ok : K true s38_T s38_t 5 s38_D5 s38_G6x28 = true := rfl
noncomputable def s38_G6x29 : List StP := [([w81,w91,w117,w155,w177,w190,w197],[0,5,6,14,13,19,70,4,7,57,52,2,8,46,33,11,30,1,25,44,9]),([w84,w91,w117,w155,w177,w190,w197],[11,14,19,5,6,7,26,51,13,2,4,1,0,52,8]),([w91,w117,w155,w184,w190,w197],[0,51,47,65,4,7,5,8,28,2,6,14,13,12]),([w35,w91,w117,w155,w177,w190,w197],[0,47,65,4,5,13,2,6,70,57,11,1]),([w35,w91,w117,w121,w155,w190],[0,49,69,14,2,1,6,11,64,23,5,45,7,44]),([w35,w91,w117,w155,w190,w197],[0,51,47,7,4,8,5,13,2,65,6,48,44,28,1]),([w91,w117,w151,w177,w190],[0,61,70,79,5,2,13,3,78,7,28,14,6,8,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G6x29_ok : K true s38_T s38_t 5 s38_D5 s38_G6x29 = true := rfl
noncomputable def s38_D6 : BTree StP := (BN (BN (BN (BN (BN (BL s38_G6x0) (BN (BL s38_G6x7) (BL s38_G6x22))) (BN (BL s38_G6x3) (BN (BL s38_G6x10) (BL s38_G6x26)))) (BL [])) (BN (BN (BN (BN (BL s38_G6x1) (BL s38_G6x15)) (BL s38_G6x23)) (BN (BN (BL s38_G6x4) (BL s38_G6x18)) (BL []))) (BN (BL []) (BN (BL s38_G6x20) (BN (BL s38_G6x13) (BL s38_G6x28)))))) (BN (BN (BL s38_G6x11) (BN (BN (BL s38_G6x16) (BN (BL s38_G6x8) (BL s38_G6x24))) (BN (BN (BL s38_G6x5) (BL s38_G6x19)) (BN (BL s38_G6x12) (BL s38_G6x27))))) (BN (BL []) (BN (BN (BN (BL s38_G6x2) (BL s38_G6x17)) (BN (BL s38_G6x9) (BL s38_G6x25))) (BN (BN (BL s38_G6x6) (BL s38_G6x21)) (BN (BL s38_G6x14) (BL s38_G6x29)))))))
theorem s38_I6 : LevelNT true s38_T 6 s38_D6 := (LN (LN (LN (LN (LN (LL s38_B s38_W s38_I5 s38_G6x0_ok) (LN (LL s38_B s38_W s38_I5 s38_G6x7_ok) (LL s38_B s38_W s38_I5 s38_G6x22_ok))) (LN (LL s38_B s38_W s38_I5 s38_G6x3_ok) (LN (LL s38_B s38_W s38_I5 s38_G6x10_ok) (LL s38_B s38_W s38_I5 s38_G6x26_ok)))) levelEmpty) (LN (LN (LN (LN (LL s38_B s38_W s38_I5 s38_G6x1_ok) (LL s38_B s38_W s38_I5 s38_G6x15_ok)) (LL s38_B s38_W s38_I5 s38_G6x23_ok)) (LN (LN (LL s38_B s38_W s38_I5 s38_G6x4_ok) (LL s38_B s38_W s38_I5 s38_G6x18_ok)) levelEmpty)) (LN levelEmpty (LN (LL s38_B s38_W s38_I5 s38_G6x20_ok) (LN (LL s38_B s38_W s38_I5 s38_G6x13_ok) (LL s38_B s38_W s38_I5 s38_G6x28_ok)))))) (LN (LN (LL s38_B s38_W s38_I5 s38_G6x11_ok) (LN (LN (LL s38_B s38_W s38_I5 s38_G6x16_ok) (LN (LL s38_B s38_W s38_I5 s38_G6x8_ok) (LL s38_B s38_W s38_I5 s38_G6x24_ok))) (LN (LN (LL s38_B s38_W s38_I5 s38_G6x5_ok) (LL s38_B s38_W s38_I5 s38_G6x19_ok)) (LN (LL s38_B s38_W s38_I5 s38_G6x12_ok) (LL s38_B s38_W s38_I5 s38_G6x27_ok))))) (LN levelEmpty (LN (LN (LN (LL s38_B s38_W s38_I5 s38_G6x2_ok) (LL s38_B s38_W s38_I5 s38_G6x17_ok)) (LN (LL s38_B s38_W s38_I5 s38_G6x9_ok) (LL s38_B s38_W s38_I5 s38_G6x25_ok))) (LN (LN (LL s38_B s38_W s38_I5 s38_G6x6_ok) (LL s38_B s38_W s38_I5 s38_G6x21_ok)) (LN (LL s38_B s38_W s38_I5 s38_G6x14_ok) (LL s38_B s38_W s38_I5 s38_G6x29_ok)))))))
noncomputable def s38_G7x0 : List StP := [([w70,w91,w117,w155,w177,w190],[0,47,49,6,2,5,8,7,16,1,14,4,3,43,44,15,12]),([w91,w117,w141,w155,w177,w190],[0,51,52,7,9,53,49,4,3,19,8,5,45,15,6,11,43]),([w28,w91,w117,w155,w177,w190],[51,49,54,14,21,7,22,5,6,45,50,4,20]),([w45,w91,w117,w155,w177,w190],[0,47,50,13,5,55,7,49,6,8,19,3,4,44,20,2,16]),([w81,w91,w117,w155,w177,w190],[0,54,48,44,19,6,23,5,51,1,4,13,11]),([w53,w91,w117,w155,w177,w190],[0,51,52,44,48,24,21,25,6,7,4,11,14]),([w84,w91,w117,w155,w177,w190],[0,54,49,19,6,51,26,56,5,13,4,11,2,27,1,8]),([w91,w117,w155,w177,w190,w195],[0,51,52,49,7,58,1,5,8,11,19,6,27,2,44]),([w6,w91,w117,w155,w177,w190],[0,54,49,3,8,51,57,11,5,13,6,2,43,16,29,12,9,7]),([w54,w91,w117,w155,w177,w190],[0,51,52,7,14,49,59,5,8,4,1,6,11,43,29,19]),([w91,w109,w117,w155,w177,w190],[0,49,47,17,24,25,28,6,19,60,12,14,1,7,8]),([w91,w117,w155,w184,w190],[0,62,44,51,4,9,12,19,5,7,28,45,8,6,60,13]),([w35,w91,w117,w155,w177,w190],[0,49,60,44,4,23,6,2,5,13,45,1,14,11]),([w35,w91,w117,w155,w190],[0,60,49,2,51,11,7,3,8,44,14,6,5,23,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G7x0_ok : K true s38_T s38_t 6 s38_D6 s38_G7x0 = true := rfl
noncomputable def s38_G7x1 : List StP := [([w8,w91,w117,w155,w177,w190],[0,49,69,44,2,21,24,57,9,11,13,6,45,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G7x1_ok : K true s38_T s38_t 6 s38_D6 s38_G7x1 = true := rfl
noncomputable def s38_G7x2 : List StP := [([w7,w91,w117,w155,w177,w190],[0,47,51,4,5,67,9,57,8,14,66,1,44,48,19,2,31,23]),([w36,w91,w117,w155,w177,w190],[56,46,2,51,16,0,66,63,5,6,48,8,68,7,1,3,4,13,12,31])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G7x2_ok : K true s38_T s38_t 6 s38_D6 s38_G7x2 = true := rfl
noncomputable def s38_G7x3 : List StP := [([w91,w117,w155,w173,w177,w190],[0,49,69,44,19,6,56,16,9,13,4,5,45,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G7x3_ok : K true s38_T s38_t 6 s38_D6 s38_G7x3 = true := rfl
noncomputable def s38_G7x4 : List StP := [([w91,w111,w117,w155,w177,w190],[0,47,51,11,64,9,56,7,3,63,5,6,14,44,48,21,30,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G7x4_ok : K true s38_T s38_t 6 s38_D6 s38_G7x4 = true := rfl
noncomputable def s38_G7x5 : List StP := [([w91,w117,w155,w177,w190,w197],[0,66,51,4,7,65,14,8,57,2,13,5,19,46,63,48,28,30,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G7x5_ok : K true s38_T s38_t 6 s38_D6 s38_G7x5 = true := rfl
noncomputable def s38_D7 : BTree StP := (BN (BN (BN (BN (BL s38_G7x0) (BN (BL s38_G7x1) (BL s38_G7x3))) (BL [])) (BL [])) (BN (BL s38_G7x2) (BN (BL []) (BN (BL []) (BN (BL s38_G7x4) (BL s38_G7x5))))))
theorem s38_I7 : LevelNT true s38_T 7 s38_D7 := (LN (LN (LN (LN (LL s38_B s38_W s38_I6 s38_G7x0_ok) (LN (LL s38_B s38_W s38_I6 s38_G7x1_ok) (LL s38_B s38_W s38_I6 s38_G7x3_ok))) levelEmpty) levelEmpty) (LN (LL s38_B s38_W s38_I6 s38_G7x2_ok) (LN levelEmpty (LN levelEmpty (LN (LL s38_B s38_W s38_I6 s38_G7x4_ok) (LL s38_B s38_W s38_I6 s38_G7x5_ok))))))
noncomputable def s38_G8x0 : List StP := [([w91,w117,w155,w177,w190],[0,43,2,3,7,44,9,11,8,14,5,6,10,13,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_G8x0_ok : K true s38_T s38_t 7 s38_D7 s38_G8x0 = true := rfl
noncomputable def s38_D8 : BTree StP := (BL s38_G8x0)
theorem s38_I8 : LevelNT true s38_T 8 s38_D8 := (LL s38_B s38_W s38_I7 s38_G8x0_ok)
theorem s38_L : LowN true s38_R s38_T 9 := lowSearchT s38_B s38_I8 0 rfl
def s39_T : Nat := 0x03aa03aa03aa03aa
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0x0000000000000f0f,3,[0,3,1]) := phaseSlice (w := 0) (flip := false) s5_B s5_L rfl
theorem s39_L : LowN true s39_R s39_T 4 := lowProjected (k := 3) s39_B s39_slice (by decide)
def s40_T : Nat := 0xbffebffebffebffe
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_slice : SliceN true s40_R s40_T (0x0000000000005555,5,[1,2,3]) := phaseSlice (w := 0) (flip := false) s29_B s29_L rfl
theorem s40_L : LowN true s40_R s40_T 6 := lowProjected (k := 5) s40_B s40_slice (by decide)
def stop_T : Nat := 0xd454ccccdafacaaa
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,9,13),(3,5,13),(4,4,20),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000,9,[1,2,3,5,0]),(0xff00ff00ff00ff00,9,[1,2,4,5,0]),(0x00000000ffffffff,7,[1,4,0,2,3]),(0x00ff00ff00ff00ff,7,[1,2,4,0,5]),(0xffffffff00000000,7,[1,2,3,4,0]),(0xff000000ff000000,7,[1,2,5,0]),(0xff00ff0000000000,6,[1,2,4,0]),(0xcccc0000cccc0000,6,[2,3,0,5]),(0x00f000f000f000f0,6,[1,4,0,5]),(0x00cc00cc00cc00cc,6,[2,0,5,4]),(0xc0c0c0c0c0c0c0c0,6,[3,0,4,5]),(0xffff000000000000,5,[1,2,3,0]),(0x3333000033330000,5,[2,3,5,0]),(0x000f000f000f000f,5,[1,0,4,5]),(0x0f000f000f000f00,5,[1,0,4,5]),(0x00000000f0f0f0f0,5,[1,4,0,3]),(0x3300330033003300,5,[4,2,5,0]),(0xcc00cc00cc00cc00,5,[2,0,5,4]),(0x0000000033333333,5,[4,0,2,3]),(0x00c000c000c000c0,5,[0,4,5]),(0xf0f0f0f000000000,4,[1,3,4,0]),(0x0000f0f00000f0f0,4,[1,0,3,5]),(0x0033003300330033,4,[2,4,0,5]),(0x000000000000ffff,4,[1,0,2,3]),(0x0000ff000000ff00,4,[1,0,2,5]),(0x5500550055005500,4,[1,2,4,5]),(0xaa00aa00aa00aa00,4,[5,4,2,1]),(0x3030303030303030,4,[4,3,5,0]),(0xaaaa0000aaaa0000,4,[5,2,3,1]),(0xa0a0a0a0a0a0a0a0,4,[5,4,3,1]),(0x00ff00ff00000000,4,[1,2,4,0]),(0xff00000000000000,4,[1,2,0]),(0x0000000033330000,4,[0,2,3]),(0x0000000033003300,4,[4,0,2]),(0x000f0000000f0000,4,[1,0,5]),(0x3300000033000000,4,[2,5,0]),(0x000c000c000c000c,4,[0,5,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 16) (flip := false) s27_B s27_L rfl,phaseSlice (w := 8) (flip := false) s38_B s38_L rfl,phaseSlice (w := 0) (flip := false) s11_B s11_L rfl,phaseSlice (w := 0) (flip := false) s33_B s33_L rfl,phaseSlice (w := 32) (flip := false) s17_B s17_L rfl,phaseSlice (w := 24) (flip := false) s24_B s24_L rfl,phaseSlice (w := 40) (flip := false) s15_B s15_L rfl,phaseSlice (w := 18) (flip := false) s26_B s26_L rfl,phaseSlice (w := 4) (flip := false) s30_B s30_L rfl,phaseSlice (w := 2) (flip := false) s32_B s32_L rfl,phaseSlice (w := 6) (flip := false) s40_B s40_L rfl,phaseSlice (w := 48) (flip := false) s13_B s13_L rfl,phaseSlice (w := 16) (flip := false) s25_B s25_L rfl,phaseSlice (w := 0) (flip := false) s28_B s28_L rfl,phaseSlice (w := 8) (flip := false) s28_B s28_L rfl,phaseSlice (w := 4) (flip := false) s6_B s6_L rfl,phaseSlice (w := 8) (flip := false) s36_B s36_L rfl,phaseSlice (w := 10) (flip := false) s37_B s37_L rfl,phaseSlice (w := 0) (flip := false) s10_B s10_L rfl,phaseSlice (w := 6) (flip := false) s29_B s29_L rfl,phaseSlice (w := 36) (flip := false) s16_B s16_L rfl,phaseSlice (w := 4) (flip := false) s18_B s18_L rfl,phaseSlice (w := 0) (flip := false) s31_B s31_L rfl,phaseSlice (w := 0) (flip := false) s7_B s7_L rfl,phaseSlice (w := 8) (flip := false) s18_B s18_L rfl,phaseSlice (w := 8) (flip := false) s34_B s34_L rfl,phaseSlice (w := 9) (flip := true) s35_B s35_L rfl,phaseSlice (w := 4) (flip := false) s39_B s39_L rfl,phaseSlice (w := 17) (flip := true) s19_B s19_L rfl,phaseSlice (w := 5) (flip := true) s35_B s35_L rfl,phaseSlice (w := 32) (flip := false) s14_B s14_L rfl,phaseSlice (w := 56) (flip := false) s12_B s12_L rfl,phaseSlice (w := 16) (flip := false) s8_B s8_L rfl,phaseSlice (w := 8) (flip := false) s3_B s3_L rfl,phaseSlice (w := 16) (flip := false) s3_B s3_L rfl,phaseSlice (w := 24) (flip := false) s22_B s22_L rfl,phaseSlice (w := 2) (flip := false) s8_B s8_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,2),(3,5,3)]))) (RN (RL (10,[(1,1,3)])) (RL (1,[(1,4,1),(2,4,1)])))) (RN (RN (RL (1,[(3,4,3)])) (RL (0,[(2,4,1),(3,5,2),(2,4,3)]))) (RN (RL (0,[(3,4,1),(2,0,3)])) (RL (27,[(1,1,2)]))))) (RN (RN (RN (RL (36,[])) (RL (10,[(2,1,3),(3,4,2)]))) (RN (RL (20,[])) (RL (0,[(3,4,1),(0,0,3),(1,5,6),(0,1,2)])))) (RN (RN (RL (4,[(0,4,1)])) (RL (0,[(1,4,3),(0,1,2),(3,6,3)]))) (RL (0,[(2,0,1),(1,5,4)]))))) (RN (RN (RN (RN (RL (0,[(0,4,0)])) (RL (0,[(1,1,3),(0,2,5)]))) (RN (RL (23,[])) (RL (0,[(0,1,2),(1,5,3),(0,0,6)])))) (RN (RN (RL (1,[(0,1,3)])) (RL (22,[]))) (RL (2,[(3,2,1)])))) (RN (RN (RN (RL (0,[(2,4,1)])) (RL (0,[(1,4,1),(2,4,3),(0,1,2)]))) (RN (RL (0,[(2,4,1),(1,4,3)])) (RL (0,[(0,1,2),(2,4,5),(1,5,3),(0,4,7)])))) (RN (RN (RL (0,[(0,4,0),(0,1,2)])) (RL (9,[(3,1,2)]))) (RL (0,[(2,0,3),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(2,0,4)])) (RL (1,[(0,1,3),(2,4,5)]))) (RN (RL (28,[])) (RL (8,[(0,2,3)])))) (RN (RN (RL (1,[(0,0,3)])) (RL (0,[(3,4,1),(2,4,3),(0,1,2)]))) (RL (4,[(0,0,1)])))) (RN (RN (RN (RL (1,[(0,4,1)])) (RL (6,[(3,3,0)]))) (RN (RL (0,[(1,4,1),(0,1,2)])) (RL (0,[(2,4,3),(3,4,3),(0,1,2),(1,6,7)])))) (RN (RN (RL (7,[(1,2,3)])) (RL (0,[(2,4,3),(3,4,3),(0,1,2)]))) (RL (1,[(0,0,3),(1,4,5)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(3,1,3),(3,5,4)]))) (RN (RL (0,[(0,4,1),(3,4,3)])) (RL (0,[(0,1,2),(3,5,3),(3,6,4)])))) (RN (RN (RL (25,[])) (RL (32,[(0,1,2)]))) (RL (0,[(2,4,3),(0,1,2)])))) (RN (RN (RN (RL (6,[])) (RL (8,[(1,1,3)]))) (RN (RL (1,[(3,4,1),(0,4,3)])) (RL (19,[(0,0,2)])))) (RN (RN (RL (29,[])) (RL (1,[(0,0,3),(2,4,5),(3,6,2)]))) (RL (1,[(1,4,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,1,3),(1,4,5)]))) (RN (RL (10,[(3,1,3)])) (RL (0,[(0,1,2),(2,4,5),(1,5,3)])))) (RN (RN (RL (0,[(2,0,1)])) (RL (23,[(0,2,3)]))) (RL (0,[(0,4,3),(1,4,3)])))) (RN (RN (RN (RL (0,[(0,4,1)])) (RL (9,[(0,1,2),(1,1,2)]))) (RN (RL (0,[(1,4,1),(2,4,3)])) (RL (0,[(0,4,3),(1,4,3),(3,5,6),(0,1,2)])))) (RN (RN (RL (0,[(0,4,0),(3,4,1)])) (RL (9,[(2,1,2),(3,4,3)]))) (RL (0,[(2,0,1),(3,5,2)]))))) (RN (RN (RN (RN (RL (18,[])) (RL (0,[(2,1,3),(3,5,4)]))) (RN (RL (0,[(0,4,1),(1,4,3)])) (RL (8,[(3,2,3)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (0,[(0,4,3),(1,4,3),(0,1,2)]))) (RL (0,[(2,4,3),(3,4,3)])))) (RN (RN (RN (RL (0,[(0,4,3)])) (RL (27,[]))) (RN (RL (3,[(0,3,4)])) (RL (6,[(3,0,1)])))) (RN (RN (RL (7,[(0,2,3)])) (RL (0,[(3,4,3),(0,1,2),(1,6,3)]))) (RL (0,[(2,0,3),(0,1,2)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,3),(3,4,5)]))) (RN (RL (0,[(3,4,0),(0,1,2)])) (RL (0,[(0,1,2),(1,5,3),(3,4,6)])))) (RN (RN (RL (0,[(0,1,2)])) (RL (0,[(3,4,1),(0,0,3),(0,1,2)]))) (RL (0,[(1,4,3),(0,1,2)])))) (RN (RN (RN (RL (0,[(1,4,1)])) (RL (8,[(1,2,3)]))) (RN (RL (0,[(2,4,1),(3,5,2)])) (RL (0,[(2,0,3),(1,5,4),(0,1,2),(2,6,7)])))) (RN (RN (RL (32,[])) (RL (0,[(2,4,3),(0,1,2),(1,5,6)]))) (RL (1,[(0,0,3),(2,4,5)]))))) (RN (RN (RN (RN (RL (1,[(3,4,0)])) (RL (35,[]))) (RN (RL (0,[(0,4,1),(0,0,3)])) (RL (8,[(2,1,3)])))) (RN (RN (RL (34,[])) (RL (0,[(0,4,3),(0,1,2),(1,6,3)]))) (RL (0,[(3,4,3),(3,5,2)])))) (RN (RN (RN (RL (0,[(2,4,3)])) (RL (24,[]))) (RN (RL (6,[(3,3,1)])) (RL (6,[(2,0,1)])))) (RN (RN (RL (10,[(2,1,3)])) (RL (0,[(2,0,3),(1,5,4),(0,1,2)]))) (RL (0,[(0,1,2),(2,4,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,1,3),(1,4,5)]))) (RN (RL (7,[(3,2,3)])) (RL (0,[(0,1,2),(1,4,5),(2,4,5)])))) (RN (RN (RL (0,[(0,0,1)])) (RL (36,[(0,2,1)]))) (RN (RL (0,[(3,4,1),(0,1,2)])) (RL (19,[(2,0,2)]))))) (RN (RN (RN (RL (0,[(2,1,4)])) (RL (4,[(2,4,0)]))) (RN (RL (21,[])) (RL (34,[(0,0,2)])))) (RN (RN (RL (4,[(0,4,0)])) (RL (0,[(1,4,3),(0,1,2),(3,6,5)]))) (RL (0,[(2,0,1),(3,5,4)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,1,3),(1,5,4)]))) (RN (RL (0,[(0,4,1),(0,4,3)])) (RL (0,[(0,1,2),(1,5,3),(3,5,3)])))) (RN (RN (RL (0,[(1,1,3)])) (RL (0,[(0,4,3),(1,4,3),(3,5,6)]))) (RL (11,[])))) (RN (RN (RN (RL (1,[(3,4,1)])) (RL (0,[(1,4,1),(2,4,3),(0,5,2)]))) (RN (RL (0,[(2,4,1),(2,4,3)])) (RL (0,[(0,1,2),(2,4,5),(1,5,3),(3,4,7)])))) (RN (RN (RL (4,[(1,4,0)])) (RL (0,[(3,4,3),(0,1,2),(1,5,6)]))) (RL (0,[(2,0,3),(3,5,4)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,1,3),(0,4,5)]))) (RN (RL (4,[(3,4,0)])) (RL (0,[(0,1,2),(1,5,3),(0,4,6)])))) (RN (RN (RL (0,[(2,0,3)])) (RL (0,[(3,4,1),(0,0,3),(1,5,6)]))) (RL (4,[(3,0,1)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(0,4,1),(1,4,1),(3,5,6)]))) (RN (RL (0,[(1,4,1),(0,5,2)])) (RL (0,[(3,4,3),(0,1,2),(1,5,6),(1,6,3)])))) (RN (RN (RL (30,[])) (RL (0,[(2,4,3),(0,0,3),(0,1,2)]))) (RL (0,[(0,0,3),(2,4,5)]))))) (RN (RN (RN (RN (RL (1,[(0,4,0)])) (RL (0,[(3,1,3),(3,5,2)]))) (RN (RL (3,[(3,3,4)])) (RL (15,[(3,2,1)])))) (RN (RN (RL (26,[])) (RL (0,[(0,4,3),(0,1,2),(1,5,6)]))) (RL (9,[(2,1,2)])))) (RN (RN (RN (RL (0,[(1,4,3)])) (RL (0,[(1,1,4),(0,3,4)]))) (RN (RL (0,[(3,4,1),(2,4,3)])) (RL (0,[(0,1,2),(1,5,3),(0,4,6),(0,0,6)])))) (RN (RN (RL (7,[(2,2,3)])) (RL (0,[(0,0,3),(2,4,5),(0,1,2)]))) (RL (1,[(2,4,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,1,3),(2,4,5)]))) (RN (RL (0,[(3,4,0),(0,4,1)])) (RL (1,[(2,4,1),(1,1,3)])))) (RN (RN (RL (0,[(0,0,3)])) (RL (0,[(3,4,1),(0,4,3),(0,1,2)]))) (RL (0,[(0,4,3),(0,1,2)])))) (RN (RN (RN (RL (14,[])) (RL (28,[(0,1,2)]))) (RN (RL (6,[(1,3,1)])) (RL (15,[(0,0,3)])))) (RN (RN (RL (4,[(3,4,1)])) (RL (31,[]))) (RL (0,[(0,0,3),(1,4,5)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,1,3),(1,5,4)]))) (RN (RL (0,[(0,4,1),(2,4,3)])) (RL (0,[(0,1,2),(3,5,3),(1,6,4)])))) (RN (RN (RL (0,[(3,1,3)])) (RL (9,[(0,1,2)]))) (RL (0,[(2,4,3),(0,0,3)])))) (RN (RN (RN (RL (1,[(0,4,3)])) (RL (5,[(1,3,1)]))) (RN (RL (0,[(3,4,1),(0,4,3)])) (RL (0,[(0,1,2),(1,5,3),(3,5,3),(3,7,4)])))) (RN (RN (RL (10,[(0,1,3)])) (RL (0,[(0,0,3),(1,4,5),(0,1,2)]))) (RL (0,[(0,1,2),(1,4,5)])))))) (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(1,1,3),(0,0,5)]))) (RN (RL (0,[(0,4,1),(1,4,1)])) (RL (19,[])))) (RN (RN (RL (0,[(0,1,3)])) (RL (0,[(3,4,1),(2,0,3),(0,1,2)]))) (RL (9,[(1,1,2)])))) (RN (RN (RN (RL (15,[])) (RL (8,[(2,2,3)]))) (RN (RL (0,[(2,4,1),(3,4,1)])) (RL (0,[(0,1,2),(2,4,5),(1,5,3),(0,0,7)])))) (RN (RN (RL (33,[])) (RL (0,[(2,4,3),(0,1,2),(3,6,3)]))) (RL (0,[(0,0,3),(0,1,2)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (0,[(0,4,0),(3,4,1),(0,1,2)]))) (RN (RL (0,[(0,4,1),(2,0,3)])) (RL (6,[(3,3,1),(2,3,1)])))) (RN (RN (RL (0,[(0,4,0),(0,4,1)])) (RL (6,[(2,3,1)]))) (RL (0,[(3,4,3),(0,1,2)])))) (RN (RN (RN (RL (0,[(3,4,3)])) (RL (0,[(2,4,1),(3,5,2),(1,4,3)]))) (RN (RL (0,[(3,4,1),(0,0,3)])) (RL (0,[(0,1,2),(2,4,5),(1,5,3),(0,4,7),(0,0,7)])))) (RN (RN (RL (17,[])) (RL (0,[(2,0,3),(3,5,4),(0,1,2)]))) (RL (0,[(0,1,2),(1,5,3)])))))))))
def stop_t : Tabs := (226,89,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (14,12)) (RL (50,48))) (RL (52,36))) (RN (RN (RL (38,6)) (RL (43,59))) (RL (54,55)))) (RN (RN (RN (RL (5,13)) (RL (7,2))) (RL (28,12))) (RN (RN (RL (3,0)) (RL (14,32))) (RL (1,32))))) (RN (RN (RN (RN (RL (14,10)) (RL (39,36))) (RL (14,8))) (RN (RN (RL (19,51)) (RL (47,13))) (RL (35,32)))) (RN (RN (RN (RL (1,33)) (RL (9,8))) (RL (34,33))) (RN (RL (1,4)) (RL (17,49)))))) (RN (RN (RN (RN (RN (RL (15,13)) (RL (1,16))) (RL (42,40))) (RN (RN (RL (63,55)) (RL (28,61))) (RL (42,10)))) (RN (RN (RN (RL (35,51)) (RL (5,12))) (RL (38,2))) (RN (RL (39,55)) (RL (50,55))))) (RN (RN (RN (RN (RL (5,4)) (RL (25,29))) (RL (34,0))) (RN (RN (RL (52,53)) (RL (31,51))) (RL (31,29)))) (RN (RN (RN (RL (34,32)) (RL (20,6))) (RL (7,6))) (RN (RL (60,29)) (RL (20,53))))))) (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (38,37))) (RL (11,13))) (RN (RN (RL (52,48)) (RL (20,0))) (RL (58,59)))) (RN (RN (RN (RL (20,4)) (RL (19,18))) (RL (34,6))) (RN (RL (22,6)) (RL (9,41))))) (RN (RN (RN (RN (RL (9,13)) (RL (39,37))) (RL (3,33))) (RN (RN (RL (1,2)) (RL (60,44))) (RL (22,18)))) (RN (RN (RN (RL (50,51)) (RL (52,61))) (RL (60,61))) (RN (RL (5,0)) (RL (39,6)))))) (RN (RN (RN (RN (RN (RL (3,2)) (RL (63,61))) (RL (38,36))) (RN (RN (RL (63,59)) (RL (60,53))) (RL (31,13)))) (RN (RN (RN (RL (34,2)) (RL (15,6))) (RL (23,55))) (RN (RL (5,37)) (RL (50,18))))) (RN (RN (RN (RN (RL (14,6)) (RL (21,29))) (RL (28,29))) (RN (RN (RL (35,33)) (RL (15,2))) (RL (52,49)))) (RN (RN (RN (RL (20,16)) (RL (22,4))) (RL (11,10))) (RN (RL (35,2)) (RL (60,48)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([0x5cdc000050500000,w91,w115,w204],[2,14,11,10,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_G3x1 : List StP := [([w19,w115,w127,w199],[1,14,2,11,10,15]),([w19,w115,w127,w204],[14,2,11,10,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G3x1_ok : K true stop_T stop_t 2 stop_D2 stop_G3x1 = true := rfl
noncomputable def stop_D3 : BTree StP := (BN (BL []) (BN (BL []) (BN (BL stop_G3x0) (BL stop_G3x1))))
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LN levelEmpty (LN levelEmpty (LN (LL stop_B stop_W stop_I2 stop_G3x0_ok) (LL stop_B stop_W stop_I2 stop_G3x1_ok))))
noncomputable def stop_G4x0 : List StP := [([w48,w62,w91,w117,w204],[11,10,7,3,1,6,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w19,w115,w131,w155,w199],[1,14,7,11,10,15,13,18,16]),([w19,w115,w131,w155,w204],[14,7,11,10,18,16,1,15,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_G4x2 : List StP := [([w91,0xbaba0000bafa0000,w115,w142,w204],[2,11,10,19,31,3,15,41,12,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x2_ok : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
noncomputable def stop_G4x3 : List StP := [([w78,w90,w115,w155,w190],[2,19,9,14,3,11,10,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x3_ok : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
noncomputable def stop_G4x4 : List StP := [([w19,w115,w129,w190,w199],[1,14,2,3,11,10,36,0,16,18]),([w19,w115,w129,w190,w204],[0,14,2,11,10,16,18,3,8]),([0x5cdc5cdc50505050,w91,w115,w190,w204],[0,2,14,10,16,11,18,3,1,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x4_ok : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
noncomputable def stop_G4x5 : List StP := [([0x5ddd000055550000,w91,w115,w155,w204],[2,11,10,14,3,7,9,15,13,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x5_ok : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
noncomputable def stop_G4x6 : List StP := [([w19,w48,w87,w115,w190],[3,11,10,24,2,19,1,7,46]),([w19,w48,w90,w115,w190],[3,11,10,1,2,19,7,31]),([w18,w19,w48,w115,w190],[1,11,10,24,315,7]),([w19,w49,w90,w115,w190],[2,3,11,10,1,19,7,28]),([w19,w33,w90,w115,w190],[2,13,11,10,19,7,28,1,24,5]),([w24,w90,w115,w155,w190],[2,19,1,13,11,10,28,3,16,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x6_ok : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
noncomputable def stop_G4x7 : List StP := [([w91,w115,w127,w142,w199],[0,1,2,11,6,10,19,14,15]),([w91,w115,w127,w142,w204],[0,2,11,10,19,14,1,15,12,41,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G4x7_ok : K true stop_T stop_t 3 stop_D3 stop_G4x7 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BN (BN (BN (BN (BL []) (BN (BL stop_G4x3) (BL stop_G4x6))) (BL stop_G4x4)) (BL [])) (BL stop_G4x2)) (BN (BN (BL stop_G4x5) (BN (BL stop_G4x1) (BL stop_G4x7))) (BL stop_G4x0)))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LN (LN levelEmpty (LN (LL stop_B stop_W stop_I3 stop_G4x3_ok) (LL stop_B stop_W stop_I3 stop_G4x6_ok))) (LL stop_B stop_W stop_I3 stop_G4x4_ok)) levelEmpty) (LL stop_B stop_W stop_I3 stop_G4x2_ok)) (LN (LN (LL stop_B stop_W stop_I3 stop_G4x5_ok) (LN (LL stop_B stop_W stop_I3 stop_G4x1_ok) (LL stop_B stop_W stop_I3 stop_G4x7_ok))) (LL stop_B stop_W stop_I3 stop_G4x0_ok)))
noncomputable def stop_G5x0 : List StP := [([w19,w48,w55,w117,w190,w204],[1,11,10,8,13,15,16,18,33,7,14,4,2,12]),([w19,w48,w56,w117,w190,w204],[1,11,10,16,18,4,3,19,33,7,14,2,8,13,21]),([w91,w117,w155,w159,w160,w190],[1,16,31,32,11,33,24,18,8]),([w18,w90,w91,w115,w155,w190],[1,16,10,11,24,143,19,118,9,6,7,2])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w48,w91,w117,w130,w142,w199],[7,3,1,11,10,6,8,12,17,13,19]),([w91,w117,w124,w130,w142,w199],[1,2,16,11,6,10,19,13,17,3,7,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w91,w117,w142,w166,w201],[136,170,1,55,5,12,19,21,2,4,18,11,6,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w19,w48,w117,w163,w190,w199],[1,8,11,10,17,105,15,4,12,7,2,19]),([w19,w48,w117,w143,w190,w199],[1,8,11,41,17,15,14,6,16,23,5,12,13]),([w48,w76,w91,w117,w190,w204],[113,3,1,11,10,6,8,19,0]),([w57,w91,w117,0xdd00dd00ee00ee00,w155,w190],[12,9,6,15,10,16,8,13,3,11,21,19]),([w91,w117,w142,w155,w160,w190],[1,32,31,11,41,15,13,17,6,8]),([0x055505550aaa0aaa,w91,w117,w142,w155,w190],[1,31,11,32,15,12,10,17,21,9,8,19,5]),([w27,w91,w117,w155,w163,w190],[12,19,1,15,3,16,31,57,11,10,8,5]),([w91,w117,w143,w155,w159,w190],[1,32,31,13,9,11,12,33,15,28,21]),([w90,w91,w117,w155,w159,w190],[1,19,11,10,24,12,13,28,2,7,31]),([w91,w117,w142,w155,0xf555f5550aaa0aaa,w190],[1,40,13,32,11,15,41,17,8,5,9,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w48,w62,w91,w117,w142,w199],[11,10,7,3,1,6,8,12,17,19,13,0]),([w62,w91,w117,w155,w204],[0,295,143,65,3,60,14,9,11,16,2,10,252,54])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w75,w91,w142,w166,w199],[136,1,13,55,6,12,41,11,40,19,4,15,23,21,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w91,w117,w142,w165,w199],[252,170,46,68,19,4,10,15,5,6,11,41]),([w48,w91,w117,w142,w165,w199],[7,3,1,6,8,11,10,12,17,13,19]),([w91,w115,w131,w142,w155,w199],[0,1,2,11,13,10,15,9,7,14,19,6,18,16]),([w91,w115,w131,w142,w155,w204],[0,2,11,10,1,15,13,19,7,14,12,41,20,9,18,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w19,w48,w117,w159,w190,w199],[1,11,13,24,33,16,18,7,4,6,10,32,8,105]),([w48,w91,w117,w159,w190,w204],[3,11,10,19,13,1,16,18,2,7,105,32,24,21,33,6]),([w19,w48,w117,w158,w190,w204],[1,11,10,8,13,15,16,18,33,7,4,2,14,12]),([w19,w48,w117,w159,w190,w204],[1,11,10,24,13,16,18,33,7,4,14,32,21,8]),([w18,w20,w91,w117,w155,w190],[1,11,10,8,4,31,21,28,12,15,19,32,9]),([w18,w19,w91,w115,w155,w190],[0,1,11,10,24,16,143,13,28,6,145,31]),([w19,w90,w115,w155,w190],[0,310,313,24,265,11,10,13,19,16,2,1]),([w23,w90,w91,w115,w155,w190],[9,19,102,2,0,12,16,118,10,11,14,6,3,1,7,5]),([w26,w62,w91,w117,w155,0xfffff000f555f000],[252,14,65,16,12,7,60,17,1,10,9,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w19,w48,w116,w142,w190,w199],[297,1,10,11,8,2,16,15,7,4,6,41]),([w91,w115,w129,w142,w190,w199],[0,14,6,2,19,11,10,16,1,36,18,3]),([w91,w115,w129,w142,w190,w204],[1,14,2,19,0,3,36,11,10,17,16,64,18,41,6]),([w23,w48,w91,w115,w190,w204],[0,106,10,11,2,14,16,7,1,18]),([w19,w115,w140,w155,w190,w199],[3,14,9,2,1,16,24,11,10,40,106,13,46,18]),([w19,w56,w90,w117,w155,w190],[3,33,11,15,2,19,12,8,13,28,57,31]),([w19,w115,w140,w155,w190,w204],[3,14,24,2,19,10,11,9,13,1,21,16,31,106,18]),([w24,w91,w115,w155,w190,w199],[40,9,3,10,11,14,24,16,19,18,97]),([w24,w91,w115,w155,w190,w204],[0,31,19,16,10,11,106,14,13,1,24,8,18])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w91,w117,w126,w128,w142,w199],[1,2,6,14,19,17,13,3,11,10,8,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w26,w48,w91,w117,w142,w187],[11,41,3,12,6,8,1,13,17,19,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_G5x11 : List StP := [([w61,w91,w117,w177,0xffff00005a5a0000,w199],[5,6,9,8,10,16,13,12,1,3,11,19]),([0xaaaaaaaa0000aaaa,w91,w117,w142,w166,w199],[2,1,3,5,6,10,11,12,13,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x11_ok : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
noncomputable def stop_G5x12 : List StP := [([w26,w48,w62,w91,w117,w142],[0,11,41,3,12,6,8,1,13,17,7])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x12_ok : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
noncomputable def stop_G5x13 : List StP := [([w64,w91,w117,w142,w187,w199],[2,15,16,8,11,10,19,1,17,13,7,4]),([w48,w117,w142,w164,w187,w199],[3,46,11,13,16,10,15,6,19,12,1,8]),([w19,w48,w117,w142,w187,w199],[297,1,10,11,8,4,16,15,7,2,6,41])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x13_ok : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
noncomputable def stop_G5x14 : List StP := [([w19,w48,w87,w117,w190,w204],[7,2,19,46,3,1,11,10,12,8,24,13,0]),([w19,w48,w90,w117,w190,w204],[7,2,19,31,3,1,11,10,12,8,13,0]),([w18,w19,w48,w117,w190,w204],[0,1,10,11,24,8,241,12,13,7,6,2]),([w19,w48,w117,w142,w189,w199],[297,1,10,11,8,4,16,15,7,2,6,41]),([w19,w90,w117,w155,w159,w190],[13,11,33,3,31,24,2,7,12,8,19,1]),([w19,w49,w90,w117,w190,w204],[2,7,19,31,3,1,11,10,12,8,13,0]),([w18,w49,w91,w117,w190,w204],[1,10,11,24,6,8,2,7,111,14,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x14_ok : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
noncomputable def stop_G5x15 : List StP := [([w61,w91,w117,w177,w186,w199],[5,6,9,8,10,16,13,12,1,3,11,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x15_ok : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
noncomputable def stop_G5x16 : List StP := [([w48,w87,w91,w115,w142,w190],[170,3,1,6,118,16,11,10,24,19,2,0]),([w48,w90,w91,w115,w142,w190],[0,3,11,41,19,1,145,7,16,118,14,13,6,2,12]),([w19,w87,w91,w115,w155,w190],[0,24,11,10,1,16,9,118,13,2,46,28,31]),([w19,w90,w91,w115,w155,w190],[0,310,11,24,10,16,19,13,1,118,31]),([w49,w90,w91,w115,w142,w190],[0,3,11,41,19,1,2,7,28,16,118,14,13,6,12]),([w90,w115,w140,w142,w155,w190],[0,11,41,13,3,19,24,2,28,7,14,23,9,1,20]),([w29,w90,w115,w142,w155,w190],[2,13,14,3,75,19,7,67,10,9,28,12,1,11,20,41]),([w33,w90,w91,w115,w142,w190],[0,11,41,19,13,2,16,24,12,28,7,1,118,14,9,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x16_ok : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
noncomputable def stop_G5x17 : List StP := [([w19,w48,w91,w115,w190,w199],[0,1,297,10,11,3,289,6,13,19,16]),([w19,w48,w91,w115,w190,w204],[0,10,11,1,24,13,289,297,6,16]),([w19,w48,w115,w190,w199],[0,299,297,1,2,10,11,289,24,14,16,13]),([w19,w48,w115,w190,w204],[0,299,297,1,2,10,289,11,24,14,16,13]),([w19,w29,w115,w155,w190,w199],[0,14,9,16,10,13,11,40,1,15,3,106,46,18]),([w19,w33,w91,w115,w190,w199],[106,10,11,9,40,19,46,16,1,18,24,5]),([w19,w29,w115,w155,w190,w204],[0,14,10,16,11,31,106,1,13,53,19,9,3,15,8,18]),([w19,w33,w91,w115,w190,w204],[0,10,11,106,31,314,19,13,16,9,1,18,24,15]),([w91,w115,w155,0xf222f222faaafaaa,w190,w204],[14,10,16,19,11,31,102,9,1,75,15,12,20,6,41]),([w78,w91,w115,w155,w190,w204],[2,1,3,16,19,20,10,0,102,49,14,11,9,15,8,6]),([w91,0xbababababafabafa,w115,w142,w190,w204],[0,10,7,16,3,31,15,41,18,2,19,64,11,12,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x17_ok : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
noncomputable def stop_G5x18 : List StP := [([w91,w117,w126,w142,w199],[251,171,19,2,14,1,10,5,13,12,15,3,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G5x18_ok : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x7) (BL stop_G5x16))) (BN (BN (BL stop_G5x3) (BL stop_G5x14)) (BN (BL stop_G5x8) (BL stop_G5x17)))) (BL [])) (BN (BN (BL stop_G5x2) (BL stop_G5x5)) (BL []))) (BN (BN (BN (BL stop_G5x1) (BN (BL stop_G5x4) (BL stop_G5x18))) (BL stop_G5x10)) (BN (BN (BL stop_G5x12) (BL stop_G5x9)) (BN (BL stop_G5x13) (BN (BN (BL stop_G5x6) (BL stop_G5x15)) (BL stop_G5x11))))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x7_ok) (LL stop_B stop_W stop_I4 stop_G5x16_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LL stop_B stop_W stop_I4 stop_G5x14_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x8_ok) (LL stop_B stop_W stop_I4 stop_G5x17_ok)))) levelEmpty) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LL stop_B stop_W stop_I4 stop_G5x5_ok)) levelEmpty)) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x1_ok) (LN (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LL stop_B stop_W stop_I4 stop_G5x18_ok))) (LL stop_B stop_W stop_I4 stop_G5x10_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x12_ok) (LL stop_B stop_W stop_I4 stop_G5x9_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x13_ok) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x6_ok) (LL stop_B stop_W stop_I4 stop_G5x15_ok)) (LL stop_B stop_W stop_I4 stop_G5x11_ok))))))
noncomputable def stop_G6x0 : List StP := [([w64,w91,w117,w142,w190,w199,w203],[15,16,8,11,10,19,1,18,14,23,31,13,2,12]),([w48,w70,w117,w142,w190,w199,w203],[6,11,10,15,1,13,8,19,18,16,21,49,3,4,12]),([w61,w91,w117,w177,w190,w199,0xffffffff5a5a5a5a],[0,27,1,8,30,10,9,3,13,29,17,19,18,42,5,136,12]),([w19,w48,w117,w142,w190,w199,w203],[297,1,10,16,8,24,11,23,6,57,13,2,41,12]),([w48,w55,w91,w117,w142,w190,w204],[0,1,11,16,19,10,118,15,2,33,13,7,3,14,105,12,32,21,41,6]),([w19,w48,w117,w142,w190,w199,w200],[297,1,10,16,8,24,11,23,19,57,13,2,41,12]),([w48,w56,w91,w117,w142,w190,w204],[0,1,11,41,16,118,3,19,13,2,21,7,14,105,12,32,15,6]),([w26,w48,w91,w96,w117,w142,w190],[15,11,41,1,18,8,6,16,14,13,57,12,19,23,2,3]),([w19,w55,w91,w117,w155,w190,w204],[143,1,19,24,16,118,10,11,8,13,15,18,33,12,40,0]),([w19,w56,w91,w117,w155,w190,w204],[0,292,24,11,10,1,13,16,143,118,33,9,18,8,76,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w1,w64,w91,w117,w142,w190,w199],[0,16,1,8,10,11,19,113,9,17,14,2,95,97,136,13,12,23,32,15]),([w1,w48,w70,w117,w142,w190,w199],[7,2,95,6,8,67,10,13,49,15,1,11,12,17,3,19,14,32]),([w1,w45,w48,w117,w142,w190,w199],[4,7,2,3,24,6,8,67,10,13,14,54,16,1,26,32,12,11,17,19]),([w91,w117,w142,w166,w199,w203],[237,154,170,240,41,1,5,11,113,12]),([w91,w117,w142,w167,w190,w199],[0,170,152,113,6,2,10,46,3,16,135,41,8,15,19,55,145,171]),([w48,w91,w117,w142,w167,w190,w199],[0,3,6,11,12,8,1,10,17,2,19,136,23,16,14,57,15]),([w48,w91,w117,w142,w163,w190,w199],[0,113,11,15,19,10,105,3,16,145,17,2,1,12,14,57,41]),([w19,w48,w87,w117,w142,w190,w199],[0,11,41,3,24,12,8,2,16,105,7,14,6,57,46,1,5,17,13]),([w48,w91,w117,w142,w143,w190,w199],[0,184,3,10,16,15,6,11,105,41,14,23,1,2,12,32]),([w1,w48,w117,w142,w164,w190,w199],[40,1,3,19,6,2,10,136,0,13,46,16,11,15,8,12,14,32]),([w1,w19,w48,w117,w142,w190,w199],[0,297,3,10,8,11,136,24,16,2,40,1,13,23,6,12,32,41]),([w4,w48,w117,w142,w164,w190,w199],[16,40,15,1,19,6,2,10,41,13,11,17,12,297,32]),([w18,w19,w48,w117,w142,w190,w199],[0,1,10,24,11,12,8,241,16,13,7,6,57,2,5,17,41]),([w0,w19,w48,w117,w142,w190,w199],[0,297,1,10,24,11,8,286,12,106,136,13,23,19,32,16,41]),([w26,w48,w76,w91,w117,w142,w190],[0,1,11,113,6,8,3,41,12,17,13,14,15,136]),([0x50505050a0a0a0a0,w57,w91,w117,w155,w177,w190],[32,31,1,8,10,9,3,33,5,16,17,6,42,12,11,19]),([w32,w57,w91,w117,w155,w177,w190],[12,28,32,31,1,6,8,9,11,10,21,15,5,37,54,19]),([w57,w91,w117,w142,w155,w190],[0,300,113,15,8,9,32,12,135,31,1,10,16,13,11,18,33,54,41]),([w19,w91,w117,w155,w163,w190,w199],[0,1,16,10,11,8,24,12,96,19,145,40,2,31,15,5,17]),([w1,w91,w117,w155,w159,w190],[0,265,302,113,3,32,9,24,13,11,1,8,33,16,46,21,135,54]),([w18,w19,w91,w117,w155,w190,w204],[0,1,16,10,11,24,8,143,113,31,111,105,13,145,9,76,5]),([w19,w90,w117,w155,w190,w204],[0,265,261,306,286,24,10,11,1,16,2,105,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w91,w117,0xf000ff00fa00ff00,w155,w187,w199],[1,2,8,5,10,12,46,65,18,11,118,9,13,3,4,6,41,51,17,60])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w91,w117,w142,w166,w199,w205],[170,246,113,1,2,86,11,5,55,6,4,40,174,135,244,95,19,12]),([w52,w91,w117,w155,w177,0xffff000054540000,w199],[3,6,9,11,10,13,54,17,8,1,19,4])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w1,w91,w117,w142,w166,w199],[0,170,152,241,242,113,3,6,1,5,11,252,55,13]),([w61,w91,w117,w177,w190,w199,w202],[0,136,1,6,30,8,17,3,19,18,56,9,10,15]),([w26,w48,w91,w117,w142,w190,w203],[15,11,41,1,18,14,16,8,6,13,57,19,12,23,3,2]),([w27,w48,w91,w117,w142,w190,w199],[135,1,184,10,8,105,15,11,16,18,23,57,41]),([w48,w91,w117,w142,w159,w190,w199],[0,135,1,10,113,24,105,41,11,18,16,145,2,32,13]),([w48,w91,w117,w159,w190,w199],[0,237,113,1,8,11,33,24,18,21,54,6,2,4,32,13,19]),([w19,w48,w55,w117,w142,w190,w199],[0,1,11,41,15,13,16,8,18,4,33,7,14,2,6,32,5,105,12]),([w19,w48,w91,w117,w190,w199,w204],[0,297,10,1,11,24,111,113,16,8,88]),([w19,w48,w117,w142,w158,w190,w199],[0,1,11,41,15,16,8,18,4,13,33,7,2,6,14,32,5,105,12]),([w19,w48,w117,w190,w199,w204],[0,136,297,106,2,10,1,111,8,24,11,16]),([w26,w48,w91,w117,w190,w204],[0,106,136,184,113,2,10,1,11,8,6,18,14,15,3]),([w57,w91,w117,0xddddddddeeeeeeee,w155,w177,w190],[0,6,9,63,10,16,3,31,11,19,12,15,85,13,21,1,118]),([0x1111111122222222,w57,w91,w117,w155,w177,w190],[13,32,31,3,5,6,8,9,10,33,1,12,38,11,16,19]),([w87,w91,w115,w142,w155,w190],[0,262,301,261,11,24,118,9,2,1,10,13,19,16,28,31]),([w19,w91,w117,w155,w159,w190,w199],[0,265,1,10,24,11,8,16,113,40,2,33]),([w91,w117,w155,w159,w190,w204],[0,265,303,113,2,24,1,10,13,11,145,4,19,54,21,33,96]),([w19,w91,w117,w155,w158,w190,w204],[0,1,16,10,11,8,13,24,40,46,15,18,33,2,87,145,19,12]),([w19,w91,w117,w155,w159,w190,w204],[2,1,24,16,113,265,10,11,31,0,96,13,21,33,8]),([w19,w56,w117,w155,w190,w204],[0,265,307,292,24,1,10,2,16,143,11,76,4,31,102,18,33,13,8,54]),([w90,w91,w115,w142,w155,w190],[0,310,311,3,16,11,41,19,118,12,13,2,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w91,w117,w126,w128,w155,w177,w199],[0,1,2,6,9,17,14,20,19,13,3,11,10,30,8,91])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w91,w117,w155,w166,w177,w201],[0,136,162,46,55,20,12,19,15,4,33,13,5,6,11,8,9,10])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w48,w91,w117,w130,w155,w177,w199],[7,3,1,11,10,5,9,8,12,17,2,6,30,13,15,19,0]),([w91,w117,w124,w130,w155,w177,w199],[0,1,2,9,49,11,10,15,12,17,19,8,6,5]),([w30,w91,w117,w130,w142,w155,w199],[2,1,3,128,8,9,16,171,0,12,13,10,11,49,14,15,19,5,17]),([w91,w117,w130,w142,w155,w199],[0,268,171,2,10,13,19,11,8,15,3,16,14,12,5,18])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w47,w91,w117,w142,w166,w199],[0,237,252,136,12,245,5,95,2,4,6,13,244,111,113,19]),([w46,w48,w91,w117,w142,w190,w199],[6,10,13,8,17,11,16,54,2,4,26,19,1,7]),([w48,w91,w113,w117,w142,w190,w199],[8,11,10,17,6,13,16,54,2,14,19,7,1]),([w30,w48,w91,w117,w142,w190,w199],[0,113,11,19,1,3,8,10,13,17,6,136]),([w48,w89,w91,w117,w142,w190,w199],[152,47,15,1,6,8,11,10,12,17,24,13,19]),([w19,w48,w117,w164,w190,w199],[136,106,135,6,10,12,1,111,13,24,19,11,16,18,15,8,297]),([w19,w48,w91,w117,w190,w204],[0,106,136,8,13,1,10,297,111,24,11,113,16]),([w19,w48,w117,w190,w204],[0,106,136,8,1,2,297,10,13,111,24,11,16]),([w57,0xa0a0a0a050505050,w91,w117,w155,w177,w190],[9,31,3,11,62,19,6,1,10,12,18,17,43,21,5,15]),([w91,w117,w142,w155,w163,w190,w203],[1,3,57,19,31,2,15,11,10,20,8,41,12,0,13,28,17]),([w27,w87,w91,w117,w142,w155,w190],[0,1,11,41,12,13,57,15,31,17,28,9,14,21,8,3,5]),([w55,w91,w117,w142,w143,w155,w190],[0,1,33,12,32,40,15,41,13,11,17,28,14,9,8,6]),([w55,w90,w91,w117,w142,w155,w190],[0,1,33,11,8,15,19,3,12,17,13,28,2,7,96,57,32,5]),([w30,w91,w117,w124,w142,w190,w199],[2,1,3,95,8,6,10,136,0,12,13,14,49,11,17,19]),([w50,w89,w91,w117,w142,w190,w199],[95,4,47,15,1,6,8,11,10,12,17,2,24,13,19]),([w18,w91,w117,w142,w155,w190,w200],[0,1,11,41,40,57,15,12,21,28,17,14,19,3,8,5,9]),([w19,w91,w116,w142,w155,w190,w199],[0,265,1,10,24,11,12,8,40,16,2,9,170,13,76,41]),([w91,w115,w140,w142,w155,w190,w199],[0,145,11,19,14,18,10,3,24,170,106,9,49,1]),([w56,w90,w91,w117,w142,w155,w190],[0,3,33,15,11,19,12,13,2,17,28,7,96,57,32,9,20,41]),([w56,w91,w117,w155,w159,w190,w204],[0,3,16,10,18,33,7,15,11,19,167,13,31,2,32,24,21,9]),([w91,w115,w140,w142,w155,w190,w204],[0,10,11,16,19,14,13,3,106,24,170,45,2,49,1,21,20,41,9,18]),([w23,w91,w115,w155,w190,w204],[0,262,289,312,11,10,14,2,19,3,1,16,9,89])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w26,w62,w91,w117,w142,w155],[0,295,143,1,16,11,14,41,8,2,65,9,3,252,54,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w91,w117,w142,w147,w187,w199],[252,269,46,4,1,5,6,16,3,171,15,54,242,11,10,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w91,w117,w155,w165,w177,w199],[0,170,248,2,10,15,12,11,3,5,8,4,6,9,13,20,19]),([w48,w91,w117,w155,w165,w177,w199],[7,3,1,5,11,10,9,8,12,17,2,6,30,13,15,0,19]),([w26,w91,w117,w142,w155,w187],[0,295,15,14,11,269,8,3,41,9,12,46,16,13,54,252])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w63,w91,w155,w177,w190,w199,0xffffffff66666666],[5,8,26,25,16,19,11,22,12,10,15,85,1,6,13,17,102,97,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w64,w91,w117,w155,w177,w187,w199],[0,2,15,19,11,10,1,8,12,7,17,5,4,13,20]),([w70,w91,w117,w142,w155,w187,w199],[0,10,12,11,8,16,19,1,2,15,170,4,3,295,22,7,13,5,17]),([w91,w117,w136,w155,w187,w199],[234,143,2,3,8,5,10,19,11,65,14,12,6,13,16,60]),([w91,w97,w117,w155,w177,w187,w199],[2,3,9,11,10,15,13,7,28,8,19,12,6,54,5]),([w45,w91,w117,w142,w155,w187,w199],[10,13,9,16,17,8,11,54,26,2,19,4,1,3,25,7,5]),([w77,w91,w117,w142,w155,w187,w199],[1,10,12,8,28,27,19,3,16,15,7,184,29,2,5,11]),([w91,w117,w142,w169,w187,w199],[0,295,171,65,170,19,3,46,47,134,184,11,16,6,41,54]),([w91,w117,w155,w161,w187,w199],[1,2,16,8,10,12,46,65,11,20,19,58,3,4,6,9,118,17,41,60]),([w91,w117,w155,w157,w187,w199],[134,11,13,3,65,16,10,2,9,17,5,14,19,7,18,60,8,118]),([w48,w91,w117,w142,w155,w187,w199],[170,3,9,11,10,8,1,12,17,2,15,16,6,19]),([w48,w91,w117,w142,w187,w199],[0,184,3,10,8,11,65,16,171,60,14,19,1,2,54,6,13,41,17]),([w52,w91,w117,w155,w177,w187,w199],[3,6,9,11,10,13,54,17,8,1,19,4]),([w91,w117,w155,w170,w187,w199],[1,2,5,8,10,12,46,65,11,118,20,19,13,16,3,4,17,41,51,60]),([w91,w94,w117,w155,w177,w187,w199],[1,6,9,11,10,13,17,16,8,3,19,2,20]),([w91,w117,w155,w156,w187,w199],[1,2,16,8,10,12,46,65,11,19,6,58,3,17,4,9,54,118,18,41,60]),([w91,w98,w117,w155,w177,w187,w199],[3,5,9,11,15,13,26,17,6,8,19,2,10,54]),([w91,w117,w142,w155,w164,w187,w199],[1,3,75,46,9,16,0,2,10,11,12,13,15,6,8,19,170,118,17]),([w19,w91,w117,w142,w155,w187,w199],[0,265,1,10,24,11,12,8,16,13,46,2,9,170,76,41])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([0x0000000066666666,w63,w91,w155,w177,w190,w199],[25,16,19,8,10,6,22,26,21,11,1,12,15,38,45,18]),([w48,w87,w117,w142,w164,w190,w199],[46,3,1,6,40,16,11,10,17,12,24,19,14,13,2,4,8,57]),([w48,w87,w91,w117,w142,w190,w204],[0,3,11,10,19,12,1,113,24,170,16,118,2,13,57,41]),([w48,w117,w142,w162,w164,w190,w199],[3,1,6,40,16,46,11,10,15,24,19,8,14,13,57,12,2]),([w48,w90,w91,w117,w142,w190,w199],[3,8,11,10,19,17,1,12,15,145,7,14,105,13,57,2]),([w48,w90,w91,w117,w142,w190,w204],[170,3,1,16,118,11,10,105,19,113,13,2,0,57,12,15,41,8]),([w48,w76,w91,w117,w142,w190,w199],[0,113,11,15,6,8,41,3,17,1,12,136,13,14]),([w87,w91,w117,w123,w155,w177,w190],[1,12,19,11,24,10,8,5,21,28,57,7,14,6,16]),([w19,w87,w91,w117,w155,w190,w204],[0,1,16,10,11,24,8,113,118,31,2,46,111,105,13,76,5]),([w1,w65,w91,w117,w155,w177,w190],[12,9,15,10,5,8,11,28,21,32,23,18,2,1,19]),([w1,w91,w117,w142,w155,w159,w190],[0,265,3,11,41,32,24,13,46,2,28,21,8,16]),([w19,w91,w117,w143,w155,w190,w199],[0,1,8,11,41,24,16,12,9,118,40,14,76,31,5,13,17]),([w19,w91,w117,w142,w155,w189,w199],[0,265,1,10,24,11,12,8,40,16,2,9,170,13,76,41]),([w0,w91,w117,w142,w155,w158,w190],[0,265,1,11,32,15,41,21,28,40,33,2,9,8,16]),([w19,w90,w91,w117,w155,w190,w204],[0,265,10,11,286,24,1,16,8,105,13]),([w49,w90,w91,w117,w142,w190,w199],[3,8,11,10,19,17,1,2,7,12,15,95,14,105,13,57]),([w76,w91,w117,w155,w190,w204],[0,143,113,309,3,8,145,9,14,11,54,1,10,19,20,16]),([w49,w90,w91,w117,w142,w190,w204],[111,2,7,3,1,16,118,11,10,14,105,19,0,13,57,12,15,41,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w62,w91,w117,w142,w155,w199],[0,171,143,2,41,1,11,8,16,14,9,12,3,13,54,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w75,w91,w155,w166,w177,w199],[0,136,1,13,40,6,10,9,11,12,55,19,20,4,15,23,21,5,8])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w16,w48,w91,w117,w177,w186,w199],[0,136,1,20,10,17,8,19,11,13,3,6,7]),([w48,w91,w117,w142,w186,w199],[136,184,1,234,10,2,8,11,19,3,18,17,14,13,65,171,6])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w2,w48,w87,w91,w117,w142,w190],[12,17,21,4,2,1,8,6,26,10,152,7,15,36,11,13,19]),([w1,w48,w91,w112,w117,w142,w190],[113,21,1,3,8,6,10,61,13,17,12,11,14,15,19]),([w1,w71,w91,w117,w142,w155,w190],[11,12,15,21,32,9,28,10,8,23,17,36,2,1,5,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w5,w91,w117,w142,w166,w199],[0,170,296,113,40,55,1,4,71,5,18,11,135,95,244,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w91,w114,w136,w155,w190,w199],[135,143,5,10,15,55,50,11,13,7,20,21,28]),([w48,w91,w114,w117,w142,w190,w199],[8,11,10,19,21,1,95,16,14,2,13,7,105,54,18,6,3]),([w1,w26,w48,w91,w117,w142,w190],[13,113,1,3,8,6,10,136,0,17,12,14,15,19,11,41]),([w48,w71,w91,w117,w142,w190,w199],[8,11,10,13,6,16,2,54,4,21,19,7,18,1,32]),([w91,w117,w128,w142,w190,w199],[0,106,298,2,8,14,36,6,10,3,11,16,95,17,13,19]),([w48,w91,w115,w142,w190,w199],[0,299,184,1,10,2,6,16,3,11,170,14,19,106,13]),([w48,w91,w115,w142,w190,w204],[0,299,184,1,10,2,106,19,16,3,170,14,11,13,41,6]),([w20,w91,w117,w155,w190,w199],[0,150,265,304,1,8,4,24,13,11,40,9,10,16,54,21]),([w19,w91,w115,w155,w190,w199],[0,289,305,265,24,1,9,10,11,16,40,19,13]),([w19,w91,w115,w155,w190,w204],[0,289,305,265,24,1,10,11,13,145,16,19,31]),([w29,w91,w115,w142,w155,w190,w199],[0,232,145,19,11,14,18,9,170,10,1,15,3,106,49]),([w33,w91,w115,w142,w190,w199],[0,106,145,308,244,40,11,19,2,24,65,9,10,1]),([w18,w90,w91,w117,w155,w190,w204],[0,1,16,10,11,24,143,8,7,19,118,113,9,2,57,5]),([w29,w91,w115,w142,w155,w190,w204],[0,10,16,19,11,14,106,170,1,13,15,2,3,269,53,49,12,20,41,9,18]),([w33,w91,w115,w142,w190,w204],[0,299,308,7,10,19,11,14,145,106,170,15,24,16,31,13,89,41])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w91,w117,w126,w155,w177,w199],[0,162,171,248,14,15,10,11,12,2,3,5,6,8,9,13,41])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w25,w91,w117,w142,w187,w199],[252,269,14,46,1,16,5,6,170,54,3,10,15,254,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_G6x23 : List StP := [([w91,w117,w155,0xfcfc000054540000,w177,w199],[170,2,1,10,8,5,11,9,14,12,68,6,54,19,46,13,15,41,20,60,51]),([w91,0xcc00ff00ee00ff00,w117,w155,w187,w199],[143,171,48,1,5,10,11,19,8,2,6,3,12,13,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G6x23_ok : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x12)) (BN (BL stop_G6x4) (BL stop_G6x18))) (BN (BN (BL stop_G6x1) (BL stop_G6x14)) (BN (BL stop_G6x8) (BL stop_G6x20)))) (BN (BL []) (BN (BL stop_G6x2) (BL stop_G6x22)))) (BN (BL stop_G6x6) (BL stop_G6x16))) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x9)) (BN (BL stop_G6x19) (BN (BL []) (BN (BL stop_G6x11) (BL stop_G6x23))))) (BN (BN (BL stop_G6x7) (BN (BL stop_G6x15) (BN (BL stop_G6x10) (BL stop_G6x21)))) (BN (BL stop_G6x13) (BN (BN (BL stop_G6x3) (BL stop_G6x17)) (BL []))))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x12_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x18_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x1_ok) (LL stop_B stop_W stop_I5 stop_G6x14_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LL stop_B stop_W stop_I5 stop_G6x20_ok)))) (LN levelEmpty (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x22_ok)))) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x16_ok))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x5_ok) (LL stop_B stop_W stop_I5 stop_G6x9_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x19_ok) (LN levelEmpty (LN (LL stop_B stop_W stop_I5 stop_G6x11_ok) (LL stop_B stop_W stop_I5 stop_G6x23_ok))))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x7_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x15_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x10_ok) (LL stop_B stop_W stop_I5 stop_G6x21_ok)))) (LN (LL stop_B stop_W stop_I5 stop_G6x13_ok) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x3_ok) (LL stop_B stop_W stop_I5 stop_G6x17_ok)) levelEmpty)))))
noncomputable def stop_G7x0 : List StP := [([w64,w91,w117,w155,w177,w190,w199,w203],[0,15,19,11,10,1,8,20,14,23,13,28,105,95,5,31,2,12]),([w70,w77,w117,w155,w177,w190,w199,w203],[14,113,3,19,8,10,11,4,1,66,23,6,27,13,28,7,15,16,5,18,12]),([w48,w70,w117,w155,w177,w190,w199,w203],[0,9,11,10,15,1,13,6,8,19,23,20,2,95,21,49,5,31,3,4,12]),([w70,w91,w117,w142,w155,w190,w199,w203],[0,10,11,8,16,19,1,15,21,156,23,113,18,14,3,13,45,31,5,12]),([w91,w117,w136,w155,w190,w199,w203],[0,135,142,143,5,10,15,8,3,9,11,13,23,14,57,2,28,105,95,12]),([w91,w117,w155,0xf5f5f5f5a0a0a0a0,w177,w190,w199],[113,15,11,19,135,2,8,16,46,93,21,10,28,1,4,5,27,9,92,55,96,162,134]),([w91,w117,w142,w169,w190,w199,w203],[0,237,154,113,240,46,10,16,11,1,8,15,18,14,5,19,12]),([w91,w117,w155,w161,w190,w199,w203],[158,154,135,113,10,16,8,15,13,1,23,6,12]),([w1,w91,w117,w155,w166,w177,w199],[0,170,152,241,113,5,46,3,20,10,162,135,9,6,112,19,1,11,8,55]),([w91,w117,w142,w166,w199],[0,95,111,174,113,13,6,11,23,15,12,55,21,5,19,2]),([w91,w117,w155,w157,w190,w199,w203],[154,249,113,135,134,8,15,14,11,16,19,1,46,10,21,96,18]),([w48,w91,w95,w117,w142,w190,w199],[136,113,106,19,1,8,10,17,135,184,2,14,15,11]),([w48,w91,w117,w142,w190,w199,w203],[0,237,184,1,8,10,16,11,6,113,14,15,13,54,57,21,95,41,105,12]),([w48,w55,w91,w117,w142,w190,w199],[0,237,113,15,33,18,8,1,11,21,105,6,2,95,54,118,14,12,4,32,13,41,19]),([w26,w48,w91,w117,w142,w190,w199],[0,106,113,136,1,41,18,14,11,8,6,15,3,135,19]),([w80,w117,w155,w177,w190,w199,w203],[142,113,9,134,11,8,16,20,15,23,10,2,46,13,1,3,58]),([w52,w117,w155,w177,w190,w199,w203],[135,142,113,9,5,1,8,13,10,23,6,11,54,20,12]),([w91,w117,w155,w170,w190,w199,w203],[143,142,113,5,1,19,8,10,11,3,20,15,12]),([w91,w117,w155,w156,w190,w199,w203],[144,143,113,19,1,8,6,10,16,11,3,15,12]),([w73,w91,w117,w155,w177,w190,w199,w203],[1,5,8,10,24,11,19,20,28,13,155,14,31,23,16,12]),([w19,w91,w117,w142,w155,w190,w199,w203],[0,265,1,10,24,11,8,16,113,167,46,14,9,78,31,13,41,12]),([w55,w73,w91,w117,w155,w177,w190,w199],[1,5,8,10,24,11,19,20,142,18,28,13,15,109,102,33,12,2,7,63]),([w73,w91,w117,w155,w177,w190,w199,0xffffffff8a8a8a8a],[134,24,11,20,13,8,19,10,16,1,14,99,23,7]),([0x7575757500000000,w73,w91,w117,w155,w177,w190,w199],[134,24,11,20,13,8,18,33,19,15,101,7,23,1,5,102,10,2]),([w19,w91,w117,w142,w155,w190,w199,w200],[0,265,1,10,24,11,8,40,16,14,19,170,13,113,76,41,12]),([w91,w96,w117,w142,w155,w190,w199],[143,113,293,1,16,19,8,135,14,10,23,11,54,9,97,95,13,12]),([0xaaaa0000a0a00000,w91,w117,w155,w177,w188,w199],[162,195,171,55,15,19,20,2,48,18,44,8,9,95,144,136,118,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w25,w91,w117,w155,w177,w187,w199],[0,162,170,248,14,65,60,19,2,3,5,6,27,10,134,183,151,144,16,118,11,8,9,82,17])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w91,w117,w132,w155,w177,w199,w203],[142,154,9,134,13,144,6,8,3,11,14,16,1,19,50,15,102,10,57,18])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w55,w91,w117,w132,w155,w177,w199],[144,156,155,13,134,2,8,19,106,6,142,33,48,16,1,15,153,32])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([0x44444444eeeeeeee,w91,w117,w155,w177,w190,w199],[144,149,19,8,5,10,135,12,4,16,46,105,26,24,3,148]),([w87,w91,w117,w136,w155,w190,w199],[145,148,149,135,11,12,143,19,5,3,24,20,10,8,57,16]),([w1,w91,w117,w136,w155,w190,w199],[0,143,151,152,9,6,145,3,10,12,135,15,5,19,11,32]),([w1,w91,w117,w142,w169,w190,w199],[0,170,152,242,241,113,3,6,15,184,8,10,11,13,5,12]),([w1,w91,w117,w155,w161,w190,w199],[0,143,152,243,113,6,9,3,8,15,16,10,11,19,13]),([w1,w91,w117,w155,w157,w190,w199],[0,134,152,113,250,9,8,15,12,3,14,11,105,13,16]),([w1,w48,w91,w117,w142,w190,w199],[0,184,254,3,8,1,113,6,10,12,11,16,14,54,135,15,95,105,17,32,41]),([w26,w48,w91,w117,w142,w190],[0,106,136,113,13,1,41,18,12,11,8,6,14,3,16,15,19]),([w57,w91,w117,w155,w177,w190],[0,118,259,15,100,5,113,12,32,6,8,135,1,134,11,9,3,33,16]),([w91,w117,w142,w155,w163,w190,w199],[0,261,113,263,15,3,16,11,40,10,12,145,19,2,118,31,41,17]),([w19,w87,w91,w117,w142,w155,w190,w199],[0,1,10,24,11,16,8,113,118,40,12,111,2,9,46,105,13,76,31,5,41,17]),([w87,w91,w117,w142,w155,w190,w204],[0,113,264,118,180,24,2,19,16,11,1,10,4,145,12,102,258,111,105,13,31,150,54,41]),([w1,w32,w55,w91,w117,w155,w177,w190],[0,9,11,33,13,8,12,32,63,28,21,5,24,2,99,1,6,14,15,17,51,37,54,19]),([w1,w80,w117,w155,w177,w190,w199],[134,151,113,9,11,2,16,14,3,8,17,13,15,10,12]),([w1,w52,w117,w155,w177,w190,w199],[170,151,113,9,6,3,54,8,10,46,11,2,14,1,77,13,24,17,12,41]),([w1,w91,w117,w155,w170,w190,w199],[0,143,151,113,3,5,19,9,10,11,15,8,20,105,13]),([w1,w91,w117,w155,w156,w190,w199],[0,144,143,113,19,3,6,8,10,11,15,16,9,13]),([0x30303030babababa,w91,w117,w155,w177,w190,w199],[151,152,9,7,28,6,8,10,54,15,3,51,11,96,90,40,19,14,99,101,20,41]),([w91,0xbabababa00000000,w98,w117,w155,w177,w190,w199],[135,15,26,54,12,9,8,11,20,3,24,7,23,2,101,19,10]),([w90,w91,w117,w142,w155,w190,w199],[0,286,287,261,118,1,8,16,10,11,3,19,2,113,105]),([w90,w91,w117,w142,w155,w190,w204],[0,286,287,261,118,1,16,10,11,3,19,2,113,105,13,41,8]),([w76,w91,w117,w142,w155,w190,w199],[0,143,113,294,3,8,16,9,1,11,14,10,118,23,54,97,95,105,5,12]),([w26,w76,w91,w117,w142,w155,w190],[0,143,113,294,3,145,8,54,9,1,11,14,10,13,16,102,105])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([0x7777777722222222,w91,w117,w155,w177,w190,w199],[144,156,8,5,10,9,13,135,4,105,33,46,16,6,134,19]),([w55,w91,w117,w136,w155,w190,w199],[145,135,155,150,11,13,16,118,33,14,15,95,105,12,32]),([w2,w77,w87,w91,w117,w155,w177,w190],[8,26,15,68,19,27,5,12,150,13,28,16,21,1,7,6,14,29,2]),([w1,w77,w91,w112,w117,w155,w177,w190],[13,28,2,21,3,1,9,8,61,23,12,150,6,10,27,56,5,14,15,19,16]),([w16,w48,w91,w117,w177,w190,w199,w202],[0,136,1,6,8,17,30,19,20,59,10,105,3,23,9,5,15]),([w48,w91,w117,w142,w190,w199,w202],[0,106,184,136,1,2,6,113,10,135,8,17,3,19]),([w2,w48,w87,w91,w117,w155,w177,w190],[12,17,21,4,2,1,8,9,26,10,152,7,15,36,5,11,13,19,6,30,0]),([w1,w48,w91,w112,w117,w155,w177,w190],[113,21,1,3,13,9,8,61,17,12,5,11,10,14,15,19,6,20,0]),([w48,w91,w117,w142,w190,w199,w204],[0,136,184,106,1,2,41,111,54,19,10,3,11,135,6]),([w2,w87,w91,w117,w142,w155,w190],[0,262,261,113,11,8,4,118,19,10,12,13,21,150,60,28,16]),([w91,w117,w123,w155,w177,w190,w199],[0,142,191,154,9,7,16,10,20,11,19,1,8,24,40,13,96,90,99,41,58]),([w26,w91,w117,w142,w155,w190,w203],[0,143,113,266,1,16,9,8,145,3,11,14,10,54,19,12,102]),([w27,w91,w117,w142,w155,w190,w199],[0,143,193,267,240,40,1,150,16,10,118,8,11,14]),([w65,w91,w117,w155,w177,w190,w199],[0,144,113,2,8,11,28,9,24,40,41,58,5,35,92,101,18,96,90,20,23]),([w91,w117,w142,w155,w159,w190,w199],[0,274,113,275,24,1,16,11,41,40,18,150,2,13,32,64]),([w91,w117,w155,w159,w190,w199],[0,113,275,274,15,145,150,4,16,40,8,13,24,10,32,11,18,33,19]),([w19,w55,w91,w117,w142,w155,w190,w199],[143,1,24,9,16,113,118,10,11,15,8,0,96,18,33,12,40,76,13,83,5,41]),([w55,w91,w117,w142,w155,w190,w204],[0,113,276,118,167,15,2,16,3,33,19,11,13,18,4,21,102,258,12,40,145,54,41]),([w19,w91,w117,w142,w155,w158,w190,w199],[2,1,24,9,16,113,145,118,10,11,13,0,8,40,76,46,15,5,96,41,18,33,12]),([w19,w91,w117,w155,w190,w199,w204],[0,265,102,284,111,10,1,24,11,16,113,8,40,150,76]),([w56,w91,w117,w142,w155,w190,w199],[150,118,288,167,1,16,2,9,113,33,54,11,13,97,95,18,4,76,7,19,21]),([w26,w91,w117,w155,w190,w204],[0,113,102,118,291,15,14,11,9,16,3,10,8,19]),([w56,w91,w117,w142,w155,w190,w204],[0,292,288,274,118,3,16,10,1,19,2,41,18,11,12,13,9]),([w26,w91,w96,w117,w142,w155,w190],[0,143,113,293,1,16,9,8,145,3,11,14,10,54,12,19,102])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w30,w91,w117,w130,w155,w177,w199],[0,134,194,11,93,3,65,19,6,151,13,16,8,9,10,17,171,49,14,60]),([w91,w117,w130,w155,w177,w199],[0,194,278,171,93,65,151,16,14,11,6,3,60,10,19,134,8,13,17])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w45,w70,w91,w142,w155,w190,w199],[232,95,102,12,41,2,8,19,11,15,13,24,16,3,23,1,26,135,18]),([w64,w70,w91,w117,w142,w190,w199],[232,106,145,95,11,19,21,8,10,12,18,24]),([w64,w91,w117,w142,w190,w199],[0,136,95,10,9,13,145,18,11,12,15,19,8,24,14,1,16]),([w63,w70,w91,w155,w177,w190,w199],[93,95,97,100,11,21,15,19,16,8,26,12,20,5]),([w63,w91,w155,w177,w190,w199],[0,92,95,102,12,100,21,5,8,19,15,45,11,26,135,18,134]),([w48,w70,w91,w117,w142,w190,w199],[0,106,233,6,12,95,21,10,16,11,19,8,135,2,15,1,18,113,184]),([w70,w91,w93,w117,w155,w177,w190,w199],[106,10,19,20,12,21,18,8,11,15,1,33,3,6,7,97]),([w87,w117,w141,w155,w177,w190,w203],[135,100,150,16,13,24,4,14,57,31,8,55,5,19,60,23,32,1]),([w45,w63,w91,w155,w177,w190,w199],[93,95,97,100,12,8,5,26,19,21,11,16,6]),([w28,w46,w91,w155,w177,w190,w199],[134,93,149,9,11,24,4,26,16,99,15,53,18,19,3,68,8]),([w28,w91,w113,w155,w177,w190,w199],[93,134,24,3,152,6,9,100,13,8,11,5,16]),([w45,w48,w91,w117,w142,w190,w199],[0,237,106,8,26,11,16,12,3,95,24,18,2,19,1,184,113]),([w45,w88,w91,w117,w155,w177,w190,w199],[106,10,8,13,17,5,19,11,16,9,26,7,1,3,24,6]),([w61,w77,w91,w117,w177,w190,w199],[136,150,95,10,8,1,13,19,12,16,27,18,29,56,15]),([w61,w91,w117,w177,w190,w199],[0,95,239,150,134,8,13,105,113,19,1,18,11,56,109,5,15,10,12]),([w46,w77,w91,w117,w155,w177,w190,w199],[8,10,13,68,19,95,24,2,5,27,105,12,28,4,26,16,1,7,6,29]),([w77,w91,w113,w117,w155,w177,w190,w199],[134,27,28,3,95,8,9,16,10,12,5,7,6,29,2]),([w91,w117,w154,w169,w177,w190,w199],[113,105,3,23,11,19,15,8,10,5,12,20,6,13,16,49,29,55,9,18,21]),([w47,w91,w117,w155,w166,w177,w199],[0,136,162,158,135,17,161,5,95,8,2,4,6,13,244,245,111,113]),([w48,w91,w117,w157,w190,w199],[136,95,6,2,16,134,135,14,19,3,5,8,18,15,12,113,11]),([w48,w61,w91,w117,w177,w190,w199],[0,136,95,17,9,10,1,27,8,113,13,3,12,19,20,59,15]),([w16,w91,w117,w153,w177,w190,w199],[106,113,24,11,19,10,17,1,21,9,6,8,30,23,20,71,55,16,5]),([w46,w48,w91,w117,w155,w177,w190,w199],[0,8,10,13,17,11,9,6,2,93,148,4,26,20,19,1,95,105,7,5,30]),([w48,w91,w113,w117,w155,w177,w190,w199],[0,9,11,10,12,8,113,3,6,2,17,14,93,151,20,13,19,7,5,30,1]),([w30,w48,w91,w117,w155,w177,w190,w199],[0,113,11,19,1,3,13,17,8,10,20,9,6,107,5,14]),([w48,w89,w91,w117,w155,w177,w190,w199],[152,47,15,1,5,9,8,11,10,12,17,24,105,13,4,6,73,0,19]),([w48,w91,w117,w142,w164,w190,w199],[0,136,135,106,1,10,12,111,15,19,6,54,18,214,8,113,184,11]),([w48,w117,w142,w164,w190,w199],[0,136,106,1,54,2,12,135,40,10,19,6,15,14,18,8,11]),([w19,w48,w91,w117,w142,w190,w199],[0,106,136,13,1,41,12,111,24,11,135,8,113,184,18,16,5]),([w19,w48,w117,w142,w190,w199],[0,106,136,1,41,2,13,111,12,8,24,11,14,18,16,6,5]),([w48,w91,w117,w142,w190,w204],[0,136,106,1,41,2,184,13,111,12,54,118,19,10,3,11,6]),([w46,w91,w117,w142,w155,w190,w199],[0,232,113,258,149,8,13,2,26,19,11,12,105,24,16]),([w51,w91,w117,w142,w190,w199],[106,113,136,19,1,13,8,3,10,11,12,95,16]),([w32,w87,w91,w117,w155,w177,w190,w203],[0,100,11,19,10,12,57,31,13,9,5,28,21,1,8,101,14,24,15,54,17]),([w87,w91,w117,w142,w155,w190,w203],[0,150,113,260,1,236,8,145,13,15,57,118,41,21,19,31,16,11]),([w32,w91,w113,w155,w177,w190,w199],[152,93,97,100,11,2,28,3,20,8,9,54,134,7,1,10]),([w91,w113,w117,w142,w155,w190,w199],[0,232,152,199,2,10,8,11,13,19,54,12,14,1,18]),([w91,w117,w142,w153,w190,w199],[106,118,136,1,10,6,95,3,8,16,11,12,13,19]),([w91,w117,w155,0xfcfcfcfc54545454,w177,w190,w199],[0,170,151,113,2,9,6,3,54,8,10,46,11,13,36,17,96,90,41]),([w30,w91,w117,w124,w155,w177,w190,w199],[0,113,11,15,19,14,9,10,13,17,3,1,136,6,8,5]),([w30,w91,w117,w142,w155,w190,w199],[0,199,113,279,13,1,8,16,9,11,3,10,97,105,14,19,17]),([w34,w91,w117,w142,w190,w199],[136,113,95,11,19,1,8,13,3,10,12]),([w50,w89,w91,w117,w155,w177,w190,w199],[0,134,11,24,13,9,10,1,8,17,6,95,4,47,2]),([w89,w91,w117,w142,w155,w190,w199],[0,261,281,149,118,1,9,16,10,11,24,8,13,105,4]),([w91,w117,w155,0xfafafafababababa,w177,w190,w199],[136,3,12,15,5,9,13,10,20,7,8,49,95,11,19,93,26,101,6,54]),([0x0a0a0a0a8a8a8a8a,w91,w117,w155,w177,w190,w199],[136,134,24,11,13,16,1,95,49,10,90,7,12,18,93,101,9,8,5]),([w19,w91,w117,w155,w164,w190,w199],[0,150,102,283,12,282,15,9,10,13,11,19,16,1,24,40,46,18,8,265]),([w19,w91,w117,w155,w190,w204],[0,102,111,284,13,265,8,24,10,11,1,16,285,113]),([w91,w117,w142,w155,w168,w190,w199],[136,113,1,11,3,28,19,12,8,10,23,49,97,95,9,5]),([w17,w91,w117,w142,w155,w190,w199],[136,113,1,11,3,17,19,13,10,9,97,95,8,23,49,5]),([0x5555000050500000,w91,w117,w155,w177,w188,w199],[150,162,195,65,18,8,6,9,118,111,2,48,12,1,95,144,5,10,113,11,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w5,w91,w117,w155,w166,w177,w199],[0,162,113,248,15,55,72,40,71,13,4,17,11,5,33,8,135,247,95,244,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w91,0xcccc000044440000,w117,w155,w177,w187,w199],[144,171,14,19,20,60,3,5,8,15,134,151,46,16,13,65,143,79,41,10,51])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([0x3333000011110000,w91,w117,w155,w177,w187,w199],[0,171,151,2,13,16,9,46,6,19,118,144,1,51,194,8,15,65,143,3,80,18,81,11])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w70,w91,w117,w155,w177,w187,w199],[0,144,134,20,11,19,13,8,1,65,5,151,194,10,3,170,101,22,7,2,16,17,60]),([w91,w117,w141,w155,w177,w187,w199],[0,234,144,13,134,9,11,18,14,24,19,6,48,68,118,60,8,120,22,3,143,194]),([w28,w91,w117,w155,w177,w187,w199],[234,134,144,11,6,9,1,65,12,147,194,4,18,60,14,19,25,8]),([w45,w91,w117,w155,w177,w187,w199],[0,144,238,5,26,19,3,8,6,16,147,134,2,7,11,170,120,162,13,12,25,24,68]),([w77,w91,w117,w155,w177,w187,w199],[0,134,27,28,3,65,16,8,60,4,170,5,9,10,144,141,11,18,151,195,162,2,29,14,19]),([w91,w117,w155,w169,w177,w187,w199],[0,170,173,15,7,11,13,10,6,60,8,3,47,134,141,9,46,20,65,120,29,144,151,162,19]),([w16,w91,w117,w155,w177,w187,w199],[134,2,151,24,144,170,6,118,0,171,11,13,47,7,30,9,8,16,5,10,12]),([w48,w91,w117,w155,w177,w187,w199],[0,184,10,3,11,65,9,12,2,6,170,134,1,8,14,20,144,17,151,162,13,19,120,30,60]),([w91,w104,w117,w155,w177,w187,w199],[144,234,13,19,8,16,6,2,46,10,41,60,1,5,34,15,51]),([w91,w117,w155,w172,w177,w187,w199],[0,170,151,171,2,13,9,5,8,10,54,1,134,46,41,51,3,20,34,15,36,6,143,118,195]),([w21,w91,w117,w155,w177,w187,w199],[0,144,171,4,12,11,8,16,6,46,3,36,134,9,41,51,15,151,118,143,13,37]),([w32,w91,w117,w155,w177,w187,w199],[0,234,191,2,9,151,10,5,46,28,15,54,41,134,8,19,51,1,144,143,195,162,24,20,37,35,65]),([w91,w117,w142,w155,w187,w199],[0,118,234,1,2,10,269,9,16,268,65,171,11,46,3,13,41,8,198,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w1,w64,w91,w117,w155,w177,w190,w199],[0,1,9,10,20,19,11,113,14,101,15,23,95,93,12,2,105,8,13,5,32,17]),([w1,w48,w70,w117,w155,w177,w190,w199],[7,2,95,9,8,67,10,13,49,15,1,5,11,12,17,3,6,20,19,14,32,0]),([w1,w70,w91,w117,w142,w155,w190,w199],[97,95,2,8,9,16,106,10,146,0,13,14,3,19,113,11,118,45,1,23,12,63,15,5,17]),([w1,w91,w97,w117,w155,w177,w190,w199],[2,101,95,105,15,3,9,8,10,93,0,13,14,23,11,12,32,6,99,54,5,17,19]),([w1,w45,w77,w117,w155,w177,w190,w199],[4,2,95,9,8,67,10,13,49,1,14,5,16,26,32,12,23,3,24,6,27,63,17,19]),([w1,w45,w48,w117,w155,w177,w190,w199],[4,7,2,3,24,6,20,9,8,67,10,13,14,113,1,26,69,23,5,11,12,17,0,19]),([w1,w45,w91,w117,w142,w155,w190,w199],[149,24,3,8,9,16,106,10,160,0,13,14,1,54,26,113,12,118,23,53,11,63,5,19,17]),([w1,w77,w91,w117,w142,w155,w190,w199],[0,113,15,11,19,3,8,136,10,184,27,12,14,17,9,13,5]),([w91,w117,w155,w167,w177,w190,w199],[0,170,152,173,2,10,113,15,11,6,9,23,93,55,134,8,20,162,19]),([w48,w91,w117,w155,w167,w177,w190,w199],[23,3,1,134,9,8,11,10,12,17,2,6,30,95,14,57,15,0,107,19]),([w48,w87,w91,w117,w142,w190,w199],[0,113,253,24,19,1,8,11,17,41,16,2,184,135,54,6,4,117,12,95,105,57]),([w1,w48,w91,w117,w142,w155,w190,w199],[0,113,11,15,19,3,8,10,136,17,12,1,14,9,13,16,6]),([w91,0xbabababa30303030,w117,w155,w177,w190,w199],[144,113,4,8,11,12,9,40,28,15,5,26,68,101,92,96,90,54,51,20,41]),([w87,w91,w98,w117,w155,w177,w190,w199],[3,5,8,10,20,19,15,11,151,12,26,24,13,2,7,31,101,99,54]),([w87,w91,w117,w142,w155,w164,w190,w199],[0,1,10,11,24,16,9,19,12,143,40,15,113,118,111,105,13,75,31,6,8,17]),([w91,w117,w155,w171,w177,w199,w203],[150,142,113,6,1,8,13,10,54,23,15,58,11,46,41,102,153,12]),([w1,w55,w91,w117,w142,w155,w190],[0,113,270,118,15,9,32,3,12,8,13,83,11,16,41,21,17,135,54]),([w1,w52,w91,w117,w155,w177,w190,w199],[0,135,113,10,24,54,8,9,1,11,12,3,6,92,17]),([w1,w91,w94,w117,w155,w177,w190,w199],[0,100,11,20,19,14,3,16,8,10,24,6,9,1,93,13,12,17]),([w1,w91,w98,w117,w155,w177,w190,w199],[0,15,5,8,10,3,19,6,11,12,148,9,26,13,14,23,63,101,99,54,17]),([w91,w117,w142,w143,w155,w190,w199],[0,143,199,272,241,1,40,118,41,16,11,9,3,14,113,12]),([w1,w91,w117,w142,w155,w164,w190,w199],[0,1,10,16,11,19,9,12,3,15,46,180,136,113,118,111,13,84,14,83,6,8,17]),([w1,w19,w91,w117,w142,w155,w190,w199],[0,265,3,10,11,24,113,8,16,136,46,40,1,111,13,14,9,78,12,83,41]),([0x00000000babababa,w91,w98,w117,w155,w177,w190,w199],[135,15,26,54,12,8,9,3,6,10,23,7,99,11,14,17]),([w91,w117,w142,w155,w162,w164,w190,w199],[0,150,15,10,12,16,9,11,19,40,24,1,75,46,2,6,8,105,113,145,118]),([w4,w91,w117,w142,w155,w164,w190,w199],[0,150,15,10,12,16,1,19,9,46,11,41,265,40,105,113,75,14,6,170]),([w18,w19,w91,w117,w142,w155,w190,w199],[0,1,10,24,11,16,12,143,8,40,113,111,105,13,9,145,76,31,5,41,17]),([w0,w19,w91,w117,w142,w155,w190,w199],[0,265,1,10,24,11,12,8,40,180,16,136,102,111,13,14,19,170,76,41])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w48,w91,w117,w155,w177,w186,w199],[0,251,1,9,10,17,65,2,170,6,8,14,19,162,11,13,20,136,5,195,3,30])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w87,w91,w92,w117,w155,w177,w190],[135,100,150,15,11,16,21,10,8,101,13,12,5,4,74,51,60,55,19]),([w1,w71,w91,w117,w155,w177,w190],[0,145,139,11,32,5,9,21,10,8,23,28,135,12,15,16,17,60,36,65,19]),([w1,w91,w104,w112,w155,w177,w190],[144,113,190,11,14,3,9,24,6,8,16,26,35,1,28,46,21,58,5,143,17,41]),([w1,w91,w117,w155,w171,w177,w199],[0,170,151,113,9,6,3,54,10,8,11,46,14,15,153,102,13,17,12,41]),([w1,w32,w91,w112,w155,w177,w190],[151,113,191,9,11,14,3,5,46,41,13,24,20,8,35,54,1,100,21,58,36,143]),([w1,w91,w117,w139,w155,w177,w190],[158,150,147,8,5,100,1,13,10,24,21,58,14,12,16,50,11,51,41]),([w1,w91,w112,w117,w142,w155,w190],[0,199,113,271,118,9,3,16,11,8,13,14,1,10,21,150,19,17,12]),([w52,w91,w117,w155,w177,w190,w199,0xffffffff54545454],[0,135,113,11,24,54,9,8,10,1,12,3,6,17,92])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w91,w114,w141,w155,w177,w190,w199],[0,135,93,150,100,11,16,14,24,10,13,92,8,15,1,101]),([w71,w91,w141,w155,w177,w190,w199],[135,93,150,16,10,24,4,11,8,15,45,3,99,18,19,1,35]),([w28,w87,w117,w155,w177,w190,w203],[236,100,235,134,31,57,11,10,13,5,28,19,16,4,14,3,32,17,60]),([w77,w91,w114,w117,w155,w177,w190,w199],[8,10,13,27,5,19,113,2,14,16,93,142,28,21,9,7,6,29,3,105]),([w71,w77,w91,w117,w155,w177,w190,w199],[150,8,10,13,15,11,2,16,9,21,5,19,93,92,4,7,6,29,32]),([w91,w117,0xececececa0a0a0a0,w155,w177,w190,w199],[150,113,1,8,10,5,13,16,14,11,70,19,2,93,9,55,44,41,95,20,48,96,90,162,58]),([0xa0a0a0a0ecececec,w91,w117,w155,w177,w190,w199],[106,150,15,10,8,2,93,55,19,11,14,16,13,44,95,5,90,162,29]),([w91,w117,w155,w166,w177,w199,w203],[0,158,154,135,113,10,5,15,8,13,1,23,12]),([w48,w91,w114,w117,w155,w177,w190,w199],[0,135,10,1,95,9,11,8,21,105,2,6,20,13,7,5,101,100,30,14]),([w48,w71,w91,w117,w155,w177,w190,w199],[0,9,11,10,13,36,95,8,6,4,105,15,2,21,19,7,5,139,99,1,30,32,20]),([w91,w117,w128,w155,w177,w190,w199],[0,106,113,255,1,9,8,11,3,17,13,6,10,20,19]),([w48,w91,w112,w117,w142,w190,w199],[0,106,113,256,19,1,8,14,3,11,10,13,18,135,6,15]),([0x50505050dcdcdcdc,w91,w117,w155,w177,w190,w199],[106,10,2,9,11,6,93,15,13,54,8,14,19,4,17,95,1,162,61,24,65,20]),([w2,w48,w91,w117,w142,w190,w199],[0,106,184,257,8,2,15,26,54,6,4,95,13,16,135,1,24,11]),([w91,w117,w155,0xfcfcfcfca8a8a8a8,w177,w190,w199],[150,142,113,13,1,8,5,10,14,16,36,58,20,46,11,96,90,41]),([w32,w91,w114,w155,w177,w190,w199],[154,93,97,100,11,191,2,1,19,54,7,135,3,9,20,8,10]),([w91,w114,w117,w142,w155,w190,w199],[0,145,154,232,193,118,11,2,8,19,16,10,105]),([w1,w26,w91,w117,w142,w155,w190],[0,143,113,273,3,145,8,54,9,1,11,14,10,118,13,102,105,16]),([w71,w91,w117,w142,w155,w190,w199],[0,232,113,258,4,8,11,150,15,16,95,23,19,18,105,10]),([w91,w117,w139,w142,w155,w190,w199],[150,193,277,113,1,8,16,13,14,10,97,9,105,12,19,11]),([0xaa00aa00ee00ee00,w91,w92,w117,w155,w190,w199],[150,118,158,15,16,10,8,97,3,5,4,81,21,58,102,12]),([w91,w92,w117,w142,w155,w190,w199],[0,150,274,280,118,15,16,8,4,3,54,10,47,12,11]),([w91,w115,w142,w155,w190,w199],[0,289,290,118,1,97,14,40,11,9,16,10,3,13,19,15]),([w91,w115,w142,w155,w190,w204],[0,289,290,118,2,1,258,3,19,16,11,14,10,31,13,15,41,9])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w91,w117,w147,w155,w177,w187,w199],[0,171,195,248,2,162,15,68,19,194,4,172,5,6,8,9,11,151,144,10,21])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w87,w91,w117,w132,w155,w177,w199],[144,134,149,148,19,11,24,8,14,106,13,2,57,1,16,12]),([w1,w91,w117,w132,w155,w177,w199],[134,151,152,9,3,194,8,16,14,11,142,144,15,18,19,106,32,10]),([w91,w117,w155,w166,w177,w199,w205],[0,162,246,158,23,5,8,15,9,113,21,4,6,33,61,19,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x5) (BL stop_G7x14))) (BN (BN (BL stop_G7x4) (BL stop_G7x12)) (BN (BL stop_G7x7) (BL stop_G7x15)))) (BL [])) (BN (BN (BN (BN (BL stop_G7x1) (BL stop_G7x9)) (BL [])) (BL [])) (BL []))) (BN (BN (BL []) (BN (BN (BN (BL stop_G7x2) (BL stop_G7x10)) (BL [])) (BL []))) (BN (BN (BL stop_G7x6) (BL stop_G7x16)) (BN (BN (BN (BL stop_G7x3) (BL stop_G7x11)) (BL [])) (BN (BL stop_G7x13) (BN (BL stop_G7x8) (BL stop_G7x17)))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x7_ok) (LL stop_B stop_W stop_I6 stop_G7x15_ok)))) levelEmpty) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x1_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) levelEmpty) levelEmpty) levelEmpty)) (LN (LN levelEmpty (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok)) levelEmpty) levelEmpty)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok)) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) levelEmpty) (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x17_ok)))))))
noncomputable def stop_G8x0 : List StP := [([w70,w91,w117,w155,w177,w190,w199,w203],[0,144,139,145,5,19,11,20,1,10,23,142,135,8,113,13,21,45,15,16,106,95,12]),([w91,w117,w141,w155,w177,w190,w199,w203],[0,135,142,150,147,16,10,8,11,100,99,45,9,1,3,118,12]),([w55,w91,w117,w141,w155,w177,w190,w199],[0,144,135,150,33,24,16,106,13,118,4,11,100,14,95,153,12,8,32,1,3]),([w28,w91,w117,w155,w177,w190,w199,w203],[0,142,154,9,134,13,100,6,8,135,10,14,1,16,11,15,19,143,50,102,119,53,18]),([w45,w91,w117,w155,w177,w190,w199,w203],[144,135,150,26,5,8,21,13,92,100,14,1,101,99,53,23,16,12]),([w77,w91,w117,w155,w177,w190,w199,w203],[0,150,164,1,8,13,5,15,113,18,134,10,14,19,135,143,9,27,21,100,142,56,50,57,95,105]),([w55,w77,w91,w117,w155,w177,w190,w199],[0,150,113,166,15,8,5,18,33,21,2,9,58,109,105,48,1,14,95,12,100,155,6,167,118,32,11,41]),([w91,w117,w155,w169,w177,w190,w199,w203],[0,135,154,158,113,15,8,10,13,118,99,1,23,56,14,6,5,119,12]),([w16,w91,w117,w155,w177,w190,w199,w203],[0,150,154,178,113,24,13,8,5,1,10,18,118,23,58,138,6,143,11,59,46,41,105,109,12]),([w48,w91,w117,w155,w177,w190,w199,w203],[0,150,141,135,158,1,8,10,6,113,95,9,14,20,100,142,138,99,59,57,11,13,21,105,12]),([w91,w104,w117,w155,w177,w190,w199,w203],[144,154,190,10,8,16,6,9,49,46,11,13,1,5,34,15,41,102,97,12]),([w91,w117,w155,w172,w177,w190,w199,w203],[0,150,142,113,13,1,8,5,10,14,118,36,54,58,20,46,100,34,15,11,143,119,41,102,97,12]),([w21,w91,w117,w155,w177,w190,w199,w203],[0,144,150,11,14,21,106,41,46,58,16,6,118,1,36,97,15,5,143,37,12]),([w32,w91,w117,w155,w177,w190,w199,w203],[0,154,191,142,9,10,23,5,28,8,100,15,135,11,20,46,54,1,143,24,31,37,35,41,58,102,97,12]),([w91,w117,w142,w155,w190,w199,w203],[0,118,192,154,1,150,8,16,193,46,41,15,14,11,13,113,9,31,105,12]),([w26,w91,w117,w142,w155,w190,w199],[0,113,102,218,15,14,16,11,18,3,9,8,10,19,5]),([w91,0xafafafafaaaaaaaa,w117,w155,w177,w190,w199],[95,111,229,99,158,5,1,8,11,10,13,17,6,19,3,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w28,w87,w91,w117,w155,w177,w190,w199],[0,144,134,149,11,20,19,100,101,6,9,8,3,14,13,1,15,16]),([w77,w87,w91,w117,w155,w177,w190,w199],[0,134,113,163,24,19,27,8,16,95,105,100,4,5,12,101,3,148,6,9,14,13,2,57,10,17]),([w48,w87,w91,w117,w155,w177,w190,w199],[0,113,181,182,24,11,1,17,2,134,9,8,12,10,95,105,100,148,141,4,135,6,20,57]),([w32,w87,w91,w117,w155,w177,w190,w199],[0,145,148,113,11,19,20,7,9,10,54,151,24,12,134,101,13,8,31]),([w87,w91,w117,w142,w155,w190,w199],[0,113,189,24,145,19,149,2,11,1,54,180,8,12,118,40,41,95,13,31,17]),([w1,w91,w117,w142,w155,w190,w199],[0,118,198,152,3,9,199,15,16,46,41,14,11,12,113,8,95,105,13,32]),([0xaaaaaaaa88888888,w91,w117,w155,w177,w190,w199],[100,92,95,102,12,5,21,19,20,11,8,1,24,10]),([0x88888888aaaaaaaa,w91,w117,w155,w177,w190,w199],[92,95,99,102,6,9,10,12,15,3,5,8,11,21,19]),([w26,w91,w117,w142,w155,w190],[0,111,218,102,13,113,14,15,11,3,12,9,16,10,8,19,18,5]),([0xaaaaaaaaa0a0a0a0,w91,w117,w155,w177,w190,w199],[95,111,223,101,5,1,9,2,8,134,28,3,20,11,16,10,99]),([0xa0a0a0a0aaaaaaaa,w91,w117,w155,w177,w190,w199],[95,1,3,5,6,111,9,8,134,230,10,27,99,28,12,16,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w91,w117,0xeeeeeeee00000000,w155,w177,w190],[92,1,3,99,13,12,95,5,6,102,9,8,10,11,19]),([0x00000000eeeeeeee,w91,w117,w155,w177,w190],[92,95,101,102,6,9,13,10,12,15,3,5,8,11]),([w28,w55,w91,w117,w155,w177,w190,w199],[0,145,155,156,9,13,6,18,33,142,8,11,134,3,121,1,15,153,102,32,19]),([w77,w91,w117,w155,w177,w190,w199,0xffffffffa0a0a0a0],[106,150,136,113,8,1,28,5,2,14,19,18,20,27,29,15,10]),([0x5f5f5f5f00000000,w77,w91,w117,w155,w177,w190,w199],[106,113,136,109,28,3,138,27,134,95,15,8,9,11,6,10,14,16,5]),([w91,w117,w155,w166,w177,w199],[0,95,111,112,13,113,2,9,15,11,19,5,12,55,21,8,23,20]),([w48,w91,w117,w155,w177,w190,w199,w202],[0,106,141,136,1,9,10,2,6,113,8,135,17,18,3,30,19]),([w48,w91,w95,w117,w155,w177,w190,w199],[0,106,113,136,19,1,17,8,10,95,141,11,3,15,5,135,14,6]),([w48,w55,w91,w117,w155,w177,w190,w199],[0,135,113,158,15,33,8,6,105,95,20,100,2,21,101,1,155,5,9,14,109,12,4,32,11,13]),([w2,w87,w91,w117,w155,w177,w190],[0,144,118,4,5,113,24,28,8,61,12,6,11,15,10,21,60,9,16]),([w32,w55,w91,w117,w155,w177,w190,w199],[0,145,155,113,11,28,7,9,33,20,54,142,105,135,15,95,109,12,8,32,19]),([w55,w91,w117,w142,w155,w190,w199],[0,113,201,15,145,4,150,156,13,8,54,40,18,33,1,118,96,12,167,32,41,19,11]),([w91,w117,w142,w155,w190,w199,w204],[0,111,118,217,102,2,1,16,10,19,11,3,40,113,41]),([0x5555555550505050,w91,w117,w155,w177,w190,w199],[95,111,224,101,6,3,8,2,18,9,135,10,15,17,11,99])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w45,w70,w91,w155,w177,w190,w199],[0,93,97,100,95,11,2,12,5,24,135,8,26,3,23,15,134,9,16,17]),([0x8080808080808080,w91,w117,w155,w177,w190,w199],[93,95,3,20,90,96,10,27,100,44,5,6,97,8,9,12,16]),([w64,w70,w91,w117,w155,w177,w190,w199],[0,106,93,100,95,97,11,21,10,17,19,15,1,8,24]),([w64,w91,w117,w155,w177,w190,w199],[0,136,95,11,1,100,19,8,13,10,12,24,101,14,99,20]),([w70,w91,w141,w155,w177,w190,w199],[0,92,95,102,100,12,21,24,19,45,8,15,20,11,134,1,3,10,135]),([w70,w77,w91,w117,w155,w177,w190,w199],[0,134,95,137,28,8,19,15,11,21,2,1,100,16,3,105,138,113,6,27,139,18,10]),([w48,w70,w91,w117,w155,w177,w190,w199],[0,106,140,95,17,9,21,10,15,1,11,8,19,135,2,113,141,5,139,100,6]),([w70,w91,w117,w142,w155,w190,w199],[0,95,146,102,145,12,21,9,11,18,19,10,23,8,113,118,1,15,3,2]),([w3,w70,w91,w117,w155,w177,w190,w199],[0,106,144,19,10,20,11,8,21,12,7,1,15,18,113,134,17,3]),([w91,w117,w136,w155,w190,w199],[0,92,95,96,2,13,9,6,10,12,15,3,8,11,14,19,18]),([w28,w45,w91,w155,w177,w190,w199],[0,92,95,102,100,13,12,6,9,15,53,8,134,24,1,11,19,52,5,26,135,18]),([0x4040404040404040,w91,w117,w155,w177,w190,w199],[93,95,100,97,17,26,8,16,6,13,9,11,1,5,3,15]),([w45,w91,w97,w117,w155,w177,w190,w199],[106,93,100,95,97,12,26,28,54,8,11,15,9,10]),([w91,w97,w117,w155,w177,w190,w199],[0,136,95,11,3,100,28,19,8,10,12,15,14,5,150,101,54]),([w45,w77,w91,w117,w155,w177,w190,w199],[0,106,150,157,95,8,24,12,26,3,2,19,134,16,5,138,113,6,11]),([w45,w48,w91,w117,w155,w177,w190,w199],[0,135,95,158,12,8,26,24,3,100,2,6,1,105,141,113,5,159,17,20,19,11]),([w45,w91,w117,w142,w155,w190,w199],[0,95,160,102,145,13,12,9,18,11,8,26,23,54,113,118,3,19,1,2,150,24]),([w3,w45,w91,w117,w155,w177,w190,w199],[0,106,144,8,10,13,20,19,7,12,113,92,26,18,11,135,17,1]),([0x4c4c4c4c4c4c4c4c,w91,w117,w155,w177,w190,w199],[93,95,100,97,11,12,5,8,10,6,9,13,1,16]),([w48,w77,w91,w117,w177,w190,w199],[106,136,8,19,1,2,135,95,134,6,20,14,10,16,18,15,11]),([w77,w91,w117,w169,w177,w190,w199],[0,95,111,161,150,134,6,29,8,12,15,1,20,56,5,19,105,18,27,10]),([w77,w91,w117,w142,w155,w190,w199],[0,136,95,28,9,3,27,113,105,8,12,15,19,10,14,115,118,150,5]),([w91,w117,w142,w169,w190,w199],[0,111,174,95,12,113,15,6,13,11,23,8,115,10,19,3,5,16,18]),([w91,w117,w155,w161,w190,w199],[0,95,96,175,13,1,6,113,9,12,11,14,3,8,10,15,18,19]),([w91,w117,w155,w157,w190,w199],[95,1,3,5,0,2,96,9,8,176,10,11,113,12,13,14,15,18,19]),([w16,w48,w91,w117,w177,w190,w199],[0,95,177,135,9,17,30,1,5,105,18,6,8,20,10,59,19,113,109,15,134,11]),([w74,w91,w117,w155,w177,w190,w199],[93,95,3,20,90,96,10,11,100,12,16,97,8,9,13]),([w48,w91,w117,w142,w155,w190,w199],[0,136,95,11,1,9,17,113,8,10,150,14,19,2,15,16,118,6]),([w48,w91,w117,w142,w190,w199],[0,187,106,1,6,17,8,13,3,41,95,16,2,15,11,19,90,18,14]),([w46,w91,w117,w155,w177,w190,w199],[0,93,97,99,4,5,8,12,113,26,6,24,11,13,17,92,101,105,9,16]),([w51,w91,w117,w155,w177,w190,w199],[0,106,113,136,19,17,1,8,13,10,3,11,5,20]),([w87,w91,w117,w155,w177,w190,w203],[0,118,188,99,1,100,5,8,135,57,13,113,9,134,15,12,21,28,11,3,31,16]),([w91,w117,w154,w155,w177,w190,w199],[0,106,136,101,3,9,27,23,8,5,10,99,12,13,1,95,16,19]),([w91,w113,w117,w155,w177,w190,w199],[0,93,97,100,14,152,11,5,12,8,6,3,10,99,9,13,1,105,16,17]),([w91,w117,w153,w155,w177,w190,w199],[106,1,3,95,99,6,0,23,9,8,136,10,11,101,12,13,19]),([0xa0a0a0a0f0f0f0f0,w91,w117,w155,w177,w190,w199],[106,113,136,28,1,19,8,10,3,11,12,5,96,90,18,64]),([0xaa00aa00ff00ff00,w91,w117,w155,w190,w199],[111,200,102,99,6,1,13,9,8,5,3,10,11,12,19]),([w80,w91,w117,w155,w177,w190,w199],[0,92,95,102,150,134,12,1,8,20,113,5,21,15,19,10,11,3,101]),([w52,w91,w117,w155,w177,w190,w199],[0,92,95,102,13,113,6,9,12,10,135,1,5,8,11,24,101,19,20]),([w91,w117,w155,w170,w190,w199],[92,1,3,95,5,20,96,9,8,10,11,113,12,0,13,14,15,19]),([w91,w94,w117,w155,w177,w190,w199],[0,106,202,95,9,17,24,1,100,8,158,10,11,14,16,6,19,4,101]),([w79,w91,w117,w155,w177,w190,w199],[106,203,95,9,15,3,100,12,8,27,150,14,5,101,10,19,6,99,134,4,16]),([w91,w117,w155,w156,w190,w199],[0,95,204,96,13,100,1,6,9,12,11,14,3,8,10,15,18,19]),([w91,w98,w117,w155,w177,w190,w199],[0,92,95,102,135,12,15,9,5,7,3,8,10,23,99,101,20,26,19,11]),([w73,w91,w117,w155,w177,w190,w199],[92,1,24,95,5,20,102,19,8,10,11,134,99,0,13,101,7,23]),([w30,w91,w117,w155,w177,w190,w199],[0,207,99,208,134,3,6,151,15,93,113,13,8,14,11,16,9,17,105,10]),([w34,w91,w117,w155,w177,w190,w199],[0,136,113,95,11,19,1,28,8,3,10,12,5,20]),([w89,w91,w117,w155,w177,w190,w199],[0,118,211,149,1,5,24,93,4,6,8,134,13,11,9,105,10,99,101,16]),([w91,w117,0xf0f0f0f030303030,w155,w177,w190,w199],[0,136,95,101,7,9,10,11,8,36,13,24,12,54,5,19]),([w91,0xcc00cc00ff00ff00,w117,w155,w190,w199],[96,9,8,92,1,3,95,5,6,10,11,99,13,12,19]),([w91,w117,w142,w155,w164,w190,w199],[0,111,213,102,13,1,12,150,16,10,40,11,15,9,214,46,19,113,118,8,18]),([w19,w91,w117,w142,w155,w190,w199],[0,111,216,102,13,1,12,24,11,16,10,215,40,8,113,118,46,9,18]),([w91,w117,w142,w155,w190,w204],[0,111,217,102,2,13,118,1,31,16,10,11,12,3,19,41,8]),([w91,w117,w142,w152,w155,w190,w199],[0,136,95,113,11,23,19,36,8,3,10,27,13,12,5,18]),([w3,w91,w117,w142,w155,w190,w199],[136,113,95,11,19,1,8,13,3,10,12,16,20]),([w91,w117,w155,w168,w177,w190,w199],[0,219,99,220,106,15,158,5,100,113,8,12,3,28,6,10,11,9,16]),([w17,w91,w117,w155,w177,w190,w199],[0,99,221,222,106,15,5,100,113,3,6,13,8,17,9,10,11,16]),([0x0c0c0c0ccccccccc,w91,w117,w155,w177,w190,w199],[106,93,99,5,8,10,11,19,6,13,12,18]),([w91,w117,w155,0xff00ff00f000f000,w190,w199],[95,1,3,16,20,96,9,8,226,10,11,101,12,13]),([w91,w93,w117,w155,w177,w190,w199],[0,113,227,106,15,135,101,8,6,9,18,7,33,40,90,3,93,96,12,13,20]),([w88,w91,w117,w155,w177,w190,w199],[0,113,228,106,24,134,101,8,5,9,7,20,16,90,11,40,93,96,12,13,1,10]),([w91,0xcccccccc0c0c0c0c,w117,w155,w177,w190,w199],[106,93,100,20,19,16,8,10,11,13,12,15]),([w91,w117,0xf000f000ff00ff00,w155,w190,w199],[95,1,3,96,9,8,5,6,231,10,11,99,13,12,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w91,w117,w155,w171,w177,w199],[0,92,95,102,13,6,9,113,10,12,11,14,15,3,8,19,5,20]),([w91,0xbbbbbbbbaaaaaaaa,w117,w155,w177,w190,w199],[92,1,3,95,5,6,102,9,8,10,11,99,13,12,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w91,w117,w155,w177,w187,w199],[0,1,2,3,4,5,6,7,118,8,9,194,120,12,13,15,10,195,11,16,17,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w1,w70,w91,w117,w155,w177,w190,w199],[0,144,134,19,11,20,10,95,23,1,15,9,99,101,106,6,8,13,14,3,113,45,16,17,12]),([w87,w91,w117,w141,w155,w177,w190,w199],[0,145,148,149,8,19,11,16,10,3,24,135,12,147,106,4,1,101]),([w1,w91,w117,w141,w155,w177,w190,w199],[0,151,147,152,9,134,6,10,100,135,16,8,3,14,50,12,24,106,45,11,32,143,118,99]),([w1,w28,w91,w117,w155,w177,w190,w199],[0,134,151,152,9,6,100,8,11,1,18,101,99,142,14,10,15,19,3,120,53,32]),([w1,w45,w91,w117,w155,w177,w190,w199],[0,144,159,145,5,8,3,6,26,9,11,147,99,134,23,95,106,13,113,53,24,16]),([w1,w77,w91,w117,w155,w177,w190,w199],[0,134,138,165,3,9,5,113,8,16,95,27,14,12,105,141,15,99,13,151,100,56,32,10,11,17]),([w1,w91,w117,w155,w169,w177,w190,w199],[0,170,152,173,172,113,15,6,9,3,134,141,8,11,13,56,10,12]),([w1,w16,w91,w117,w155,w177,w190,w199],[0,134,152,179,113,24,8,9,11,118,12,99,3,13,14,6,59,23,16]),([w1,w48,w91,w117,w155,w177,w190,w199],[0,184,183,3,9,113,6,134,8,12,1,11,10,14,17,15,100,151,135,20,141,95,105,59,32]),([w1,w55,w91,w117,w155,w177,w190],[0,118,196,99,15,100,32,113,5,135,21,12,8,28,134,17,3,9,11,62,16]),([w1,w91,w104,w117,w155,w177,w190,w199],[0,144,152,190,10,9,6,16,8,14,46,11,102,97,13,1,5,12,34,15,41]),([w1,w91,w117,w155,w172,w177,w190,w199],[0,170,151,113,9,5,3,20,8,10,118,46,11,106,14,36,54,100,97,13,134,34,15,143,120,99,41]),([w1,w21,w91,w117,w155,w177,w190,w199],[0,144,170,14,11,41,106,3,6,16,118,8,9,17,12,46,36,97,13,134,15,5,143,37]),([w1,w32,w91,w117,w155,w177,w190,w199],[0,152,191,151,9,10,23,5,100,15,8,12,105,134,11,20,46,54,97,13,1,143,99,24,32,37,35,41,51])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w91,w117,w132,w155,w177,w199],[0,92,95,102,2,13,9,6,10,12,1,11,8,14,18,19,3,15])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w1,w91,w112,w117,w155,w177,w190],[0,118,197,99,14,100,3,151,6,113,8,12,5,9,11,1,13,10,17,21,16]),([0x5555555544444444,w91,w117,w155,w177,w190,w199],[100,92,95,102,13,5,12,8,26,19,6,11,3,15]),([0x3333333330303030,w91,w155,w177,w190,w199],[92,95,101,102,3,5,9,10,15,11,20,8,12,21]),([w91,w117,w155,w177,w188,w199],[0,95,111,101,2,10,195,5,9,11,1,6,8,12,44,3,18,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w77,w91,w112,w117,w155,w177,w190,w199],[0,106,113,168,95,9,27,8,28,1,14,3,10,19,16,5,6,150,134,15]),([w2,w77,w91,w117,w155,w177,w190,w199],[0,106,138,169,95,9,4,15,8,28,5,26,27,24,16,93,150,134,1,6]),([w48,w91,w112,w117,w155,w177,w190,w199],[0,106,113,185,95,9,8,10,14,11,1,3,13,19,6,5,101,135,15,20]),([w2,w48,w91,w117,w155,w177,w190,w199],[0,106,141,186,95,9,4,15,8,26,24,13,20,93,135,1,5,99,11,6]),([w91,w114,w117,w155,w177,w190,w199],[0,93,97,101,154,5,14,11,100,19,20,1,10,99,8,105,16]),([w71,w91,w117,w155,w177,w190,w199],[0,93,97,99,4,5,8,11,113,13,15,6,101,28,92,105,10,9,23,16]),([w91,w104,w112,w155,w177,w190,w199],[0,100,95,93,97,14,11,24,13,16,10,19,15,6,8,5]),([w32,w91,w112,w155,w177,w190,w199],[92,3,1,113,36,6,102,9,10,28,24,15,5,20,8,11,0,14,19]),([w91,w117,w139,w155,w177,w190,w199],[0,205,99,206,150,18,24,142,6,93,1,14,10,11,8,13,49,105,95,9,12]),([w91,w112,w117,w142,w155,w190,w199],[97,113,0,14,1,95,3,102,9,8,16,209,10,11,13,15,19]),([w91,w92,w117,w155,w177,w190,w199],[0,118,210,150,15,5,4,93,155,16,10,3,8,47,11,13,135,105,95,101,96,12]),([w2,w91,w117,w142,w155,w190,w199],[0,95,118,212,102,4,9,15,13,8,54,26,24,11,1,16]),([w91,0xccccccccc0c0c0c0,w155,w177,w190,w199],[95,111,225,101,6,1,9,16,10,3,8,11,17,13,5])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x4)) (BN (BL stop_G8x2) (BL stop_G8x8))) (BN (BN (BL stop_G8x1) (BL stop_G8x6)) (BN (BL stop_G8x3) (BL stop_G8x9)))) (BL [])) (BL [])) (BN (BL []) (BN (BL []) (BN (BL stop_G8x5) (BL stop_G8x7)))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x4_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x8_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LL stop_B stop_W stop_I7 stop_G8x6_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LL stop_B stop_W stop_I7 stop_G8x9_ok)))) levelEmpty) levelEmpty) (LN levelEmpty (LN levelEmpty (LN (LL stop_B stop_W stop_I7 stop_G8x5_ok) (LL stop_B stop_W stop_I7 stop_G8x7_ok)))))
noncomputable def stop_G9x0 : List StP := [([w91,w117,w155,w177,w190,w199,w203],[0,118,119,1,5,8,23,14,10,6,9,13,11,3,99,15,95,31,21,16,28,19,12]),([0x0f0f0f0f00000000,w91,w117,w155,w177,w190,w199],[0,95,111,133,99,15,14,11,9,3,5,8,10,18,90,12,6,28,17,16,43,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w87,w91,w117,w155,w177,w190,w199],[0,99,116,117,24,20,100,4,113,11,16,12,19,1,101,95,10,13,8,31,17]),([w1,w91,w117,w155,w177,w190,w199],[0,118,120,3,6,9,15,23,12,14,5,8,10,11,99,95,101,13,32,16,17])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w55,w91,w117,w155,w177,w190,w199],[0,99,121,122,15,18,4,113,100,11,13,3,6,101,95,33,8,5,12,9,32,21,28]),([w91,w117,w155,w177,w190,w199,0xfffffffff0f0f0f0],[95,1,3,18,20,111,9,8,131,10,11,99,17,101,28,0,2,42,90,12])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w70,w91,w117,w155,w177,w190,w199],[0,98,103,100,95,12,20,15,16,11,21,2,1,19,10,93,94,8,99,101,23,22]),([w91,w117,w141,w155,w177,w190,w199],[0,92,95,102,13,6,9,10,4,18,3,12,94,8,11,14,19,22,1,24,90,99,101]),([w28,w91,w117,w155,w177,w190,w199],[0,92,95,102,13,6,9,4,1,98,10,12,8,11,14,18,19,3,101,99,25,15]),([w45,w91,w117,w155,w177,w190,w199],[0,94,104,100,95,13,5,24,12,2,18,11,3,6,8,26,19,98,99,101,23,25]),([w77,w91,w117,w155,w177,w190,w199],[0,108,110,95,15,12,3,28,106,2,5,9,18,10,27,8,107,99,101,14,29,19]),([w91,w117,w155,w169,w177,w190,w199],[0,95,111,112,12,15,113,6,9,13,11,23,107,8,10,19,3,29,5,20,90,99,101]),([w16,w91,w117,w155,w177,w190,w199],[0,95,111,114,13,24,113,11,9,5,12,23,108,8,10,18,19,1,6,90,101,99,30]),([w48,w91,w117,w155,w177,w190,w199],[0,107,115,95,13,15,2,1,106,17,6,9,10,20,3,8,11,108,99,101,14,30,19]),([w91,w104,w117,w155,w177,w190,w199],[0,95,123,2,13,9,97,102,15,6,8,10,12,18,19,11,100,14,24,1,90,99,101,34,35]),([w91,w117,w155,w172,w177,w190,w199],[92,1,3,95,5,20,0,2,102,9,8,10,11,113,12,13,14,34,15,36,6,90,91,99,101,19]),([w21,w91,w117,w155,w177,w190,w199],[0,95,124,4,12,97,9,102,1,6,13,11,8,100,18,19,90,3,14,36,15,101,99,10,37]),([w32,w91,w117,w155,w177,w190,w199],[0,95,92,102,7,9,28,10,5,20,15,12,8,11,14,19,1,6,101,99,24,37]),([w91,w117,w142,w155,w190,w199],[0,128,95,1,2,13,9,15,102,16,41,40,11,14,90,19,18,3,8,12]),([w91,w117,w152,w155,w177,w190,w199],[0,99,129,130,95,36,23,105,5,100,13,6,27,3,19,10,101,8,12,16,42]),([w3,w91,w117,w155,w177,w190,w199],[0,118,132,95,7,1,9,105,18,20,10,101,3,13,99,8,11,12,43])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_G9x4 : List StP := [([0x3333333300000000,w91,w117,w155,w177,w190,w199],[0,92,95,99,102,18,33,23,9,6,8,11,15,90,13,1,3,21,12,39,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G9x4_ok : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := rfl
noncomputable def stop_G9x5 : List StP := [([w91,w117,w155,w177,w190,w199,0xffffffffcccccccc],[92,15,24,95,5,6,102,9,8,10,11,99,12,101,21,0,2,38,13])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G9x5_ok : K true stop_T stop_t 8 stop_D8 stop_G9x5 = true := rfl
noncomputable def stop_G9x6 : List StP := [([w91,w112,w117,w155,w177,w190,w199],[0,99,125,126,95,14,20,16,11,93,1,10,13,3,19,101,8,9,38]),([w2,w91,w117,w155,w177,w190,w199],[0,118,127,95,4,5,15,93,8,13,6,101,24,99,26,11,36,97,9,39,16])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G9x6_ok : K true stop_T stop_t 8 stop_D8 stop_G9x6 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G9x0) (BL stop_G9x4)) (BN (BL stop_G9x2) (BL stop_G9x5))) (BN (BL stop_G9x1) (BN (BL stop_G9x3) (BL stop_G9x6)))) (BL [])) (BL [])) (BL []))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LL stop_B stop_W stop_I8 stop_G9x4_ok)) (LN (LL stop_B stop_W stop_I8 stop_G9x2_ok) (LL stop_B stop_W stop_I8 stop_G9x5_ok))) (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LN (LL stop_B stop_W stop_I8 stop_G9x3_ok) (LL stop_B stop_W stop_I8 stop_G9x6_ok)))) levelEmpty) levelEmpty) levelEmpty)
noncomputable def stop_G10x0 : List StP := [([w91,w117,w155,w177,w190,w199],[0,90,91,2,12,15,5,3,18,8,13,10,11,14,6,7,9,17,19])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (15300079014303681194 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xd454ccccdafacaaa
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨1, by decide⟩
    let r1 : Row := ⟨33, by decide⟩
    let r2 : Row := ⟨35, by decide⟩
    let r3 : Row := ⟨51, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

end LB
end PEqualNP.Outside.L_meta_147752

theorem PEqualNP.Outside.L_meta_147752 :
    ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15300079014303681194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  intro h
  have h13 := PEqualNP.Outside.L_meta_147752.LB.lower 12 h
  omega
