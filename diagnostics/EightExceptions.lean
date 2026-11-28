import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.FiveCycle
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 32
def zero : Sig := 0
def one : Sig := BitVec.allOnes 32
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
def bit (i : Fin 32) (a : Sig) : Bool := a.getLsbD i.val
theorem bit_zero (i) : bit i zero = false := by simp [bit,zero]
theorem bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
theorem bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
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
theorem get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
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
theorem extract {u target} (gs : List Gate) (w : List Sig)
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

abbrev Row := Fin 32
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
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
def inputs : List Sig := [2863311530,3435973836,4042322160,4278255360,4294901760]
def graph : Sig := 4293589192
def sample (r : Row) (j : Fin 5) := bit r (inputs.getD j.val zero)
def edge (x : Fin 5 → Bool) : Bool := (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3) || (x 3 && x 4) || (x 4 && x 0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem edge_table : ∀ r : Row, bit r graph = edge (sample r) := by decide +kernel
theorem graph_proper : proper graph := by unfold proper; decide +kernel
theorem input_list : List.ofFn (fun j : Fin 5 => inputs.getD j.val zero) = inputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = inputs.map (bit r) := by
  rw [←input_list]
  rw [List.map_ofFn]
  rfl
theorem table_eval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates inputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
def neighbor670 (i : Fin 5) : Nat := [1,2,3,4,0].getD i.val 0
def absentRow670 (i : Fin 5) : Row := Fin.ofNat 32 (1 <<< neighbor670 i)
def presentRow670 (i : Fin 5) : Row := Fin.ofNat 32 ((1 <<< i.val) ||| (1 <<< neighbor670 i))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem requiredInputs :
    (∀ i : Fin 5, bit (absentRow670 i) graph ≠ bit (presentRow670 i) graph) ∧
    (∀ i j : Fin 5, i ≠ j →
      bit (absentRow670 i) (inputs.getD j.val zero) =
      bit (presentRow670 i) (inputs.getD j.val zero)) := by decide +kernel
theorem twoRoots (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : PEqualNP.MetaComplexity.circuitFun 5 C = edge) (small : C.size ≤ 5) :
    ∃ (u : Bool) (k : Nat), k ≤ (if u then 4 else 5) ∧ Live u graph k inputs.toFinset := by
  have goalEq : (execute C.gates inputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (table_eval C legal C.output r).trans ((congrFun computes (sample r)).trans (edge_table r).symm)
  have len : C.gates.length ≤ 5 := small
  have mode : ∃ u : Bool, (u=false → ∀ g ∈ C.gates, isNot g=false) ∧ C.gates.countP (fun g => !isNot g) ≤ (if u then 4 else 5) := by
    by_cases hn : ∀ g ∈ C.gates, isNot g=false
    · refine ⟨false,fun _ => hn,?_⟩
      have := List.countP_le_length (p:=fun g => !isNot g) (l:=C.gates)
      simp only [Bool.false_eq_true,ite_false]
      omega
    · refine ⟨true,by simp,?_⟩
      push Not at hn
      obtain ⟨g,hg,hx⟩ := hn
      have lt : C.gates.countP (fun g => !isNot g) < C.gates.length := by
        rcases Nat.lt_or_ge (C.gates.countP (fun g => !isNot g)) C.gates.length with h | h
        · exact h
        · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg
          simp only [Bool.not_eq_true'] at eq
          exact absurd eq hx
      simp only [ite_true]
      omega
  obtain ⟨u,mono,count⟩ := mode
  have out := get_rep (u:=u) (execute C.gates inputs) C.output
  rw [goalEq] at out
  unfold PEqualNP.Outside.L_meta_9755.FiveCycle.Repr at out
  have pg : bit 0 graph = false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates inputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : inputs.all plainWord = true := by decide +kernel
  rw [nrm_map ns] at sub
  have idx (a : Sig) (ha : a ∈ inputs) : ∃ i : Fin 5, inputs.getD i.val zero = a := by
    rw [←input_list] at ha
    exact List.mem_ofFn.mp ha
  have eq : S = inputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨i,rfl⟩ := idx a (List.mem_toFinset.mp ha)
      apply raw_required run inputs (inputs.getD i.val zero) sub (absentRow670 i) (presentRow670 i)
        (requiredInputs.1 i)
      intro v hv hn
      obtain ⟨j,rfl⟩ := idx v hv
      apply requiredInputs.2 i j
      rintro rfl
      exact hn rfl
  exact ⟨u,k,hk.trans count,eq ▸ run⟩
theorem directSplit
    (m : ∀ k, k ≤ 5 → ¬Live false graph k inputs.toFinset)
    (s : ∀ k, k ≤ 4 → ¬Live true graph k inputs.toFinset) :
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 5 edge 5 := by
  rintro ⟨C,legal,small,computes⟩
  obtain ⟨mode,k,hk,run⟩ := twoRoots C legal (funext computes) small
  cases mode
  · exact m k hk run
  · exact s k hk run
abbrev I := Fin 5
abbrev Op := Fin 4
def src (i : I) : Sig := inputs.getD i.val zero
def marks : Array Nat := #[0,1,2,4,1,0,1,2,4,1,2,1,2,4,1,2,1,2,4,1,16,4,2,4,1,2,1,2,4,1,2,4,2,4,1,16,1,2,4,1,2,1,2,4,1,20,1,9,4,1,20,1,2,4,1,2,1,9,4,1,2,1,2,4,1,10,1,2,5,1,10,1,2,4,1,2,1,2,5,1,2,1,2,4,8,16,1,2,4,1,16,1,2,4,8,2,1,2,4,1,16,4,2,4,1,2,1,2,4,1,16,1,2,4,1,2,4,2,4,1,2,0,2,4,1,2,0,2,4,1,2,1,2,4,1,2,1,2,4,1,2,1,8,4,1,2,4,2,4,1,2,4,8,4,1,2,1,2,4,1,2,1,2,4,1,2,9,2,18,1,2,9,2,4,1,2,1,2,18,1,2,1,2,4,1,2,20,2,4,10,2,20,2,4,1,2,1,2,4,10,2,1,2,4,1,20,1,9,4,1,2,1,9,4,1,20,1,2,4,1,2,1,8,4,1,2,4,2,4,1,2,1,2,4,1,2,4,8,4,1,2,1,0,4,1,2,1,0,4,1,2,1,2,4,1,2,1,2,4,1,2,1,2,16,1,2,1,8,4,1,2,1,8,16,1,2,1,2,4,1,2,1,2,4,1,2,1,18,4,5,2,1,18,4,1,2,1,2,4,5,2,1,2,4,1,10,1,2,5,1,2,1,2,5,1,10,1,2,4,1,2,1,2,4,1,2,9,2,18,1,2,1,2,18,1,2,9,2,4,1,2,1,2,16,1,2,1,8,4,1,2,1,2,4,1,2,1,8,16,1,2,1,2,0,1,2,1,2,0,1,2,1,2,4,1,2,1,2,4,1,2,1,2,4,1,2,1,2,16,8,2,1,2,16,1,2,1,2,4,8,2,1,2,4,8,16,1,2,4,1,2,1,2,4,1,16,1,2,4,8,2,1,2,4,1,2,20,2,4,10,2,1,2,4,10,2,20,2,4,1,2,1,2,4,1,2,1,18,4,5,2,1,2,4,5,2,1,18,4,1,2,1,2,4,1,2,1,2,16,8,2,1,2,4,8,2,1,2,16,1,2,1,2,4,0,2,1,2,4,0,2,1,2,4,1,2,1,2,4,1]

def key (i j : I) (d : Op) (v : I) := ((i.val*5+j.val)*4+d.val)*5+v.val
def rowA (i j : I) (d : Op) (v : I) : Row := Fin.ofNat 32 (marks.getD (key i j d v) 0)
def rowB (i j : I) (d : Op) (v : I) : Row :=
  Fin.ofNat 32 ((rowA i j d v).val ^^^ (1 <<< v.val))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem witnesses : ∀ i j : I, i≠j → ∀ d : Op, ∀ v : I,
    let r := rowA i j d v
    let s := rowB i j d v
    bit r graph ≠ bit s graph ∧
    bit r (bin d.val (src i) (src j)) = bit s (bin d.val (src i) (src j)) ∧
    ∀ w : I, w≠v → bit r (src w)=bit s (src w) := by decide +kernel

theorem identify (a : Sig) (ha : a∈inputs.toFinset) : ∃ i : I, a=src i := by
  have hm : a∈inputs := List.mem_toFinset.mp ha
  rw [←input_list] at hm
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp hm
  exact ⟨i,eq.symm⟩

theorem noFive (u : Bool) (k : Nat) (cost : k≤5) :
    ¬ Live u graph k inputs.toFinset := by
  intro run
  have card : inputs.toFinset.card=5 := by decide +kernel
  cases k with
  | zero =>
    have h := live_size run
    omega
  | succ k =>
    obtain ⟨U,a,b,d,good,source,_,_,neq,new_,tail_⟩ := run
    have ain : a∈inputs.toFinset := by rw [source]; exact Finset.mem_insert_self _ _
    have bin' : b∈inputs.toFinset := by rw [source]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨i,rfl⟩ := identify a ain
    obtain ⟨j,rfl⟩ := identify b bin'
    have ij : i≠j := by rintro rfl; exact neq rfl
    have dl : d<4 := by rcases good with good | ⟨_,good⟩ <;> omega
    let op : Op := ⟨d,dl⟩
    have inc : U⊆inputs.toFinset := by rw [source]; exact fun _ hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
    have rev : inputs.toFinset⊆U := by
      intro p hp
      obtain ⟨v,rfl⟩ := identify p hp
      obtain ⟨dif,equal,other⟩ := witnesses i j ij op v
      obtain ⟨y,hy,sep⟩ := live_row_difference tail_ dif
      rcases Finset.mem_insert.mp hy with rfl | hu
      · exact (sep equal).elim
      · obtain ⟨w,hw⟩ := identify y (inc hu)
        by_cases eq : w=v
        · simpa only [hw,eq] using hu
        · exact (sep (by simpa only [hw] using other w eq)).elim
    have Ueq := Finset.Subset.antisymm inc rev
    have fresh : bin d (src i) (src j) ∉ U := fun hh => new_ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh))
    have h := live_size tail_
    rw [Finset.card_insert_of_notMem fresh,Ueq,card] at h
    omega

theorem cycleLower : ¬ PEqualNP.MetaComplexity.HasCircuitSize 5 edge 5 := by
  apply directSplit (noFive false)
  intro k h
  exact noFive true k (by omega)
def portIndex : Array Nat := #[5,5,5,5,5,0,3,1,4,2,5,5,5,0,1,5,3,5,4,2,5,0,1,5,5,5,4,2,5,3,0,5,5,5,1,4,5,3,5,2,5,5,0,1,2,5,5,4,5,3,5,5,0,1,5,3,5,4,2,5,5,0,1,2,5,5,4,5,3,5,0,5,5,2,1,4,5,5,3,5]
def graph10 (x : Fin 10 → Bool) : Bool := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)

abbrev Sector := Fin 8
def addr (s : Sector) (i : Fin 10) := portIndex.getD (10*s.val+i.val) 5
def embed (s : Sector) (x : Fin 5 → Bool) (i : Fin 10) :=
  if h : addr s i<5 then x ⟨addr s i,h⟩ else false
def addOne (z : Fin 10 → Bool) (j i : Fin 10) := z i || decide (i=j)
def trigger (s : Sector) (x : Fin 10 → Bool) : Bool :=
  (List.ofFn fun i : Fin 10 => decide (addr s i=5) && x i).any id
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem tableEight : ∀ s x, (edge x=true → graph10 (embed s x)=true ∧ trigger s (embed s x)=false) ∧
    (edge x=false → ∃ j : Fin 10, graph10 (addOne (embed s x) j)=false ∧ trigger s (addOne (embed s x) j)=true) := by decide +kernel
theorem repairMinor (s : Sector) (g : (Fin 10 → Bool) → Bool)
    (mono : ∀ x y, (∀ i, x i=true → y i=true) → g x=true → g y=true)
    (repair : ∀ z, graph10 z ≠ trigger s z → g z=graph10 z) :
    ∀ x, g (embed s x)=edge x := by
  intro x
  obtain ⟨a,b⟩ := tableEight s x
  cases h : edge x with
  | true =>
    obtain ⟨p,q⟩ := a h
    exact (repair _ (by rw [p,q]; decide)).trans p
  | false =>
    obtain ⟨j,p,q⟩ := b h
    have gz := (repair _ (by rw [p,q]; decide)).trans p
    cases gg : g (embed s x) with
    | false => rfl
    | true =>
      have le : ∀ i, embed s x i=true → addOne (embed s x) j i=true := by
        intro i hi
        simp [addOne,hi]
      have := mono _ _ le gg
      simp_all

def actualBank (s : Sector) := List.ofFn fun i : Fin 10 => inputs.getD (addr s i) zero
theorem bankEval (s : Sector) (r : Row) :
    List.ofFn (embed s (sample r))=(actualBank s).map (bit r) := by
  rw [actualBank,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  unfold embed
  split
  · rfl
  · rename_i h
    have hi : inputs.length ≤ addr s i := by change 5 ≤ addr s i; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hi,bit_zero]

theorem sane {u T k S} (run : Live u T k S) : ∀ a∈S, proper a := by
  induction run using Live.ind with
  | stop hp => simpa using hp
  | @binary k U a b d hd ha hb hab hf tail ih =>
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact ha
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hb
    exact ih _ (Finset.mem_insert_of_mem hv)

set_option maxRecDepth 8192 in
theorem bankFacts : ∀ s : Sector,
    (actualBank s).all plainWord=true ∧
    ∀ i : Fin 10, inputs.getD (addr s i) zero=zero ∨ inputs.getD (addr s i) zero ∈ inputs := by decide +kernel

theorem obstruction (s : Sector) (g : (Fin 10 → Bool) → Bool)
    (mono : ∀ x y, (∀ i, x i=true → y i=true) → g x=true → g y=true)
    (repair : ∀ z, graph10 z ≠ trigger s z → g z=graph10 z) :
    ¬ PEqualNP.MetaComplexity.HasCircuitSize 10 g 5 := by
  rintro ⟨C,legal,small,computes⟩
  have eq : (execute C.gates (actualBank s)).getD C.output zero=graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    have atR : bit r ((execute C.gates (actualBank s)).getD C.output zero) =
        (C.wires (List.ofFn (embed s (sample r)))).getD C.output false := by
      rw [←b_read,execute_bits _ _ _ (fun g hg => (legal g hg).1),bankEval]
      rfl
    exact atR.trans ((computes _).trans ((repairMinor s g mono repair _).trans (edge_table r).symm))
  have out := get_rep (u:=true) (execute C.gates (actualBank s)) C.output
  rw [eq] at out
  unfold Repr at out
  have pg : bit 0 graph=false := by decide +kernel
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract C.gates (actualBank s) legal (by intro h; cases h) graph_proper (out.resolve_right (fun h => h graph_proper))
  rw [nrm_map (bankFacts s).1] at sub
  have incl : ∀ a∈S, a∈inputs := by
    intro a ha
    obtain ⟨i,eqi⟩ := List.mem_ofFn.mp (show a∈actualBank s from sub a ha)
    rcases (bankFacts s).2 i with z | z
    · exact ((sane run a ha).1 (eqi.symm.trans z)).elim
    · exact eqi ▸ z
  have bank : S=inputs.toFinset := by
    apply Finset.Subset.antisymm
    · exact fun a h => List.mem_toFinset.mpr (incl a h)
    · intro a ha
      obtain ⟨i,rfl⟩ := identify a ha
      apply raw_required run inputs (src i) incl (absentRow670 i) (presentRow670 i) (requiredInputs.1 i)
      intro y hy ne
      obtain ⟨j,rfl⟩ := identify y (List.mem_toFinset.mpr hy)
      apply requiredInputs.2 i j
      rintro rfl
      exact ne rfl
  have len : C.gates.length≤5 := small
  have lim := List.countP_le_length (p:=fun a : Gate => !isNot a) (l:=C.gates)
  exact noFive true k (by omega) (bank ▸ run)
end PEqualNP.Outside.L_meta_9755.FiveCycle
