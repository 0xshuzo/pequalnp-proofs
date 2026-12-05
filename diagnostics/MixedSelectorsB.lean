import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.Reentry
open PEqualNP.ProofComplexity
variable {V J : Type} [DecidableEq V] [DecidableEq J]
abbrev X (V : Type) := V → Bool
def par (a : X V) (f : Finset V) := decide (Odd (f.filter (fun v => a v=true)).card)
def zero : X V := fun _ => false
@[simp] theorem par_zero (f : Finset V) : par zero f=false := by simp [par,zero]
abbrev Tickets (J V : Type) := Finset (J × Finset V)
def Good (A : X V → J → Prop) (T : Tickets J V) (D : LinClause V) (g : X V → J) :=
  (∀ x, ¬LinClauseSat x D → A x (g x)) ∧
  ∀ x, g x≠g zero → ∃ f, (g x,f)∈T ∧ par x f=true
def Ready (A : X V → J → Prop) (T : Tickets J V) (pi : List (LinClause V)) :=
  ∀ D∈pi, ∃ g, Good A T D g
noncomputable def charge (F : Set (LinClause V)) (pi : List (LinClause V)) : Nat := by
  classical exact (pi.filter (fun D => decide (D ∉ F))).length

theorem cons_ready {A : X V → J → Prop} {T : Tickets J V} {pi : List (LinClause V)} {D : LinClause V}
    (old : Ready A T pi) {g : X V → J} (fresh : Good A T D g) : Ready A T (D::pi) := by
  intro R h; rcases List.mem_cons.mp h with rfl | h
  · exact ⟨g,fresh⟩
  · exact old _ h
theorem old_input {F : Set (LinClause V)} {A : X V → J → Prop} {pi : List (LinClause V)} {D : LinClause V}
    (sup : ∀ C∈F, ∃ j, ∀ x, ¬LinClauseSat x C → A x j) (hD : D∈F)
    (ih : ∃ T, T.card≤charge F pi ∧ Ready A T pi) : ∃ T, T.card≤charge F (D::pi) ∧ Ready A T (D::pi) := by
  classical
  obtain ⟨T,small,ready⟩:=ih
  obtain ⟨j,ok⟩:=sup D hD
  exact ⟨T,by simpa [charge,List.filter_cons,hD] using small,cons_ready ready (g:=fun _ => j) ⟨ok,fun _ h=>(h rfl).elim⟩⟩

theorem res_side {C D R : LinClause V} (hr : IsLinResolvent C D R) (x : X V) (bad : ¬LinClauseSat x R) :
    if par x (Classical.choose hr) then ¬LinClauseSat x C else ¬LinClauseSat x D := by
  let f:=Classical.choose hr
  obtain ⟨_,_,he⟩:=Classical.choose_spec hr
  change if par x f then ¬LinClauseSat x C else ¬LinClauseSat x D
  by_cases odd : Odd (f.filter (fun v=>x v=true)).card
  · simp [par,odd]
    rintro ⟨q,hq,hs⟩
    apply bad; refine ⟨q,?_,hs⟩; rw [he]
    apply Finset.mem_union_left _; apply Finset.mem_erase.mpr
    refine ⟨?_,hq⟩; rintro rfl; exact Bool.noConfusion (hs.1 odd)
  · simp [par,odd]
    rintro ⟨q,hq,hs⟩
    apply bad; refine ⟨q,?_,hs⟩; rw [he]
    apply Finset.mem_union_right _; apply Finset.mem_erase.mpr
    refine ⟨?_,hq⟩; rintro rfl; exact odd (hs.2 rfl)

theorem encode (F : Set (LinClause V)) (A : X V → J → Prop)
    (sup : ∀ C∈F, ∃ j, ∀ x, ¬LinClauseSat x C → A x j) {pi : List (LinClause V)} (h : IsLinDerivation F pi) :
    ∃ T : Tickets J V, T.card≤charge F pi ∧ Ready A T pi := by
  classical
  induction h with
  | nil => exact ⟨∅,by simp,by simp [Ready]⟩
  | ax _ hD ih => exact old_input sup hD ih
  | @weak pi C D _ hC hw ih =>
    by_cases isAx : D ∈F
    · exact old_input sup isAx ih
    obtain ⟨T,hT,rd⟩:=ih
    obtain ⟨g,hg,gt⟩:=rd C hC
    refine ⟨T,?_,cons_ready rd (g:=g) ⟨fun x b => hg x (fun yes => b (hw x yes)),gt⟩⟩
    simpa [charge,List.filter_cons,isAx] using (Nat.le_succ_of_le hT)
  | @res pi C D R _ hC hD hr ih =>
    by_cases isAx : R ∈F
    · exact old_input sup isAx ih
    obtain ⟨T,hT,rd⟩:=ih
    obtain ⟨left,correctL,crossL⟩:=rd C hC
    obtain ⟨right,correctR,crossR⟩:=rd D hD
    let f:=Classical.choose hr
    let g (x : X V) := if par x f then left x else right x
    let U:=insert (left zero,f) T
    have sub : T⊆U := Finset.subset_insert _ _
    have base : g zero=right zero := by simp [g]
    have older : Ready A U pi := by
      intro B hB; obtain ⟨old,c,t⟩:=rd B hB
      refine ⟨old,c,?_⟩
      intro x d; obtain ⟨k,hk,hv⟩:=t x d
      exact ⟨k,sub hk,hv⟩
    refine ⟨U,?_,cons_ready older (g:=g) ⟨?_,?_⟩⟩
    · have cap:=Finset.card_insert_le (left zero,f) T
      have nxt : charge F (R::pi) = charge F pi + 1 := by simp [charge,List.filter_cons,isAx]
      dsimp [U]; omega
    · intro x b; have side:=res_side hr x b
      change (if par x f then ¬LinClauseSat x C else ¬LinClauseSat x D) at side
      cases hv : par x f with
      | false => exact (by simpa [g,hv] using correctR x (by simpa [hv] using side))
      | true => exact (by simpa [g,hv] using correctL x (by simpa [hv] using side))
    · intro x different
      cases hv : par x f with
      | false =>
        have neq : right x≠right zero := by simpa [g,hv] using different
        obtain ⟨k,hk,v⟩:=crossR _ neq
        exact ⟨k,by simpa [g,hv] using sub hk,v⟩
      | true =>
        by_cases eq : left x=left zero
        · exact ⟨f,by simp [U,g,hv,eq],hv⟩
        · obtain ⟨k,hk,v⟩:=crossL _ eq
          exact ⟨k,by simpa [g,hv] using sub hk,v⟩

theorem count (F : Set (LinClause V)) (A : X V → J → Prop)
    (sup : ∀ D∈F, ∃ j, ∀ x, ¬LinClauseSat x D → A x j) [Fintype J] [Nonempty J] (w : J → Fin 3 → X V)
    (forces : ∀ c r j, A (w c r) j → j=c)
    (even : ∀ c (f : Finset V), ∃ r, par (w c r) f=false)
    {pi : List (LinClause V)} (proof : IsLinDerivation F pi ∧ (∅ : LinClause V)∈pi) :
    2 * (Fintype.card J - 1) ≤ charge F pi := by
  classical
  obtain ⟨der,mem⟩:=proof
  obtain ⟨T,small,rd⟩:=encode F A sup der
  obtain ⟨g,cor,cross⟩:=rd ∅ mem
  have val (c : J) (r : Fin 3) : g (w c r)=c :=
    forces c r _ (cor _ (by simp [LinClauseSat]))
  let K := (Finset.univ : Finset J).erase (g zero)
  let B (c : J) := T.filter (fun t=>t.1=c)
  have fibers (c : J) (hc : c∈K) : 2≤(B c).card := by
    have ne := (Finset.mem_erase.mp hc).1
    have enter (r : Fin 3) : ∃ f, (c,f)∈T ∧ par (w c r) f=true := by
      simpa only [val] using cross (w c r) (by rw [val]; exact ne)
    obtain ⟨f,hf,_⟩:=enter 0
    obtain ⟨r,off⟩:=even c f
    obtain ⟨k,hk,on⟩:=enter r
    have neq : f≠k := by rintro rfl; rw [off] at on; contradiction
    have sub : ({(c,f),(c,k)} : Finset (J × Finset V)) ⊆ B c := by
      intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨hf,rfl⟩
      · exact Finset.mem_filter.mpr ⟨hk,rfl⟩
    simpa [neq] using Finset.card_le_card sub
  have all : (∑ c : J,(B c).card) = T.card :=
    (Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=T) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have low := Finset.sum_le_sum fibers
  have more : (∑ c∈K,(B c).card) ≤ ∑ c : J,(B c).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have ksize : K.card=Fintype.card J-1 := by simp [K]
  have twice : 2*K.card ≤ ∑ c∈K,(B c).card := by simpa [Nat.mul_comm] using low
  omega
end PEqualNP.Outside.L_pcx_134_aux.Reentry
namespace PEqualNP.Outside.L_pcx_134_aux.PairData
open PEqualNP.ProofComplexity
def satB {V : Type} (a : V → Bool) (C : LinClause V) : Bool :=
  decide (∃ q ∈ C, decide (Odd (q.1.filter (fun v => a v = true)).card) = q.2)

theorem satB_iff {V : Type} (a : V → Bool) (C : LinClause V) :
    satB a C = true ↔ LinClauseSat a C := by
  unfold satB LinClauseSat LinEqSat
  simp only [decide_eq_true_eq]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rcases q with ⟨f, b⟩
  cases b <;> simp

abbrev Variable := Fin 5 × Fin 2
abbrev Assignment := Variable → Bool

structure Collision where
  left : Fin 5
  right : Fin 5
  hole : Fin 4
  ordered : left < right
  deriving DecidableEq

def otherHoles (h : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter (· != h)

def otherRank (i j p : Fin 5) : ℕ :=
  ((List.finRange 5).filter (fun q => decide (q < p) && q != i && q != j)).length

def sampleHole (i j : Fin 5) (h : Fin 4) (phase : Fin 3) (p : Fin 5) : Fin 4 :=
  if p = i ∨ p = j then h else (otherHoles h).getD ((otherRank i j p + phase.val) % 3) h

def sample (c : Collision) (phase : Fin 3) : Assignment :=
  fun v => (sampleHole c.left c.right c.hole phase v.1).val.testBit v.2.val

def allIn (h : Fin 4) : Assignment := fun v => h.val.testBit v.2.val

theorem sample_hole_facts : ∀ (i j : Fin 5) (h : Fin 4) (r : Fin 3), i < j →
    sampleHole i j h r i = h ∧ sampleHole i j h r j = h ∧
    ∀ p q : Fin 5, p < q →
      (sampleHole i j h r p = sampleHole i j h r q ↔ p = i ∧ q = j) := by
  decide +kernel

theorem bit_geometry : ∀ (i j : Fin 5) (h : Fin 4) (p : Fin 5) (b : Fin 2), i < j →
    ((∀ r : Fin 3, (sampleHole i j h r p).val.testBit b.val = h.val.testBit b.val) ↔
      p = i ∨ p = j) ∧
    ((sampleHole i j h 0 p).val.testBit b.val ^^
      ((sampleHole i j h 1 p).val.testBit b.val ^^
        (sampleHole i j h 2 p).val.testBit b.val)) = h.val.testBit b.val := by
  decide +kernel

theorem sample_bits_xor (c : Collision) (v : Variable) :
    (sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole v :=
  (bit_geometry c.left c.right c.hole v.1 v.2 c.ordered).2

def parity (f : Finset Variable) (a : Assignment) : Bool :=
  decide (Odd (f.filter (fun v => a v = true)).card)

theorem parity_insert (a : Assignment) (f : Finset Variable) (v : Variable)
    (fresh : v ∉ f) : parity (insert v f) a = (a v ^^ parity f a) := by
  cases hv : a v
  · simp [parity, Finset.filter_insert, hv]
  · simp [parity, Finset.filter_insert, hv, Finset.card_insert_of_notMem,
      (show v ∉ f.filter (fun v => a v = true) from fun hm => fresh (Finset.mem_of_mem_filter v hm)),
      Nat.odd_add_one]
    let n := (f.filter (fun v => a v = true)).card
    change decide (Even n) = !decide (Odd n)
    by_cases ho : Odd n
    · have he : ¬ Even n := fun h => (Nat.not_odd_iff_even.mpr h) ho
      simp [ho, he]
    · have he : Even n := Nat.not_odd_iff_even.mp ho
      simp [ho, he]

theorem parity_xor (f : Finset Variable) (a b : Assignment) :
    parity f (fun v => a v ^^ b v) = (parity f a ^^ parity f b) := by
  classical
  induction f using Finset.induction_on with
  | empty => simp [parity]
  | insert v f fresh ih =>
    rw [parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, ih]
    cases a v <;> cases b v <;> cases parity f a <;> cases parity f b <;> rfl

theorem allIn_follows (c : Collision) (f : Finset Variable) (b : Bool)
    (agrees : ∀ r : Fin 3, parity f (sample c r) = b) :
    parity f (allIn c.hole) = b := by
  have eq : (fun v => sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole :=
    funext (sample_bits_xor c)
  rw [← eq, parity_xor, parity_xor, agrees 0, agrees 1, agrees 2]
  cases b <;> rfl

def p : Fin 10 → Fin 5 := ![0,0,0,0,1,1,1,2,2,3]
def q : Fin 10 → Fin 5 := ![1,2,3,4,2,3,4,3,4,4]

theorem ordered : ∀ k : Fin 10, p k<q k := by decide +kernel
def key (k : Fin 10) (h : Fin 4) : Collision := ⟨p k,q k,h,ordered k⟩
def guard (k : Fin 10) : LinClause Variable :=
  {({(p k,0),(q k,0)},true),({(p k,1),(q k,1)},true)}
def w (k : Fin 10) (r : Fin 3) := sample (key k 0) r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem witness : ∀ c r j, satB (w c r) (guard j)=decide (j≠c) := by decide +kernel
theorem forces (c : Fin 10) (r : Fin 3) (j : Fin 10) (h : ¬LinClauseSat (w c r) (guard j)) : j=c := by
  by_contra n
  exact h (satB_iff _ _ |>.mp (by rw [witness];simp [n]))
theorem even (c : Fin 10) (f : Finset Variable) : ∃ r, parity f (w c r)=false := by
  by_contra bad
  have all (r : Fin 3) : parity f (w c r)=true := by
    cases eq : parity f (w c r) with
    | false => exact (bad ⟨r,eq⟩).elim
    | true => rfl
  have eq:=allIn_follows (key c 0) f true all
  have zz : allIn (key c 0).hole=(fun _ => false) := by
    funext v; simp [allIn,key]
  rw [zz] at eq
  simp [parity] at eq
end PEqualNP.Outside.L_pcx_134_aux.PairData
namespace PEqualNP.Outside.L_pcx_134_aux.Reentry
open PEqualNP.ProofComplexity PairData
def pairLocal : Set (LinClause Variable) :=
  {D | ∃ k : Fin 10, ∀ x, ¬LinClauseSat x D → ¬LinClauseSat x (guard k)}
theorem all_local_free {pi : List (LinClause Variable)} (ref : IsLinDerivation pairLocal pi ∧ (∅ : LinClause Variable)∈pi) : 18 ≤ charge pairLocal pi := by
  have h:=count pairLocal (fun x k => ¬LinClauseSat x (guard k)) (fun _ mem => mem)
    w forces (fun c f=>even c f) ref
  simpa using h

def bits (h : Fin 4) : Fin 2 → Bool := fun b => h.val.testBit b.val

def holeOf (a : Fin 2 → Bool) : Fin 4 :=
  if a 1 then (if a 0 then 3 else 2) else (if a 0 then 1 else 0)

theorem bits_hole (a : Fin 2 → Bool) : bits (holeOf a) = a := by
  funext b
  cases h0 : a 0 <;> cases h1 : a 1 <;> fin_cases b <;> simp [holeOf, bits, h0, h1] <;> rfl

theorem hole_bits : ∀ h : Fin 4, holeOf (bits h) = h := by decide +kernel

theorem bits_injective : Function.Injective bits := by
  intro h k eq
  rw [← hole_bits h, ← hole_bits k, eq]

def pairClause (i j : Fin 5) (a : Fin 2 → Bool) : Clause Variable :=
  Finset.univ.image (fun b : Fin 2 => ((i, b), !a b)) ∪
    Finset.univ.image (fun b : Fin 2 => ((j, b), !a b))

def OriginalClause (c : Collision) : LinClause Variable :=
  linOfClause (pairClause c.left c.right (bits c.hole))

abbrev Formula := (fun C => linOfClause C) '' BPHP 5 2

theorem Collision.mem_formula (c : Collision) : OriginalClause c ∈ Formula :=
  ⟨pairClause c.left c.right (bits c.hole), ⟨c.left, c.right, bits c.hole, c.ordered.ne, rfl⟩, rfl⟩

theorem clause_key {D : LinClause Variable} (mem : D ∈ Formula) :
    ∃ c : Collision, D = OriginalClause c := by
  obtain ⟨D0, ⟨i, j, a, hne, rfl⟩, rfl⟩ := mem
  rcases lt_or_gt_of_ne hne with forward | backward
  · exact ⟨⟨i, j, holeOf a, forward⟩, by simp [OriginalClause, pairClause, bits_hole]⟩
  · exact ⟨⟨j, i, holeOf a, backward⟩, by simp [OriginalClause, pairClause, bits_hole, Finset.union_comm]⟩

theorem singleton_iff (v : Variable) (s : Bool) (a : Assignment) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases hv : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, hv]

theorem falsifies_pair_iff (i j : Fin 5) (b : Fin 2 → Bool) (a : Assignment) :
    ¬ LinClauseSat a (linOfClause (pairClause i j b)) ↔
      (∀ q, a (i, q) = b q) ∧ (∀ q, a (j, q) = b q) := by
  have eval : LinClauseSat a (linOfClause (pairClause i j b)) ↔
      (∃ q, a (i, q) = !(b q)) ∨ (∃ q, a (j, q) = !(b q)) := by
    unfold LinClauseSat linOfClause pairClause
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, (⟨q, rfl⟩ | ⟨q, rfl⟩), rfl⟩, sat⟩
      · exact Or.inl ⟨q, (singleton_iff _ _ _).mp sat⟩
      · exact Or.inr ⟨q, (singleton_iff _ _ _).mp sat⟩
    · rintro (⟨q, e⟩ | ⟨q, e⟩)
      · exact ⟨_, ⟨_, Or.inl ⟨q, rfl⟩, rfl⟩, (singleton_iff _ _ _).mpr e⟩
      · exact ⟨_, ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩, (singleton_iff _ _ _).mpr e⟩
  rw [eval]
  constructor
  · intro hn
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have no : a (i, q) ≠ !(b q) := fun e => hn (Or.inl ⟨q, e⟩)
      cases hv : a (i, q) <;> cases hb : b q <;> simp_all
    · have no : a (j, q) ≠ !(b q) := fun e => hn (Or.inr ⟨q, e⟩)
      cases hv : a (j, q) <;> cases hb : b q <;> simp_all
  · rintro ⟨l, r⟩ (⟨q, e⟩ | ⟨q, e⟩)
    · have eq := l q; rw [eq] at e; cases h : b q <;> simp [h] at e
    · have eq := r q; rw [eq] at e; cases h : b q <;> simp [h] at e


theorem eq_not_odd (x : Assignment) (u v : Variable) (uv : u≠v) (same : x u=x v) :
    ¬LinEqSat x ({u,v},true) := by
  cases hv : x v <;> simp [LinEqSat,Finset.filter_insert,Finset.filter_singleton,same,hv,uv]
theorem guard_false_of_agree (c : Fin 10) (x : Assignment) (same : ∀ b : Fin 2, x (p c,b)=x (q c,b)) :
    ¬LinClauseSat x (guard c) := by
  rintro ⟨a,ha,hs⟩
  have uv (b : Fin 2) : (p c,b)≠(q c,b) := fun h => (ordered c).ne (congrArg Prod.fst h)
  change a ∈ ({({(p c,0),(q c,0)},true),({(p c,1),(q c,1)},true)} : LinClause Variable) at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact eq_not_odd x _ _ (uv 0) (same 0) hs
  · exact eq_not_odd x _ _ (uv 1) (same 1) hs
theorem BPHP_local : Formula ⊆ pairLocal := by
  intro D hD
  obtain ⟨c,rfl⟩:=clause_key hD
  obtain ⟨k,hi,hj⟩ := (by decide +kernel : ∀ i j : Fin 5, i<j → ∃ k : Fin 10, p k=i ∧ q k=j) c.left c.right c.ordered
  refine ⟨k,?_⟩
  intro x bad
  obtain ⟨e,g⟩:=(falsifies_pair_iff _ _ _ _).mp bad
  apply guard_false_of_agree
  intro b; rw [hi,hj,e b,g b]
theorem lift_der {F G : Set (LinClause Variable)} (mono : F⊆G) {pi : List (LinClause Variable)}
    (h : IsLinDerivation F pi) : IsLinDerivation G pi := by
  induction h with
  | nil => exact .nil
  | ax _ mem ih => exact .ax ih (mono mem)
  | res _ hC hD hr ih => exact .res ih hC hD hr
  | weak _ hC hr ih => exact .weak ih hC hr
theorem eighteen_nonlocal (pi : List (LinClause Variable)) (h : IsLinRefutation (BPHP 5 2) pi) :
    18≤charge pairLocal pi := all_local_free ⟨lift_der BPHP_local h.1,h.2⟩
end PEqualNP.Outside.L_pcx_134_aux.Reentry

namespace PEqualNP.Outside.L_pcx_134_aux.Reentry
open PEqualNP.ProofComplexity PairData

/-- Each output other than the base color needs one ticket. A marked output needs
two when every linear form vanishes on some one of its forced private boards. -/
theorem mixed_count {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype J] [Nonempty J]
    (F : Set (LinClause V)) (A : X V → J → Prop)
    (sup : ∀ C∈F, ∃ j, ∀ x, ¬LinClauseSat x C → A x j)
    (w : J → Fin 3 → X V) (forced : ∀ c r j, A (w c r) j → j=c)
    (marked : Finset J) (even : ∀ c∈marked, ∀ f : Finset V, ∃ r, par (w c r) f=false)
    {pi : List (LinClause V)} (ref : IsLinDerivation F pi ∧ (∅ : LinClause V)∈pi) :
    Fintype.card J + marked.card ≤ charge F pi + 2 := by
  classical
  obtain ⟨T,cap,rd⟩:=encode F A sup ref.1
  obtain ⟨g,correct,cross⟩:=rd ∅ ref.2
  let K := (Finset.univ : Finset J).erase (g zero)
  let H := marked.erase (g zero)
  let B (j : J) := T.filter (fun t=>t.1=j)
  have val (c : J) (r : Fin 3) : g (w c r)=c :=
    forced c r _ (correct _ (by simp [LinClauseSat]))
  have enter (c : J) (hc : c≠g zero) (r : Fin 3) :
      ∃ f, (c,f)∈T ∧ par (w c r) f=true := by
    simpa only [val] using cross (w c r) (by rw [val]; exact hc)
  have per (c : J) (hc : c∈K) : 1 + (if c∈H then 1 else 0) ≤ (B c).card := by
    have neq := (Finset.mem_erase.mp hc).1
    obtain ⟨f,hf,_⟩ := enter c neq 0
    by_cases hm : c∈H
    · obtain ⟨r,off⟩ := even c (Finset.mem_erase.mp hm).2 f
      obtain ⟨k,hk,on⟩ := enter c neq r
      have unequal : f≠k := by rintro rfl; rw [off] at on; contradiction
      have sub : ({(c,f),(c,k)} : Finset (J × Finset V)) ⊆ B c := by
        intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨hf,rfl⟩
        · exact Finset.mem_filter.mpr ⟨hk,rfl⟩
      simpa [hm,unequal] using Finset.card_le_card sub
    · have pos : 0 < (B c).card :=
        Finset.card_pos.mpr ⟨(c,f),Finset.mem_filter.mpr ⟨hf,rfl⟩⟩
      simpa [hm] using pos
  have total : (∑ c : J, (B c).card)=T.card :=
    (Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=T) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have bound := Finset.sum_le_sum per
  have upper : (∑ c∈K, (B c).card) ≤ ∑ c : J, (B c).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have subH : H⊆K := by intro c hc; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hc).1,Finset.mem_univ _⟩
  have filt : K.filter (fun c => c∈H) = H := by
    ext c
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨subH h,h⟩⟩
  have lhs : (∑ c∈K, (1+(if c∈H then 1 else 0) : ℕ))=K.card+H.card := by
    rw [Finset.sum_add_distrib]
    have inter : K ∩ H = H := by
      ext c; exact ⟨fun h => (Finset.mem_inter.mp h).2, fun h => Finset.mem_inter.mpr ⟨subH h,h⟩⟩
    simp [inter]
  have big : marked.card ≤ H.card+1 := by
    by_cases h : g zero∈marked
    · simpa only [H,Finset.card_erase_add_one h] using Nat.le_refl marked.card
    · simp [H,Finset.erase_eq_of_notMem h]
  have ksize : K.card=Fintype.card J - 1 := by simp [K]
  omega

abbrev Label := Fin 10 × Fin 4
def witnessLabel (j : Label) (r : Fin 3) := sample (key j.1 j.2) r
def markZero : Finset Label := Finset.univ.filter (fun j => j.2=0)
def privateOnly : Set (LinClause Variable) :=
  {D | ∃ c : Label, ∀ j r, ¬LinClauseSat (witnessLabel j r) D → j=c}
def traceColor (a : Assignment) (c : Label) : Prop :=
  ∀ j r, a=witnessLabel j r → j=c
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem only_raw : ∀ (c j : Label) (r : Fin 3), satB (witnessLabel j r) (OriginalClause (key c.1 c.2)) =
    decide (j≠c) := by decide +kernel
theorem raw_private : Formula ⊆ privateOnly := by
  intro D hD
  obtain ⟨c,rfl⟩:=clause_key hD
  obtain ⟨k,l,qk⟩:=(by decide +kernel : ∀ i j : Fin 5, i<j → ∃ k : Fin 10, p k=i ∧ q k=j) c.left c.right c.ordered
  have ek : OriginalClause c = OriginalClause (key k c.hole) := by
    simp [OriginalClause,key,l,qk]
  refine ⟨(k,c.hole),?_⟩
  intro j r bad
  by_contra unequal
  apply bad
  apply (satB_iff _ _).mp
  rw [ek,show satB (witnessLabel j r) (OriginalClause (key k c.hole)) =
       decide (j≠(k,c.hole)) from only_raw (k,c.hole) j r]
  simp [unequal]
theorem forty_eight (pi : List (LinClause Variable)) (h : IsLinRefutation (BPHP 5 2) pi) :
    48≤ charge privateOnly pi := by
  have native : IsLinDerivation privateOnly pi := lift_der raw_private h.1
  have low := mixed_count privateOnly traceColor (fun C hc => by
    obtain ⟨c,which⟩:=hc
    refine ⟨c,?_⟩
    intro x bad j r eq
    exact which j r (eq ▸ bad))
    witnessLabel (fun c r j forcing=>(forcing c r rfl).symm) markZero
    (fun c hc f=>by
      rcases c with ⟨k,hole⟩
      have eq : hole=0 := (Finset.mem_filter.mp hc).2
      subst hole
      exact PairData.even k f) ⟨native,h.2⟩
  have n : Fintype.card Label=40 := by decide
  have m : markZero.card=10 := by decide
  omega
end PEqualNP.Outside.L_pcx_134_aux.Reentry
