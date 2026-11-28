import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_178_affine


def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (smear 16 (a &&& q)))))).testBit 0

theorem smear_xor (s a b : Nat) :
    smear s (a ^^^ b) = smear s a ^^^ smear s b := by
  simp only [smear, Nat.shiftRight_xor_distrib]
  ac_rfl

theorem parity_left (a b q : Nat) :
    parity (a ^^^ b) q = (parity a q ^^ parity b q) := by
  simp only [parity, Nat.and_xor_distrib_right, smear_xor, Nat.testBit_xor]

theorem parity_right (a b q : Nat) :
    parity q (a ^^^ b) = (parity q a ^^ parity q b) := by
  simp only [parity, Nat.and_xor_distrib_left, smear_xor, Nat.testBit_xor]

def span : List Nat -> List Nat
  | [] => [0]
  | b :: bs => let xs := span bs; xs ++ xs.map (fun x => x ^^^ b)

theorem span_map (g : Nat -> Nat) (g0 : g 0 = 0)
    (gxor : ∀ x y, g (x ^^^ y) = g x ^^^ g y)
    (bs : List Nat) (x : Nat) (hx : x ∈ span bs) :
    g x ∈ span (bs.map g) := by
  induction bs generalizing x with
  | nil =>
    simp [span] at hx
    subst x
    simp [span, g0]
  | cons b bs ih =>
    simp only [span, List.map_cons, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl (ih x hx)
    · exact Or.inr ⟨g y, ih y hy, (gxor y b).symm⟩

theorem span_filter (bs : List Nat) (x : Nat) (hx : x ∈ span bs) :
    x ∈ span (bs.filter (fun b => b != 0)) := by
  induction bs generalizing x with
  | nil => simpa using hx
  | cons b bs ih =>
    simp only [span, List.mem_append, List.mem_map] at hx
    by_cases hb : b = 0
    · subst b
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false]
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact ih x hx
      · simpa using ih y hy
    · have hb' : (b != 0) = true := by simpa using hb
      simp only [List.filter_cons, hb', ite_true, span, List.mem_append, List.mem_map]
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact Or.inl (ih x hx)
      · exact Or.inr ⟨y, ih y hy, rfl⟩

def correct (a b x : Nat) : Nat := if parity a x then x ^^^ b else x

theorem correct_zero (a b : Nat) : correct a b 0 = 0 := by
  simp [correct, parity, smear]

theorem correct_xor (a b x y : Nat) :
    correct a b (x ^^^ y) = correct a b x ^^^ correct a b y := by
  cases hx : parity a x <;> cases hy : parity a y <;>
    simp [correct, parity_right, hx, hy] <;> try ac_rfl
  calc
    x ^^^ y = (x ^^^ y) ^^^ (b ^^^ b) := by simp
    _ = _ := by ac_rfl

def basisStep (a : Nat) (bs : List Nat) : List Nat :=
  match bs.find? (parity a) with
  | none => bs
  | some b => (bs.map (correct a b)).filter (fun v => v != 0)

theorem step_sound (a : Nat) (bs : List Nat) (q : Nat)
    (hmem : q ∈ span bs) (heven : parity a q = false) :
    q ∈ span (basisStep a bs) := by
  unfold basisStep
  split
  next => exact hmem
  next b _ =>
    have h := span_map (correct a b) (correct_zero a b) (correct_xor a b) bs q hmem
    exact span_filter _ _ (by simpa [correct, heven] using h)

open PEqualNP.ProofComplexity
abbrev V := Fin 5 × Fin 4

def idx (v : V) : Nat := 4 * v.1.val + v.2.val
def assignment (a : Nat) (v : V) : Bool := a.testBit (idx v)
def formMask (S : Finset V) : Nat := S.fold (· ^^^ ·) 0 (fun v => 2 ^ idx v)

theorem idx_lt (v : V) : idx v < 20 := by
  have h₁ := v.1.isLt
  have h₂ := v.2.isLt
  unfold idx
  omega

theorem idx_inj : Function.Injective idx := by
  intro v w h
  have hv := v.2.isLt
  have hw := w.2.isLt
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mask_insert (S : Finset V) {v : V} (h : v ∉ S) :
    formMask (insert v S) = 2 ^ idx v ^^^ formMask S := by
  simp [formMask, Finset.fold_insert h]

theorem mask_lt (S : Finset V) : formMask S < 1048576 := by
  change formMask S < 2 ^ 20
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert v S h ih =>
    rw [mask_insert S h]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) (idx_lt v)) ih

theorem bit_mask (S : Finset V) (v : V) :
    (formMask S).testBit (idx v) = decide (v ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert w S h ih =>
    rw [mask_insert S h, Nat.testBit_xor, Nat.testBit_two_pow, ih]
    by_cases hw : v = w
    · subst w
      simp [h]
    · have hidx : idx w ≠ idx v := fun e => hw (idx_inj e.symm)
      simp [hidx, hw]

theorem mask_nz {S : Finset V} (h : S.Nonempty) : formMask S ≠ 0 := by
  obtain ⟨v,hv⟩ := h
  intro hz
  have h' := bit_mask S v
  simp [hz,hv] at h'

theorem parity_unit (a j : Nat) (hj : j < 20) : parity a (2 ^ j) = a.testBit j := by
  have hb : a &&& (2 ^ j) = if a.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : j = i
    · subst i
      cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow]
    · cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow, h]
  have hp : ∀ k : Fin 20, parity (2 ^ k.val) (2 ^ k.val) = true := by decide +kernel
  have hs := hp ⟨j,hj⟩
  unfold parity at hs ⊢
  rw [hb]
  cases ht : a.testBit j
  · simp [smear]
  · simpa only [ht, ite_true, Nat.and_self] using hs

theorem parity_form (a : Nat) (S : Finset V) :
    parity a (formMask S) = decide (Odd (S.filter (fun v => assignment a v = true)).card) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask,parity,smear]
  | @insert v S h ih =>
    rw [mask_insert S h, parity_right, parity_unit _ _ (idx_lt v), ih]
    change (assignment a v ^^ _) = _
    cases hv : assignment a v with
    | false => simp [Finset.filter_insert,hv]
    | true =>
      have hv' : v ∉ S.filter (fun w => assignment a w = true) := by
        intro hh
        exact h (Finset.mem_filter.mp hh).1
      rw [Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem hv']
      cases hd : decide (Odd (S.filter (fun w => assignment a w = true)).card) with
      | false =>
        have ho : ¬ Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_false hd
        have he : Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]
      | true =>
        have ho : Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_true hd
        have he : ¬ Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]

theorem linEqSat_iff (a : Nat) (e : LinEq V) :
    LinEqSat (assignment a) e ↔ parity a (formMask e.1) = e.2 := by
  rw [parity_form]
  unfold LinEqSat
  cases he : e.2 <;> simp [he]

theorem flat_closed (D : LinClause V) (x y z : Nat)
    (hx : ¬ LinClauseSat (assignment x) D) (hy : ¬ LinClauseSat (assignment y) D)
    (hz : ¬ LinClauseSat (assignment z) D) :
    ¬ LinClauseSat (assignment (x ^^^ y ^^^ z)) D := by
  rintro ⟨e,he,sat⟩
  have no (a : Nat) (h : ¬ LinClauseSat (assignment a) D) :
      parity a (formMask e.1) ≠ e.2 := fun eq => h ⟨e,he,(linEqSat_iff _ _).2 eq⟩
  have nx := no x hx
  have ny := no y hy
  have nz := no z hz
  have val := (linEqSat_iff _ _).1 sat
  rw [parity_left,parity_left] at val
  cases heq : e.2 <;> cases h1 : parity x (formMask e.1) <;> cases h2 : parity y (formMask e.1) <;>
    cases h3 : parity z (formMask e.1) <;> simp_all



abbrev Key := Fin 45
abbrev Row := Fin 5
abbrev Hole := Fin 4
def rowKey (i : Row) : Key := ⟨i.val,by omega⟩
def pairPos (i j : Row) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  a * (9-a) / 2 + (b-a-1)
def edgeKey (i j : Row) (h : Hole) : Key := ⟨(5 + 10*h.val + pairPos i j)%45,Nat.mod_lt _ (by decide)⟩
theorem edgeSymm (i j : Row) (h : Hole) : edgeKey i j h = edgeKey j i h := by
  simp [edgeKey,pairPos,min_comm,max_comm]
def ij : Array (Row × Row) := #[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def bad (x : Nat) (k : Key) : Bool :=
  if k.val < 5 then ((x >>> (4*k.val)) &&& 15) == 0
  else let v := ij[(k.val-5)%10]!
       let h := (k.val-5)/10
       x.testBit (4*v.1.val+h) && x.testBit (4*v.2.val+h)

def onlyMask (m x : Nat) := (List.finRange 45).all fun k => !(bad x k) || m.testBit k.val
def noHit (m x : Nat) := (List.finRange 45).all fun k => !(bad x k) || !m.testBit k.val
def miss (C : LinClause V) (a : Nat) := ¬ LinClauseSat (assignment a) C


def triples : Array (Nat × Nat × Nat) := #[(149521,149521,149521),(84002,84002,84002),(75844,75844,75844),(74888,74888,74888),(147840,149520,149521),(82560,84000,84002),(74880,75840,75844),(74880,75840,74888),(136320,149520,149521),(74880,84000,84002),(75840,82560,75844),(74880,98880,74888),(74880,149520,149521),(84000,136320,84002),(75840,266880,75844),(74880,528960,74888),(147840,149520,147841),(82560,84000,82562),(74880,75840,74884),(74880,75840,75848),(147841,147841,147841),(82562,82562,82562),(74884,74884,74884),(75848,75848,75848),(136320,147840,147841),(74880,82560,82562),(74880,82560,74884),(75840,98880,75848),(74880,147840,147841),(82560,136320,82562),(74880,266880,74884),(75840,528960,75848),(136320,149520,136321),(74880,84000,74882),(75840,82560,82564),(74880,98880,98888),(136320,147840,136321),(74880,82560,74882),(74880,82560,82564),(75840,98880,98888),(136321,136321,136321),(74882,74882,74882),(82564,82564,82564),(98888,98888,98888),(74880,136320,136321),(74880,136320,74882),(82560,266880,82564),(98880,528960,98888),(74880,149520,74881),(84000,136320,136322),(75840,266880,266884),(74880,528960,528968),(74880,147840,74881),(82560,136320,136322),(74880,266880,266884),(75840,528960,528968),(74880,136320,74881),(74880,136320,136322),(82560,266880,266884),(98880,528960,528968),(74881,74881,74881),(136322,136322,136322),(266884,266884,266884),(528968,528968,528968)]
def crosses : Array (Nat × Nat × Nat) := #[(0,0,0),(74881,74882,74883),(74881,74884,74885),(74881,74888,74889),(74881,74882,74883),(0,0,0),(74882,74884,74886),(74882,74888,74890),(74881,74884,74885),(74882,74884,74886),(0,0,0),(74884,74888,74892),(74881,74888,74889),(74882,74888,74890),(74884,74888,74892),(0,0,0)]
def colKey (p h : Fin 4) : Key := ⟨5+10*h.val+p.val,by omega⟩
def Col (k : Key) (h : Fin 4) := ∃ p : Fin 4, k=colKey p h
def Star (k : Key) := ∃ h : Fin 4, Col k h
instance (k : Key) (h : Fin 4) : Decidable (Col k h) := inferInstanceAs (Decidable (∃ p : Fin 4, k=colKey p h))
instance (k : Key) : Decidable (Star k) := inferInstanceAs (Decidable (∃ h : Fin 4, Col k h))
def Limited (a : Nat) (s : Key → Prop) := ∀ k : Key, bad a k=true → s k
def Bounds (A : Finset Key) (D : LinClause V) :=
  (∀ a,Limited a (· ∈ A) → miss D a) ∧ (∀ a,miss D a → ∃ k∈A,bad a k=true)
def triple (p q h : Fin 4) := triples[16*p.val+4*q.val+h.val]!
def cross (h k : Fin 4) := crosses[4*h.val+k.val]!
def allKeys (a : Nat) (f : Key → Bool) := (List.finRange 45).all (fun k => !(bad a k) || f k)
theorem allKeys_spec (a : Nat) (P : Key → Prop) [DecidablePred P] (u : allKeys a (fun k => decide (P k))=true) :
    Limited a P := by
  intro k hk
  have g := List.all_eq_true.mp u k (List.mem_finRange k)
  simpa [hk] using g
def tripTest (v : Nat × Nat × Nat) (s t : Key → Bool) :=
  allKeys v.1 s && allKeys v.2.1 s && allKeys v.2.2 s && allKeys (v.1 ^^^ v.2.1 ^^^ v.2.2) t
def rowTest (p q h : Fin 4) := tripTest (triple p q h)
  (fun k => decide (k=0 ∨ k=colKey p h)) (fun k => decide (k=colKey q h))
def crossTest (h k : Fin 4) := tripTest (cross h k)
  (fun i => decide (Col i h ∨ Col i k)) (fun i => decide (¬Star i))
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem rowsGood (p : Fin 4) : ∀ q h : Fin 4,rowTest p q h=true := by
  fin_cases p <;> decide +kernel
theorem columnsGood : ∀ h k : Fin 4,h≠k → crossTest h k=true := by decide +kernel
theorem propagate {A : Finset Key} {D : LinClause V} (bd : Bounds A D)
    (v : Nat × Nat × Nat) (s t : Key → Prop) [DecidablePred s] [DecidablePred t]
    (data : tripTest v (fun k => decide (s k)) (fun k => decide (t k))=true)
    (sub : ∀k,s k → k∈A) : ∃k∈A,t k := by
  simp only [tripTest,Bool.and_eq_true] at data
  have m (x : Nat) (proof : allKeys x (fun k => decide (s k))=true) : miss D x :=
    bd.1 x (fun j hj => sub j (allKeys_spec x s proof j hj))
  obtain ⟨j,hj,b⟩ := bd.2 _ (flat_closed D _ _ _ (m _ data.1.1.1) (m _ data.1.1.2) (m _ data.1.2))
  exact ⟨j,hj,allKeys_spec _ t data.2 j b⟩
theorem fullColumn {A : Finset Key} {D : LinClause V} (bd : Bounds A D) (row : (0:Key)∈A)
    (p h : Fin 4) (used : colKey p h∈A) (q : Fin 4) : colKey q h∈A := by
  obtain ⟨j,hj,rfl⟩ := propagate bd (triple p q h) (fun i => i=0 ∨ i=colKey p h) (fun i => i=colKey q h) (rowsGood p q h) (fun i e => by
    change i=0 ∨ i=colKey p h at e
    rcases e with rfl|rfl <;> assumption)
  exact hj
theorem oneColumn {A : Finset Key} {D : LinClause V} (bd : Bounds A D)
    (onlyStar : ∀i∈A,Star i) (h k : Fin 4)
    (a : ∀p,colKey p h∈A) (b : ∀p,colKey p k∈A) : h=k := by
  by_contra ne
  obtain ⟨j,hj,non⟩ := propagate bd (cross h k) (fun i => Col i h ∨ Col i k) (fun i => ¬Star i) (columnsGood h k ne) (fun i e => by
    change Col i h ∨ Col i k at e
    rcases e with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact a p
    · exact b p)
  exact non (onlyStar j hj)
end PEqualNP.Outside.L_pcx_178_affine
namespace PEqualNP.Outside.L_pcx_178_affine
open PEqualNP.ProofComplexity
def Neg (D : LinClause V) := ∀ e∈D,e.2=false
def inBank (A : Finset Key) := ∀i∈A,i=0 ∨ Star i

inductive Priced : Finset Key → LinClause V → Nat → Prop
| raw (k : Key) (D : LinClause V) (negative : k≠0 → Neg D) (bd : Bounds {k} D) : Priced {k} D 0
| weak {A C n} (t : Priced A C n) (D : LinClause V)
    (sem : ∀x, LinClauseSat x C → LinClauseSat x D) (bd : Bounds A D) : Priced A D (n+1)
| fork {A B C D n m} (t : Priced A C n) (u : Priced B D m) (E : LinClause V)
    (apart : Disjoint A B) (res : IsLinResolvent C D E) (bd : Bounds (A∪B) E) :
    Priced (A∪B) E (n+m)

theorem bounded {A C n} (t : Priced A C n) : Bounds A C := by cases t <;> assumption
theorem unpaid {A C n} (t : Priced A C n) (zero : n=0) (rowFree : (0:Key)∉A) :
    Neg C ∧ A.card≤1 := by
  induction t with
  | raw k D neg bd =>
    exact ⟨neg (by rintro rfl; exact rowFree (Finset.mem_singleton_self _)),by simp⟩
  | weak => omega
  | @fork A B C D n m t u E apart res bd ih jh =>
    have dn := (jh (by omega) (fun b => rowFree (Finset.mem_union_right _ b))).1
    obtain ⟨f,_,mem,_⟩ := res
    exact Bool.noConfusion (dn (f,true) mem)

def channels (A : Finset Key) := Finset.univ.filter fun h : Fin 4 => colKey 0 h∈A

theorem sidePrice {A B : Finset Key} {D E F : LinClause V} {m}
    (left : Bounds A D) (right : Priced B E m) (parent : Bounds (A∪B) F)
    (ra : (0:Key)∈A) (rb : (0:Key)∉B) (bank : inBank (A∪B)) :
    (channels (A∪B)).card ≤ (channels A).card+m := by
  classical
  let extra := channels (A∪B) \ channels A
  have more (h : Fin 4) (hh : h∈extra) (p : Fin 4) : colKey p h∈B := by
    obtain ⟨hu,ha⟩ := Finset.mem_sdiff.mp hh
    have all := fullColumn parent (Finset.mem_union_left _ ra) 0 h (Finset.mem_filter.mp hu).2 p
    rcases Finset.mem_union.mp all with m|m
    · exact False.elim (ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fullColumn left ra p h m 0⟩))
    · exact m
  have bonly : ∀ i∈B,Star i := by
    intro i hi
    rcases bank i (Finset.mem_union_right _ hi) with rfl|z
    · contradiction
    · exact z
  have lim : extra.card≤1 := Finset.card_le_one.mpr (fun h hh k hk =>
    oneColumn (bounded right) bonly h k (more h hh) (more k hk))
  have paid : extra.card≤m := by
    by_cases z : m=0
    · have single := (unpaid right z rb).2
      have emp : extra=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro h hh
        have e := Finset.card_le_one.mp single _ (more h hh 0) _ (more h hh 1)
        have ne : colKey 0 h≠colKey 1 h := by
          intro same
          have s := congrArg Fin.val same
          simp only [colKey] at s
          omega
        exact ne e)
      simp [emp]
    · omega
  have subset : channels (A∪B)⊆channels A ∪ extra := by
    intro h hm
    by_cases am : h∈channels A
    · exact Finset.mem_union_left _ am
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm,am⟩)
  exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left paid _))

theorem rootPrice {A C n} (t : Priced A C n) (row : (0:Key)∈A) (bank : inBank A) :
    (channels A).card≤n := by
  classical
  induction t with
  | raw k D neg bd =>
    have eq : (0:Key)=k := Finset.mem_singleton.mp row
    subst k
    have emp : channels {0} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro h hh
      have e := Finset.mem_singleton.mp (Finset.mem_filter.mp hh).2
      have s := congrArg Fin.val e
      change 5+10*h.val+0=0 at s
      omega)
    simp [emp]
  | weak t D sem bd ih => exact (ih row bank).trans (Nat.le_succ _)
  | @fork A B C D n m t u E apart res bd ih jh =>
    rcases Finset.mem_union.mp row with a|b
    · have rb := fun h => (Finset.disjoint_left.mp apart) a h
      exact (sidePrice (bounded t) u bd a rb bank).trans
        (Nat.add_le_add_right (ih a (fun i hi => bank i (Finset.mem_union_left _ hi))) m)
    · have ra := fun h => (Finset.disjoint_left.mp apart) h b
      have s := sidePrice (bounded u) t (by simpa only [Finset.union_comm] using bd)
        b ra (by simpa only [Finset.union_comm] using bank)
      have f := s.trans (Nat.add_le_add_right (jh b (fun i hi => bank i (Finset.mem_union_right _ hi))) n)
      simpa only [Finset.union_comm,Nat.add_comm] using f

theorem fourCoins {A C n} (t : Priced A C n) (row : (0:Key)∈A) (bank : inBank A)
    (full : ∀ h : Fin 4,colKey 0 h∈A) : 4≤n := by
  have e : channels A=Finset.univ := Finset.eq_univ_of_forall (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,full h⟩)
  simpa [e] using rootPrice t row bank
end PEqualNP.Outside.L_pcx_178_affine
