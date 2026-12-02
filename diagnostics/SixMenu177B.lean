import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177.SixMenu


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


abbrev C := LinClause V
abbrev PairC := C × C
def Sat (val : Nat → Bool) (C : LinClause V) := ∃ e ∈ C, val (formMask e.1) = e.2
def fake (x q f : Nat) := if f=q then false else parity x f
def Bad (x q : Nat) (w : PairC) := Sat (fake x q) w.1 ∧ ¬Sat (fake x q) w.2
def Valid (w : PairC) := ∀ b : V → Bool, LinClauseSat b w.1 → LinClauseSat b w.2
theorem real_sat (x : Nat) (C : LinClause V) : LinClauseSat (assignment x) C ↔ Sat (parity x) C := by
  constructor
  · rintro ⟨e,he,ok⟩
    exact ⟨e,he,(linEqSat_iff x e).mp ok⟩
  · rintro ⟨e,he,ok⟩
    exact ⟨e,he,(linEqSat_iff x e).mpr ok⟩

theorem single_conflict {I : Type} (x q : I → Nat) (w : PairC) (valid : Valid w)
    (varies : ∀ i, ∃ j, q i ≠ q j ∧ parity (x j) (q i) = true)
    (off : ∃ i j, parity (x j) (q i) = false) : ¬ ∀ i, Bad (x i) (q i) w := by
  intro bad
  have avoid : ∀ i, ∀ e ∈ w.2, formMask e.1 ≠ q i := by
    intro i e he eq
    cases sign : e.2 with
    | false =>
      apply (bad i).2
      exact ⟨e,he,by simp [fake,eq,sign]⟩
    | true =>
      obtain ⟨j,ne,yes⟩ := varies i
      apply (bad j).2
      exact ⟨e,he,by simp [fake,eq,ne,yes,sign]⟩
  have before (i : I) : ¬Sat (parity (x i)) w.1 := by
    intro incoming
    obtain ⟨e,he,eq⟩ := (real_sat _ _).mp (valid _ ((real_sat _ _).mpr incoming))
    apply (bad i).2
    exact ⟨e,he,by simpa [fake,avoid i e he] using eq⟩
  obtain ⟨i,j,no⟩ := off
  obtain ⟨e,he,here⟩ := (bad i).1
  have changed : formMask e.1=q i := by
    by_contra ne
    exact before i ⟨e,he,by simpa [fake,ne] using here⟩
  have sign : e.2=false := by simpa [fake,changed] using here.symm
  exact before j ⟨e,he,by simpa [changed,sign] using no⟩

theorem fake_res {val : Nat → Bool} {A B R : C} (r : IsLinResolvent A B R)
    (hA : Sat val A) (hB : Sat val B) : Sat val R := by
  obtain ⟨f,_,_,rfl⟩ := r
  obtain ⟨u,hu,su⟩ := hA
  obtain ⟨v,hv,sv⟩ := hB
  by_cases e : u = (f,false)
  · by_cases e' : v = (f,true)
    · subst u; subst v
      exact False.elim (Bool.false_ne_true (su.symm.trans sv))
    · exact ⟨v,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e',hv⟩),sv⟩
  · exact ⟨u,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hu⟩),su⟩

inductive Trace (F : Set C) : List C → List PairC → Prop where
  | nil : Trace F [] []
  | ax {p ws Q} (tail : Trace F p ws) (h : Q ∈ F) : Trace F (Q::p) ws
  | res {p ws A B R} (tail : Trace F p ws) (a : A∈p) (b : B∈p) (h : IsLinResolvent A B R) : Trace F (R::p) ws
  | weak {p ws A B} (tail : Trace F p ws) (a : A∈p) (h : Valid (A,B)) : Trace F (B::p) ((A,B)::ws)

theorem record {F : Set C} {p : List C} (d : IsLinDerivation F p) : ∃ ws, Trace F p ws := by
  induction d with
  | nil => exact ⟨[],Trace.nil⟩
  | ax _ h ih => obtain ⟨ws,t⟩ := ih; exact ⟨ws,.ax t h⟩
  | res _ a b r ih => obtain ⟨ws,t⟩ := ih; exact ⟨ws,.res t a b r⟩
  | weak _ a h ih => obtain ⟨ws,t⟩ := ih; exact ⟨_,.weak t a h⟩

theorem trace_all {F : Set C} {p ws} (d : Trace F p ws) (val : Nat → Bool)
    (source : ∀ Q∈F, Sat val Q) (ok : ∀ w ∈ ws, Sat val w.1 → Sat val w.2) : ∀ Q ∈ p, Sat val Q := by
  induction d with
  | nil => simp
  | ax tail h ih => intro Q hQ; rcases List.mem_cons.mp hQ with rfl | old; exact source _ h; exact ih ok _ old
  | res tail a b r ih =>
    intro Q hQ; rcases List.mem_cons.mp hQ with rfl | old
    · exact fake_res r (ih ok _ a) (ih ok _ b)
    · exact ih ok _ old
  | weak tail a h ih =>
    have prev := ih (fun w hw => ok w (List.mem_cons_of_mem _ hw))
    intro Q hQ; rcases List.mem_cons.mp hQ with rfl | old
    · exact ok _ (List.mem_cons_self ..) (prev _ a)
    · exact prev _ old

theorem valid_all {F : Set C} {p ws} (d : Trace F p ws) : ∀ w∈ws, Valid w := by
  induction d with
  | nil => simp
  | ax _ _ ih => exact ih
  | res _ _ _ _ ih => exact ih
  | weak _ _ h ih => intro w hw; rcases List.mem_cons.mp hw with rfl | old; exact h; exact ih _ old

theorem failed {F : Set C} {p ws} (d : Trace F p ws) (empty : ∅ ∈ p) (x q : Nat)
    (source : ∀ Q∈F, Sat (fake x q) Q) : ∃ w∈ws, Bad x q w := by
  classical
  by_contra! no
  have ok : ∀ w∈ws, Sat (fake x q) w.1 → Sat (fake x q) w.2 := by
    intro w hw a
    by_contra b
    exact no w hw ⟨a,b⟩
  obtain ⟨e,he,_⟩ := trace_all d _ source ok ∅ empty
  simpa using he

theorem classify {A I : Type} (ws : List A) (small : ws.length ≤ 2)
    (pick : I → A) (mem : ∀ i, pick i ∈ ws) : ∃ color : I → Bool, ∀ i j, color i=color j → pick i=pick j := by
  classical
  cases ws with
  | nil => exact ⟨fun _ => false, fun i _ _ => False.elim (by simpa using mem i)⟩
  | cons a t =>
    refine ⟨fun i => decide (pick i=a),?_⟩
    intro i j eq
    by_cases ia : pick i=a
    · have h : decide (pick j=a)=true := by simpa [ia] using eq.symm
      exact ia.trans (of_decide_eq_true h).symm
    · have ja : pick j≠a := by intro h; simp [ia,h] at eq
      have mi := (List.mem_cons.mp (mem i)).resolve_left ia
      have mj := (List.mem_cons.mp (mem j)).resolve_left ja
      cases t with
      | nil => simp at mi
      | cons b t =>
        cases t with
        | nil =>
          have hi : pick i=b := by simpa using mi
          have hj : pick j=b := by simpa using mj
          exact hi.trans hj.symm
        | cons c t => simp at small
def a : Array Nat := #[0,0,0,0,0,0,0,1,1,1,1,2,2]
def b : Array Nat := #[1,1,2,2,3,3,4,2,2,3,4,3,3]
def c : Array Nat := #[2,3,4,5,4,5,5,4,5,4,5,4,5]
def words : Array Nat := #[272402,149522,272417,149537,270977,148097,75842,137282,75812,137252,74372,135812,541204,295444,541249,295489,541729,295969,84004,268324,84034,268354,83074,267394,164888,533528,164993,533633,165953,534593,99368,529448,99458,529538,100418,530498,541204,295444,541249,295489,541729,295969,149524,272404,149569,272449,148609,271489,99368,529448,99458,529538,100418,530498,164888,533528,164993,533633,165953,534593,268321,84001,268306,83986,266626,82306,137281,75841,137236,75796,135556,74116,99368,529448,99458,529538,100418,530498,295448,541208,295553,541313,296993,542753,137281,75841,137236,75796,135556,74116,268321,84001,268306,83986,266626,82306,533522,164882,533537,164897,533057,164417,272402,149522,272417,149537,270977,148097,137281,75841,137236,75796,135556,74116,529441,99361,529426,99346,528706,98626,272402,149522,272417,149537,270977,148097,533522,164882,533537,164897,533057,164417,84004,268324,84034,268354,83074,267394,541204,295444,541249,295489,541729,295969]
def omissions : Array Nat := #[17,18,20,21,22,23,17,18,20,21,22,23,27,28,30,31,32,33,27,28,30,31,32,33,37,38,40,41,42,43,37,38,40,41,42,43,27,28,30,31,32,33,27,28,30,31,32,33,37,38,40,41,42,43,37,38,40,41,42,43,7,8,10,11,12,13,7,8,10,11,12,13,37,38,40,41,42,43,37,38,40,41,42,43,7,8,10,11,12,13,7,8,10,11,12,13,17,18,20,21,22,23,17,18,20,21,22,23,7,8,10,11,12,13,7,8,10,11,12,13,17,18,20,21,22,23,17,18,20,21,22,23,27,28,30,31,32,33,27,28,30,31,32,33]
def qvals : Array Nat := #[546,546,1092,1092,2184,2184,1092,1092,2184,2184,273,273,2184,2184,273,273,546,546,273,273,546,546,1092,1092]
def holes : Array Nat := #[1,1,2,2,3,3,2,2,3,3,0,0,3,3,0,0,1,1,0,0,1,1,2,2]
def places : Array Nat := #[0,0,1,1,2,2]
def miss : Array Nat := #[1,3,2,3,0,3]

abbrev I := Fin 6
abbrev E := Fin 13
def sampleAddress (k : Fin 4) (i : I) := k.val*6+i.val
def hole (k : Fin 4) (i : I) : Fin 4 := Fin.ofNat 4 holes[sampleAddress k i]!
def Q (k : Fin 4) (i : I) := qvals[sampleAddress k i]!
def X (k : Fin 4) (i : I) (z : Fin 6) := words[(sampleAddress k i)*6+z.val]!
def omittedSlot (k : Fin 4) (i : I) (z : Fin 6) := omissions[(sampleAddress k i)*6+z.val]!
def loc (i : I) := places[i.val]!
def off (i : I) := miss[i.val]!
def atEdge (e : E) (i : Fin 3) : I := Fin.ofNat 6 (if i=0 then a[e.val]! else if i=1 then b[e.val]! else c[e.val]!)
theorem cover_color : ∀ color : I → Bool, ∃ e : E, ∀ i : Fin 3, color (atEdge e i)=color (atEdge e 0) := by decide +kernel
theorem varie : ∀ e : E, ∀ i : Fin 3, ∃ j : Fin 3, loc (atEdge e i) ≠ loc (atEdge e j) ∧ loc (atEdge e i) ≠ off (atEdge e j) := by decide +kernel
theorem offEdge : ∀ e : E, ∃ i j : Fin 3, loc (atEdge e i)=off (atEdge e j) := by decide +kernel
theorem different : ∀ k : Fin 4, ∀ i j : I, loc i ≠ loc j → Q k i ≠ Q k j := by decide +kernel
theorem signature : ∀ k : Fin 4, ∀ i : I, ∀ z : Fin 6, ∀ j : I, parity (X k i z) (Q k j)=decide (loc j ≠ off i) := by decide +kernel
def bank : Array (Finset (Nat × Bool)) := #[
{(1,true),(2,true),(4,true),(8,true)},
{(16,true),(32,true),(64,true),(128,true)},
{(256,true),(512,true),(1024,true),(2048,true)},
{(4096,true),(8192,true),(16384,true),(32768,true)},
{(65536,true),(131072,true),(262144,true),(524288,true)},
{(1,false),(16,false)},
{(1,false),(256,false)},
{(1,false),(4096,false)},
{(1,false),(65536,false)},
{(16,false),(256,false)},
{(16,false),(4096,false)},
{(16,false),(65536,false)},
{(256,false),(4096,false)},
{(256,false),(65536,false)},
{(4096,false),(65536,false)},
{(2,false),(32,false)},
{(2,false),(512,false)},
{(2,false),(8192,false)},
{(2,false),(131072,false)},
{(32,false),(512,false)},
{(32,false),(8192,false)},
{(32,false),(131072,false)},
{(512,false),(8192,false)},
{(512,false),(131072,false)},
{(8192,false),(131072,false)},
{(4,false),(64,false)},
{(4,false),(1024,false)},
{(4,false),(16384,false)},
{(4,false),(262144,false)},
{(64,false),(1024,false)},
{(64,false),(16384,false)},
{(64,false),(262144,false)},
{(1024,false),(16384,false)},
{(1024,false),(262144,false)},
{(16384,false),(262144,false)},
{(8,false),(128,false)},
{(8,false),(2048,false)},
{(8,false),(32768,false)},
{(8,false),(524288,false)},
{(128,false),(2048,false)},
{(128,false),(32768,false)},
{(128,false),(524288,false)},
{(2048,false),(32768,false)},
{(2048,false),(524288,false)},
{(32768,false),(524288,false)},
{(16,true),(256,true),(4096,false),(273,false)},
{(256,true),(4096,false),(273,false)},
{(4096,false),(273,false)},
{(16,true),(256,true),(65536,false),(273,false)},
{(256,true),(65536,false),(273,false)},
{(65536,false),(273,false)},
{(32,true),(512,true),(8192,false),(546,false)},
{(512,true),(8192,false),(546,false)},
{(8192,false),(546,false)},
{(32,true),(512,true),(131072,false),(546,false)},
{(512,true),(131072,false),(546,false)},
{(131072,false),(546,false)},
{(64,true),(1024,true),(16384,false),(1092,false)},
{(1024,true),(16384,false),(1092,false)},
{(16384,false),(1092,false)},
{(64,true),(1024,true),(262144,false),(1092,false)},
{(1024,true),(262144,false),(1092,false)},
{(262144,false),(1092,false)},
{(128,true),(2048,true),(32768,false),(2184,false)},
{(2048,true),(32768,false),(2184,false)},
{(32768,false),(2184,false)},
{(128,true),(2048,true),(524288,false),(2184,false)},
{(2048,true),(524288,false),(2184,false)},
{(524288,false),(2184,false)}]

def enc (D : C) := D.image fun e => (formMask e.1,e.2)
def source (k : Fin 4) (which : Fin 4 → Fin 6) : Set C :=
  {D | ∃ n : Fin 69, enc D=bank[n.val]! ∧ ∀ i : I, n.val ≠ omittedSlot k i (which (hole k i))}
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem source_table : ∀ k : Fin 4, ∀ i : I, ∀ z : Fin 6, ∀ n : Fin 69, n.val ≠ omittedSlot k i z →
  ∃ e ∈ bank[n.val]!, fake (X k i z) (Q k i) e.1=e.2 := by
  intro k
  fin_cases k <;> decide +kernel

theorem three_weakenings (k : Fin 4) (which : Fin 4 → Fin 6) {p ws}
    (d : Trace (source k which) p ws) (empty : ∅ ∈ p) : 3 ≤ ws.length := by
  classical
  by_contra! h
  let word (i : I) := X k i (which (hole k i))
  have use (i : I) := failed d empty (word i) (Q k i) (by
    rintro D ⟨n,eq,absent⟩
    obtain ⟨e,he,ok⟩ := source_table k i _ n (absent i)
    rw [←eq] at he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact ⟨f,hf,ok⟩)
  choose pick mem hits using use
  obtain ⟨color,mono⟩ := classify ws (by omega) pick mem
  obtain ⟨e,all⟩ := cover_color color
  let root := atEdge e 0
  apply single_conflict (fun i => word (atEdge e i)) (fun i => Q k (atEdge e i))
    (pick root) (valid_all d _ (mem root))
  · intro i
    obtain ⟨j,diff,yes⟩ := varie e i
    exact ⟨j,different k _ _ diff,(signature k (atEdge e j) (which (hole k (atEdge e j))) (atEdge e i)).trans (decide_eq_true yes)⟩
  · obtain ⟨i,j,no⟩ := offEdge e
    exact ⟨i,j,(signature k (atEdge e j) (which (hole k (atEdge e j))) (atEdge e i)).trans (by simp [no])⟩
  · intro i
    have eq := mono (atEdge e i) root (all i)
    rw [←eq]; exact hits _
end PEqualNP.Outside.L_pcx_177.SixMenu
