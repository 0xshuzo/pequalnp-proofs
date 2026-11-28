import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177_tree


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




theorem zeroSpan (ls : List Nat) : 0 ∈ span ls := by
  induction ls with
  | nil => simp [span]
  | cons b bs ih => exact List.mem_append_left _ ih

theorem xorSpan (ls : List Nat) {x y : Nat} (hx : x ∈ span ls) (hy : y ∈ span ls) :
    x ^^^ y ∈ span ls := by
  induction ls generalizing x y with
  | nil =>
    simp [span] at hx hy
    simp [hx,hy,span]
  | cons b ls ih =>
    simp only [span,List.mem_append,List.mem_map] at hx hy ⊢
    rcases hx with h | ⟨u,hu,rfl⟩ <;> rcases hy with h' | ⟨v,hv,rfl⟩
    · exact Or.inl (ih h h')
    · exact Or.inr ⟨x ^^^ v,ih h hv,by ac_rfl⟩
    · exact Or.inr ⟨u ^^^ y,ih hu h',by ac_rfl⟩
    · have e : (u ^^^ b) ^^^ (v ^^^ b) = (u ^^^ v) ^^^ (b ^^^ b) := by ac_rfl
      apply Or.inl
      rw [e,Nat.xor_self,Nat.xor_zero]
      exact ih hu hv

theorem singletonSpan (ls : List Nat) {q : Nat} (mem : q ∈ ls) : q ∈ span ls := by
  induction ls with
  | nil => simp at mem
  | cons b ls ih =>
    rcases List.mem_cons.mp mem with eq|isin
    · subst q
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨0,zeroSpan ls,by simp⟩
    · exact List.mem_append_left _ (ih isin)

def units := List.ofFn (fun v : Fin 20 => 2 ^ v.val)
theorem starts (S : Finset V) : formMask S ∈ span units := by
  induction S using Finset.induction_on with
  | empty => simpa only [formMask, Finset.fold_empty] using zeroSpan units
  | @insert v S out ih =>
    rw [mask_insert S out]
    apply xorSpan units _ ih
    apply singletonSpan
    exact List.mem_ofFn.mpr ⟨⟨idx v,idx_lt v⟩,rfl⟩

def kernel (o : Nat) (xs bs : List Nat) : List Nat :=
  xs.foldl (fun s x => basisStep (x ^^^ o) s) bs

theorem kernel_sound (o q : Nat) (xs bs : List Nat) (mem : q ∈ span bs)
    (constant : ∀ x ∈ xs, parity x q = parity o q) : q ∈ span (kernel o xs bs) := by
  induction xs generalizing bs with
  | nil => exact mem
  | cons x xs ih =>
    apply ih
    · apply step_sound _ _ _ mem
      rw [parity_left,constant x List.mem_cons_self]
      cases parity o q <;> rfl
    · exact fun t ht => constant t (List.mem_cons_of_mem _ ht)

abbrev I := Fin 12
abbrev J := Fin 21
def privateRows : I → List Nat := ![[541201,295441,533521,272401,164881,540947,540977,541457,532757,532817,549137,270617,270737,794897,270609,532753,540945,529427,99347],[540961,295201,532801,270721,164161,528707,528677,528737,529697,545057,266537,268577,790817,266529,528673,529217,528705,98627,540946],[529441,268321,528961,266881,137281,71747,71717,71777,70697,72737,103457,594977,70689,88097,71713,79937,71745,529426,528706],[540962,295202,529442,268322,99362,541219,541234,541474,528934,528994,545314,266794,266914,791074,266786,528930,541218,533539,164899],[541202,295442,528962,266882,98882,533059,533014,533074,534034,549394,270874,272914,795154,270866,533010,533314,533058,164419,541217],[533522,272402,532802,270722,75842,141379,141334,141394,140314,142354,173074,664594,140306,157714,141330,145474,141378,533537,533057],[532804,164164,528964,137284,98884,533573,533588,533828,529478,529508,537668,136268,136388,660548,136260,529476,533572,541253,295493],[533524,164884,529444,136324,99364,541733,541718,541748,542228,549908,148508,150548,672788,148500,541716,541988,541732,295973,533569],[541204,149524,540964,147844,84004,280613,280598,280628,279068,281108,311828,803348,279060,288788,280596,284708,280612,541249,541729],[270728,147848,266888,136328,82568,272521,272536,272776,268426,268456,276616,137356,137416,399496,137352,268424,272520,295561,541321],[272408,149528,268328,137288,84008,297001,296986,297016,297496,305176,165916,166936,428056,165912,296984,297256,297000,542761,272513],[295448,164888,295208,164168,99368,558121,558106,558136,557596,558616,573976,819736,557592,566296,558104,562216,558120,295553,296993]]
def origin : I → Nat := ![541201,540961,529441,540962,541202,533522,532804,533524,541204,270728,272408,295448]
def label : I → J := ![5,6,7,9,10,11,13,14,15,17,18,19]
def options : I → List Nat := ![[0,1,16,17],[0,17,256,273],[0,273,4096,4369],[0,2,32,34],[0,34,512,546],[0,546,8192,8738],[0,4,64,68],[0,68,1024,1092],[0,1092,16384,17476],[0,8,128,136],[0,136,2048,2184],[0,2184,32768,34952]]
def ports : List (LinClause (Fin 5 × Fin 4)) := [
{({(0,0)},true),({(0,1)},true),({(0,2)},true),({(0,3)},true)},
{({(1,0)},true),({(1,1)},true),({(1,2)},true),({(1,3)},true)},
{({(2,0)},true),({(2,1)},true),({(2,2)},true),({(2,3)},true)},
{({(3,0)},true),({(3,1)},true),({(3,2)},true),({(3,3)},true)},
{({(4,0)},true),({(4,1)},true),({(4,2)},true),({(4,3)},true)},
{({(0,0)},false),({(1,0)},false)},
{({(2,0)},false),({(0,0),(1,0)},false)},
{({(3,0)},false),({(0,0),(1,0),(2,0)},false)},
{({(4,0)},false),({(0,0),(1,0),(2,0),(3,0)},false)},
{({(0,1)},false),({(1,1)},false)},
{({(2,1)},false),({(0,1),(1,1)},false)},
{({(3,1)},false),({(0,1),(1,1),(2,1)},false)},
{({(4,1)},false),({(0,1),(1,1),(2,1),(3,1)},false)},
{({(0,2)},false),({(1,2)},false)},
{({(2,2)},false),({(0,2),(1,2)},false)},
{({(3,2)},false),({(0,2),(1,2),(2,2)},false)},
{({(4,2)},false),({(0,2),(1,2),(2,2),(3,2)},false)},
{({(0,3)},false),({(1,3)},false)},
{({(2,3)},false),({(0,3),(1,3)},false)},
{({(3,3)},false),({(0,3),(1,3),(2,3)},false)},
{({(4,3)},false),({(0,3),(1,3),(2,3),(3,3)},false)}]
def bank (j : J) := ports.getD j.val ∅
def satAt (w : Nat) (C : LinClause V) : Bool :=
  decide (∃ e ∈ C, parity w (formMask e.1) = e.2)
theorem satAt_eq (w : Nat) (C : LinClause V) : satAt w C = true ↔ LinClauseSat (assignment w) C := by
  simp only [satAt,decide_eq_true_eq,LinClauseSat,linEqSat_iff]

def allOther (i : I) (w : Nat) := ∀ j : J, j≠label i → LinClauseSat (assignment w) (bank j)
def sep (i : I) (D : LinClause V) :=
    ∀ w, allOther i w → ¬LinClauseSat (assignment w) D
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
private theorem rows0 : ∀ w ∈ privateRows 0, ∀ j : J, j ≠ label 0 → satAt w (bank j) = true := by decide +kernel
private theorem basis0 : ∀ m ∈ span (kernel (origin 0) (privateRows 0) units), m ∈ options 0 := by decide +kernel
private theorem rows1 : ∀ w ∈ privateRows 1, ∀ j : J, j ≠ label 1 → satAt w (bank j) = true := by decide +kernel
private theorem basis1 : ∀ m ∈ span (kernel (origin 1) (privateRows 1) units), m ∈ options 1 := by decide +kernel
private theorem rows2 : ∀ w ∈ privateRows 2, ∀ j : J, j ≠ label 2 → satAt w (bank j) = true := by decide +kernel
private theorem basis2 : ∀ m ∈ span (kernel (origin 2) (privateRows 2) units), m ∈ options 2 := by decide +kernel
private theorem rows3 : ∀ w ∈ privateRows 3, ∀ j : J, j ≠ label 3 → satAt w (bank j) = true := by decide +kernel
private theorem basis3 : ∀ m ∈ span (kernel (origin 3) (privateRows 3) units), m ∈ options 3 := by decide +kernel
private theorem rows4 : ∀ w ∈ privateRows 4, ∀ j : J, j ≠ label 4 → satAt w (bank j) = true := by decide +kernel
private theorem basis4 : ∀ m ∈ span (kernel (origin 4) (privateRows 4) units), m ∈ options 4 := by decide +kernel
private theorem rows5 : ∀ w ∈ privateRows 5, ∀ j : J, j ≠ label 5 → satAt w (bank j) = true := by decide +kernel
private theorem basis5 : ∀ m ∈ span (kernel (origin 5) (privateRows 5) units), m ∈ options 5 := by decide +kernel
private theorem rows6 : ∀ w ∈ privateRows 6, ∀ j : J, j ≠ label 6 → satAt w (bank j) = true := by decide +kernel
private theorem basis6 : ∀ m ∈ span (kernel (origin 6) (privateRows 6) units), m ∈ options 6 := by decide +kernel
private theorem rows7 : ∀ w ∈ privateRows 7, ∀ j : J, j ≠ label 7 → satAt w (bank j) = true := by decide +kernel
private theorem basis7 : ∀ m ∈ span (kernel (origin 7) (privateRows 7) units), m ∈ options 7 := by decide +kernel
private theorem rows8 : ∀ w ∈ privateRows 8, ∀ j : J, j ≠ label 8 → satAt w (bank j) = true := by decide +kernel
private theorem basis8 : ∀ m ∈ span (kernel (origin 8) (privateRows 8) units), m ∈ options 8 := by decide +kernel
private theorem rows9 : ∀ w ∈ privateRows 9, ∀ j : J, j ≠ label 9 → satAt w (bank j) = true := by decide +kernel
private theorem basis9 : ∀ m ∈ span (kernel (origin 9) (privateRows 9) units), m ∈ options 9 := by decide +kernel
private theorem rows10 : ∀ w ∈ privateRows 10, ∀ j : J, j ≠ label 10 → satAt w (bank j) = true := by decide +kernel
private theorem basis10 : ∀ m ∈ span (kernel (origin 10) (privateRows 10) units), m ∈ options 10 := by decide +kernel
private theorem rows11 : ∀ w ∈ privateRows 11, ∀ j : J, j ≠ label 11 → satAt w (bank j) = true := by decide +kernel
private theorem basis11 : ∀ m ∈ span (kernel (origin 11) (privateRows 11) units), m ∈ options 11 := by decide +kernel
theorem privateSpec (i : I) {w : Nat} (m : w ∈ privateRows i) : allOther i w := by
  intro j ne
  apply (satAt_eq _ _).mp
  fin_cases i
  · exact rows0 w m j ne
  · exact rows1 w m j ne
  · exact rows2 w m j ne
  · exact rows3 w m j ne
  · exact rows4 w m j ne
  · exact rows5 w m j ne
  · exact rows6 w m j ne
  · exact rows7 w m j ne
  · exact rows8 w m j ne
  · exact rows9 w m j ne
  · exact rows10 w m j ne
  · exact rows11 w m j ne
theorem compressed (i : I) (m : Nat) (h : m ∈ span (kernel (origin i) (privateRows i) units)) :
    m ∈ options i := by
  fin_cases i
  · exact basis0 m h
  · exact basis1 m h
  · exact basis2 m h
  · exact basis3 m h
  · exact basis4 m h
  · exact basis5 m h
  · exact basis6 m h
  · exact basis7 m h
  · exact basis8 m h
  · exact basis9 m h
  · exact basis10 m h
  · exact basis11 m h
theorem origin_in : ∀ i : I, origin i ∈ privateRows i := by decide +kernel
theorem incompatibleOptions : ∀ i j : I, i ≠ j → ∀ m ∈ options i, m ≠ 0 → m ∈ options j →
    parity (origin i) m ≠ parity (origin j) m := by decide +kernel

private theorem sameBit (x y b : Bool) (h : x ≠ b) (g : y ≠ b) : x=y := by
  cases x <;> cases y <;> cases b <;> simp_all

theorem forced (i : I) (D : LinClause V) (own : sep i D)
    (e : LinEq V) (mem : e ∈ D) :
    formMask e.1 ∈ options i ∧ parity (origin i) (formMask e.1) ≠ e.2 := by
  have no (w : Nat) (hw : w ∈ privateRows i) : parity w (formMask e.1) ≠ e.2 := by
    intro eq
    exact own w (privateSpec i hw) ⟨e,mem,(linEqSat_iff _ _).2 eq⟩
  have off := no _ (origin_in i)
  refine ⟨compressed _ _ (kernel_sound _ _ _ _ (starts _) ?_),off⟩
  intro w hw
  have h := no _ hw
  exact sameBit _ _ _ h off

theorem twelveSeparate (i j : I) (ne : i ≠ j) (D : LinClause V)
    (hit : ∃ x, LinClauseSat x D) (one : sep i D) (two : sep j D) : False := by
  obtain ⟨x,e,mem,yes⟩ := hit
  obtain ⟨ia,ib⟩ := forced i D one e mem
  obtain ⟨ja,jb⟩ := forced j D two e mem
  by_cases nonempty : e.1.Nonempty
  · have diff := incompatibleOptions i j ne _ ia (mask_nz nonempty) ja
    exact diff (sameBit _ _ _ ib jb)
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    have again : LinEqSat (assignment (origin i)) e := by
      simpa only [LinEqSat,empty,Finset.filter_empty,Finset.card_empty] using yes
    exact ib ((linEqSat_iff _ _).mp again)

end PEqualNP.Outside.L_pcx_177_tree
