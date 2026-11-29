import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_119.ShortCut
def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0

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

open PEqualNP.ProofComplexity
abbrev V := Fin 4 × Fin 3

def idx (v : V) : Nat := 3 * v.1.val + v.2.val
def assignment (a : Nat) (v : V) : Bool := a.testBit (idx v)
def formMask (S : Finset V) : Nat := S.fold (· ^^^ ·) 0 (fun v => 2 ^ idx v)

theorem idx_lt (v : V) : idx v < 12 := by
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

theorem mask_lt (S : Finset V) : formMask S < 4096 := by
  change formMask S < 2 ^ 12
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

theorem parity_unit (a j : Nat) (hj : j < 12) : parity a (2 ^ j) = a.testBit j := by
  have hb : a &&& (2 ^ j) = if a.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : j = i
    · subst i
      cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow]
    · cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow, h]
  have hp : ∀ k : Fin 12, parity (2 ^ k.val) (2 ^ k.val) = true := by decide +kernel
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

def rawForms : List (Nat × Bool) := [(7,false),(56,false),(448,false),(3584,false),(9,true),(65,true),(72,true),(513,true),(520,true),(576,true),(18,true),(130,true),(144,true),(1026,true),(1040,true),(1152,true),(36,true),(260,true),(288,true),(2052,true),(2080,true),(2304,true)]

def rawMask (x : Nat) := rawForms.foldr (fun (m,collide) acc =>
  let v := x &&& m
  (if (if collide then v == m else v == 0) then 1 else 0)+2*acc) 0
def localSeed (g x : Nat) := (rawMask x &&& g) == rawMask x
def pickSeeds : Nat → List Nat → List Nat
  | _,[] => []
  | f,x::xs => if f%2=1 then x::pickSeeds (f/2) xs else pickSeeds (f/2) xs
theorem picked {v f : Nat} {bs : List Nat} (h : v ∈ pickSeeds f bs) : v ∈ bs := by
  induction bs generalizing f with
  | nil => simp [pickSeeds] at h
  | cons b bs ih =>
    simp only [pickSeeds] at h
    split at h
    · rcases List.mem_cons.mp h with e|y
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (ih y))
    · exact List.mem_cons.mpr (Or.inr (ih h))
def eval (p : Nat) : List Nat → Nat
  | [] => p
  | x::xs => eval p xs ^^^ p ^^^ x
def forced (c : Nat) := (List.range ((c / 16777216) % 4 + 1)).map
  (fun i => (c >>> (26+12*i)) % 4096)
def lhs (p : Nat) (bs : List Nat) (c : Nat) :=
  eval p (pickSeeds ((c/4096)%4096) bs ++ forced c)
def output (c : Nat) := c%4096
def record (g p : Nat) (bs cs : List Nat) : Bool :=
  localSeed g p && bs.all (localSeed g) && cs.all (fun c => lhs p bs c == output c)
theorem eval_false (D : LinClause V) (p : Nat) (hp : ¬ LinClauseSat (assignment p) D)
    (xs : List Nat) (hh : ∀ x ∈ xs, ¬ LinClauseSat (assignment x) D) :
    ¬ LinClauseSat (assignment (eval p xs)) D := by
  induction xs with
  | nil => exact hp
  | cons a as ih =>
    exact flat_closed D _ _ _ (ih (fun x hx => hh x (by simp [hx]))) hp
      (hh a (by simp))
theorem force_output (g p : Nat) (bs cs : List Nat) (c : Nat) (D : LinClause V)
    (valid : record g p bs cs = true) (mem : c ∈ cs)
    (owner : ∀ x, localSeed g x = true → ¬LinClauseSat (assignment x) D)
    (inputs : ∀ x ∈ forced c, ¬ LinClauseSat (assignment x) D) :
    ¬ LinClauseSat (assignment (output c)) D := by
  simp only [record,Bool.and_eq_true] at valid
  obtain ⟨⟨hp,hb⟩,hc⟩ := valid
  have eq : lhs p bs c = output c := beq_iff_eq.mp (List.all_eq_true.mp hc c mem)
  rw [←eq]
  apply eval_false D p (owner p hp)
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact owner x (List.all_eq_true.mp hb x (picked h))
  · exact inputs x h
def codeAssignment (a : V → Bool) : Nat :=
  formMask (Finset.univ.filter (fun v => a v = true))

theorem assignment_code (a : V → Bool) : assignment (codeAssignment a) = a := by
  funext v
  simp [assignment, codeAssignment, bit_mask]

theorem code_lt (a : V → Bool) : codeAssignment a < 4096 := mask_lt _


abbrev Dead (D : LinClause V) (v : Nat) := ¬LinClauseSat (assignment v) D
/-- A labelled owner site in an externally verified prefix environment. -/
structure Site (D : LinClause V) (g : Nat) (prior : Nat → Prop) : Prop where
  owns : ∀ x, localSeed g x = true → Dead D x
  upper : ∀ x, Dead D x → prior x ∨ rawMask x &&& g ≠ 0
  proper : ∃ a : V → Bool, LinClauseSat a D

/-- Excludes a whole bank of root pivots at once. Each premise about a
compulsory point is a test on the earlier suppliers and on the pivot. -/

theorem singleReject (D : LinClause V) (m g p x z : Nat) (seeds : List Nat)
    (hp : localSeed g p=true) (hs : seeds.all (localSeed g)=true)
    (eq : eval p (x::seeds)=z) (out : rawMask z &&& (m ||| g)=0)
    (owns : ∀ t, localSeed g t=true → Dead D t)
    (upper : ∀ t, Dead D t → rawMask t &&& (m ||| g) ≠ 0) : ¬ Dead D x := by
  intro fx
  have ff : Dead D (eval p (x::seeds)) := by
    apply eval_false D p (owns p hp)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact fx
    · exact owns t (List.all_eq_true.mp hs t h)
  rw [eq] at ff
  exact upper z ff out
theorem point00 (D : LinClause V)
  (owns : ∀ t, localSeed 1331522 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 1331522) ≠ 0) : ¬Dead D 66 :=
  singleReject D 732337 1331522 644 66 161 [802, 1092, 1281] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point01 (D : LinClause V)
  (owns : ∀ t, localSeed 1331522 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 1331522) ≠ 0) : ¬Dead D 68 :=
  singleReject D 732337 1331522 644 68 273 [660, 1092, 1281] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point02 (D : LinClause V)
  (owns : ∀ t, localSeed 1331522 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 1331522) ≠ 0) : ¬Dead D 3457 :=
  singleReject D 732337 1331522 644 3457 49 [660, 802, 1092, 2114] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point10 (D : LinClause V)
  (owns : ∀ t, localSeed 2396740 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 2396740) ≠ 0) : ¬Dead D 10 :=
  singleReject D 732337 2396740 532 10 273 [802, 1036, 1057] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point11 (D : LinClause V)
  (owns : ∀ t, localSeed 2396740 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 2396740) ≠ 0) : ¬Dead D 12 :=
  singleReject D 732337 2396740 532 12 161 [660, 1036, 1057] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point12 (D : LinClause V)
  (owns : ∀ t, localSeed 2396740 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 2396740) ≠ 0) : ¬Dead D 3121 :=
  singleReject D 732337 2396740 532 3121 385 [660, 802, 1036, 2058] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point20 (D : LinClause V)
  (owns : ∀ t, localSeed 3195656 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 3195656) ≠ 0) : ¬Dead D 10 :=
  singleReject D 732337 3195656 84 10 2065 [140, 161, 2146] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point21 (D : LinClause V)
  (owns : ∀ t, localSeed 3195656 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 3195656) ≠ 0) : ¬Dead D 12 :=
  singleReject D 732337 3195656 84 12 1057 [140, 161, 1108] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
theorem point22 (D : LinClause V)
  (owns : ∀ t, localSeed 3195656 t=true → Dead D t)
  (upper : ∀ t, Dead D t → rawMask t &&& (732337 ||| 3195656) ≠ 0) : ¬Dead D 433 :=
  singleReject D 732337 3195656 84 433 3073 [140, 266, 1108, 2146] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) owns upper
end PEqualNP.Outside.L_pcx_119.ShortCut

namespace PEqualNP.Outside.Lpcx119Pivot
def raw : List (Nat × Bool) := [(7,false),(56,false),(448,false),(3584,false),(9,true),(65,true),(72,true),(513,true),(520,true),(576,true),(18,true),(130,true),(144,true),(1026,true),(1040,true),(1152,true),(36,true),(260,true),(288,true),(2052,true),(2080,true),(2304,true)]
def ref : List Nat := [672,644,532,84,1289,1121,1100,673,652,596,786,674,660,1122,1108,1164,676,788,802,2132,2146,2314]
def faults (x : Nat) := (List.range 22).filter (fun k =>
  let (m,edge) := raw.getD k (0,false)
  if edge then (x &&& m)==m else (x &&& m)==0)
def clear (m x : Nat) : Bool := (faults x).all (fun k => !m.testBit k)
def openKeys (m x : Nat) := (faults x).filter (fun k => !m.testBit k)
def authorized (m : Nat) (xs : List Nat) (x : Nat) := clear m x || xs.contains x
def phase (φ : Nat → Bool) (m : Nat) (xs : List Nat) : Prop := ∀ x, authorized m xs x = true →
  ∃ k ∈ openKeys m x, φ (x ^^^ ref.getD k 0) = false
def pick : List (Nat × Bool) → Nat → Nat × Bool
  | [],_ => (0,false)
  | v::s,n =>
    let q := pick s (n/2)
    if n%2=1 then (v.1 ^^^ q.1, v.2 ^^ q.2) else q

theorem pick_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (n : Nat)
    (ok : ∀ v∈st, φ v.1 = v.2) : φ (pick st n).1 = (pick st n).2 := by
  induction st generalizing n with
  | nil => exact zero
  | cons v st ih =>
    have h := ih (n/2) (fun u hu => ok u (by simp [hu]))
    have hv := ok v (by simp)
    by_cases b : n%2=1 <;> simp [pick,b,lin,h,hv]

def localCheck (st : List (Nat × Bool)) (w d : Nat) (b : Bool) (c : Nat) :=
  let q := pick st (c/2)
  if c%2=1 then q == (w,true) else q == (w ^^^ d,b)

theorem local_sound (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1 = v.2)
    {w d c : Nat} {b : Bool} (hw : φ w=false) (hc : localCheck st w d b c = true) : φ d=b := by
  have eq := pick_sound φ lin zero st (c/2) ok
  unfold localCheck at hc
  dsimp only at hc
  split at hc
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simp [hw] at eq
  · have p := beq_iff_eq.mp hc
    rw [p] at eq
    simpa [lin,hw] using eq

inductive T where
  | close (cs : List Nat)
  | step (x d : Nat) (b : Bool) (cs : List Nat) (next : T)
  | fork (d : Nat) (off onBranch : T)

def run (m : Nat) (xs : List Nat) : T → List (Nat × Bool) → Bool
  | .close cs, st =>
    cs.any (fun c => pick st c == (0,true)) ||
    (List.range 12).all (fun i => cs.any (fun c => pick st c == (2^i,false)))
  | .step x d b cs next,st =>
    authorized m xs x && (openKeys m x).all (fun k => cs.any (localCheck st (x ^^^ ref.getD k 0) d b)) &&
      run m xs next ((d,b)::st)
  | .fork d a b, st => run m xs a ((d,false)::st) && run m xs b ((d,true)::st)

theorem sound (m : Nat) (xs : List Nat) (φ : Nat → Bool) (lin : ∀ x y, φ (x ^^^ y) = (φ x ^^ φ y))
    (zero : φ 0=false) (nonzero : ∃ i<12, φ (2^i)=true) (valid : phase φ m xs)
    (tr : T) (st : List (Nat × Bool)) (ok : ∀ v∈st, φ v.1=v.2)
    (h : run m xs tr st=true) : False := by
  induction tr generalizing st with
  | close cs =>
    simp only [run,Bool.or_eq_true] at h
    rcases h with hc | hu
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hc
      have p := beq_iff_eq.mp hc
      have eq := pick_sound φ lin zero st c ok
      rw [p] at eq
      simp [zero] at eq
    · obtain ⟨i,hi,ht⟩ := nonzero
      obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hu i (List.mem_range.mpr hi))
      have eq := pick_sound φ lin zero st c ok
      rw [beq_iff_eq.mp hc] at eq
      simp [ht] at eq
  | step x d b cs next ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨k,hk,w⟩ := valid x h.1.1
    obtain ⟨c,_,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.2 k hk)
    have hd := local_sound φ lin zero st ok w hc
    apply ih ((d,b)::st) _ h.2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | old
    · exact hd
    · exact ok _ old
  | fork d a b ia ib =>
    simp only [run,Bool.and_eq_true] at h
    cases eq : φ d with
    | false =>
      apply ia ((d,false)::st) _ h.1
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old
    | true =>
      apply ib ((d,true)::st) _ h.2
      intro v hv
      rcases List.mem_cons.mp hv with rfl | old
      · exact eq
      · exact ok _ old

def last0 : T := (.step 66 22 false [0] (.step 68 6 false [2] (.step 98 32 false [4] (.step 140 200 false [12] (.step 161 11 false [22] (.step 266 323 false [34] (.step 1036 1539 false [100] (.step 2058 2563 false [136] (.step 3457 576 false [36,154] (.step 10 67 false [544,546] (.step 14 2 false [1602,1606] (.step 20 1 false [6,14] (.close [3072,1,2,1026,131,512,388,7,68,44,15,28])))))))))))))
theorem lastRun0 : run 2063859 [66, 68, 3457] last0 [] = true := by decide +kernel
theorem end0 (φ : Nat → Bool)
  (lin : ∀ x y, φ (x ^^^ y)=(φ x ^^ φ y)) (zero : φ 0=false)
  (nz : ∃i<12,φ (2^i)=true) (D : PEqualNP.ProofComplexity.LinClause PEqualNP.Outside.L_pcx_119.ShortCut.V)
  (owns : ∀ t, PEqualNP.Outside.L_pcx_119.ShortCut.localSeed 1331522 t=true →
    PEqualNP.Outside.L_pcx_119.ShortCut.Dead D t)
  (upper : ∀ t, PEqualNP.Outside.L_pcx_119.ShortCut.Dead D t →
    PEqualNP.Outside.L_pcx_119.ShortCut.rawMask t &&& (732337 ||| 1331522) ≠ 0)
  (route : ∀ x, (clear 2063859 x=true ∨ (clear 732337 x=true ∧ ¬PEqualNP.Outside.L_pcx_119.ShortCut.Dead D x)) →
    ∃ k∈openKeys 2063859 x,φ (x ^^^ ref.getD k 0)=false) : False := by
  apply sound 2063859 [66, 68, 3457] φ lin zero nz _ last0 [] (by simp) lastRun0
  intro x h
  apply route
  simp only [authorized,Bool.or_eq_true] at h
  rcases h with clearAll | member
  · exact Or.inl clearAll
  · right
    have hm : x ∈ ([66, 68, 3457] : List Nat) := by simpa using member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0|h1|h2
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point00 D owns upper⟩
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point01 D owns upper⟩
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point02 D owns upper⟩
def last1 : T := (.step 10 94 false [0] (.step 12 6 false [2] (.step 98 48 false [2] (.step 140 128 false [12] (.step 161 27 false [22] (.step 266 256 false [32] (.step 1092 1539 false [108] (.step 2114 2563 false [152] (.step 3121 520 false [322,388] (.step 66 11 false [288,610] (.step 70 2 false [66,1734] (.step 132 1 false [14,3334] (.close [256,1,2,1026,132,644,3203,7,64,44,15,28])))))))))))))
theorem lastRun1 : run 3129077 [10, 12, 3121] last1 [] = true := by decide +kernel
theorem end1 (φ : Nat → Bool)
  (lin : ∀ x y, φ (x ^^^ y)=(φ x ^^ φ y)) (zero : φ 0=false)
  (nz : ∃i<12,φ (2^i)=true) (D : PEqualNP.ProofComplexity.LinClause PEqualNP.Outside.L_pcx_119.ShortCut.V)
  (owns : ∀ t, PEqualNP.Outside.L_pcx_119.ShortCut.localSeed 2396740 t=true →
    PEqualNP.Outside.L_pcx_119.ShortCut.Dead D t)
  (upper : ∀ t, PEqualNP.Outside.L_pcx_119.ShortCut.Dead D t →
    PEqualNP.Outside.L_pcx_119.ShortCut.rawMask t &&& (732337 ||| 2396740) ≠ 0)
  (route : ∀ x, (clear 3129077 x=true ∨ (clear 732337 x=true ∧ ¬PEqualNP.Outside.L_pcx_119.ShortCut.Dead D x)) →
    ∃ k∈openKeys 3129077 x,φ (x ^^^ ref.getD k 0)=false) : False := by
  apply sound 3129077 [10, 12, 3121] φ lin zero nz _ last1 [] (by simp) lastRun1
  intro x h
  apply route
  simp only [authorized,Bool.or_eq_true] at h
  rcases h with clearAll | member
  · exact Or.inl clearAll
  · right
    have hm : x ∈ ([10, 12, 3121] : List Nat) := by simpa using member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0|h1|h2
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point10 D owns upper⟩
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point11 D owns upper⟩
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point12 D owns upper⟩
def last2 : T := (.step 10 542 false [0] (.step 12 6 false [2] (.step 546 48 false [2] (.step 770 384 false [4] (.step 1036 1024 false [24] (.step 1057 27 false [42] (.step 1092 195 false [102] (.step 2058 2048 false [128] (.step 433 72 false [356,388] (.step 514 11 false [266,272] (.step 518 2 false [22,34] (.step 1028 1 false [3206,3310] (.close [128,1,2,1026,68,580,3139,7,44,300,15,16])))))))))))))
theorem lastRun2 : run 3927993 [10, 12, 433] last2 [] = true := by decide +kernel
theorem end2 (φ : Nat → Bool)
  (lin : ∀ x y, φ (x ^^^ y)=(φ x ^^ φ y)) (zero : φ 0=false)
  (nz : ∃i<12,φ (2^i)=true) (D : PEqualNP.ProofComplexity.LinClause PEqualNP.Outside.L_pcx_119.ShortCut.V)
  (owns : ∀ t, PEqualNP.Outside.L_pcx_119.ShortCut.localSeed 3195656 t=true →
    PEqualNP.Outside.L_pcx_119.ShortCut.Dead D t)
  (upper : ∀ t, PEqualNP.Outside.L_pcx_119.ShortCut.Dead D t →
    PEqualNP.Outside.L_pcx_119.ShortCut.rawMask t &&& (732337 ||| 3195656) ≠ 0)
  (route : ∀ x, (clear 3927993 x=true ∨ (clear 732337 x=true ∧ ¬PEqualNP.Outside.L_pcx_119.ShortCut.Dead D x)) →
    ∃ k∈openKeys 3927993 x,φ (x ^^^ ref.getD k 0)=false) : False := by
  apply sound 3927993 [10, 12, 433] φ lin zero nz _ last2 [] (by simp) lastRun2
  intro x h
  apply route
  simp only [authorized,Bool.or_eq_true] at h
  rcases h with clearAll | member
  · exact Or.inl clearAll
  · right
    have hm : x ∈ ([10, 12, 433] : List Nat) := by simpa using member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h0|h1|h2
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point20 D owns upper⟩
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point21 D owns upper⟩
    · subst x; exact ⟨by decide +kernel,PEqualNP.Outside.L_pcx_119.ShortCut.point22 D owns upper⟩
end PEqualNP.Outside.Lpcx119Pivot
