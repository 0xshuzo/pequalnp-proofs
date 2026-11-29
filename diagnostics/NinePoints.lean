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
