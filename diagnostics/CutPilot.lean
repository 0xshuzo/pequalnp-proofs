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
def family12 : List Nat := [640208445907010,319152124358722,635811473137730,316451275719860292,354873166008404,300688127268249684,3613086202955051092,354876857020500,305132411555924,320250696462420,3613578844293849172,316453483198808321,359008951079169,356810464694529,216346847609098,2616101316358832716,216373355635276,2616103794554987084,877289651419767380,895308447975760468,2607094120795103828,156363670145,77799926792836,640793433883268,75597212574348,75600903537292,568208486580876,216369060668044,585804967592588,216372751630988,886296851278463628,10715561563517114925708,603401448604300,2616101320653800076,1249965277685248652,1471856346038035084,357140908761740,2616101350718599820,638684604949132,638688295912076,9865667837125252371108,87644181249,77258492478210,77808382509826,218030340571906,87577072386,569959960806146,570509850837762,587556441817858,147706626818,640345884852994,640895774884610,2622857312196367108,75609359254282,216381207347978,358768969782026,357153055441674,638696751629066,1456002761614168852,601211015283476,2318547111064388372,2462645810492359444,355503788000020,2390868605072839444,601244771046164,2607094163744756500,2607094223874310932,2480547204989731620,2480720695294706468,139116692354,355469428290516,18924705537,638354160883969,2622859579804879105,638593672415498,10747851280248026962188]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem audit12 : record 1040 786 [1289,2130,2185] family12 = true := by decide +kernel
end PEqualNP.Outside.L_pcx_119.ShortCut
