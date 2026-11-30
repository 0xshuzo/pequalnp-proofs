import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177_FourRows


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
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev I := Fin 16
def boards : I → Nat := ![263040,541185,541184,274440,136320,9480,132120,9345,266880,9240,540930,541200,270345,147464,147600,1170]

def cell (x : Nat) (p : Fin 5) (h : Fin 4) : Bool := x.testBit (4*p.val+h.val)
def model (x : Nat) : Bool :=
  ((List.finRange 5).all (fun p => (List.finRange 4).any (fun h => cell x p h))) &&
  ((List.finRange 4).all (fun h => (List.finRange 5).all (fun p =>
    (List.finRange 5).all (fun q => decide (p=q) || decide (h.val=0 ∧ p.val<4 ∧ q.val<4) ||
      !cell x p h || !cell x q h))))
def joint (i j k : I) : Nat := boards i ^^^ boards j ^^^ boards k
theorem reaches : ∀ i : I, ∀ p q : Fin 5, ∀ h : Fin 4,
    cell (boards i) p h = true → cell (boards i) q h = true → p=q := by decide +kernel
theorem mono (χ : I → Bool) : ∃ i j k : I, model (joint i j k) = true ∧ χ i = χ j ∧ χ i = χ k := by
  classical
  by_contra bad
  have avoid (i j k : I) (ok : model (joint i j k) = true) {v : Bool}
      (x : χ i = v) (y : χ j = v) (z : χ k = v) : False :=
    bad ⟨i,j,k,ok,x.trans y.symm,x.trans z.symm⟩
  have force (i j k : I) (ok : model (joint i j k) = true) {v : Bool}
      (h1 : χ i = v) (h2 : χ j = v) : χ k = !v := by
    cases v <;> cases h3 : χ k <;> first | rfl | exact False.elim (avoid i j k ok h1 h2 h3)
  cases h5 : χ 5 with
  | false =>
    cases h3 : χ 3 with
    | false =>
      have h6 : χ 6 = true := force 3 5 6 (by decide +kernel) h3 h5
      have h7 : χ 7 = true := force 3 5 7 (by decide +kernel) h3 h5
      have h9 : χ 9 = true := force 3 5 9 (by decide +kernel) h3 h5
      have h15 : χ 15 = true := force 3 5 15 (by decide +kernel) h3 h5
      have h4 : χ 4 = false := force 7 9 4 (by decide +kernel) h7 h9
      have h12 : χ 12 = true := force 4 5 12 (by decide +kernel) h4 h5
      have h8 : χ 8 = false := force 7 9 8 (by decide +kernel) h7 h9
      have h10 : χ 10 = false := force 7 15 10 (by decide +kernel) h7 h15
      have h1 : χ 1 = true := force 8 10 1 (by decide +kernel) h8 h10
      have h2 : χ 2 = true := force 8 10 2 (by decide +kernel) h8 h10
      have h11 : χ 11 = false := force 1 2 11 (by decide +kernel) h1 h2
      have h14 : χ 14 = true := force 4 10 14 (by decide +kernel) h4 h10
      exact avoid 8 10 11 (by decide +kernel) h8 h10 h11
    | true =>
      cases h12 : χ 12 with
      | false =>
        have h4 : χ 4 = true := force 5 12 4 (by decide +kernel) h5 h12
        have h9 : χ 9 = true := force 5 12 9 (by decide +kernel) h5 h12
        have h7 : χ 7 = false := force 4 9 7 (by decide +kernel) h4 h9
        have h13 : χ 13 = true := force 5 7 13 (by decide +kernel) h5 h7
        have h14 : χ 14 = false := force 4 13 14 (by decide +kernel) h4 h13
        exact avoid 5 7 14 (by decide +kernel) h5 h7 h14
      | true =>
        have h0 : χ 0 = false := force 3 12 0 (by decide +kernel) h3 h12
        have h6 : χ 6 = false := force 3 12 6 (by decide +kernel) h3 h12
        have h4 : χ 4 = true := force 0 6 4 (by decide +kernel) h0 h6
        have h8 : χ 8 = true := force 0 6 8 (by decide +kernel) h0 h6
        have h11 : χ 11 = false := force 3 12 11 (by decide +kernel) h3 h12
        cases h1 : χ 1 with
        | false =>
          have h2 : χ 2 = true := force 1 11 2 (by decide +kernel) h1 h11
          have h9 : χ 9 = true := force 1 5 9 (by decide +kernel) h1 h5
          have h10 : χ 10 = true := force 1 11 10 (by decide +kernel) h1 h11
          exact avoid 2 8 10 (by decide +kernel) h2 h8 h10
        | true =>
          have h2 : χ 2 = false := force 1 4 2 (by decide +kernel) h1 h4
          have h14 : χ 14 = false := force 1 4 14 (by decide +kernel) h1 h4
          have h10 : χ 10 = false := force 1 8 10 (by decide +kernel) h1 h8
          exact avoid 2 10 11 (by decide +kernel) h2 h10 h11
  | true =>
    cases h3 : χ 3 with
    | false =>
      cases h12 : χ 12 with
      | false =>
        have h0 : χ 0 = true := force 3 12 0 (by decide +kernel) h3 h12
        have h6 : χ 6 = true := force 3 12 6 (by decide +kernel) h3 h12
        have h4 : χ 4 = false := force 0 6 4 (by decide +kernel) h0 h6
        have h8 : χ 8 = false := force 0 6 8 (by decide +kernel) h0 h6
        have h11 : χ 11 = true := force 3 12 11 (by decide +kernel) h3 h12
        cases h1 : χ 1 with
        | false =>
          have h2 : χ 2 = true := force 1 4 2 (by decide +kernel) h1 h4
          have h14 : χ 14 = true := force 1 4 14 (by decide +kernel) h1 h4
          have h10 : χ 10 = true := force 1 8 10 (by decide +kernel) h1 h8
          exact avoid 2 10 11 (by decide +kernel) h2 h10 h11
        | true =>
          have h2 : χ 2 = false := force 1 11 2 (by decide +kernel) h1 h11
          have h9 : χ 9 = false := force 1 5 9 (by decide +kernel) h1 h5
          have h10 : χ 10 = false := force 1 11 10 (by decide +kernel) h1 h11
          exact avoid 2 8 10 (by decide +kernel) h2 h8 h10
      | true =>
        have h4 : χ 4 = false := force 5 12 4 (by decide +kernel) h5 h12
        have h9 : χ 9 = false := force 5 12 9 (by decide +kernel) h5 h12
        have h7 : χ 7 = true := force 4 9 7 (by decide +kernel) h4 h9
        have h13 : χ 13 = false := force 5 7 13 (by decide +kernel) h5 h7
        have h14 : χ 14 = true := force 4 13 14 (by decide +kernel) h4 h13
        exact avoid 5 7 14 (by decide +kernel) h5 h7 h14
    | true =>
      have h6 : χ 6 = false := force 3 5 6 (by decide +kernel) h3 h5
      have h7 : χ 7 = false := force 3 5 7 (by decide +kernel) h3 h5
      have h9 : χ 9 = false := force 3 5 9 (by decide +kernel) h3 h5
      have h15 : χ 15 = false := force 3 5 15 (by decide +kernel) h3 h5
      have h4 : χ 4 = true := force 7 9 4 (by decide +kernel) h7 h9
      have h12 : χ 12 = false := force 4 5 12 (by decide +kernel) h4 h5
      have h8 : χ 8 = true := force 7 9 8 (by decide +kernel) h7 h9
      have h10 : χ 10 = true := force 7 15 10 (by decide +kernel) h7 h15
      have h1 : χ 1 = false := force 8 10 1 (by decide +kernel) h8 h10
      have h2 : χ 2 = false := force 8 10 2 (by decide +kernel) h8 h10
      have h11 : χ 11 = true := force 1 2 11 (by decide +kernel) h1 h2
      have h14 : χ 14 = false := force 4 10 14 (by decide +kernel) h4 h10
      exact avoid 8 10 11 (by decide +kernel) h8 h10 h11
abbrev Cell := V
theorem resolutionSound {x : Cell → Bool} {C D R : LinClause Cell}
    (p : IsLinResolvent C D R) (c : LinClauseSat x C) (d : LinClauseSat x D) :
    LinClauseSat x R := by
  obtain ⟨f,_,_,rfl⟩ := p
  obtain ⟨u,hu,su⟩ := c
  obtain ⟨v,hv,sv⟩ := d
  by_cases e : u = (f,false)
  · by_cases e' : v = (f,true)
    · subst u
      subst v
      have impossible : false = true := su.mp (sv.mpr rfl)
      contradiction
    · exact ⟨v,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e',hv⟩),sv⟩
  · exact ⟨u,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hu⟩),su⟩

theorem derivationSound {F : Set (LinClause Cell)} {π} {x : Cell → Bool}
    (d : IsLinDerivation F π) (init : ∀ C ∈ F, LinClauseSat x C) :
    ∀ C ∈ π, LinClauseSat x C := by
  induction d with
  | nil => simp
  | ax _ ax ih =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl|old
    · exact init _ ax
    · exact ih _ old
  | res _ hC hD step ih =>
    intro R hr
    rcases List.mem_cons.mp hr with rfl|old
    · exact resolutionSound step (ih _ hC) (ih _ hD)
    · exact ih _ old
  | weak _ hc w ih =>
    intro D hd
    rcases List.mem_cons.mp hd with rfl|old
    · exact w _ (ih _ hc)
    · exact ih _ old

def row (p : Fin 5) : Clause Cell :=
  Finset.univ.image (fun h : Fin 4 => ((p,h),true))
def coll (p q : Fin 5) (h : Fin 4) : Clause Cell :=
  {((p,h),false),((q,h),false)}
theorem litEq {x : Cell → Bool} (v : Cell) (b : Bool) (h : x v = b) :
    LinEqSat x ({v},b) := by
  have e : ({v} : Finset Cell).filter (fun u => x u = true) = (if b then {v} else ∅) := by
    ext u
    by_cases eq : u = v
    · subst u
      cases b <;> simp [h]
    · cases b <;> simp [eq]
  unfold LinEqSat
  change (Odd (({v} : Finset Cell).filter (fun u => x u = true)).card ↔ b = true)
  rw [e]
  cases b <;> simp


def suffix : Set (LinClause V) := {K | (∃ p, K = linOfClause (row p)) ∨
    ∃ (p q : Fin 5) (h : Fin 4), p ≠ q ∧ ¬ (h.val=0 ∧ p.val<4 ∧ q.val<4) ∧ K = linOfClause (coll p q h)}

theorem models (x : Nat) (mx : model x = true) : ∀ R ∈ suffix, LinClauseSat (assignment x) R := by
  unfold model at mx
  rw [Bool.and_eq_true] at mx
  obtain ⟨hr,hh⟩ := mx
  intro R raw
  rcases raw with ⟨p,rfl⟩ | ⟨p,q,h,ne,late,rfl⟩
  · obtain ⟨h,_,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr p (by simp))
    refine ⟨_,Finset.mem_image.mpr ⟨((p,h),true),?_,rfl⟩,litEq _ true yes⟩
    exact Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩
  · have pair := List.all_eq_true.mp
        (List.all_eq_true.mp (List.all_eq_true.mp hh h (by simp)) p (by simp)) q (by simp)
    by_cases hp : cell x p h = true
    · have no : cell x q h = false := by
        cases e : cell x q h with
        | false => rfl
        | true => simp [ne,late,hp,e] at pair
      exact ⟨_,Finset.mem_image.mpr ⟨((q,h),false),by simp [coll],rfl⟩,litEq _ false no⟩
    · have no : cell x p h = false := Bool.eq_false_iff.mpr hp
      exact ⟨_,Finset.mem_image.mpr ⟨((p,h),false),by simp [coll],rfl⟩,litEq _ false no⟩
theorem sharedPhysical {π : List (LinClause V)} (der : IsLinDerivation suffix π)
    {K H : LinClause V} (k : K ∈ π) (h : H ∈ π) :
    ∃ i : I, LinClauseSat (assignment (boards i)) K ∧ LinClauseSat (assignment (boards i)) H := by
  classical
  by_contra none
  let color : I → Bool := fun i => decide (¬ LinClauseSat (assignment (boards i)) K)
  obtain ⟨i,j,m,ok,ij,im⟩ := mono color
  by_cases red : color i = true
  · have nk : ¬ LinClauseSat (assignment (joint i j m)) K :=
      flat_closed K _ _ _ (of_decide_eq_true red)
        (of_decide_eq_true (ij.symm.trans red)) (of_decide_eq_true (im.symm.trans red))
    exact nk (derivationSound der (models _ ok) _ k)
  · have ab (u : I) (e : color u = color i) : ¬ LinClauseSat (assignment (boards u)) H := by
      intro sh
      apply none
      refine ⟨u,?_,sh⟩
      by_contra nk
      exact red (e.symm.trans (decide_eq_true nk))
    exact (flat_closed H _ _ _ (ab _ rfl) (ab _ ij.symm) (ab _ im.symm))
      (derivationSound der (models _ ok) _ h)

def oldAxioms : Set (LinClause V) :=
  {K | ∃ p q : Fin 5, p ≠ q ∧ K = linOfClause (coll p q 0)}
theorem goodOld (i : I) : ∀ A ∈ oldAxioms, LinClauseSat (assignment (boards i)) A := by
  rintro A ⟨p,q,ne,rfl⟩
  by_cases hp : cell (boards i) p 0 = true
  · have hq : cell (boards i) q 0 = false :=
      Bool.eq_false_iff.mpr (fun h => ne (reaches i p q 0 hp h))
    exact ⟨_,Finset.mem_image.mpr ⟨((q,0),false), by simp [coll],rfl⟩,litEq _ false hq⟩
  · exact ⟨_,Finset.mem_image.mpr ⟨((p,0),false), by simp [coll],rfl⟩,
        litEq _ false (Bool.eq_false_iff.mpr hp)⟩

theorem twoStage {α β : List (LinClause V)} {K H : LinClause V}
    (left : IsLinDerivation suffix α) (hk : K ∈ α) (hh : H ∈ α)
    (right : IsLinDerivation (oldAxioms ∪ {K,H}) β) : (∅ : LinClause V) ∉ β := by
  obtain ⟨i,sK,sH⟩ := sharedPhysical left hk hh
  have init : ∀ A ∈ (oldAxioms ∪ {K,H} : Set (LinClause V)), LinClauseSat (assignment (boards i)) A := by
    intro A ha
    rcases ha with old | extra
    · exact goodOld i _ old
    · change A = K ∨ A = H at extra
      rcases extra with rfl | rfl
      · exact sK
      · exact sH
  intro mem
  obtain ⟨q,hq,_⟩ := derivationSound right init _ mem
  exact Finset.notMem_empty q hq
end PEqualNP.Outside.L_pcx_177_FourRows
