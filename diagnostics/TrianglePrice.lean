import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_177.TrianglePrice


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


abbrev Edge := Fin 10
abbrev Tri := Fin 10
abbrev Point := Fin 48
def points : Array Nat := #[541200,295440,533520,164880,272400,149520,540960,295200,529440,99360,268320,84000,532800,164160,528960,98880,137280,75840,270720,147840,266880,82560,136320,74880,541185,295425,533505,164865,272385,149505,540930,295170,529410,99330,268290,83970,532740,164100,528900,98820,137220,75780,270600,147720,266760,82440,136200,74760]
def left : Array Nat := #[0,0,0,0,1,1,1,2,2,3]
def right : Array Nat := #[1,2,3,4,2,3,4,3,4,4]
def triMask : Array Nat := #[19,37,73,134,266,524,176,336,608,896]
def aa : Array Nat := #[0,0,0,6,6,8,0,0,0,6,0,2,3,0,0,2,0,0,2,0,2,0,1,0,1,0,0,1,0,0,4,1,0,1,0,0,1,0,0,0]
def bb : Array Nat := #[6,8,9,14,15,17,6,6,8,14,6,6,6,12,13,16,6,6,6,12,12,12,12,8,8,10,14,14,12,8,18,18,18,10,10,9,20,20,19,11]
def cc : Array Nat := #[24,24,24,24,24,26,38,39,45,45,30,30,30,30,30,32,36,37,43,43,36,36,36,38,38,38,32,32,42,44,42,42,42,44,44,45,34,34,37,39]

def point (p : Point) := points[p.val]!
def irow (e : Edge) : Fin 5 := Fin.ofNat 5 (left[e.val]!)
def jrow (e : Edge) : Fin 5 := Fin.ofNat 5 (right[e.val]!)
def inTri (t : Tri) (e : Edge) := (triMask[t.val]!).testBit e.val
def aa' (h : Fin 4) (t : Tri) : Point := Fin.ofNat 48 (aa[10*h.val+t.val]!)
def bb' (h : Fin 4) (t : Tri) : Point := Fin.ofNat 48 (bb[10*h.val+t.val]!)
def cc' (h : Fin 4) (t : Tri) : Point := Fin.ofNat 48 (cc[10*h.val+t.val]!)
def witness (h : Fin 4) (t : Tri) :=
  point (aa' h t) ^^^ point (bb' h t) ^^^ point (cc' h t)
theorem rows_ok : ∀ (h : Fin 4) (t : Tri) (p : Fin 5), ∃ k : Fin 4,
    assignment (witness h t) (p,k) = true := by decide +kernel
theorem collisions_ok : ∀ (h : Fin 4) (t : Tri) (k : Fin 4) (e : Edge),
    assignment (witness h t) (irow e,k) = true →
    assignment (witness h t) (jrow e,k) = true → k=h ∧ inTri t e = true := by decide +kernel
def selected (m : Fin 1024) (e : Edge) := m.val.testBit e.val
def edgeCount (m : Fin 1024) := (List.finRange 10).countP (fun e => selected m e)
theorem mantel : ∀ m : Fin 1024, (∀ t : Tri, ∃ e : Edge, inTri t e = true ∧ selected m e = true) →
    4 ≤ edgeCount m := by decide +kernel
def basis (m : Fin 4 → Fin 1024) : Set (LinClause V) := {K |
    (∃ p, K=linOfClause (row p)) ∨
    ∃ (h : Fin 4) (e : Edge), selected (m h) e = true ∧ K=linOfClause (coll (irow e) (jrow e) h)}
theorem per_hole {m : Fin 4 → Fin 1024} {π : List (LinClause V)}
    (d : IsLinDerivation (basis m) π) {D : LinClause V} (hd : D ∈ π)
    (miss : ∀ p : Point, ¬LinClauseSat (assignment (point p)) D) (h : Fin 4) :
    4 ≤ edgeCount (m h) := by
  apply mantel
  intro t
  by_contra no
  have wrong := flat_closed D _ _ _ (miss (aa' h t)) (miss (bb' h t)) (miss (cc' h t))
  apply wrong
  apply derivationSound d _ D hd
  intro R hr
  rcases hr with ⟨p,rfl⟩ | ⟨k,e,picked,rfl⟩
  · obtain ⟨k,yes⟩ := rows_ok h t p
    refine ⟨_,Finset.mem_image.mpr ⟨((p,k),true),?_,rfl⟩,litEq _ true yes⟩
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  · by_cases hi : assignment (witness h t) (irow e,k) = true
    · have hj : assignment (witness h t) (jrow e,k) = false := Bool.eq_false_iff.mpr (by
        intro yes
        obtain ⟨rfl,inT⟩ := collisions_ok h t k e hi yes
        exact no ⟨e,inT,picked⟩)
      exact ⟨_,Finset.mem_image.mpr ⟨((jrow e,k),false),by simp [coll],rfl⟩,litEq _ false hj⟩
    · exact ⟨_,Finset.mem_image.mpr ⟨((irow e,k),false),by simp [coll],rfl⟩,litEq _ false (Bool.eq_false_iff.mpr hi)⟩
theorem sixteen {m : Fin 4 → Fin 1024} {π : List (LinClause V)}
    (d : IsLinDerivation (basis m) π) {D : LinClause V} (hd : D ∈ π)
    (miss : ∀ p : Point, ¬LinClauseSat (assignment (point p)) D) :
    16 ≤ ∑ h, edgeCount (m h) := by
  calc 16 = ∑ _h : Fin 4, 4 := by decide
       _ ≤ _ := Finset.sum_le_sum (fun h _ => per_hole d hd miss h)
end PEqualNP.Outside.L_pcx_177.TrianglePrice
