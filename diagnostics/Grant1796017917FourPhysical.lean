import Mathlib
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
namespace FourCnf
abbrev G := Fin 512
abbrev W := Fin 64
def L (s : W) (v : Fin 3) : Bool := s.val.testBit v.val
def R (s : W) (v : Fin 3) : Bool := s.val.testBit (3 + v.val)
def E (g : G) (i j : Fin 3) : Bool := g.val.testBit (3*i.val + j.val)
def ok (g : G) : Bool := decide
 ((∀ i, E g i i = true) ∧
 (∀ i j k m, i ≠ j → k ≠ m → E g i k = true → E g j k = true →
    E g i m = true → E g j m = false))
def free (g : G) (s : W) : Bool := decide
 (∀ i j, L s i = true → R s j = true → E g i j = false)
def blocks (s t : W) : Bool := decide
 (∃ i, (L s i = true ∨ L t i = true) ∧ (R s i = true ∨ R t i = true))
def book (g : G) : Array W :=
  match g.val with
  | 273 => #[7, 14, 21, 28, 35]
  | 275 => #[7, 14, 28, 35, 42]
  | 277 => #[7, 14, 21, 28, 42]
  | 279 => #[7, 14, 28, 42, 56]
  | 281 => #[7, 21, 28, 35, 49]
  | 285 => #[7, 21, 28, 34, 56]
  | 305 => #[7, 14, 21, 28, 49]
  | 307 => #[7, 14, 28, 33, 56]
  | 309 => #[7, 14, 21, 28, 56]
  | 313 => #[7, 21, 28, 49, 56]
  | 337 => #[7, 21, 35, 42, 49]
  | 339 => #[7, 20, 35, 42, 56]
  | 345 => #[7, 21, 35, 49, 56]
  | 369 => #[7, 10, 21, 49, 56]
  | 371 => #[7, 10, 20, 33, 56]
  | 401 => #[7, 14, 35, 42, 49]
  | 403 => #[7, 14, 35, 42, 56]
  | 405 => #[7, 14, 17, 42, 56]
  | 409 => #[7, 12, 35, 49, 56]
  | 413 => #[7, 12, 17, 34, 56]
  | 465 => #[7, 35, 42, 49, 56]
  | _ => #[]
def row (g : G) (i : Fin 5) : W := (book g)[i.val]?.getD 0
def checkRow (g : G) : Bool := decide
 ((∀ i, free g (row g i) = true) ∧
 (∀ i j, i ≠ j → blocks (row g i) (row g j) = true))
theorem book_ok : ∀ g : G, ok g = true → checkRow g = true := by decide +kernel

theorem price (g : G) (hg : ok g = true) (k : ℕ)
    (al ar : Fin k → Fin 3 → Bool)
    (matched : ∀ t i, al t i = true ∨ ar t i = true)
    (safe : ∀ s, free g s = true → ∃ t, (∀ i, L s i = true → al t i = false) ∧
      (∀ i, R s i = true → ar t i = false)) : 5 ≤ k := by
  have data := of_decide_eq_true (book_ok g hg : decide _ = true)
  choose t hL hR using fun i => safe (row g i) (data.1 i)
  have inj : Function.Injective t := by
    intro a b e
    by_contra ne
    obtain ⟨i, hl, hr⟩ := of_decide_eq_true (data.2 a b ne : decide _ = true)
    rcases matched (t a) i with h | h
    · rcases hl with hl | hl
      · exact Bool.noConfusion ((hL a i hl).symm.trans h)
      · rw [e] at h
        exact Bool.noConfusion ((hL b i hl).symm.trans h)
    · rcases hr with hr | hr
      · exact Bool.noConfusion ((hR a i hr).symm.trans h)
      · rw [e] at h
        exact Bool.noConfusion ((hR b i hr).symm.trans h)
  simpa using Fintype.card_le_of_injective _ inj
end FourCnf
namespace FourCnf
def octet (x y z : Bool) : Fin 8 :=
  ⟨x.toNat + 2*y.toNat + 4*z.toNat, by cases x <;> cases y <;> cases z <;> decide⟩
def triple (x y z : Fin 8) : G := ⟨x.val + 8*y.val + 64*z.val, by omega⟩
def pack (a b c d e f g h k : Bool) := triple (octet a b c) (octet d e f) (octet g h k)
theorem key : ∀ a b c d e f g h k : Bool, ∀ i j : Fin 3,
  E (pack a b c d e f g h k) i j =
  (![![a,b,c],![d,e,f],![g,h,k]] : Fin 3 → Fin 3 → Bool) i j := by decide +kernel
theorem encode (F : Fin 3 → Fin 3 → Bool) : ∃ g, ∀ i j, E g i j = F i j := by
  refine ⟨pack (F 0 0) (F 0 1) (F 0 2) (F 1 0) (F 1 1) (F 1 2)
    (F 2 0) (F 2 1) (F 2 2), ?_⟩
  intro i j
  rw [key]
  fin_cases i <;> fin_cases j <;> rfl
theorem physical {P Q : Type} (edge : P → Q → Bool)
    (sq : ∀ u v x y, u ≠ v → x ≠ y → edge u x = true → edge v x = true →
       edge u y = true → edge v y = false)
    (p : Fin 3 → P) (q : Fin 3 → Q) (ip : Function.Injective p) (iq : Function.Injective q)
    (diag : ∀ i, edge (p i) (q i) = true) (k : ℕ)
    (left : Fin k → P → Prop) (right : Fin k → Q → Prop)
    (accepts : ∀ t i, left t (p i) ∨ right t (q i))
    (sound : ∀ (x : P → Prop) (y : Q → Prop),
      (∀ t, (∃ a, x a ∧ left t a) ∨ (∃ b, y b ∧ right t b)) →
      ∃ a b, x a ∧ y b ∧ edge a b = true) : 5 ≤ k := by
  classical
  obtain ⟨g, eg⟩ := encode (fun i j => edge (p i) (q j))
  have hg : ok g = true := by
    apply decide_eq_true
    constructor
    · intro i
      simpa only [eg] using diag i
    · intro i j r s ij rs a b c
      simp only [eg] at a b c ⊢
      exact sq _ _ _ _ (fun h => ij (ip h)) (fun h => rs (iq h)) a b c
  apply price g hg k (fun t i => decide (left t (p i))) (fun t i => decide (right t (q i)))
  · simpa only [decide_eq_true_eq] using accepts
  · intro s hs
    have dead := of_decide_eq_true (hs : decide _ = true)
    by_contra fails
    let x : P → Prop := fun a => ∃ i, L s i = true ∧ p i = a
    let y : Q → Prop := fun b => ∃ i, R s i = true ∧ q i = b
    have touches : ∀ t, (∃ a, x a ∧ left t a) ∨ (∃ b, y b ∧ right t b) := by
      intro t
      by_contra misses
      have nl : ∀ i, L s i = true → decide (left t (p i)) = false := by
        intro i hi
        apply decide_eq_false
        intro h
        exact misses (Or.inl ⟨p i, ⟨i,hi,rfl⟩, h⟩)
      have nr : ∀ i, R s i = true → decide (right t (q i)) = false := by
        intro i hi
        apply decide_eq_false
        intro h
        exact misses (Or.inr ⟨q i, ⟨i,hi,rfl⟩, h⟩)
      exact fails ⟨t,nl,nr⟩
    obtain ⟨a,b,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩,he⟩ := sound x y touches
    have no := dead i j hi hj
    rw [eg] at no
    exact Bool.noConfusion (no.symm.trans he)
end FourCnf
