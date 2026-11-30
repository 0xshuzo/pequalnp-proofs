import PEqualNP.Defs
namespace ShoreShift
variable {P Q : Type}
abbrev Word (P : Type) := P → Bool
def hit (E : P → Q → Prop) (x w : Word P) (q : Q) := ∃ p, E p q ∧ x p ≠ w p
theorem swapHit {E : P → Q → Prop} {x y : Word P} {q} : hit E x y q ↔ hit E y x q := by
  constructor <;> rintro ⟨p,h,ne⟩ <;> exact ⟨p,h,Ne.symm ne⟩
theorem noSelf (E : P → Q → Prop) (x : Word P) (q : Q) : ¬ hit E x x q := by
  rintro ⟨p,_,h⟩
  exact h rfl
theorem sameBit {a b c : Bool} (h : a ≠ b) (i : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all
theorem pairOfThree (f : Fin 3 → Bool) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a = f b := by
  by_cases n : f 0 = f 1
  · exact ⟨0,1,2,by decide,by decide,by decide,n⟩
  by_cases h : f 0 = f 2
  · exact ⟨0,2,1,by decide,by decide,by decide,h⟩
  exact ⟨1,2,0,by decide,by decide,by decide,sameBit n h⟩

variable (E : P → Q → Prop) (w : Fin 3 → Word P) (bit : Word P → Fin 3 → Bool)
def OneBit : Prop := ∀ x i j, bit x i = bit x j → ∀ q, hit E x (w i) q ↔ hit E x (w j) q

theorem discrete (law : OneBit E w bit) (visible : ∀ i j, i ≠ j → ∃ q, hit E (w i) (w j) q)
    {q : Q} (active : hit E (w 0) (w 1) q) : ∀ i j, i ≠ j → hit E (w i) (w j) q := by
  have different (i j : Fin 3) (ne : i ≠ j) : bit (w i) i ≠ bit (w i) j := by
    obtain ⟨r,hr⟩ := visible i j ne
    intro e
    exact noSelf E _ r ((law _ i j e r).2 hr)
  have away (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) :
      hit E (w i) (w j) q ↔ hit E (w i) (w k) q :=
    law _ j k (sameBit (different i j ij) (different i k ik)) q
  have zero (j : Fin 3) (h : 0 ≠ j) := (away 0 1 j (by decide) h).mp active
  intro i j ij
  by_cases hi : i = 0
  · subst i
    exact zero j ij
  · exact (away i 0 j hi ij).mp ((swapHit).mp (zero i (Ne.symm hi)))

theorem noRescue (visible : ∀ i j, i ≠ j → ∃ q, hit E (w i) (w j) q)
    {v : P} {q r : Q} (evq : E v q) (evr : E v r)
    (meet : ∀ p, E p q → E p r → p = v) (diff : w 0 v ≠ w 1 v) : ¬ OneBit E w bit := by
  classical
  intro law
  have dq := discrete E w bit law visible (show hit E (w 0) (w 1) q from ⟨v,evq,diff⟩)
  have dr := discrete E w bit law visible (show hit E (w 0) (w 1) r from ⟨v,evr,diff⟩)
  obtain ⟨a,b,c,ab,ac,bc,shared⟩ := pairOfThree (fun i => w i v)
  let x : Word P := fun z => if E z q then w a z else w b z
  have eqQ (z : P) (hz : E z q) : x z = w a z := if_pos hz
  have eqR (z : P) (hz : E z r) : x z = w b z := by
    by_cases h : E z q
    · rw [eqQ z h,meet z h hz]
      exact shared
    · exact if_neg h
  have negQ : ¬ hit E x (w a) q := by
    rintro ⟨z,h,n⟩
    exact n (eqQ z h)
  have negR : ¬ hit E x (w b) r := by
    rintro ⟨z,h,n⟩
    exact n (eqR z h)
  have posQ (j : Fin 3) (h : a ≠ j) : hit E x (w j) q := by
    obtain ⟨z,ez,n⟩ := dq a j h
    exact ⟨z,ez,fun bad => n ((eqQ z ez).symm.trans bad)⟩
  obtain ⟨z,ez,n⟩ := dr b c bc
  have posR : hit E x (w c) r := ⟨z,ez,fun bad => n ((eqR z ez).symm.trans bad)⟩
  have nb : bit x a ≠ bit x b := fun e => negQ ((law _ a b e q).2 (posQ b ab))
  have nc : bit x a ≠ bit x c := fun e => negQ ((law _ a c e q).2 (posQ c ac))
  exact negR ((law _ b c (sameBit nb nc) r).2 posR)
end ShoreShift
namespace ShoreShift
variable {P Q Z : Type}
def shift (x a : Word P) : Word P := fun p => xor (x p) (a p)
def Query (E : P → Q → Prop) (x : Word P) (q : Q) := ∃ p, E p q ∧ x p = true
theorem queryShift (E : P → Q → Prop) (x a : Word P) (q : Q) :
    Query E (shift x a) q ↔ hit E x a q := by
  have iffBit (j : P) : shift x a j = true ↔ x j ≠ a j := by
    unfold shift
    cases x j <;> cases a j <;> decide
  constructor
  · rintro ⟨j,h,b⟩
    exact ⟨j,h,(iffBit j).mp b⟩
  · rintro ⟨j,h,b⟩
    exact ⟨j,h,(iffBit j).mpr b⟩
theorem decoder {E : P → Q → Prop}
    (geometry : ∀ v, ∃ q r, E v q ∧ E v r ∧ ∀ p, E p q → E p r → p = v)
    (code : Word P → Z) (extra : Word P → Bool) (dec : Z → Bool → Q → Bool)
    (exactly : ∀ x q, dec (code x) (extra x) q = true ↔ Query E x q)
    (w : Fin 3 → Word P) (inj : Function.Injective w)
    (fixed : ∀ x i j, code (shift x (w i)) = code (shift x (w j))) : False := by
  classical
  have differ (i j : Fin 3) (ne : i ≠ j) : ∃ p, w i p ≠ w j p := by
    by_contra! equal
    exact ne (inj (funext equal))
  have visible (i j : Fin 3) (ne : i ≠ j) : ∃ q, hit E (w i) (w j) q := by
    obtain ⟨v,h⟩ := differ i j ne
    obtain ⟨q,_,hq,_,_⟩ := geometry v
    exact ⟨q,v,hq,h⟩
  obtain ⟨v,h⟩ := differ 0 1 (by decide)
  obtain ⟨q,r,hq,hr,meet⟩ := geometry v
  apply noRescue E w (fun x i => extra (shift x (w i))) visible hq hr meet h
  intro x i j b t
  rw [← queryShift,← queryShift,← exactly,← exactly,fixed x i j,b]

theorem sizeLimit {E : P → Q → Prop} [Fintype P] [Fintype Z]
    (geometry : ∀ v, ∃ q r, E v q ∧ E v r ∧ ∀ p, E p q → E p r → p = v)
    (code : Word P → Z) (extra : Word P → Bool) (dec : Z → Bool → Q → Bool)
    (exactly : ∀ x q, dec (code x) (extra x) q = true ↔ Query E x q)
    (stable : ∀ a b, code a = code b → ∀ x, code (shift x a) = code (shift x b)) :
    Fintype.card (Word P) ≤ 2 * Fintype.card Z := by
  classical
  let X : Finset (Word P) := Finset.univ
  have h := Finset.card_le_mul_card_image (f := code) X 2 (fun z _ => by
    by_contra n
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp (by omega :
       2 < (X.filter (fun x => code x = z)).card)
    simp only [Finset.mem_filter] at ha hb hc
    let w : Fin 3 → Word P := ![a,b,c]
    have inj : Function.Injective w := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [w,eq_comm]
    have atz : ∀ i, code (w i) = z := by
      intro i
      fin_cases i <;> simp [w,ha.2,hb.2,hc.2]
    exact decoder geometry code extra dec exactly w inj (fun x i j => stable _ _ ((atz i).trans (atz j).symm) x))
  have m : (X.image code).card ≤ Fintype.card Z := Finset.card_le_univ _
  simpa [X] using h.trans (Nat.mul_le_mul_left 2 m)
end ShoreShift
