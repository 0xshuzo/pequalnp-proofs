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
