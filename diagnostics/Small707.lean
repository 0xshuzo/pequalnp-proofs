import PEqualNP.Defs
namespace PEqualNP.Outside.GraySmall707
open Finset
def signed {G : Type} [Neg G] (b : Bool) (z : G) : G := if b then z else -z

variable {F G : Type} [AddCommGroup G]

theorem reject2 (P : F → G) (sign : F → Bool) (a b : F)
    (inj : Function.Injective P)
    (h : signed (sign a) (P a) + signed (sign b) (P b) = 0)
    (parity : signed (sign a) (1 : ZMod 4) + signed (sign b) (1 : ZMod 4) ≠ 2) : False := by
  cases ea : sign a <;> cases eb : sign b
  · apply parity
    rw [ea,eb]
    decide
  · have pay : P b = P a := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b)) + (P a) := by simp [signed,ea,eb] <;> abel
        _ = _ := by rw [h]; simp
    have eq := congrArg sign (inj pay)
    rw [eb,ea] at eq
    contradiction
  · have pay : P a = P b := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b)) + (P b) := by simp [signed,ea,eb] <;> abel
        _ = _ := by rw [h]; simp
    have eq := congrArg sign (inj pay)
    rw [ea,eb] at eq
    contradiction
  · apply parity
    rw [ea,eb]
    decide
theorem reject4 (P : F → G) (sign : F → Bool) (a b c d : F)
    (pairs : ∀ a b c d, P a+P b=P c+P d → a=c ∨ a=d)
    (fours : ∀ a b c d, P a+P b+P c+P d=0 → a=b ∧ a=c ∧ a=d)
    (different : ¬ (a=b ∧ a=c ∧ a=d))
    (h : signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d) = 0)
    (parity : signed (sign a) (1 : ZMod 4) + signed (sign b) (1 : ZMod 4) + signed (sign c) (1 : ZMod 4) + signed (sign d) (1 : ZMod 4) ≠ 2) : False := by
  cases ea : sign a <;> cases eb : sign b <;> cases ec : sign c <;> cases ed : sign d
  · apply different (fours _ _ _ _ ?_)
    calc
      _ = -(signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) := by simp [signed,ea,eb,ec,ed] <;> abel
      _ = _ := by rw [h]; simp
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P c + P d = P a + P b := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P a + P b) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ec,ea] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ec,eb] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P b + P d = P a + P c := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P a + P c) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [eb,ea] at eq
      contradiction
    · have eq := congrArg sign x
      rw [eb,ec] at eq
      contradiction
  · have pay : P b + P c = P a + P d := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P a + P d) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [eb,ea] at eq
      contradiction
    · have eq := congrArg sign x
      rw [eb,ed] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P a + P d = P b + P c := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P b + P c) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ea,eb] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ea,ec] at eq
      contradiction
  · have pay : P a + P c = P b + P d := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P b + P d) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ea,eb] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ea,ed] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · have pay : P a + P b = P c + P d := by
      calc
        _ = (signed (sign a) (P a) + signed (sign b) (P b) + signed (sign c) (P c) + signed (sign d) (P d)) + (P c + P d) := by simp [signed,ea,eb,ec,ed] <;> abel
        _ = _ := by rw [h]; simp
    rcases pairs _ _ _ _ pay with x | x
    · have eq := congrArg sign x
      rw [ea,ec] at eq
      contradiction
    · have eq := congrArg sign x
      rw [ea,ed] at eq
      contradiction
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply parity
    rw [ea,eb,ec,ed]
    decide
  · apply different (fours _ _ _ _ (by simpa [signed,ea,eb,ec,ed] using h))

theorem impossible (P : F→G) (sign : F→Bool)
    (inj : Function.Injective P)
    (pairs : ∀ a b c d, P a+P b=P c+P d → a=c ∨ a=d)
    (fours : ∀ a b c d, P a+P b+P c+P d=0 → a=b ∧ a=c ∧ a=d)
    (X : Finset (F × Bool)) (small : X.card=2 ∨ X.card=4)
    (h : (∑ e∈X,signed (sign e.1) (P e.1))=0)
    (parity : (∑ e∈X,signed (sign e.1) (1 : ZMod 4))≠2) : False := by
  classical
  let L:=X.toList
  have nodup : L.Nodup := X.nodup_toList
  have len : L.length=2 ∨ L.length=4 := by simpa [L] using small
  have sumL : (L.map (fun e => signed (sign e.1) (P e.1))).sum=0 := by
    simpa only [L,Finset.sum_map_toList] using h
  have parL : (L.map (fun e => signed (sign e.1) (1 : ZMod 4))).sum≠2 := by
    simpa only [L,Finset.sum_map_toList] using parity
  revert nodup len sumL parL
  generalize L=l
  intro nd hl hs hp
  rcases l with _|⟨a,l⟩
  · simp at hl
  rcases l with _|⟨b,l⟩
  · simp at hl
  rcases l with _|⟨c,l⟩
  · exact reject2 P sign a.1 b.1 inj (by simpa [add_assoc] using hs) (by simpa [add_assoc] using hp)
  rcases l with _|⟨d,l⟩
  · simp at hl
  rcases l with _|⟨e,l⟩
  · have distinct : ¬ (a.1=b.1 ∧ a.1=c.1 ∧ a.1=d.1) := by
      rintro ⟨ab,ac,_⟩
      have clash : a=b ∨ a=c ∨ b=c := by
        rcases a with ⟨x,i⟩
        rcases b with ⟨y,j⟩
        rcases c with ⟨z,k⟩
        dsimp at ab ac
        subst y
        subst z
        cases i <;> cases j <;> cases k <;> simp
      simp only [List.nodup_cons,List.mem_cons,List.mem_singleton] at nd
      rcases clash with hh|hh|hh
      · exact nd.1 (Or.inl hh)
      · exact nd.1 (Or.inr (Or.inl hh))
      · exact nd.2.1 (Or.inl hh)
    exact reject4 P sign _ _ _ _ pairs fours distinct (by simpa [add_assoc] using hs) (by simpa [add_assoc] using hp)
  · simp at hl

end PEqualNP.Outside.GraySmall707
