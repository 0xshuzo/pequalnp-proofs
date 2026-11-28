import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9737.ForkInterpolation
variable {X I : Type}
def Ordered (bank : X → I → Bool) (x y : X) := ∀ i, bank x i = true → bank y i = true

def RequiredOn (d : X → Bool → Bool) (f : X → Bool) (x : X) :=
  f x = true ∧ d x false = false
def RequiredOff (d : X → Bool → Bool) (f : X → Bool) (x : X) :=
  f x = false ∧ d x true = true

theorem exact_shared (bank : X → I → Bool) (d : X → Bool → Bool) (f : X → Bool)
    (mono : ∀ x, d x false = true → d x true = true) :
    (∃ H : (I → Bool) → Bool,
      (∀ a b, (∀ i, a i = true → b i = true) → H a = true → H b = true) ∧
      ∀ x, d x (H (bank x)) = f x) ↔
      (∀ x, d x false = true → f x = true) ∧ (∀ x, f x = true → d x true = true) ∧
      ∀ p n, RequiredOn d f p → RequiredOff d f n → ¬Ordered bank p n := by
  classical
  constructor
  · rintro ⟨H,inc,fit⟩
    constructor
    · intro x low
      have eq := fit x
      cases h : H (bank x) <;> simp only [h] at eq
      · exact eq.symm.trans low
      · exact eq.symm.trans (mono x low)
    constructor
    · intro x yes
      have eq := (fit x).trans yes
      cases h : H (bank x) <;> simp only [h] at eq
      · exact mono x eq
      · exact eq
    · rintro p n ⟨fp,dp⟩ ⟨fn,dn⟩ le
      have hp : H (bank p) = true := by
        cases h : H (bank p)
        · have eq := fit p
          simp [h,dp,fp] at eq
        · rfl
      have hn := inc _ _ le hp
      have eq := fit n
      simp [hn,dn,fn] at eq
  · rintro ⟨low,high,separate⟩
    let H (a : I → Bool) := decide (∃ p, RequiredOn d f p ∧ ∀ i, bank p i = true → a i = true)
    refine ⟨H,?_,?_⟩
    · intro a b le ha
      obtain ⟨p,pos,old⟩ := of_decide_eq_true ha
      exact decide_eq_true ⟨p,pos,fun i h => le i (old i h)⟩
    · intro x
      cases fx : f x with
      | true =>
        cases dx : d x false with
        | false =>
          have hit : H (bank x)=true := decide_eq_true ⟨x,⟨fx,dx⟩,fun _ h => h⟩
          rw [hit,high x fx]
        | true =>
          cases H (bank x)
          · exact dx
          · exact high x fx
      | false =>
        cases dx : d x true with
        | true =>
          have hit : H (bank x)=false := by
            by_contra h
            have yes : H (bank x)=true := by cases hb : H (bank x) <;> simp_all
            obtain ⟨p,dp,le⟩ := of_decide_eq_true yes
            exact separate p x dp ⟨fx,dx⟩ le
          rw [hit]
          cases h : d x false with
          | false => rfl
          | true => exact Bool.noConfusion ((low x h).symm.trans fx)
        | false =>
          cases H (bank x)
          · cases h : d x false with
            | false => rfl
            | true => exact Bool.noConfusion ((mono x h).symm.trans dx)
          · exact dx

def fork (outer : X → Bool → Bool → Bool) (left right : X → Bool → Bool) (x : X) (h : Bool) :=
  outer x (left x h) (right x h)

def two_outputs (bank : X → I → Bool) (outer : X → Bool → Bool → Bool)
    (left right : X → Bool → Bool) (f : X → Bool)
    (increasing : ∀ x, fork outer left right x false = true → fork outer left right x true = true) :=
  exact_shared bank (fork outer left right) f increasing

end PEqualNP.Outside.L_meta_9737.ForkInterpolation
