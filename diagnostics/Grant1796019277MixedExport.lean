import PEqualNP.Defs
namespace MajorityImage
def pairCode (u v : Bool) : Fin 3 := if u then 2 else if v then 1 else 0
theorem pairRecover {a b c d : Bool} (ab : a = true → b = true) (cd : c = true → d = true)
    (same : pairCode a b = pairCode c d) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [pairCode]
theorem bound {A T : Type} [Fintype A] [Fintype T]
    (h u v : A → Bool) (rest : A → T)
    (low : ∀ x, u x = true → h x = true) (high : ∀ x, h x = true → v x = true)
    (separate : ∀ x y, u x = u y → v x = v y → rest x = rest y → x = y) :
    Fintype.card A ≤ 3 * Fintype.card T := by
  let pack := fun x => (pairCode (u x) (v x),rest x)
  have inj : Function.Injective pack := by
    intro x y eq
    have ep := congrArg Prod.fst eq
    have join := pairRecover (fun a => high x (low x a)) (fun a => high y (low y a)) ep
    exact separate x y join.1 join.2 (congrArg Prod.snd eq)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ inj
theorem min855 {n : Nat} (hn : 855 ≤ n)
    (h a b : Fin n → Bool) (rest : Fin n → Fin 8 → Bool)
    (separate : ∀ x y, (a x && h x) = (a y && h y) → (b x || h x) = (b y || h y) →
      rest x = rest y → x = y) : False := by
  have z := bound h (fun x => a x && h x) (fun x => b x || h x) rest
    (fun x hx => (Bool.and_eq_true_iff.mp hx).2)
    (fun x hx => by simp [hx]) separate
  norm_num [Fintype.card_fun] at z
  omega
end MajorityImage
