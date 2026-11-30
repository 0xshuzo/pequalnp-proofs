import PEqualNP.Defs

namespace EarlyFlats

def span (base : Nat) : List Nat → List Nat
  | [] => [base]
  | d :: ds => let previous := span base ds
               previous ++ previous.map (fun x => x ^^^ d)

theorem stays {P : Nat → Prop} (closed : ∀ a b c, P a → P b → P c → P (a ^^^ b ^^^ c))
    (anchor : Nat) (pa : P anchor) (pairs : List Nat) (known : ∀ b∈pairs, P b)
    (x : Nat) (px : P x) : ∀ y∈span x (pairs.map (fun b => anchor ^^^ b)), P y := by
  induction pairs with
  | nil => simpa [span] using px
  | cons b bs ih =>
    have h := ih (fun c hc => known c (List.mem_cons_of_mem _ hc))
    intro y hy
    simp only [List.map_cons,span,List.mem_append,List.mem_map] at hy
    rcases hy with e|⟨z,hz,rfl⟩
    · exact h y e
    · simpa only [Nat.xor_assoc] using closed z anchor b (h z hz) pa (known b (by simp))

def pass (allowed : Nat → Bool) (anchor : Nat) (basis : List Nat) (x : Nat) :=
  (span x (basis.map (fun b => anchor ^^^ b))).all allowed

theorem bounds {P : Nat → Prop} (closed : ∀ a b c, P a → P b → P c → P (a ^^^ b ^^^ c))
    (anchor : Nat) (pa : P anchor) (basis : List Nat) (known : ∀ b∈basis, P b)
    (allowed : Nat → Bool) (ab : ∀ x, P x → allowed x=true) (x : Nat) (px : P x) :
    pass allowed anchor basis x=true := by
  apply List.all_eq_true.mpr
  intro y hy
  exact ab y (stays closed anchor pa basis known x px y hy)

theorem two {P Q : Nat → Prop} {p q : Nat → Bool}
    (pclose : ∀ a b c, P a → P b → P c → P (a ^^^ b ^^^ c))
    (qclose : ∀ a b c, Q a → Q b → Q c → Q (a ^^^ b ^^^ c))
    (s t : Nat) (ps : P s) (qt : Q t) (u v : List Nat)
    (pu : ∀ b∈u, P b) (qv : ∀ b∈v, Q b)
    (ph : ∀ x, P x → p x=true) (qh : ∀ x, Q x → P x ∨ q x=true) :
    ∀ x, P x ∨ Q x → pass p s u x=true ∨
      pass (fun y => pass p s u y || q y) t v x=true := by
  have first := bounds pclose s ps u pu p ph
  intro x hx
  rcases hx with px|qx
  · exact Or.inl (first x px)
  · right
    apply bounds qclose t qt v qv _ _ x qx
    intro y yy
    rcases qh y yy with a|b
    · simp [first y a]
    · simp [b]
end EarlyFlats
