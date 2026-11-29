import PEqualNP.Defs

namespace SharedFactor
-- The values of the two decoders can be different between exterior contexts.
theorem decoderShape (d : Bool → Bool) (sep : d false ≠ d true) :
    ∀ v, d v = Bool.xor v (d false) := by
  intro v
  cases a : d false <;> cases b : d true <;> cases v <;> simp_all

theorem mixedColumn {I C : Type} (h : I → Bool) (d : C → Bool → Bool) (c : C)
    {x y : I} (distinct : d c (h x) ≠ d c (h y)) :
    ∀ z, d c (h z) = Bool.xor (h z) (d c false) := by
  have sep : d c false ≠ d c true := by
    intro eq
    cases hx : h x <;> cases hy : h y <;> simp_all
  exact fun z => decoderShape (d c) sep (h z)

-- Transporting across an edge of a two-coloured incidence system equals
-- XOR with the edge label. One odd closed walk is a contradiction.
def total : List Bool → Bool
  | [] => false
  | x::xs => Bool.xor x (total xs)

inductive Walk {V : Type} (edge : V → V → Bool → Prop) : V → V → List Bool → Prop
  | stop (v : V) : Walk edge v v []
  | step {u v w b bs} : edge u v b → Walk edge v w bs → Walk edge u w (b::bs)

theorem telescope {V : Type} {edge : V → V → Bool → Prop}
    (phase : V → Bool) (sound : ∀ x y b, edge x y b → Bool.xor (phase x) (phase y)=b)
    {x y bs} (path : Walk edge x y bs) : total bs=Bool.xor (phase x) (phase y) := by
  induction path with
  | stop v => cases e : phase v <;> rfl
  | @step u v w b bs first rest ih =>
    rw [total,ih,←sound u v b first]
    cases phase u <;> cases phase v <;> cases phase w <;> rfl

theorem oddClosed {V : Type} {edge : V → V → Bool → Prop} {v bs} (w : Walk edge v v bs)
    (odd : total bs=true) :
    ¬∃ phase : V → Bool, ∀ x y b, edge x y b → Bool.xor (phase x) (phase y)=b := by
  rintro ⟨p,h⟩
  have hh := telescope p h w
  rw [odd] at hh
  cases hp : p v <;> rw [hp] at hh <;> contradiction
end SharedFactor
