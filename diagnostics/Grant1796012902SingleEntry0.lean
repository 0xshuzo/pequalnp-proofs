import PEqualNP.Defs

namespace Grant9792.SingleEntry
variable {U V I : Type}
def enabled (S : Sum U V → Prop) (u : U) (v : V) := S (.inl u) ∨ S (.inr v)
def pure (S : Sum U V → Prop) := (∀u, ¬S (.inl u)) ∨ (∀v, ¬S (.inr v))

/-- A single channel formed solely by ANDs of shore-pure sums cannot
supply two disjoint dyads of a square-free bipartite graph. -/
theorem noMatching (G : U → V → Prop) (f : I → Sum U V → Prop)
    (shore : ∀i,pure (f i)) (safe : ∀u v,(∀i,enabled (f i) u v) → G u v)
    (square : ∀ a c b d,a≠c → b≠d → G a b → G a d → G c b → G c d → False)
    {a c : U} {b d : V} (ac : a≠c) (bd : b≠d)
    (one : ∀i,enabled (f i) a b) (two : ∀i,enabled (f i) c d) : False := by
  have cross (x z : U) (y w : V)
      (p : ∀i,enabled (f i) x y) (q : ∀i,enabled (f i) z w) :
      ∀i,enabled (f i) x w := by
    intro i
    rcases shore i with noleft|noright
    · exact Or.inr ((q i).resolve_left (noleft z))
    · exact Or.inl ((p i).resolve_right (noright y))
  exact square a c b d ac bd (safe a b one) (safe a d (cross a c b d one two))
    (safe c b (cross c a d b two one)) (safe c d two)

/-- A nonempty original wire at a unique OR-entry gives its downstream
raw partners one common neighbor. This enforces their shore purity. -/
theorem partnerShore {W : Type} (side : W→Bool) (G : W→W→Prop)
    (across : ∀i j,G i j → side i≠side j) (q : W) (T : W→Prop)
    (edge : ∀t,T t → G q t) : ∀t,T t → side t=(!side q) := by
  intro t ht
  have ne := across q t (edge t ht)
  cases l : side q <;> cases r : side t <;> simp_all

end Grant9792.SingleEntry
