import PEqualNP.Defs

namespace Grant9792.Crop
variable {V : Type} [DecidableEq V]
abbrev M (V : Type) := Finset V

def ready (B : Finset (M V)) (xs : List (M V)) (q : M V) : Prop := q∈B ∨ q∈xs
inductive Bank (B : Finset (M V)) : List (M V) → Prop
| nil : Bank B []
| merge {xs a b} (old : Bank B xs) (left : ready B xs a) (right : ready B xs b) :
    Bank B ((a∪b)::xs)

/-- Simultaneous projection with arbitrary fanout. Every protected output
is available unchanged, and every original output is available restricted
to the chosen mask. Exactly one union per original union suffices. -/
theorem preserve {B : Finset (M V)} {xs : List (M V)} (prog : Bank B xs)
    (H : M V) (P : M V → Prop) (down : ∀ {a s}, a⊆s → P s → P a)
    (base : ∀ q∈B, q∩H∈B)
    (publicCrop : ∀ q, P q → q⊆H ∨ q∩H∈B) :
    ∃ ys, Bank B ys ∧ ys.length=xs.length ∧
      ∀ q, ready B xs q → (P q → ready B ys q) ∧ ready B ys (q∩H) := by
  classical
  induction prog with
  | nil =>
    refine ⟨[],.nil,rfl,?_⟩
    intro q h
    have b : q∈B := h.resolve_right (by simp)
    exact ⟨fun _=>Or.inl b,Or.inl (base q b)⟩
  | @merge xs a b old ha hb ih =>
    obtain ⟨ys,prod,len,avail⟩ := ih
    have push {q : M V} {t : M V} (h : ready B ys q) : ready B (t::ys) q := by
      rcases h with base|mem
      · exact Or.inl base
      · exact Or.inr (List.mem_cons_of_mem _ mem)
    have known {q : M V} (h : ready B ((a∪b)::xs) q) :
        q=a∪b ∨ ready B xs q := by
      rcases h with base|mem
      · exact Or.inr (Or.inl base)
      · rcases List.mem_cons.mp mem with eq|prev
        · exact Or.inl eq
        · exact Or.inr (Or.inr prev)
    by_cases pub : P (a∪b)
    · have pa := down (Finset.subset_union_left : a⊆a∪b) pub
      have pb := down (Finset.subset_union_right : b⊆a∪b) pub
      refine ⟨(a∪b)::ys,.merge prod ((avail a ha).1 pa) ((avail b hb).1 pb),by simp [len],?_⟩
      intro q h
      rcases known h with rfl|prev
      · have here : ready B ((a∪b)::ys) (a∪b) := Or.inr (List.mem_cons_self ..)
        refine ⟨fun _=>here,?_⟩
        rcases publicCrop (a∪b) pub with sub|bse
        · simpa only [Finset.inter_eq_left.mpr sub] using here
        · exact Or.inl bse
      · exact ⟨fun p=>push ((avail q prev).1 p),push (avail q prev).2⟩
    · have e : (a∪b)∩H = (a∩H)∪(b∩H) := by ext i; simp only [Finset.mem_inter, Finset.mem_union]; tauto
      refine ⟨((a∩H)∪(b∩H))::ys,.merge prod (avail a ha).2 (avail b hb).2,by simp [len],?_⟩
      intro q h
      rcases known h with rfl|prev
      · refine ⟨fun p=>False.elim (pub p),?_⟩
        exact Or.inr (List.mem_cons.mpr (Or.inl e))
      · exact ⟨fun p=>push ((avail q prev).1 p),push (avail q prev).2⟩

/-- The protected supports are the possible raw shores of direct products.
On a square-free board every intersection of distinct neighborhoods is
empty or a singleton; both supports are free at the primary inputs. -/
theorem neighborhood {B : Finset (M V)} (N : V → M V) (c : V)
    (tiny : ∀ s : M V, (∀ x∈s, ∀ y∈s, x=y) → s∈B)
    (unique : ∀ i, i≠c → ∀ x∈N i, x∈N c → ∀ y∈N i, y∈N c → x=y)
    (q : M V) (hp : ∃i,q⊆N i) : q⊆N c ∨ q∩N c∈B := by
  obtain ⟨i,h⟩ := hp
  by_cases eq : i=c
  · subst i
    exact Or.inl h
  · right
    apply tiny
    intro x hx y hy
    obtain ⟨xq,xc⟩ := Finset.mem_inter.mp hx
    obtain ⟨yq,yc⟩ := Finset.mem_inter.mp hy
    exact unique i eq x (h xq) xc y (h yq) yc

end Grant9792.Crop
