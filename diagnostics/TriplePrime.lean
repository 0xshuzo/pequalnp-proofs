import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_135.TriplePrime

structure Three (α : Type) where
  a : α
  b : α
  c : α
deriving DecidableEq

def profiles {α : Type} (xs : List α) : List (Three α) :=
  xs.flatMap (fun a => xs.flatMap (fun b => xs.map (fun c => ⟨a,b,c⟩)))

theorem in_profiles {α : Type} {xs : List α} (v : Three α)
    (a : v.a ∈ xs) (b : v.b ∈ xs) (c : v.c ∈ xs) : v ∈ profiles xs := by
  obtain ⟨x,y,z⟩ := v
  exact List.mem_flatMap.mpr ⟨x,a,List.mem_flatMap.mpr ⟨y,b,List.mem_map.mpr ⟨z,c,rfl⟩⟩⟩

def partials : List (Three (Option Bool)) := profiles [none,some false,some true]
def totals : List (Three Bool) := profiles [false,true]

theorem option_mem (v : Option Bool) : v ∈ ([none,some false,some true] : List (Option Bool)) := by
  cases v with
  | none => decide
  | some b => cases b <;> decide

theorem partial_mem (v : Three (Option Bool)) : v ∈ partials :=
  in_profiles v (option_mem _) (option_mem _) (option_mem _)

def fits (g : Three (Option Bool)) (v : Three Bool) : Bool :=
  (g.a.isNone || g.a == some v.a) && (g.b.isNone || g.b == some v.b) &&
  (g.c.isNone || g.c == some v.c)

def lowGuard (g : Three (Option Bool)) : Bool :=
  g.a == some true && g.b == some true && g.c == some true

def rawPair (g g' h h' : Option Bool) : Bool :=
  g == some true && g' == some true && h.isSome && h == h'

def raw (g h : Three (Option Bool)) : Bool :=
  rawPair g.a g.b h.a h.b || rawPair g.a g.c h.a h.c || rawPair g.b g.c h.b h.c

def samePair (g g' h h' : Bool) : Bool := g && g' && h == h'

def collides (g h : Three Bool) : Bool :=
  samePair g.a g.b h.a h.b || samePair g.a g.c h.a h.c || samePair g.b g.c h.b h.c

def goodB (g h : Three (Option Bool)) : Bool :=
  lowGuard g || raw g h || totals.any (fun x => totals.any (fun y =>
    fits g x && fits h y && !(collides x y)))

theorem checked : partials.all (fun g => partials.all (goodB g)) = true := by decide +kernel

/-- A conflicting ordinary partial assignment to the three two-bit words already
forces either one physical collision, or membership of all three words in the
designated two-hole half. These are all possible prime ordinary consequences. -/
theorem complete (g h : Three (Option Bool))
    (blocked : ∀ x y, fits g x = true → fits h y = true → collides x y = true) :
    lowGuard g = true ∨ raw g h = true := by
  have a := List.all_eq_true.mp checked g (partial_mem g)
  have b : goodB g h = true := List.all_eq_true.mp a h (partial_mem h)
  by_cases gl : lowGuard g = true
  · exact Or.inl gl
  by_cases hl : raw g h = true
  · exact Or.inr hl
  have cg : lowGuard g = false := Bool.eq_false_iff.mpr gl
  have ch : raw g h = false := Bool.eq_false_iff.mpr hl
  simp only [goodB,cg,ch,Bool.false_or] at b
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp b
  obtain ⟨y,_,hy⟩ := List.any_eq_true.mp hx
  have parts := Bool.and_eq_true.mp hy
  have fitted := Bool.and_eq_true.mp parts.1
  have yes := blocked x y fitted.1 fitted.2
  simp [yes] at parts

end PEqualNP.Outside.L_pcx_135.TriplePrime
