import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69753.Lower
section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

end Live

abbrev Pt := Fin 5 × Fin 5
abbrev Wire := Set Pt
abbrev G := Wire × Wire × Bool

def init : Set Wire := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨
    (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
def step (A : Set Wire) (g : G) : Set Wire := A ∪
    {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}
def target : Wire := {p | (26957187 : Nat).testBit (5*p.1.val+p.2.val) = true}
noncomputable def ops (a b : Wire) : Finset Wire := by
  classical
  exact {a ∩ b, a ∪ b}

theorem program {goal : Wire} (gs : List G) (A : Finset Wire)
    (h : goal ∈ gs.foldl step (A : Set Wire)) : build ops goal gs.length A := by
  classical
  induction gs generalizing A with
  | nil => exact h
  | cons g gs ih =>
    rcases g with ⟨a,b,op⟩
    let z : Wire := if op then a ∩ b else a ∪ b
    by_cases ready : a ∈ A ∧ b ∈ A
    · have eq : step (A : Set Wire) (a,b,op) = ((insert z A : Finset Wire) : Set Wire) := by
        ext w
        simp [step,z,ready.1,ready.2,or_comm]
      simp only [List.foldl_cons,eq] at h
      have tail := ih (insert z A) h
      by_cases old : z ∈ A
      · exact Or.inl (by simpa [Finset.insert_eq_of_mem old] using tail)
      · have ne : a ≠ b := by
          intro same
          subst b
          cases op <;> simp [z,ready.1] at old
        have mem : z ∈ ops a b := by cases op <;> simp [ops,z]
        exact Or.inr ⟨a,ready.1,b,ready.2,ne,z,mem,tail⟩
    · have eq : step (A : Set Wire) (a,b,op) = (A : Set Wire) := by
        ext w
        by_cases aa : a ∈ A
        · have hb : b ∉ A := fun hb => ready ⟨aa,hb⟩
          simp [step,hb]
        · simp [step,aa]
      exact Or.inl (ih A (by simpa only [List.foldl_cons,eq] using h))

theorem small_basis (gs : List G) (h : target ∈ gs.foldl step init) :
    ∃ s : Finset Wire, (∀ w ∈ s, w ∈ init) ∧ s.card ≤ gs.length + 1 ∧
      ∀ p ∈ target, ∀ q ∉ target, ∃ w ∈ s, p ∈ w ∧ q ∉ w := by
  classical
  let A := init.toFinset
  have hA : (↑A : Set Wire) = init := by simp [A]
  have hb := program gs A (by simpa only [hA] using h)
  obtain ⟨s,hs,run⟩ := compress hb
  refine ⟨s,fun w hw => by simpa [A] using hs hw,live_card run,?_⟩
  intro p hp q hq
  apply live_separates (fun w : Wire => p ∈ w ∧ q ∉ w) ⟨hp,hq⟩ _ run
  intro a b w hw h
  rcases (by simpa [ops] using hw : w = a ∩ b ∨ w = a ∪ b) with rfl | rfl
  · change (p ∈ a ∧ p ∈ b) ∧ ¬(q ∈ a ∧ q ∈ b) at h
    by_cases qa : q ∈ a
    · exact Or.inr ⟨h.1.2,fun qb => h.2 ⟨qa,qb⟩⟩
    · exact Or.inl ⟨h.1.1,qa⟩
  · change (p ∈ a ∨ p ∈ b) ∧ ¬(q ∈ a ∨ q ∈ b) at h
    exact h.1.elim (fun pa => Or.inl ⟨pa,fun qa => h.2 (Or.inl qa)⟩)
      (fun pb => Or.inr ⟨pb,fun qb => h.2 (Or.inr qb)⟩)

end PEqualNP.Outside.L_meta_69753.Lower
namespace PEqualNP.Outside.L_meta_69753.Lower
inductive Tree (α : Type)
  | atom (x : α)
  | pair (o : Bool) (a b : Tree α)

namespace Tree
variable {α : Type} [DecidableEq α]
def value (f : Bool → α → α → α) : Tree α → α
  | .atom x => x
  | .pair o a b => f o (value f a) (value f b)
def count (w : α) : Tree α → Nat
  | .atom x => if x = w then 1 else 0
  | .pair _ a b => count w a + count w b
def replace (z : α) (g : Tree α) : Tree α → Tree α
  | .atom x => if x = z then g else .atom x
  | .pair o a b => .pair o (replace z g a) (replace z g b)
theorem val_replace (f : Bool → α → α → α) (z : α) (g t : Tree α) (hg : value f g = z) :
    value f (replace z g t) = value f t := by
  induction t with
  | atom x => by_cases h : x = z <;> simp [replace,value,h,hg]
  | pair o a b ia ib => simp [replace,value,ia,ib]
theorem count_replace (z w : α) (g t : Tree α) : count w (replace z g t) =
    (if w = z then 0 else count w t) + count z t * count w g := by
  induction t with
  | atom x =>
    by_cases hx : x = z <;> by_cases hw : w = z <;> simp_all [replace,count]
  | pair o a b ia ib =>
    by_cases hw : w = z <;> simp only [replace,count,ia,ib,Nat.add_mul,hw,if_true,if_false] <;> omega

theorem saturated (f : Bool → α → α → α) (target : α) (k : Nat) (s : Finset α)
    (h : live (fun a b => {f false a b,f true a b}) target k s)
    (size : s.card = k+1) : ∃ t : Tree α, value f t = target ∧
    ∀ w : α, count w t = (if w ∈ s then 1 else 0) := by
  induction k generalizing s with
  | zero =>
    change s = {target} at h
    subst s
    refine ⟨.atom target,rfl,?_⟩
    intro w
    by_cases e : target = w <;> simp_all [count,eq_comm]
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,hout,rest,rfl,tail⟩
    · have less := live_card skip
      omega
    · have zr : z ∉ rest := fun h => hout (by simp [h])
      have up := live_card tail
      rw [Finset.card_insert_of_notMem zr] at up
      have ins1 := Finset.card_insert_le b rest
      have ins2 := Finset.card_insert_le a (insert b rest)
      have na : a ∉ insert b rest := by
        intro p
        rw [Finset.insert_eq_of_mem p] at size
        omega
      have nb : b ∉ rest := by
        intro p
        rw [Finset.insert_eq_of_mem p] at size
        have li := Finset.card_insert_le a rest
        omega
      have ar : a ∉ rest := fun h => na (Finset.mem_insert_of_mem h)
      rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb] at size
      have ts : (insert z rest).card = k+1 := by rw [Finset.card_insert_of_notMem zr]; omega
      obtain ⟨t,eval,tick⟩ := ih _ tail ts
      obtain ⟨o,eq⟩ : ∃ o : Bool, f o a b = z := by
        rcases (by simpa using hz : z = f false a b ∨ z = f true a b) with e|e
        · exact ⟨false,e.symm⟩
        · exact ⟨true,e.symm⟩
      let g : Tree α := .pair o (.atom a) (.atom b)
      refine ⟨replace z g t,(val_replace f z g t eq).trans eval,?_⟩
      intro w
      rw [count_replace,tick,tick]
      have za : z ≠ a := fun e => hout (e ▸ ha)
      have zb : z ≠ b := fun e => hout (e ▸ hb)
      by_cases wa : w = a <;> by_cases wb : w = b <;> by_cases wz : w = z <;> by_cases wr : w ∈ rest <;>
        simp_all [g,count,eq_comm]
end Tree
end PEqualNP.Outside.L_meta_69753.Lower
