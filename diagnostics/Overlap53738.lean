import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_53738.KW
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

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

def Rect {P N X : Type} (f : P → N → X) : Prop :=
  ∀p q i j, f p i=f q j → f p j=f p i

def refineTag {P N X : Type} [DecidableEq X] (f : P→N→X) (z a b : X) (tag : P→N→Bool) (p : P) (n : N) :=
  if f p n=z then if tag p n then a else b else f p n

theorem refine_rect {P N X : Type} [DecidableEq X] (f : P→N→X) (z a b : X) (tag : P→N→Bool)
    (shape : Rect f) (absent : ∀p n,f p n≠a ∧ f p n≠b)
    (side : (∀p i j,tag p i=tag p j) ∨ (∀p q j,tag p j=tag q j)) :
    Rect (refineTag f z a b tag) := by
  let back (w : X) := if w=a ∨ w=b then z else w
  have undo (p : P) (n : N) : back (refineTag f z a b tag p n)=f p n := by
    by_cases eq : f p n=z
    · cases h : tag p n <;> simp [refineTag,eq,h,back]
    · simp [refineTag,eq,back,(absent p n).1,(absent p n).2]
  intro p q i j he
  have orig:=congrArg back he
  rw [undo,undo] at orig
  have corner := shape p q i j orig
  by_cases hit : f p i=z
  · have hd : f p j=z := corner.trans hit
    have hq : f q j=z := orig.symm.trans hit
    rcases side with rows|cols
    · simp only [refineTag,hd,hit,if_pos,rows p j i]
    · have e : refineTag f z a b tag p j=refineTag f z a b tag q j := by
        simp only [refineTag,hd,hq,if_pos,cols p q j]
      exact e.trans he.symm
  · simp [refineTag,corner,hit]

def ANDOR {X : Type} [DecidableEq (X→Bool)] (a b : X→Bool) : Finset (X→Bool) :=
  {fun r=>a r && b r,fun r=>a r || b r}

theorem disjointKeep {X : Type} [DecidableEq X] {a b z : X} {s t : Finset X} {k : Nat}
    (ss : s=insert a (insert b t)) (fresh : z∉s) (room : s.card=k+2)
    (budget : (insert z t).card≤k+1) : a∉t ∧ b∉t ∧ (insert z t).card=k+1 := by
  have zt : z∉t := fun h=>fresh (ss ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  rw [Finset.card_insert_of_notMem zt] at budget ⊢
  have sa := Finset.card_insert_le a (insert b t)
  have sb := Finset.card_insert_le b t
  rw [ss] at room
  constructor
  · intro ha
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem ha)] at room
    omega
  constructor
  · intro hb
    rw [Finset.insert_eq_of_mem hb] at room sa
    have ch:= Finset.card_insert_le a t
    omega
  · omega

theorem rectangles {X P N : Type} [DecidableEq (X→Bool)] (pos : P→X) (neg : N→X)
    (goal : X→Bool) (hp : ∀p,goal (pos p)=true) (hn : ∀n,goal (neg n)=false)
    {k : Nat} {s : Finset (X→Bool)} (run : live ANDOR goal k s) (tight : s.card=k+1) :
    ∃f : P→N→(X→Bool), Rect f ∧ ∀p n,f p n∈s ∧ (f p n) (pos p)=true ∧ (f p n) (neg n)=false := by
  induction k generalizing s with
  | zero =>
    change s={goal} at run
    subst s
    exact ⟨fun _ _=>goal,fun _ _ _ _ _=>rfl,fun p n=>⟨Finset.mem_singleton_self _,hp p,hn n⟩⟩
  | succ k ih =>
    rcases run with skip|⟨a,ha,b,hb,ne,z,hz,out,t,ss,tail⟩
    · have :=live_card skip
      omega
    obtain ⟨na,nb,ht⟩:=disjointKeep ss out tight (live_card tail)
    obtain ⟨f,shape,sound⟩:=ih tail ht
    have avoid (p : P) (n : N) : f p n≠a ∧ f p n≠b := by
      rcases Finset.mem_insert.mp (sound p n).1 with hh|hh
      · exact ⟨fun x=>out ((x.symm.trans hh) ▸ ha),fun x=>out ((x.symm.trans hh) ▸ hb)⟩
      · exact ⟨fun x=>na (x ▸ hh),fun x=>nb (x ▸ hh)⟩
    have keep (p : P) (n : N) (ne' : f p n≠z) : f p n∈s := by
      rw [ss]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp (sound p n).1).resolve_left ne'))
    have ops : z=(fun r=>a r && b r) ∨ z=(fun r=>a r || b r) := by simpa [ANDOR] using hz
    rcases ops with op|op
    · let test (_ : P) (n : N) := !(a (neg n))
      refine ⟨refineTag f z a b test,refine_rect _ _ _ _ _ shape avoid (.inr (fun _ _ _=>rfl)),?_⟩
      intro p n
      by_cases eq : f p n=z
      · obtain ⟨_,y,no⟩:=sound p n
        rw [eq,op] at y no
        cases h : a (neg n) <;> simp [refineTag,eq,test,h] <;> simp_all
      · simpa only [refineTag,if_neg eq] using And.intro (keep p n eq) (sound p n).2
    · let test (p : P) (_ : N) := a (pos p)
      refine ⟨refineTag f z a b test,refine_rect _ _ _ _ _ shape avoid (.inl (fun _ _ _=>rfl)),?_⟩
      intro p n
      by_cases eq : f p n=z
      · obtain ⟨_,y,no⟩:=sound p n
        rw [eq,op] at y no
        cases h : a (pos p) <;> simp [refineTag,eq,test,h] <;> simp_all
      · simpa only [refineTag,if_neg eq] using And.intro (keep p n eq) (sound p n).2
def Only {X P N : Type} (pos : P→X) (neg : N→X) (s : Finset (X→Bool)) (w : X→Bool) (p : P) (n : N) : Prop :=
  ∀v∈s, v (pos p)=true → v (neg n)=false → v=w

theorem privateCross {X P N : Type} [DecidableEq (X→Bool)] (pos : P→X) (neg : N→X)
    (goal : X→Bool) (hp : ∀p,goal (pos p)=true) (hn : ∀n,goal (neg n)=false)
    {k : Nat} {s : Finset (X→Bool)} (tight : s.card=k+1)
    {u v : X→Bool} (uv : u≠v) {p q r : P} {i j t : N}
    (ua : Only pos neg s u p i) (ub : Only pos neg s u q j)
    (va : Only pos neg s v p t) (vb : Only pos neg s v r j) :
    ¬live ANDOR goal k s := by
  intro run
  obtain ⟨f,shape,sound⟩ := rectangles pos neg goal hp hn run tight
  have label (x : P) (y : N) (w : X→Bool) (h : Only pos neg s w x y) : f x y=w := by
    obtain ⟨hm,h1,h0⟩:=sound x y
    exact h _ hm h1 h0
  have fu:=label _ _ _ ua
  have gu:=label _ _ _ ub
  have fv:=label _ _ _ va
  have gv:=label _ _ _ vb
  have crossU := (shape p q i j (fu.trans gu.symm)).trans fu
  have crossV := (shape p r t j (fv.trans gv.symm)).trans fv
  exact uv (crossU.symm.trans crossV)
end PEqualNP.Outside.L_meta_53738.KW
