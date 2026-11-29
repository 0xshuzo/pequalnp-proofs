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
namespace PEqualNP.Outside.L_meta_69753.Shore

def encode (a b c : Bool) : Fin 8 :=
  ⟨(if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0), by
    cases a <;> cases b <;> cases c <;> decide⟩
def pick (a b c d e : Fin 8) (i : Fin 5) : Fin 8 :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
def selected (a b c : Bool) (k : Fin 3) := if k = 0 then a else if k = 1 then b else c
theorem read : ∀ (a b c : Bool) (k : Fin 3), (encode a b c).val.testBit k.val = selected a b c k :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five0 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 0 b c d e i).val.testBit k.val = true → (pick 0 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five1 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 1 b c d e i).val.testBit k.val = true → (pick 1 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five2 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 2 b c d e i).val.testBit k.val = true → (pick 2 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five3 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 3 b c d e i).val.testBit k.val = true → (pick 3 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five4 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 4 b c d e i).val.testBit k.val = true → (pick 4 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five5 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 5 b c d e i).val.testBit k.val = true → (pick 5 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five6 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 6 b c d e i).val.testBit k.val = true → (pick 6 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five7 : ∀ b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick 7 b c d e i).val.testBit k.val = true → (pick 7 b c d e j).val.testBit k.val = true :=
  by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem five : ∀ a b c d e : Fin 8, ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3,
    (pick a b c d e i).val.testBit k.val = true → (pick a b c d e j).val.testBit k.val = true :=
  by
    intro a
    fin_cases a
    · exact five0
    · exact five1
    · exact five2
    · exact five3
    · exact five4
    · exact five5
    · exact five6
    · exact five7

theorem clash (f : Fin 5 → Fin 3 → Bool) :
    ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 3, f i k = true → f j k = true := by
  let v := fun i => encode (f i 0) (f i 1) (f i 2)
  obtain ⟨i,j,ne,le⟩ := five (v 0) (v 1) (v 2) (v 3) (v 4)
  have get (t : Fin 5) : pick (v 0) (v 1) (v 2) (v 3) (v 4) t = v t := by
    fin_cases t <;> rfl
  have bits (t : Fin 5) (k : Fin 3) : (v t).val.testBit k.val = f t k := by
    rw [show (v t).val.testBit k.val = selected (f t 0) (f t 1) (f t 2) k from read _ _ _ _]
    fin_cases k <;> rfl
  refine ⟨i,j,ne,?_⟩
  simpa only [get,bits] using le

theorem four {α : Type} [DecidableEq α] [Inhabited α] (s : Finset α) (P : Fin 5 → α → Prop)
    (h : ∀ i j : Fin 5, i ≠ j → ∃ w ∈ s, P i w ∧ ¬ P j w) : 4 ≤ s.card := by
  classical
  by_contra! hsmall
  let l := s.toList
  have len : l.length < 4 := by simpa [l] using hsmall
  let f := fun (i : Fin 5) (k : Fin 3) => decide (P i (l.getD k.val default))
  obtain ⟨i,j,ne,le⟩ := clash f
  obtain ⟨w,hw,pi,pj⟩ := h i j ne
  have hmem : w ∈ l := by simpa [l] using hw
  obtain ⟨v,hv,heq⟩ := List.getElem_of_mem hmem
  let k : Fin 3 := ⟨v, by omega⟩
  have get : l.getD k.val default = w := by simpa [k,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hv] using heq
  have fi : f i k = true := by
    change decide (P i (l.getD k.val default)) = true
    rw [get]
    exact decide_eq_true pi
  have fj := le k fi
  change decide (P j (l.getD k.val default)) = true at fj
  rw [get] at fj
  exact pj (of_decide_eq_true fj)

end PEqualNP.Outside.L_meta_69753.Shore
namespace PEqualNP.Outside.L_meta_69753.Lower
def IsRow (w : Wire) : Prop := ∃ a : Set (Fin 5), w = {p | p.1 ∈ a}
def IsCol (w : Wire) : Prop := ∃ a : Set (Fin 5), w = {p | p.2 ∈ a}

theorem rowSplit : ∀ i j : Fin 5, i ≠ j → ∃ t : Fin 5, (i,t) ∈ target ∧ (j,t) ∉ target := by
  unfold target
  change ∀ i j : Fin 5, i ≠ j → ∃ t : Fin 5, (26957187 : Nat).testBit (5*i.val+t.val) = true ∧ ¬ ((26957187 : Nat).testBit (5*j.val+t.val) = true)
  decide +kernel
theorem colSplit : ∀ i j : Fin 5, i ≠ j → ∃ t : Fin 5, (t,i) ∈ target ∧ (t,j) ∉ target := by
  unfold target
  change ∀ i j : Fin 5, i ≠ j → ∃ t : Fin 5, (26957187 : Nat).testBit (5*t.val+i.val) = true ∧ ¬ ((26957187 : Nat).testBit (5*t.val+j.val) = true)
  decide +kernel

theorem price (s : Finset Wire) (free : ∀ w ∈ s, w ∈ init)
    (sep : ∀ p ∈ target, ∀ q ∉ target, ∃ w ∈ s, p ∈ w ∧ q ∉ w) : 8 ≤ s.card := by
  classical
  let R := s.filter IsRow
  let C := s.filter (fun w => ¬ IsRow w)
  have rq : 4 ≤ R.card := by
    apply PEqualNP.Outside.L_meta_69753.Shore.four R (fun i w => (i,0) ∈ w)
    intro i j ne
    obtain ⟨t,hi,hj⟩ := rowSplit i j ne
    obtain ⟨w,hw,wi,wj⟩ := sep _ hi _ hj
    rcases (free w hw : IsRow w ∨ IsCol w) with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · refine ⟨_,Finset.mem_filter.mpr ⟨hw,⟨a,rfl⟩⟩,wi,wj⟩
    · exact (wj wi).elim
  have cq : 4 ≤ C.card := by
    apply PEqualNP.Outside.L_meta_69753.Shore.four C (fun i w => (0,i) ∈ w)
    intro i j ne
    obtain ⟨t,hi,hj⟩ := colSplit i j ne
    obtain ⟨w,hw,wi,wj⟩ := sep _ hi _ hj
    have nr : ¬ IsRow w := by
      rintro ⟨a,rfl⟩
      exact wj wi
    obtain ⟨b,rfl⟩ := (free w hw : IsRow w ∨ IsCol w).resolve_left nr
    exact ⟨_,Finset.mem_filter.mpr ⟨hw,nr⟩,wi,wj⟩
  have sizes : R.card + C.card = s.card := Finset.card_filter_add_card_filter_not ..
  omega

theorem seven (gs : List G) (h : target ∈ gs.foldl step init) : 7 ≤ gs.length := by
  obtain ⟨s,free,bound,sep⟩ := small_basis gs h
  have hs := price s free sep
  omega
end PEqualNP.Outside.L_meta_69753.Lower
